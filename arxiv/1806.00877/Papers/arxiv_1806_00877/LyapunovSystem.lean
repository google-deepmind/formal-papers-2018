module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoi-To Wai, Zhuoran Yang, Zhaoran Wang,
   Mingyi Hong, "Multi-Agent Reinforcement Learning via Double Averaging Primal-Dual
   Optimization", arXiv:1806.00877 (v4), https://arxiv.org/abs/1806.00877. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_00877.LyapunovBounds

/-!
# Gradient-Consensus Recursion & Full `3 × 3` Lyapunov Delay System (`arXiv:1806.00877v4`)

Completes Appendix A of `arXiv:1806.00877v4` by establishing the gradient-tracker consensus error
bound (Eq. (A.32)) and the full `3 × 3` coupled delayed Lyapunov inequality system
(Eq. (A.33)), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1806_00877.gradConsensusError_succ_le`: delayed bound for the gradient-tracker
  consensus error `E_g(t + 1)` (Eq. (A.32)).
- `Papers.arxiv_1806_00877.pdLyapunovVec_succ_le`: full componentwise `3 × 3` coupled delayed
  Lyapunov inequality system `e(t + 1) ≤ Q(γ) * delayedWindowMax e (2 * M + 1) t`
  (Eq. (A.33)).

## Source correspondence

- `append_betterProof_typo.tex`: Eq. (A.26)–Eq. (A.32)
  (`gradConsensusError_succ_le`), Eq. (A.33) (`pdLyapunovVec_succ_le`).
- `algorithm_betterProof.tex`: Eq. (20).

## Formalization notes

See `Papers/arxiv_1806_00877/README.md` (`## Formalization Notes`) for documented statement
discrepancies in `arXiv:1806.00877v4` (dual step-size scaling `β` vs `1 / β`, `‖U⁻¹‖` vs `‖U‖`,
and `ρ (1 + λ) / M` vs `2 (1 + λ) / M` in `Q(γ)`).
-/

public section

namespace Papers.arxiv_1806_00877

open Matrix
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

private lemma norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A).le_opNorm x
  rw [← Matrix.l2_opNorm_def] at h
  exact h

private lemma toEuclideanLin_mul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  apply WithLp.ofLp_injective 2
  change (A * B) *ᵥ x.ofLp = A *ᵥ (B *ᵥ x.ofLp)
  rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin x = x := by
  apply WithLp.ofLp_injective 2
  change (1 : Matrix n n ℝ) *ᵥ x.ofLp = x.ofLp
  rw [Matrix.one_mulVec]

private lemma l2_opNorm_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
    rw [Finset.sum_insert hx, Finset.sum_insert hx, add_sq]
    linarith [ih hs0, mul_nonneg (mul_nonneg zero_le_two hx0) hsum0]

private lemma sqrt_sum_norm_sq_le_sum {N d : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (∑ i : Fin N, ‖v i‖ ^ 2) ≤ ∑ i : Fin N, ‖v i‖ := by
  have hsq : ∑ i : Fin N, ‖v i‖ ^ 2 ≤ (∑ i : Fin N, ‖v i‖) ^ 2 :=
    sum_sq_le_sq_sum Finset.univ fun i _ ↦ norm_nonneg (v i)
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ norm_nonneg (v i)))

private lemma sum_le_sqrt_card_mul_sqrt_sum_sq {N : ℕ} (a : Fin N → ℝ) :
    ∑ i : Fin N, a i ≤ Real.sqrt (N : ℝ) * Real.sqrt (∑ i : Fin N, a i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun _ ↦ (1 : ℝ)) a
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hsq : (∑ i : Fin N, a i) ^ 2 ≤
      (Real.sqrt (N : ℝ) * Real.sqrt (∑ i : Fin N, a i ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i))]
    exact hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma sum_Ico_sub {G : Type*} [AddCommGroup G] (f : ℕ → G) {a b : ℕ} (h : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (f (j + 1) - f j) = f b - f a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    abel

private lemma sum_weighted_eq_sum_of_colStochastic {N d : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin N, ∑ j : Fin N, W i j • x j = ∑ j : Fin N, x j := by
  have hcol : (1 : Fin N → ℝ) ᵥ* W = 1 := (mem_doublyStochastic.mp hW).2.2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]
  have hj : ∑ i : Fin N, W i j = 1 := by
    simpa [vecMul, dotProduct] using congrFun hcol j
  rw [hj, one_smul]

private lemma rmsConsensusDispersion_kronIdMap_le {N d : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    (N : ℝ)⁻¹ * Real.sqrt (∑ i : Fin N, ‖(∑ j : Fin N, W i j • x j) - networkAvg x‖ ^ 2) ≤
      consensusRate W * rmsConsensusDispersion x := by
  by_cases hN : N = 0
  · subst hN
    simp [rmsConsensusDispersion_def]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hN_nn : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  have hrow : ∀ i : Fin N, ∑ j : Fin N, W i j = 1 := by
    intro i
    have h1 := congrFun (mem_doublyStochastic.mp hW).2.1 i
    simpa [Matrix.mulVec, dotProduct] using h1
  let u : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ x i - networkAvg x
  have hu_norm : ‖u‖ = Real.sqrt (∑ i : Fin N, ‖x i - networkAvg x‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg u), PiLp.norm_sq_eq_of_L2]
  have hkron : Matrix.kronIdMap (W - Matrix.completeConsensus (Fin N)) u =
      WithLp.toLp 2 fun i ↦ (∑ j : Fin N, W i j • x j) - networkAvg x := by
    apply WithLp.ofLp_injective 2
    funext i
    have hsum_u : ∑ j : Fin N, (N : ℝ)⁻¹ • u j = 0 := by
      rw [← Finset.smul_sum]
      simp only [u, Finset.sum_sub_distrib, smul_sub, ← networkAvg_def,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hNne, one_smul, sub_self]
    change ∑ j : Fin N, (W i j - Matrix.completeConsensus (Fin N) i j) • u j =
      (∑ j : Fin N, W i j • x j) - networkAvg x
    simp only [Matrix.completeConsensus_apply, Fintype.card_fin, sub_smul,
      Finset.sum_sub_distrib, hsum_u, sub_zero]
    simp only [u, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow i, one_smul]
  have hlhs_norm :
      Real.sqrt (∑ i : Fin N, ‖(∑ j : Fin N, W i j • x j) - networkAvg x‖ ^ 2) =
        ‖Matrix.kronIdMap (W - Matrix.completeConsensus (Fin N)) u‖ := by
    rw [hkron, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  rw [hlhs_norm, rmsConsensusDispersion_def, consensusRate_def, ← hu_norm]
  calc (N : ℝ)⁻¹ * ‖Matrix.kronIdMap (W - Matrix.completeConsensus (Fin N)) u‖
      ≤ (N : ℝ)⁻¹ * (‖W - Matrix.completeConsensus (Fin N)‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (norm_kronIdMap_le _ u) hN_nn
    _ = ‖W - Matrix.completeConsensus (Fin N)‖ * ((N : ℝ)⁻¹ * ‖u‖) := by ring

private lemma sum_localDualGrad_eq_sub {M d : ℕ} [NeZero M]
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ) (bi : Fin M → EuclideanSpace ℝ (Fin d))
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ} {bhati : EuclideanSpace ℝ (Fin d)}
    (hA : sampleAvgMat Ap = Ahat) (hC : sampleAvgMat Cp = Chat)
    (hb : (M : ℝ)⁻¹ • ∑ p : Fin M, bi p = bhati)
    (θstar wstar : EuclideanSpace ℝ (Fin d))
    (hd : centralDualGrad Ahat Chat bhati θstar wstar = 0)
    (θs ws : Fin M → EuclideanSpace ℝ (Fin d)) :
    ∑ p : Fin M, localDualGrad (Ap p) (Cp p) (bi p) (θs p) (ws p) =
      ∑ p : Fin M,
        ((Ap p).toEuclideanLin (θs p - θstar) - (Cp p).toEuclideanLin (ws p - wstar)) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hsumA : ∑ p : Fin M, (Ap p).toEuclideanLin θstar = (M : ℝ) • Ahat.toEuclideanLin θstar := by
    rw [← hA, sampleAvgMat_def, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      smul_smul, mul_inv_cancel₀ hMne, one_smul]
  have hsumC : ∑ p : Fin M, (Cp p).toEuclideanLin wstar = (M : ℝ) • Chat.toEuclideanLin wstar := by
    rw [← hC, sampleAvgMat_def, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      smul_smul, mul_inv_cancel₀ hMne, one_smul]
  have hsumb : ∑ p : Fin M, bi p = (M : ℝ) • bhati := by
    rw [← hb, smul_smul, mul_inv_cancel₀ hMne, one_smul]
  have hzero : (M : ℝ) • Ahat.toEuclideanLin θstar - (M : ℝ) • Chat.toEuclideanLin wstar -
      (M : ℝ) • bhati = 0 := by
    rw [← smul_sub, ← smul_sub, ← centralDualGrad_apply Ahat Chat bhati θstar wstar, hd, smul_zero]
  have hdiff0 : (∑ p : Fin M, (Ap p).toEuclideanLin θstar) -
      (∑ p : Fin M, (Cp p).toEuclideanLin wstar) = ∑ p : Fin M, bi p := by
    rw [hsumA, hsumC, hsumb]
    exact sub_eq_zero.mp hzero
  simp_rw [localDualGrad_apply, map_sub]
  simp only [Finset.sum_sub_distrib]
  rw [← hdiff0]
  abel

private lemma pdDual_sub_eq_sum_Ico {N M d : ℕ} [NeZero M]
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ} {bhat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hA : sampleAvgMat Ap = Ahat) (hC : sampleAvgMat Cp = Chat)
    (hb : ∀ i, sampleAvgLocalVec bpi i = bhat i)
    (ρ γ β : ℝ) {pSeq : ℕ → Fin M} (hbd : IsBoundedSampleDelay pSeq)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (hd : ∀ i, centralDualGrad Ahat Chat (bhat i) θstar (wstar i) = 0)
    {t' t : ℕ} (ht'_lo : M + 1 ≤ t') (ht'_hi : t' ≤ t + 1) (i : Fin N) :
    let θSeq := pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
    let wSeq := pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
    wSeq (t + 1) i - wSeq t' i =
      ((β * γ) / (M : ℝ)) • ∑ ℓ ∈ Finset.Ico t' (t + 1), ∑ p : Fin M,
        ((Ap p).toEuclideanLin (θSeq (visitCounter pSeq ℓ p) i - θstar) -
          (Cp p).toEuclideanLin (wSeq (visitCounter pSeq ℓ p) i - wstar i)) := by
  dsimp only
  set θSeq := pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
  set wSeq := pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
  rw [← sum_Ico_sub (fun k ↦ wSeq k i) ht'_hi, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓ_lo : M + 1 ≤ ℓ := ht'_lo.trans (Finset.mem_Ico.mp hℓ).1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  have hstep : wSeq (ℓ + 1) i - wSeq ℓ i =
      (β * γ) • aggDualGrad W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit ℓ i := by
    have hsucc := pdDual_succ_succ W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit k i
    have hagg := pdDualTracker_eq_aggDualGrad_of_ge W Ap Cp bpi ρ γ (β * γ) hbd θInit wInit hℓ_lo i
    have hk1 : k + 1 = ℓ := hk.symm
    have hk2 : k + 2 = ℓ + 1 := by omega
    rw [hk2, hk1] at hsucc
    change wSeq (ℓ + 1) i =
      wSeq ℓ i + (β * γ) • pdDualTracker W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit ℓ i at hsucc
    rw [hsucc, hagg]
    abel
  rw [hstep, aggDualGrad_def, smul_smul, ← div_eq_mul_inv]
  congr 1
  exact sum_localDualGrad_eq_sub Ap Cp (fun p ↦ bpi p i) hA hC
    (by simpa [sampleAvgLocalVec_apply] using hb i) θstar (wstar i) (hd i) _ _

private lemma avgPrimalTracker_succ_sub {N M d : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M) (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (t : ℕ) :
    let θSeq := pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
    let wSeq := pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
    let sSeq := pdPrimalTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
    let pt := pSeq (t + 1)
    let t' := visitCounter pSeq t pt
    networkAvg (sSeq (t + 1)) - networkAvg (sSeq t) =
      ((M : ℝ)⁻¹ * (N : ℝ)⁻¹) • ∑ i : Fin N,
        (localPrimalGrad (Ap pt) ρ (θSeq (t + 1) i) (wSeq (t + 1) i) -
          localPrimalGrad (Ap pt) ρ (θSeq t' i) (wSeq t' i)) := by
  dsimp only
  set θSeq := pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
  set wSeq := pdDual W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
  set sSeq := pdPrimalTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit
  set pt := pSeq (t + 1)
  set t' := visitCounter pSeq t pt
  have hsum : ∑ i : Fin N, sSeq (t + 1) i =
      (∑ i : Fin N, sSeq t i) + (M : ℝ)⁻¹ • ∑ i : Fin N,
        (localPrimalGrad (Ap pt) ρ (θSeq (t + 1) i) (wSeq (t + 1) i) -
          localPrimalGrad (Ap pt) ρ (θSeq t' i) (wSeq t' i)) := by
    have hs : ∀ i, sSeq (t + 1) i = (∑ j : Fin N, W i j • sSeq t j) +
        (M : ℝ)⁻¹ • (localPrimalGrad (Ap pt) ρ (θSeq (t + 1) i) (wSeq (t + 1) i) -
          localPrimalGrad (Ap pt) ρ (θSeq t' i) (wSeq t' i)) := by
      intro i
      simpa [sSeq, θSeq, wSeq, pt, t'] using
        pdPrimalTracker_succ W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t i
    simp_rw [hs]
    rw [Finset.sum_add_distrib, sum_weighted_eq_sum_of_colStochastic hW, Finset.smul_sum]
  rw [networkAvg_def, networkAvg_def, hsum, smul_add, add_sub_cancel_left, smul_smul,
    mul_comm (N : ℝ)⁻¹ (M : ℝ)⁻¹]

private lemma norm_pair_cauchy_le {N : ℕ} (hN : 1 ≤ N)
    {Abar Cbar β x y : ℝ} (hA : 0 ≤ Abar) (hC : 0 ≤ Cbar) :
    Abar * x + (Real.sqrt β * Cbar) * y ≤
      Real.sqrt ((N : ℝ) + 1) * max Abar (Real.sqrt β * Cbar) * Real.sqrt (x ^ 2 + y ^ 2) := by
  set M₀ := max Abar (Real.sqrt β * Cbar)
  have hM₀ : 0 ≤ M₀ := le_trans hA (le_max_left _ _)
  have hsq1 : (Abar * x + (Real.sqrt β * Cbar) * y) ^ 2 ≤
      (Abar ^ 2 + (Real.sqrt β * Cbar) ^ 2) * (x ^ 2 + y ^ 2) := by
    have hid : (Abar ^ 2 + (Real.sqrt β * Cbar) ^ 2) * (x ^ 2 + y ^ 2) -
        (Abar * x + (Real.sqrt β * Cbar) * y) ^ 2 =
        (Abar * y - (Real.sqrt β * Cbar) * x) ^ 2 := by ring
    linarith [sq_nonneg (Abar * y - (Real.sqrt β * Cbar) * x)]
  have h2_le : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hsq2 : Abar ^ 2 + (Real.sqrt β * Cbar) ^ 2 ≤ ((N : ℝ) + 1) * M₀ ^ 2 := by
    have h1 : Abar ^ 2 ≤ M₀ ^ 2 := pow_le_pow_left₀ hA (le_max_left _ _) 2
    have h2 : (Real.sqrt β * Cbar) ^ 2 ≤ M₀ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg β) hC) (le_max_right _ _) 2
    have hsum : Abar ^ 2 + (Real.sqrt β * Cbar) ^ 2 ≤ 2 * M₀ ^ 2 := by linarith
    exact hsum.trans (mul_le_mul_of_nonneg_right h2_le (sq_nonneg M₀))
  have hsq3 : (Abar * x + (Real.sqrt β * Cbar) * y) ^ 2 ≤
      (Real.sqrt ((N : ℝ) + 1) * M₀ * Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 := by
    have hx_y : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    rw [mul_pow, mul_pow, Real.sq_sqrt hN1, Real.sq_sqrt hx_y]
    calc (Abar * x + (Real.sqrt β * Cbar) * y) ^ 2
        ≤ (Abar ^ 2 + (Real.sqrt β * Cbar) ^ 2) * (x ^ 2 + y ^ 2) := hsq1
      _ ≤ (((N : ℝ) + 1) * M₀ ^ 2) * (x ^ 2 + y ^ 2) := mul_le_mul_of_nonneg_right hsq2 hx_y
  have hrhs_nn : 0 ≤ Real.sqrt ((N : ℝ) + 1) * M₀ * Real.sqrt (x ^ 2 + y ^ 2) := by positivity
  exact le_of_sq_le_sq hsq3 hrhs_nn

private lemma aTerm_coeff_combine {Abar Cbar β Unorm γ W₀ W₁ : ℝ} {N M : ℕ}
    (hM : (M : ℝ) ≠ 0) :
    2 * (M : ℝ)⁻¹ * Abar * ((β * γ) * ((M : ℝ) + 1) * (Abar * Real.sqrt (N : ℝ) * W₁ +
      Real.sqrt ((N : ℝ) + 1) * max Abar (Real.sqrt β * Cbar) * Unorm * W₀)) =
      γ * delayCoeff4 Abar Cbar β Unorm N M * W₀ + γ * delayCoeff5 Abar β N M * W₁ := by
  rw [delayCoeff4_def, delayCoeff5_def]
  field_simp [hM]
  ring

private lemma grad_final_combine {M : ℕ}
    {nInv xF xW xρ xA lam ρ γ W₀ W₁ W₂ a₄ a₅ : ℝ}
    (hnInv : 0 ≤ nInv) (htri : xF ≤ xW + xρ + xA)
    (hW : nInv * xW ≤ lam * W₂)
    (hρ : nInv * xρ ≤ delayCoeff6 lam ρ M * W₁ + (γ * ρ / (M : ℝ)) * W₂)
    (hA : nInv * xA ≤ γ * a₄ * W₀ + γ * a₅ * W₁) :
    nInv * xF ≤
      γ * a₄ * W₀ + (γ * a₅ + delayCoeff6 lam ρ M) * W₁ + (lam + γ * ρ / (M : ℝ)) * W₂ := by
  have hmul : nInv * xF ≤ nInv * (xW + xρ + xA) := mul_le_mul_of_nonneg_left htri hnInv
  have hsplit : nInv * (xW + xρ + xA) = nInv * xW + nInv * xρ + nInv * xA := by ring
  have h1 : (γ * a₅ + delayCoeff6 lam ρ M) * W₁ = γ * a₅ * W₁ + delayCoeff6 lam ρ M * W₁ := by
    ring
  have h2 : (lam + γ * ρ / (M : ℝ)) * W₂ = lam * W₂ + (γ * ρ / (M : ℝ)) * W₂ := by ring
  linarith only [hmul, hsplit, hW, hρ, hA, h1, h2]

/-- **Gradient-tracker consensus error recursion (Eq. (A.32))**: for all `t ≥ 2 * M + 1`,
`E_g(t + 1)` satisfies the third row of `Q(γ) * delayedWindowMax`. -/
theorem gradConsensusError_succ_le {N M d : ℕ} [NeZero N] [NeZero M]
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ} (hβ : 0 < β)
    {pSeq : ℕ → Fin M} (hbd : IsBoundedSampleDelay pSeq)
    (hA : sampleAvgMat Ap = Ahat) (hC : sampleAvgMat Cp = Chat)
    (hb : ∀ i, sampleAvgLocalVec bpi i = bhat i)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (hd : ∀ i, centralDualGrad Ahat Chat (bhat i) θstar (wstar i) = 0)
    (U Uinv : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ)
    (hUUinv : U * Uinv = 1)
    {Abar Cbar Unorm : ℝ}
    (hAbar : ∀ p, ‖Ap p‖ ≤ Abar) (hCbar : ∀ p, ‖Cp p‖ ≤ Cbar) (hU : ‖U‖ ≤ Unorm)
    {t : ℕ} (ht : 2 * M + 1 ≤ t) :
    let e := pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv
    gradConsensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit (t + 1) ≤
      γ * delayCoeff4 Abar Cbar β Unorm N M * delayedWindowMax e (2 * M + 1) t 0 +
        (γ * delayCoeff5 Abar β N M + delayCoeff6 (consensusRate W) ρ M) *
          delayedWindowMax e (2 * M + 1) t 1 +
        (consensusRate W + γ * ρ / (M : ℝ)) * delayedWindowMax e (2 * M + 1) t 2 := by
  dsimp only
  set e := pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv
  set W₀ : ℝ := delayedWindowMax e (2 * M + 1) t 0
  set W₁ : ℝ := delayedWindowMax e (2 * M + 1) t 1
  set W₂ : ℝ := delayedWindowMax e (2 * M + 1) t 2
  have hNpos : 0 < N := NeZero.pos N
  have hMpos : 0 < M := NeZero.pos M
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hN_nn : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hNr.le
  have hM_nn : 0 ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr hMr.le
  have hAbar_nn : 0 ≤ Abar := (norm_nonneg (Ap 0)).trans (hAbar 0)
  have hCbar_nn : 0 ≤ Cbar := (norm_nonneg (Cp 0)).trans (hCbar 0)
  have hUnorm_nn : 0 ≤ Unorm := (norm_nonneg U).trans hU
  have ht1 : 1 ≤ t := by omega
  have hM21 : 1 ≤ 2 * M + 1 := by omega
  have htM1 : M + 1 ≤ t := by omega
  have hW₀_nn : 0 ≤ W₀ := delayedWindowMax_nonneg e
    (fun q _ i ↦ pdLyapunovVec_nonneg W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv q i)
    (2 * M + 1) t 0
  have hW₁_nn : 0 ≤ W₁ := delayedWindowMax_nonneg e
    (fun q _ i ↦ pdLyapunovVec_nonneg W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv q i)
    (2 * M + 1) t 1
  have hwin0 : ∀ q, max (t + 1 - (2 * M + 1)) 1 ≤ q → q ≤ t →
      ‖pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv q‖ ≤ W₀ := by
    intro q hlo hhi
    simpa [e, W₀, pdLyapunovVec_zero] using le_delayedWindowMax e ht1 hM21 hlo hhi 0
  have hwin1 : ∀ q, max (t + 1 - (2 * M + 1)) 1 ≤ q → q ≤ t →
      consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit q ≤ W₁ := by
    intro q hlo hhi
    simpa [e, W₁, pdLyapunovVec_one] using le_delayedWindowMax e ht1 hM21 hlo hhi 1
  have hwin2 : gradConsensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t ≤ W₂ := by
    simpa [e, W₂, pdLyapunovVec_two] using
      le_delayedWindowMax e ht1 hM21 (max_le (by omega) ht1) le_rfl 2
  set θSeq := pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
  set wSeq := pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
  set sSeq := pdPrimalTracker W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
  set θbarSeq := avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
  set pt := pSeq (t + 1)
  set t' := visitCounter pSeq t pt
  obtain ⟨ht'_lo_sub, _⟩ := le_visitCounter_of_isBoundedSampleDelay hbd htM1 pt
  have ht'_le : t' ≤ t := visitCounter_le pSeq t pt
  have ht'_lo : M + 1 ≤ t' := by omega
  have ht'_win_lo : max (t + 1 - (2 * M + 1)) 1 ≤ t' := by omega
  have hrow : ∀ i : Fin N, ∑ j : Fin N, W i j = 1 := fun i ↦ by
    have h1 := congrFun (mem_doublyStochastic.mp hW).2.1 i
    simpa [Matrix.mulVec, dotProduct] using h1
  let wTerm : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦
    ∑ j : Fin N, W i j • (sSeq t j - networkAvg (sSeq t))
  let ρTerm : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦
    (ρ / (M : ℝ)) • ((θSeq (t + 1) i - θbarSeq (t + 1)) - (θSeq t' i - θbarSeq t'))
  let aTerm : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦
    (M : ℝ)⁻¹ • ((Ap pt)ᵀ).toEuclideanLin
      ((wSeq (t + 1) i - wSeq t' i) - (N : ℝ)⁻¹ • ∑ j : Fin N, (wSeq (t + 1) j - wSeq t' j))
  have hsplit : ∀ i : Fin N,
      sSeq (t + 1) i - networkAvg (sSeq (t + 1)) = wTerm i + ρTerm i + aTerm i := by
    intro i
    have hs_i : sSeq (t + 1) i = (∑ j : Fin N, W i j • sSeq t j) +
        (M : ℝ)⁻¹ • (localPrimalGrad (Ap pt) ρ (θSeq (t + 1) i) (wSeq (t + 1) i) -
          localPrimalGrad (Ap pt) ρ (θSeq t' i) (wSeq t' i)) := by
      simpa [sSeq, θSeq, wSeq, pt, t'] using
        pdPrimalTracker_succ W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i
    have havg_eq : networkAvg (sSeq (t + 1)) = networkAvg (sSeq t) +
        ((M : ℝ)⁻¹ * (N : ℝ)⁻¹) • ∑ j : Fin N,
          (localPrimalGrad (Ap pt) ρ (θSeq (t + 1) j) (wSeq (t + 1) j) -
            localPrimalGrad (Ap pt) ρ (θSeq t' j) (wSeq t' j)) :=
      (eq_add_of_sub_eq
        (avgPrimalTracker_succ_sub hW Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t)).trans
        (add_comm _ _)
    have hw_eq : (∑ j : Fin N, W i j • sSeq t j) - networkAvg (sSeq t) = wTerm i := by
      dsimp only [wTerm]
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow i, one_smul]
    have hgrad_eq : (M : ℝ)⁻¹ • ((localPrimalGrad (Ap pt) ρ (θSeq (t + 1) i) (wSeq (t + 1) i) -
          localPrimalGrad (Ap pt) ρ (θSeq t' i) (wSeq t' i)) -
          (N : ℝ)⁻¹ • ∑ j : Fin N,
            (localPrimalGrad (Ap pt) ρ (θSeq (t + 1) j) (wSeq (t + 1) j) -
              localPrimalGrad (Ap pt) ρ (θSeq t' j) (wSeq t' j))) =
        ρTerm i + aTerm i := by
      simp only [localPrimalGrad_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add,
        smul_sub, ← Finset.smul_sum, ← map_sum, ← map_smul, map_sub, ρTerm, aTerm, θbarSeq,
        avgPrimalParam_def, div_eq_mul_inv, smul_smul]
      have h1 : (M : ℝ)⁻¹ * ρ = ρ * (M : ℝ)⁻¹ := mul_comm _ _
      have h2 : (M : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ρ) = ρ * (M : ℝ)⁻¹ * (N : ℝ)⁻¹ := by ring
      rw [h1, h2]
      abel
    rw [hs_i, havg_eq]
    calc ((∑ j : Fin N, W i j • sSeq t j) + (M : ℝ)⁻¹ • _) - (networkAvg (sSeq t) + _)
        = ((∑ j : Fin N, W i j • sSeq t j) - networkAvg (sSeq t)) +
            ((M : ℝ)⁻¹ • (localPrimalGrad (Ap pt) ρ (θSeq (t + 1) i) (wSeq (t + 1) i) -
              localPrimalGrad (Ap pt) ρ (θSeq t' i) (wSeq t' i)) -
            ((M : ℝ)⁻¹ * (N : ℝ)⁻¹) • ∑ j : Fin N,
              (localPrimalGrad (Ap pt) ρ (θSeq (t + 1) j) (wSeq (t + 1) j) -
                localPrimalGrad (Ap pt) ρ (θSeq t' j) (wSeq t' j))) := by abel
      _ = wTerm i + (M : ℝ)⁻¹ • ((localPrimalGrad (Ap pt) ρ (θSeq (t + 1) i) (wSeq (t + 1) i) -
            localPrimalGrad (Ap pt) ρ (θSeq t' i) (wSeq t' i)) -
            (N : ℝ)⁻¹ • ∑ j : Fin N,
              (localPrimalGrad (Ap pt) ρ (θSeq (t + 1) j) (wSeq (t + 1) j) -
                localPrimalGrad (Ap pt) ρ (θSeq t' j) (wSeq t' j))) := by
          rw [hw_eq]; module
      _ = wTerm i + (ρTerm i + aTerm i) := by rw [hgrad_eq]
      _ = wTerm i + ρTerm i + aTerm i := (add_assoc _ _ _).symm
  let uFull : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ sSeq (t + 1) i - networkAvg (sSeq (t + 1))
  let uW : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 wTerm
  let uρ : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ρTerm
  let uA : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 aTerm
  have huFull_eq : uFull = uW + uρ + uA := by
    apply WithLp.ofLp_injective 2
    funext i
    exact hsplit i
  have hnorm_lhs : gradConsensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit (t + 1) =
      (N : ℝ)⁻¹ * ‖uFull‖ := by
    have hu_norm : ‖uFull‖ =
        Real.sqrt (∑ i : Fin N, ‖sSeq (t + 1) i - networkAvg (sSeq (t + 1))‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg uFull), PiLp.norm_sq_eq_of_L2]
    rw [gradConsensusError_def, rmsConsensusDispersion_def, hu_norm]
  have hwTerm_le : (N : ℝ)⁻¹ * ‖uW‖ ≤ consensusRate W * W₂ := by
    have huW_norm : ‖uW‖ =
        Real.sqrt (∑ i : Fin N, ‖(∑ j : Fin N, W i j • sSeq t j) - networkAvg (sSeq t)‖ ^ 2) := by
      have hid : ∀ i : Fin N, wTerm i =
          (∑ j : Fin N, W i j • sSeq t j) - networkAvg (sSeq t) := fun i ↦ by
        dsimp only [wTerm]
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow i, one_smul]
      simp_rw [← hid]
      rw [← Real.sqrt_sq (norm_nonneg uW), PiLp.norm_sq_eq_of_L2]
    have hkron := rmsConsensusDispersion_kronIdMap_le hW (sSeq t)
    rw [huW_norm]
    calc (N : ℝ)⁻¹ * Real.sqrt (∑ i : Fin N,
            ‖(∑ j : Fin N, W i j • sSeq t j) - networkAvg (sSeq t)‖ ^ 2)
        ≤ consensusRate W * rmsConsensusDispersion (sSeq t) := hkron
      _ = consensusRate W * gradConsensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t := by
          rw [gradConsensusError_def]
      _ ≤ consensusRate W * W₂ :=
          mul_le_mul_of_nonneg_left hwin2 (by rw [consensusRate_def]; exact norm_nonneg _)
  have hρTerm_le : (N : ℝ)⁻¹ * ‖uρ‖ ≤
      delayCoeff6 (consensusRate W) ρ M * W₁ + (γ * ρ / (M : ℝ)) * W₂ := by
    let v1 : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun i ↦ θSeq (t + 1) i - θbarSeq (t + 1)
    let v2 : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun i ↦ θSeq t' i - θbarSeq t'
    have huρ_eq : uρ = (ρ / (M : ℝ)) • (v1 - v2) := by
      apply WithLp.ofLp_injective 2
      funext i
      rfl
    have hθbar_eq : ∀ q : ℕ, θbarSeq q = networkAvg (θSeq q) := fun q ↦ by
      rw [show θbarSeq q = avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit q from rfl,
        avgPrimalParam_def, networkAvg_def]
    have hv1_eq : (N : ℝ)⁻¹ * ‖v1‖ =
        consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit (t + 1) := by
      have hn : ‖v1‖ = Real.sqrt (∑ i : Fin N, ‖θSeq (t + 1) i - θbarSeq (t + 1)‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg v1), PiLp.norm_sq_eq_of_L2]
      rw [hn, consensusError_def, rmsConsensusDispersion_def, hθbar_eq]
    have hv2_eq : (N : ℝ)⁻¹ * ‖v2‖ =
        consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t' := by
      have hn : ‖v2‖ = Real.sqrt (∑ i : Fin N, ‖θSeq t' i - θbarSeq t'‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg v2), PiLp.norm_sq_eq_of_L2]
      rw [hn, consensusError_def, rmsConsensusDispersion_def, hθbar_eq]
    have hEc_t1 : consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit (t + 1) ≤
        consensusRate W * W₁ + γ * W₂ := by
      have hsucc := consensusError_succ_le hW Ap Cp bpi ρ hγ (β * γ) pSeq θInit wInit ht1
      have htW₁ : consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t ≤ W₁ :=
        hwin1 t (max_le (by omega) ht1) le_rfl
      calc consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit (t + 1)
          ≤ consensusRate W * consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t +
              γ * gradConsensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t := hsucc
        _ ≤ consensusRate W * W₁ + γ * W₂ :=
            add_le_add
              (mul_le_mul_of_nonneg_left htW₁ (by rw [consensusRate_def]; exact norm_nonneg _))
              (mul_le_mul_of_nonneg_left hwin2 hγ)
    have hEc_t' : consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t' ≤ W₁ :=
      hwin1 t' ht'_win_lo ht'_le
    have hρM_nn : 0 ≤ ρ / (M : ℝ) := div_nonneg hρ hMr.le
    calc (N : ℝ)⁻¹ * ‖uρ‖
        = (N : ℝ)⁻¹ * ((ρ / (M : ℝ)) * ‖v1 - v2‖) := by
          rw [huρ_eq, norm_smul, Real.norm_of_nonneg hρM_nn]
      _ ≤ (N : ℝ)⁻¹ * ((ρ / (M : ℝ)) * (‖v1‖ + ‖v2‖)) := by
          gcongr; exact norm_sub_le v1 v2
      _ = (ρ / (M : ℝ)) * ((N : ℝ)⁻¹ * ‖v1‖ + (N : ℝ)⁻¹ * ‖v2‖) := by ring
      _ = (ρ / (M : ℝ)) * (consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit (t + 1) +
            consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t') := by
          rw [hv1_eq, hv2_eq]
      _ ≤ (ρ / (M : ℝ)) * ((consensusRate W * W₁ + γ * W₂) + W₁) := by
          gcongr
      _ = delayCoeff6 (consensusRate W) ρ M * W₁ + (γ * ρ / (M : ℝ)) * W₂ := by
          rw [delayCoeff6_def]; ring
  have haTerm_le : (N : ℝ)⁻¹ * ‖uA‖ ≤
      γ * delayCoeff4 Abar Cbar β Unorm N M * W₀ + γ * delayCoeff5 Abar β N M * W₁ := by
    have huA_le : ‖uA‖ ≤ ∑ i : Fin N, ‖aTerm i‖ := by
      have hn : ‖uA‖ = Real.sqrt (∑ i : Fin N, ‖aTerm i‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg uA), PiLp.norm_sq_eq_of_L2]
      rw [hn]
      exact sqrt_sum_norm_sq_le_sum aTerm
    have ha_i_le : ∀ i : Fin N, ‖aTerm i‖ ≤
        (M : ℝ)⁻¹ * Abar * (‖wSeq (t + 1) i - wSeq t' i‖ +
          (N : ℝ)⁻¹ * ∑ j : Fin N, ‖wSeq (t + 1) j - wSeq t' j‖) := by
      intro i
      dsimp only [aTerm]
      rw [norm_smul, Real.norm_of_nonneg hM_nn, mul_assoc ((M : ℝ)⁻¹) Abar _]
      refine mul_le_mul_of_nonneg_left ?_ hM_nn
      have hlin := norm_toEuclideanLin_le (Ap pt)ᵀ
        ((wSeq (t + 1) i - wSeq t' i) - (N : ℝ)⁻¹ • ∑ j : Fin N, (wSeq (t + 1) j - wSeq t' j))
      rw [l2_opNorm_transpose] at hlin
      refine hlin.trans (mul_le_mul (hAbar pt) ?_ (norm_nonneg _) hAbar_nn)
      calc ‖(wSeq (t + 1) i - wSeq t' i) - (N : ℝ)⁻¹ • ∑ j : Fin N, (wSeq (t + 1) j - wSeq t' j)‖
          ≤ ‖wSeq (t + 1) i - wSeq t' i‖ +
              ‖(N : ℝ)⁻¹ • ∑ j : Fin N, (wSeq (t + 1) j - wSeq t' j)‖ := norm_sub_le _ _
        _ ≤ ‖wSeq (t + 1) i - wSeq t' i‖ +
              (N : ℝ)⁻¹ * ∑ j : Fin N, ‖wSeq (t + 1) j - wSeq t' j‖ := by
            rw [norm_smul, Real.norm_of_nonneg hN_nn]
            gcongr
            exact norm_sum_le Finset.univ _
    have hsum_a : ∑ i : Fin N, ‖aTerm i‖ ≤
        2 * (M : ℝ)⁻¹ * Abar * ∑ i : Fin N, ‖wSeq (t + 1) i - wSeq t' i‖ := by
      have hsum_const : ∑ _i : Fin N, (N : ℝ)⁻¹ * ∑ j : Fin N, ‖wSeq (t + 1) j - wSeq t' j‖ =
          ∑ i : Fin N, ‖wSeq (t + 1) i - wSeq t' i‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hNr.ne']
      calc ∑ i : Fin N, ‖aTerm i‖
          ≤ ∑ i : Fin N, (M : ℝ)⁻¹ * Abar * (‖wSeq (t + 1) i - wSeq t' i‖ +
              (N : ℝ)⁻¹ * ∑ j : Fin N, ‖wSeq (t + 1) j - wSeq t' j‖) :=
            Finset.sum_le_sum fun i _ ↦ ha_i_le i
        _ = (M : ℝ)⁻¹ * Abar * ((∑ i : Fin N, ‖wSeq (t + 1) i - wSeq t' i‖) +
              ∑ _i : Fin N, (N : ℝ)⁻¹ * ∑ j : Fin N, ‖wSeq (t + 1) j - wSeq t' j‖) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = 2 * (M : ℝ)⁻¹ * Abar * ∑ i : Fin N, ‖wSeq (t + 1) i - wSeq t' i‖ := by
            rw [hsum_const]; ring
    have hw_diff_bound : ∀ (ℓ : ℕ) (p : Fin M), ℓ ∈ Finset.Ico t' (t + 1) →
        let q := visitCounter pSeq ℓ p
        (N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖(Ap p).toEuclideanLin (θSeq q i - θstar) -
              (Cp p).toEuclideanLin (wSeq q i - wstar i)‖ ≤
          Abar * Real.sqrt (N : ℝ) * W₁ +
            Real.sqrt ((N : ℝ) + 1) * max Abar (Real.sqrt β * Cbar) * Unorm * W₀ := by
      intro ℓ p hℓ q
      have hℓ_ge : t' ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
      have hℓ_lo : M + 1 ≤ ℓ := ht'_lo.trans hℓ_ge
      have hℓ_le : ℓ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hℓ).2
      obtain ⟨hq_lo, hq_pos⟩ := le_visitCounter_of_isBoundedSampleDelay hbd hℓ_lo p
      have hq_hi : q ≤ ℓ := visitCounter_le pSeq ℓ p
      have hq_win_lo : max (t + 1 - (2 * M + 1)) 1 ≤ q := by
        refine max_le ?_ hq_pos
        have ht'_lo' : t - M ≤ t' := ht'_lo_sub
        have hq_lo' : ℓ - M ≤ q := hq_lo
        omega
      have hq_win_hi : q ≤ t := hq_hi.trans hℓ_le
      have hterm_i : ∀ i : Fin N,
          ‖(Ap p).toEuclideanLin (θSeq q i - θstar) -
              (Cp p).toEuclideanLin (wSeq q i - wstar i)‖ ≤
            Abar * ‖θSeq q i - θbarSeq q‖ + Abar * ‖θbarSeq q - θstar‖ +
              Cbar * ‖wSeq q i - wstar i‖ := by
        intro i
        have h1 : ‖(Ap p).toEuclideanLin (θSeq q i - θstar)‖ ≤ Abar * ‖θSeq q i - θstar‖ :=
          (norm_toEuclideanLin_le (Ap p) _).trans
            (mul_le_mul_of_nonneg_right (hAbar p) (norm_nonneg _))
        have h2 : ‖(Cp p).toEuclideanLin (wSeq q i - wstar i)‖ ≤ Cbar * ‖wSeq q i - wstar i‖ :=
          (norm_toEuclideanLin_le (Cp p) _).trans
            (mul_le_mul_of_nonneg_right (hCbar p) (norm_nonneg _))
        have hθ_tri : ‖θSeq q i - θstar‖ ≤ ‖θSeq q i - θbarSeq q‖ + ‖θbarSeq q - θstar‖ := by
          have hsub : θSeq q i - θstar = (θSeq q i - θbarSeq q) + (θbarSeq q - θstar) := by abel
          rw [hsub]; exact norm_add_le _ _
        calc ‖(Ap p).toEuclideanLin (θSeq q i - θstar) -
                (Cp p).toEuclideanLin (wSeq q i - wstar i)‖
            ≤ ‖(Ap p).toEuclideanLin (θSeq q i - θstar)‖ +
                ‖(Cp p).toEuclideanLin (wSeq q i - wstar i)‖ := norm_sub_le _ _
          _ ≤ Abar * ‖θSeq q i - θstar‖ + Cbar * ‖wSeq q i - wstar i‖ := add_le_add h1 h2
          _ ≤ Abar * (‖θSeq q i - θbarSeq q‖ + ‖θbarSeq q - θstar‖) +
                Cbar * ‖wSeq q i - wstar i‖ := by gcongr
          _ = Abar * ‖θSeq q i - θbarSeq q‖ + Abar * ‖θbarSeq q - θstar‖ +
                Cbar * ‖wSeq q i - wstar i‖ := by ring
      have havg_cons : Abar * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖θSeq q i - θbarSeq q‖) ≤
          Abar * Real.sqrt (N : ℝ) * W₁ := by
        have hcs := sum_le_sqrt_card_mul_sqrt_sum_sq (fun i : Fin N ↦ ‖θSeq q i - θbarSeq q‖)
        have hθbar_q : θbarSeq q = networkAvg (θSeq q) := by
          rw [show θbarSeq q = avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit q from rfl,
            avgPrimalParam_def, networkAvg_def]
        have hEc : consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit q =
            (N : ℝ)⁻¹ * Real.sqrt (∑ i : Fin N, ‖θSeq q i - θbarSeq q‖ ^ 2) := by
          rw [consensusError_def, rmsConsensusDispersion_def, hθbar_q]
        have h1 : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖θSeq q i - θbarSeq q‖ ≤
            Real.sqrt (N : ℝ) * W₁ := by
          calc (N : ℝ)⁻¹ * ∑ i : Fin N, ‖θSeq q i - θbarSeq q‖
              ≤ (N : ℝ)⁻¹ * (Real.sqrt (N : ℝ) *
                  Real.sqrt (∑ i : Fin N, ‖θSeq q i - θbarSeq q‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left hcs hN_nn
            _ = Real.sqrt (N : ℝ) *
                  consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit q := by
                rw [hEc]; ring
            _ ≤ Real.sqrt (N : ℝ) * W₁ :=
                mul_le_mul_of_nonneg_left (hwin1 q hq_win_lo hq_win_hi) (Real.sqrt_nonneg _)
        calc Abar * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖θSeq q i - θbarSeq q‖)
            ≤ Abar * (Real.sqrt (N : ℝ) * W₁) := mul_le_mul_of_nonneg_left h1 hAbar_nn
          _ = Abar * Real.sqrt (N : ℝ) * W₁ := by ring
      have havg_opt : Abar * ‖θbarSeq q - θstar‖ +
            Cbar * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖wSeq q i - wstar i‖) ≤
          Real.sqrt ((N : ℝ) + 1) * max Abar (Real.sqrt β * Cbar) * Unorm * W₀ := by
        set Y : ℝ := Real.sqrt ((β * (N : ℝ))⁻¹ * ∑ i : Fin N, ‖wSeq q i - wstar i‖ ^ 2)
        have hY_nn : 0 ≤ Y := Real.sqrt_nonneg _
        have hdual_cs : Cbar * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖wSeq q i - wstar i‖) ≤
            (Real.sqrt β * Cbar) * Y := by
          have hcs := sum_le_sqrt_card_mul_sqrt_sum_sq (fun i : Fin N ↦ ‖wSeq q i - wstar i‖)
          have hrel : (N : ℝ)⁻¹ * (Real.sqrt (N : ℝ) *
                Real.sqrt (∑ i : Fin N, ‖wSeq q i - wstar i‖ ^ 2)) =
              Real.sqrt β * Y := by
            have hS : 0 ≤ ∑ i : Fin N, ‖wSeq q i - wstar i‖ ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            have hN_sq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
              Real.mul_self_sqrt hNr.le
            have hinv : (N : ℝ)⁻¹ * Real.sqrt (N : ℝ) = (Real.sqrt (N : ℝ))⁻¹ := by
              calc (N : ℝ)⁻¹ * Real.sqrt (N : ℝ)
                  = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ))⁻¹ * Real.sqrt (N : ℝ) := by rw [hN_sq]
                _ = (Real.sqrt (N : ℝ))⁻¹ *
                      ((Real.sqrt (N : ℝ))⁻¹ * Real.sqrt (N : ℝ)) := by rw [mul_inv]; ring
                _ = (Real.sqrt (N : ℝ))⁻¹ := by
                    rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hNr).ne', mul_one]
            rw [← mul_assoc, hinv]
            dsimp only [Y]
            rw [Real.sqrt_mul (inv_nonneg.mpr (mul_nonneg hβ.le hNr.le)), Real.sqrt_inv,
              Real.sqrt_mul hβ.le, mul_inv, ← mul_assoc, ← mul_assoc,
              mul_inv_cancel₀ (Real.sqrt_pos.mpr hβ).ne', one_mul]
          have h1 : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖wSeq q i - wstar i‖ ≤ Real.sqrt β * Y :=
            (mul_le_mul_of_nonneg_left hcs hN_nn).trans_eq hrel
          calc Cbar * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖wSeq q i - wstar i‖)
              ≤ Cbar * (Real.sqrt β * Y) := mul_le_mul_of_nonneg_left h1 hCbar_nn
            _ = (Real.sqrt β * Cbar) * Y := by ring
        have hpairs := norm_pair_cauchy_le hNpos hAbar_nn hCbar_nn (β := β)
          (x := ‖θbarSeq q - θstar‖) (y := Y)
        have herr_sq : ‖θbarSeq q - θstar‖ ^ 2 + Y ^ 2 =
            ‖pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar q‖ ^ 2 := by
          have hnorm := norm_pdErrVec_sq θstar wstar hβ (θbarSeq q) (wSeq q)
          have hS : 0 ≤ (β * (N : ℝ))⁻¹ * ∑ i : Fin N, ‖wSeq q i - wstar i‖ ^ 2 := by positivity
          rw [pdIterErrVec_def]
          rw [Real.sq_sqrt hS]
          exact hnorm.symm
        have herr_le : Real.sqrt (‖θbarSeq q - θstar‖ ^ 2 + Y ^ 2) ≤ Unorm * W₀ := by
          rw [herr_sq, Real.sqrt_sq (norm_nonneg _)]
          have hv_eq : pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar q =
              U.toEuclideanLin
                (pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv q) := by
            rw [pdTransformedErrVec_def, ← toEuclideanLin_mul_apply, hUUinv,
              toEuclideanLin_one_apply]
          rw [hv_eq]
          calc ‖U.toEuclideanLin _‖ ≤ ‖U‖ *
                  ‖pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv q‖ :=
                norm_toEuclideanLin_le U _
            _ ≤ Unorm * W₀ := mul_le_mul hU (hwin0 q hq_win_lo hq_win_hi) (norm_nonneg _) hUnorm_nn
        calc Abar * ‖θbarSeq q - θstar‖ +
                Cbar * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖wSeq q i - wstar i‖)
            ≤ Abar * ‖θbarSeq q - θstar‖ + (Real.sqrt β * Cbar) * Y :=
              add_le_add le_rfl hdual_cs
          _ ≤ Real.sqrt ((N : ℝ) + 1) * max Abar (Real.sqrt β * Cbar) *
                Real.sqrt (‖θbarSeq q - θstar‖ ^ 2 + Y ^ 2) := hpairs
          _ ≤ Real.sqrt ((N : ℝ) + 1) * max Abar (Real.sqrt β * Cbar) * (Unorm * W₀) := by
              refine mul_le_mul_of_nonneg_left herr_le ?_
              exact mul_nonneg (Real.sqrt_nonneg _) (le_trans hAbar_nn (le_max_left _ _))
          _ = Real.sqrt ((N : ℝ) + 1) * max Abar (Real.sqrt β * Cbar) * Unorm * W₀ := by ring
      have havg_theta : (N : ℝ)⁻¹ * (Abar * ∑ _i : Fin N, ‖θbarSeq q - θstar‖) =
          Abar * ‖θbarSeq q - θstar‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc (N : ℝ)⁻¹ * (Abar * ((N : ℝ) * ‖θbarSeq q - θstar‖))
            = Abar * ((N : ℝ)⁻¹ * (N : ℝ)) * ‖θbarSeq q - θstar‖ := by ring
          _ = Abar * ‖θbarSeq q - θstar‖ := by rw [inv_mul_cancel₀ hNr.ne', mul_one]
      calc (N : ℝ)⁻¹ * ∑ i : Fin N,
              ‖(Ap p).toEuclideanLin (θSeq q i - θstar) -
                (Cp p).toEuclideanLin (wSeq q i - wstar i)‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, (Abar * ‖θSeq q i - θbarSeq q‖ +
              Abar * ‖θbarSeq q - θstar‖ + Cbar * ‖wSeq q i - wstar i‖) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_i i) hN_nn
        _ = Abar * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖θSeq q i - θbarSeq q‖) +
              (Abar * ‖θbarSeq q - θstar‖ +
                Cbar * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖wSeq q i - wstar i‖)) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
            rw [havg_theta, mul_left_comm (N : ℝ)⁻¹ Abar, mul_left_comm (N : ℝ)⁻¹ Cbar, add_assoc]
        _ ≤ Abar * Real.sqrt (N : ℝ) * W₁ +
              Real.sqrt ((N : ℝ) + 1) * max Abar (Real.sqrt β * Cbar) * Unorm * W₀ :=
            add_le_add havg_cons havg_opt
    have hsum_w_avg : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖wSeq (t + 1) i - wSeq t' i‖ ≤
        (β * γ) * ((M : ℝ) + 1) * (Abar * Real.sqrt (N : ℝ) * W₁ +
          Real.sqrt ((N : ℝ) + 1) * max Abar (Real.sqrt β * Cbar) * Unorm * W₀) := by
      have hsub_i : ∀ i : Fin N, ‖wSeq (t + 1) i - wSeq t' i‖ ≤
          ((β * γ) / (M : ℝ)) * ∑ ℓ ∈ Finset.Ico t' (t + 1), ∑ p : Fin M,
            ‖(Ap p).toEuclideanLin (θSeq (visitCounter pSeq ℓ p) i - θstar) -
              (Cp p).toEuclideanLin (wSeq (visitCounter pSeq ℓ p) i - wstar i)‖ := by
        intro i
        rw [pdDual_sub_eq_sum_Ico W Ap Cp bpi hA hC hb ρ γ β hbd θInit wInit θstar wstar hd
          ht'_lo (ht'_le.trans (Nat.le_succ t)) i, norm_smul,
          Real.norm_of_nonneg (div_nonneg (mul_nonneg hβ.le hγ) hMr.le)]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg hβ.le hγ) hMr.le)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ norm_sum_le _ _)
      have hcard_Ico : ((Finset.Ico t' (t + 1)).card : ℝ) ≤ (M : ℝ) + 1 := by
        rw [Nat.card_Ico]; exact_mod_cast (by omega : t + 1 - t' ≤ M + 1)
      have hB_nn : 0 ≤ Abar * Real.sqrt (N : ℝ) * W₁ +
          Real.sqrt ((N : ℝ) + 1) * max Abar (Real.sqrt β * Cbar) * Unorm * W₀ := by
        have hmax_nn : 0 ≤ max Abar (Real.sqrt β * Cbar) := le_trans hAbar_nn (le_max_left _ _)
        positivity
      calc (N : ℝ)⁻¹ * ∑ i : Fin N, ‖wSeq (t + 1) i - wSeq t' i‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ((β * γ) / (M : ℝ)) *
              ∑ ℓ ∈ Finset.Ico t' (t + 1), ∑ p : Fin M,
                ‖(Ap p).toEuclideanLin (θSeq (visitCounter pSeq ℓ p) i - θstar) -
                  (Cp p).toEuclideanLin (wSeq (visitCounter pSeq ℓ p) i - wstar i)‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsub_i i) hN_nn
        _ = ((β * γ) / (M : ℝ)) * ∑ ℓ ∈ Finset.Ico t' (t + 1), ∑ p : Fin M,
              ((N : ℝ)⁻¹ * ∑ i : Fin N,
                ‖(Ap p).toEuclideanLin (θSeq (visitCounter pSeq ℓ p) i - θstar) -
                  (Cp p).toEuclideanLin (wSeq (visitCounter pSeq ℓ p) i - wstar i)‖) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            have hswap : ∀ ℓ, ∑ i : Fin N, ∑ p : Fin M,
                  ‖(Ap p).toEuclideanLin (θSeq (visitCounter pSeq ℓ p) i - θstar) -
                    (Cp p).toEuclideanLin (wSeq (visitCounter pSeq ℓ p) i - wstar i)‖ =
                ∑ p : Fin M, ∑ i : Fin N,
                  ‖(Ap p).toEuclideanLin (θSeq (visitCounter pSeq ℓ p) i - θstar) -
                    (Cp p).toEuclideanLin (wSeq (visitCounter pSeq ℓ p) i - wstar i)‖ :=
              fun ℓ ↦ Finset.sum_comm
            simp_rw [hswap, ← Finset.mul_sum]
            ring
        _ ≤ ((β * γ) / (M : ℝ)) * ∑ ℓ ∈ Finset.Ico t' (t + 1), ∑ _p : Fin M,
              (Abar * Real.sqrt (N : ℝ) * W₁ +
                Real.sqrt ((N : ℝ) + 1) * max Abar (Real.sqrt β * Cbar) * Unorm * W₀) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ hℓ ↦
              Finset.sum_le_sum fun p _ ↦ hw_diff_bound ℓ p hℓ)
              (div_nonneg (mul_nonneg hβ.le hγ) hMr.le)
        _ = (β * γ) * ((Finset.Ico t' (t + 1)).card : ℝ) *
              (Abar * Real.sqrt (N : ℝ) * W₁ +
                Real.sqrt ((N : ℝ) + 1) * max Abar (Real.sqrt β * Cbar) * Unorm * W₀) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.card_Ico]
            field_simp [hMr.ne']
        _ ≤ (β * γ) * ((M : ℝ) + 1) * (Abar * Real.sqrt (N : ℝ) * W₁ +
              Real.sqrt ((N : ℝ) + 1) * max Abar (Real.sqrt β * Cbar) * Unorm * W₀) := by
            gcongr
    calc (N : ℝ)⁻¹ * ‖uA‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖aTerm i‖ := mul_le_mul_of_nonneg_left huA_le hN_nn
      _ ≤ 2 * (M : ℝ)⁻¹ * Abar * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖wSeq (t + 1) i - wSeq t' i‖) := by
          calc (N : ℝ)⁻¹ * ∑ i : Fin N, ‖aTerm i‖
              ≤ (N : ℝ)⁻¹ * (2 * (M : ℝ)⁻¹ * Abar * ∑ i : Fin N, ‖wSeq (t + 1) i - wSeq t' i‖) :=
                mul_le_mul_of_nonneg_left hsum_a hN_nn
            _ = 2 * (M : ℝ)⁻¹ * Abar * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖wSeq (t + 1) i - wSeq t' i‖) :=
                by ring
      _ ≤ 2 * (M : ℝ)⁻¹ * Abar * ((β * γ) * ((M : ℝ) + 1) * (Abar * Real.sqrt (N : ℝ) * W₁ +
            Real.sqrt ((N : ℝ) + 1) * max Abar (Real.sqrt β * Cbar) * Unorm * W₀)) :=
          mul_le_mul_of_nonneg_left hsum_w_avg (by positivity)
      _ = γ * delayCoeff4 Abar Cbar β Unorm N M * W₀ + γ * delayCoeff5 Abar β N M * W₁ :=
          aTerm_coeff_combine hMr.ne'
  have hnorm_tri : ‖uFull‖ ≤ ‖uW‖ + ‖uρ‖ + ‖uA‖ := by
    have h1 : ‖uW + uρ‖ ≤ ‖uW‖ + ‖uρ‖ := norm_add_le uW uρ
    have h2 : ‖uW + uρ + uA‖ ≤ ‖uW + uρ‖ + ‖uA‖ := norm_add_le (uW + uρ) uA
    have h3 : ‖uFull‖ = ‖uW + uρ + uA‖ := congrArg norm huFull_eq
    linarith only [h1, h2, h3]
  rw [hnorm_lhs]
  exact grad_final_combine hN_nn hnorm_tri hwTerm_le hρTerm_le haTerm_le

/-- **Full `3 × 3` coupled delayed Lyapunov inequality system (Eq. (A.33))**: for all
`t ≥ 2 * M + 1` and `i : Fin 3`, `pdLyapunovVec ... (t + 1) i ≤ (Q * delayedWindowMax ...) i`. -/
theorem pdLyapunovVec_succ_le {N M d : ℕ} [NeZero N] [NeZero M]
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ} (hβ : 0 < β)
    {pSeq : ℕ → Fin M} (hbd : IsBoundedSampleDelay pSeq)
    (hA : sampleAvgMat Ap = Ahat) (hC : sampleAvgMat Cp = Chat)
    (hb : ∀ i, sampleAvgLocalVec bpi i = bhat i)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (hp : centralPrimalGrad Ahat ρ θstar wstar = 0)
    (hd : ∀ i, centralDualGrad Ahat Chat (bhat i) θstar (wstar i) = 0)
    (U Uinv : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ)
    (eig : Fin d ⊕ (Fin N × Fin d) → ℝ)
    (hUUinv : U * Uinv = 1)
    (hdiag : Uinv * saddleMatrixG Ahat Chat ρ β * U = Matrix.diagonal eig)
    {α Gnorm Gbar Abar Cbar Unorm UinvNorm : ℝ}
    (hγα : γ * α ≤ 1)
    (heig_norm : ‖(1 : Matrix _ _ ℝ) - γ • Matrix.diagonal eig‖ ≤ 1 - γ * α)
    (hU : ‖U‖ ≤ Unorm) (hUinv : ‖Uinv‖ ≤ UinvNorm)
    (hG : ‖saddleMatrixG (N := N) Ahat Chat ρ β‖ ≤ Gnorm)
    (hGbar : ∀ p, ‖saddleMatrixGp (N := N) (Ap p) (Cp p) ρ β‖ ≤ Gbar)
    (hAbar : ∀ p, ‖Ap p‖ ≤ Abar) (hCbar : ∀ p, ‖Cp p‖ ≤ Cbar)
    {t : ℕ} (ht : 2 * M + 1 ≤ t) (i : Fin 3) :
    pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv (t + 1) i ≤
      ∑ j : Fin 3,
        lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm
          (consensusRate W) ρ N M γ i j *
          delayedWindowMax
            (pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv)
            (2 * M + 1) t j := by
  fin_cases i
  · exact norm_transformedErrVec_succ_le hW Ap Cp bpi Ahat Chat bhat hρ hγ hβ hbd hA hC hb
      θInit wInit θstar wstar hp hd U Uinv eig hUUinv hdiag hγα heig_norm hU hUinv hG hGbar
      hAbar ht
  · set e := pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv
    have ht1 : 1 ≤ t := by omega
    have hM21 : 1 ≤ 2 * M + 1 := by omega
    have hsucc := consensusError_succ_le hW Ap Cp bpi ρ hγ (β * γ) pSeq θInit wInit ht1
    have ht1_le : consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t ≤
        delayedWindowMax e (2 * M + 1) t 1 := by
      simpa [e, pdLyapunovVec_one] using
        le_delayedWindowMax e ht1 hM21 (max_le (by omega) ht1) le_rfl 1
    have ht2_le : gradConsensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t ≤
        delayedWindowMax e (2 * M + 1) t 2 := by
      simpa [e, pdLyapunovVec_two] using
        le_delayedWindowMax e ht1 hM21 (max_le (by omega) ht1) le_rfl 2
    rw [Fin.sum_univ_three]
    dsimp only [e]
    simp only [Fin.mk_one, Fin.isValue, pdLyapunovVec_one, lyapunovDelayMatrix_one_zero,
      lyapunovDelayMatrix_one_one, lyapunovDelayMatrix_one_two, zero_mul, zero_add]
    exact hsucc.trans (add_le_add
      (mul_le_mul_of_nonneg_left ht1_le (by rw [consensusRate_def]; exact norm_nonneg _))
      (mul_le_mul_of_nonneg_left ht2_le hγ))
  · rw [Fin.sum_univ_three]
    simp only [Fin.reduceFinMk, Fin.isValue, pdLyapunovVec_two, lyapunovDelayMatrix_two_zero,
      lyapunovDelayMatrix_two_one, lyapunovDelayMatrix_two_two]
    exact gradConsensusError_succ_le hW Ap Cp bpi Ahat Chat bhat hρ hγ hβ hbd hA hC hb
      θInit wInit θstar wstar hd U Uinv hUUinv hAbar hCbar hU ht

end Papers.arxiv_1806_00877
