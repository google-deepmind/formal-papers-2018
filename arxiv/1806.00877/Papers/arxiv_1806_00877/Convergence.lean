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

public import Papers.arxiv_1806_00877.LyapunovSystem
public import Papers.arxiv_1806_00877.ProblemFormulation
public import Papers.arxiv_1806_00877.SaddleSpectrum

/-!
# Global Linear Convergence & Geometric Graph Rate of `PD-DistIAG` (`arXiv:1806.00877v4`)

Completes the main theoretical guarantees of `arXiv:1806.00877v4` under standard Lean axioms:

1. **Consensus norm equivalence (Eq. (A.11))**: establishes
   `E_c(t) ≤ N⁻¹ ∑ i, ‖θ_i^t - θ̄(t)‖ ≤ √N E_c(t)` (`consensusError_le_avg_and_avg_le`).
2. **Cyclical sample selection**: formalizes the cyclical rule `p_t = t mod M` (`cyclicalSampleSeq`)
   and verifies `IsBoundedSampleDelay` (`cyclicalSampleSeq_isBoundedSampleDelay`).
3. **Theorem 1, Part 1 (global linear convergence)**: for any doubly stochastic
   mixing matrix with `consensusRate W < 1`, `HasFullRankEmpiricalMatrices Ahat Chat`, `ρ ≥ 0`,
   and `IsBoundedSampleDelay pSeq`, sufficiently small primal step sizes `γ ∈ (0, γ_max)` (with
   dual step size `β * γ`) guarantee geometric decay `σ ∈ (0, 1)` of both the weighted
   primal-dual optimality error and average primal consensus error (`pdDistIAG_linear_convergence`).
4. **Theorem 1, Part 2 (geometric-graph asymptotic rate)**: for fixed empirical
   properties and `consensusRate W ≤ 1 - c / N`, setting `γ = cγ / max(N^2, M^2)` yields global
   linear convergence at rate `σ ≤ 1 - cσ / max(M N^2, M^3)` uniformly over `N, M ≥ 1`
   (`pdDistIAG_geometric_graph_rate`).
5. **Joint MDP non-vacuity witness**: constructs a concrete `N = 3`, `M = 2`, `d = 2`, `|S| = 2`
   multi-agent MDP instance jointly satisfying every hypothesis of `pdDistIAG_linear_convergence`
   and `pdDistIAG_geometric_graph_rate` (`pdDistIAG_nonvacuity_witness`).

## Main declarations

- `Papers.arxiv_1806_00877.consensusError_le_avg_and_avg_le`
- `Papers.arxiv_1806_00877.cyclicalSampleSeq`,
  `Papers.arxiv_1806_00877.cyclicalSampleSeq_isBoundedSampleDelay`
- `Papers.arxiv_1806_00877.pdDistIAG_linear_convergence`,
  `Papers.arxiv_1806_00877.pdDistIAG_tendsto_saddlePoint`,
  `Papers.arxiv_1806_00877.pdDistIAG_geometric_graph_rate`
- `Papers.arxiv_1806_00877.pdDistIAG_nonvacuity_witness`

## Source correspondence

- `algorithm_betterProof.tex`: Assumption A1, cyclical selection `p_t = (t mod M) + 1`,
  Theorem 1 (Parts 1 & 2).
- `append_betterProof_typo.tex`: Appendix A Theorem, Eq. (A.11),
  Lemma 2, Lemma 3.

## Formalization notes

See `Papers/arxiv_1806_00877/README.md` (`## Formalization Notes`) and
`Papers/arxiv_1806_00877/AppendixErrata.lean` for documented statement discrepancies in
`arXiv:1806.00877v4`.
-/

public section

namespace Papers.arxiv_1806_00877

open Matrix ProbabilityTheory
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Consensus Norm Equivalence (Eq. (A.11)) -/

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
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

/-- Norm equivalence bounds (Eq. (A.11)):
`E_c(t) ≤ N⁻¹ ∑ i, ‖θ_i^t - θ̄(t)‖ ≤ √N E_c(t)` for every iteration `t : ℕ`. -/
theorem consensusError_le_avg_and_avg_le {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ₁ γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    consensusError W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t i -
          avgPrimalParam W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t‖ ∧
    (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t i -
          avgPrimalParam W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t‖ ≤
      Real.sqrt (N : ℝ) * consensusError W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t := by
  let a : Fin N → ℝ := fun i ↦
    ‖pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t i -
      avgPrimalParam W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t‖
  have ha_nn : ∀ i : Fin N, 0 ≤ a i := fun _ ↦ norm_nonneg _
  have hsum_nn : 0 ≤ ∑ i : Fin N, a i := Finset.sum_nonneg fun i _ ↦ ha_nn i
  have hNinv_nn : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  have hsqrt_le : Real.sqrt (∑ i : Fin N, a i ^ 2) ≤ ∑ i : Fin N, a i := by
    have hsq : ∑ i : Fin N, a i ^ 2 ≤ (∑ i : Fin N, a i) ^ 2 :=
      sum_sq_le_sq_sum_nonneg Finset.univ fun i _ ↦ ha_nn i
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hsum_nn)
  have hcs : ∑ i : Fin N, a i ≤ Real.sqrt (N : ℝ) * Real.sqrt (∑ i : Fin N, a i ^ 2) := by
    have hmul := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ ↦ (1 : ℝ)) a
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hmul
    have hsq : (∑ i : Fin N, a i) ^ 2 ≤
        (Real.sqrt (N : ℝ) * Real.sqrt (∑ i : Fin N, a i ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i))]
      exact hmul
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [consensusError_def, rmsConsensusDispersion_def, networkAvg_def, ← avgPrimalParam_def]
  change (N : ℝ)⁻¹ * Real.sqrt (∑ i : Fin N, a i ^ 2) ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, a i ∧
    (N : ℝ)⁻¹ * ∑ i : Fin N, a i ≤
      Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ * Real.sqrt (∑ i : Fin N, a i ^ 2))
  refine ⟨mul_le_mul_of_nonneg_left hsqrt_le hNinv_nn, ?_⟩
  calc (N : ℝ)⁻¹ * ∑ i : Fin N, a i
      ≤ (N : ℝ)⁻¹ * (Real.sqrt (N : ℝ) * Real.sqrt (∑ i : Fin N, a i ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hNinv_nn
    _ = Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ * Real.sqrt (∑ i : Fin N, a i ^ 2)) := by ring

/-! ### 2. Cyclical Sample Selection & Shifted Delayed Lyapunov Decay -/

/-- Cyclical sample-selection rule visiting sample `t mod M` at iteration `t`. -/
def cyclicalSampleSeq (M : ℕ) [NeZero M] (t : ℕ) : Fin M :=
  ⟨t % M, Nat.mod_lt t (NeZero.pos M)⟩

theorem cyclicalSampleSeq_def (M : ℕ) [NeZero M] (t : ℕ) :
    cyclicalSampleSeq M t = ⟨t % M, Nat.mod_lt t (NeZero.pos M)⟩ := by rfl

@[simp, grind =]
theorem cyclicalSampleSeq_val (M : ℕ) [NeZero M] (t : ℕ) :
    (cyclicalSampleSeq M t).val = t % M := by rfl

private lemma le_visitCounter_of_eq {M : ℕ} (pSeq : ℕ → Fin M) {p : Fin M} {ℓ t : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓt : ℓ ≤ t) (hp : pSeq ℓ = p) :
    ℓ ≤ visitCounter pSeq t p := by
  induction t, hℓt using Nat.le_induction with
  | base =>
    have h1 : ℓ = (ℓ - 1) + 1 := by omega
    have hpt : p = pSeq ((ℓ - 1) + 1) := by rw [← h1]; exact hp.symm
    have hvc : visitCounter pSeq ℓ p = ℓ := by
      conv_lhs => rw [h1, visitCounter_succ, ite_eq_left hpt]
      exact h1.symm
    exact hvc.ge
  | succ k hk ih =>
    rw [visitCounter_succ]
    split_ifs
    · omega
    · exact ih

/-- The cyclical sample-selection rule `cyclicalSampleSeq M` satisfies the bounded sample-delay
assumption `IsBoundedSampleDelay` (Assumption A1). -/
theorem cyclicalSampleSeq_isBoundedSampleDelay (M : ℕ) [NeZero M] :
    IsBoundedSampleDelay (cyclicalSampleSeq M) := by
  rw [isBoundedSampleDelay_iff]
  intro t ht p
  have hM_pos : 0 < M := NeZero.pos M
  have hle : visitCounter (cyclicalSampleSeq M) t p ≤ t := visitCounter_le _ t p
  have hdiff_nn : 0 ≤ (t : ℤ) - (visitCounter (cyclicalSampleSeq M) t p : ℤ) := by omega
  rw [abs_of_nonneg hdiff_nn]
  by_cases htM : t < M
  · omega
  · push Not at htM
    have hdiv_mod : M * (t / M) + t % M = t := Nat.div_add_mod t M
    have hq_pos : 1 ≤ t / M := Nat.div_pos htM hM_pos
    have hr_lt : t % M < M := Nat.mod_lt t hM_pos
    have hex : ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ t ∧ t - ℓ ≤ M ∧ ℓ % M = p.val := by
      by_cases hpr : p.val ≤ t % M
      · refine ⟨M * (t / M) + p.val, by nlinarith [hM_pos, hq_pos], by omega,
          by omega, ?_⟩
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt]
      · push Not at hpr
        refine ⟨M * (t / M - 1) + p.val, by omega, ?_, ?_, ?_⟩
        · have hmul : M * (t / M - 1) + M = M * (t / M) := by
            have hk : t / M - 1 + 1 = t / M := by omega
            calc M * (t / M - 1) + M = M * (t / M - 1 + 1) := by ring
              _ = M * (t / M) := by rw [hk]
          omega
        · have hmul : M * (t / M - 1) + M = M * (t / M) := by
            have hk : t / M - 1 + 1 = t / M := by omega
            calc M * (t / M - 1) + M = M * (t / M - 1 + 1) := by ring
              _ = M * (t / M) := by rw [hk]
          omega
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt]
    obtain ⟨ℓ, hℓ_pos, hℓ_le, hsub_le, hℓ_mod⟩ := hex
    have hp_eq : cyclicalSampleSeq M ℓ = p := Fin.ext hℓ_mod
    have hvc := le_visitCounter_of_eq (cyclicalSampleSeq M) hℓ_pos hℓ_le hp_eq
    omega

private lemma delayed_matrix_ineq_rpow_decay_from {n K : ℕ} [NeZero n] (hK : 1 ≤ K)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsPrimitive) (hρ : Matrix.perronRoot Q < 1)
    {e : ℕ → Fin n → ℝ} (he_nn : ∀ t, ∀ i, 0 ≤ e t i)
    (hrec : ∀ t, K ≤ t → ∀ i, e (t + 1) i ≤ ∑ j, Q i j * delayedWindowMax e K t j) :
    0 < Matrix.perronRoot Q ^ ((1 : ℝ) / (K : ℝ)) ∧
      Matrix.perronRoot Q ^ ((1 : ℝ) / (K : ℝ)) < 1 ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ t, 1 ≤ t → ∀ i,
          e t i ≤ C * (Matrix.perronRoot Q ^ ((1 : ℝ) / (K : ℝ))) ^ t := by
  let f : ℕ → Fin n → ℝ := fun k i ↦
    if k = 1 then delayedWindowMax e K K i else e (k + (K - 1)) i
  have hf_nn : ∀ k, 1 ≤ k → ∀ i, 0 ≤ f k i := by
    intro k hk i
    dsimp only [f]
    split_ifs
    · exact delayedWindowMax_nonneg e (fun q _ j ↦ he_nn q j) K K i
    · exact he_nn _ i
  have hf_rec : ∀ k, 1 ≤ k → ∀ i, f (k + 1) i ≤ ∑ j, Q i j * delayedWindowMax f K k j := by
    intro k hk i
    have hk1_ne : k + 1 ≠ 1 := by omega
    have hidx : k + 1 + (K - 1) = k + (K - 1) + 1 := by omega
    have hf_succ : f (k + 1) i = e (k + (K - 1) + 1) i := by
      dsimp only [f]
      rw [ite_eq_right hk1_ne, hidx]
    rw [hf_succ]
    refine (hrec (k + (K - 1)) (by omega) i).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hQ.nonneg i j)
    refine delayedWindowMax_le_of_forall e (by omega : 1 ≤ k + (K - 1)) hK fun q hq_lo hq_hi ↦ ?_
    have hq_ge1 : 1 ≤ q := le_trans (le_max_right _ _) hq_lo
    by_cases hqK : q ≤ K
    · have hk_eq : k = k + (K - 1) + 1 - K := by omega
      have hq_ge_k : k ≤ q := by
        have h1 := le_trans (le_max_left _ _) hq_lo
        omega
      have hk_le_K : k ≤ K := hq_ge_k.trans hqK
      have hwin_eq : e q j ≤ delayedWindowMax e K K j :=
        le_delayedWindowMax e hK hK (by omega) hqK j
      have hf1 : delayedWindowMax e K K j = f 1 j := by simp [f]
      have hf_win : f 1 j ≤ delayedWindowMax f K k j :=
        le_delayedWindowMax f hk hK (by omega) hk j
      exact hwin_eq.trans (hf1.symm ▸ hf_win)
    · push Not at hqK
      set q' : ℕ := q - (K - 1)
      have hq'_ge2 : 2 ≤ q' := by omega
      have hq'_ne : q' ≠ 1 := by omega
      have hq'_add : q' + (K - 1) = q := by omega
      have hf_eq : e q j = f q' j := by
        dsimp only [f]
        rw [ite_eq_right hq'_ne, hq'_add]
      have h1 : k + (K - 1) + 1 - K ≤ q := le_trans (le_max_left _ _) hq_lo
      have hq'_lo : max (k + 1 - K) 1 ≤ q' := by omega
      have hq'_hi : q' ≤ k := by omega
      rw [hf_eq]
      exact le_delayedWindowMax f hk hK hq'_lo hq'_hi j
  obtain ⟨hr_pos, hr_lt, C₀, hC₀_nn, hf_bd⟩ :=
    delayed_matrix_ineq_rpow_decay hK hQ hρ hf_nn hf_rec
  set r : ℝ := Matrix.perronRoot Q ^ ((1 : ℝ) / (K : ℝ))
  have hr_pow_pos : 0 < r ^ (K - 1) := pow_pos hr_pos _
  set C : ℝ := C₀ / r ^ (K - 1)
  have hC_nn : 0 ≤ C := div_nonneg hC₀_nn hr_pow_pos.le
  refine ⟨hr_pos, hr_lt, C, hC_nn, fun t ht i ↦ ?_⟩
  by_cases htK : t ≤ K
  · have he_le : e t i ≤ delayedWindowMax e K K i :=
      le_delayedWindowMax e hK hK (by omega) htK i
    have hf1 : delayedWindowMax e K K i = f 1 i := by simp [f]
    have h1 : f 1 i ≤ C₀ * r ^ 1 := hf_bd 1 le_rfl i
    have hK_eq : K - 1 + 1 = K := by omega
    have hpow_le : r ^ K ≤ r ^ t := pow_le_pow_of_le_one hr_pos.le hr_lt.le htK
    calc e t i ≤ C₀ * r ^ 1 := he_le.trans (hf1 ▸ h1)
      _ = C * r ^ (K - 1) * r := by
        dsimp only [C]; rw [pow_one, div_mul_cancel₀ _ hr_pow_pos.ne']
      _ = C * r ^ K := by rw [mul_assoc, ← pow_succ, hK_eq]
      _ ≤ C * r ^ t := mul_le_mul_of_nonneg_left hpow_le hC_nn
  · push Not at htK
    set k : ℕ := t - (K - 1)
    have hk_ge2 : 2 ≤ k := by omega
    have hk_ge1 : 1 ≤ k := by omega
    have hk_ne : k ≠ 1 := by omega
    have hk_add : k + (K - 1) = t := by omega
    have hf_eq : e t i = f k i := by
      dsimp only [f]
      rw [ite_eq_right hk_ne, hk_add]
    have h1 : f k i ≤ C₀ * r ^ k := hf_bd k hk_ge1 i
    calc e t i ≤ C₀ * r ^ k := hf_eq ▸ h1
      _ = C * (r ^ (K - 1) * r ^ k) := by
        dsimp only [C]; rw [← mul_assoc, div_mul_cancel₀ _ hr_pow_pos.ne']
      _ = C * r ^ t := by rw [← pow_add, add_comm (K - 1) k, hk_add]

private lemma norm_toEuclideanLin_le_conv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A).le_opNorm x
  rw [← Matrix.l2_opNorm_def] at h
  exact h

private lemma toEuclideanLin_mul_apply_conv {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  apply WithLp.ofLp_injective 2
  change (A * B) *ᵥ x.ofLp = A *ᵥ (B *ᵥ x.ofLp)
  rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply_conv {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin x = x := by
  apply WithLp.ofLp_injective 2
  change (1 : Matrix n n ℝ) *ᵥ x.ofLp = x.ofLp
  rw [Matrix.one_mulVec]

private lemma convergence_of_perronRoot_lt_one {N M d : ℕ} [NeZero N] [NeZero M]
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (hA : sampleAvgMat Ap = Ahat) (hC : sampleAvgMat Cp = Chat)
    (hb : ∀ i, sampleAvgLocalVec bpi i = bhat i)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {β : ℝ} (hβ : 0 < β)
    {pSeq : ℕ → Fin M} (hbd : IsBoundedSampleDelay pSeq)
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (hp : centralPrimalGrad Ahat ρ θstar wstar = 0)
    (hd : ∀ i, centralDualGrad Ahat Chat (bhat i) θstar (wstar i) = 0)
    (U Uinv : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ)
    (eig : Fin d ⊕ (Fin N × Fin d) → ℝ)
    (hUUinv : U * Uinv = 1)
    (hdiag : Uinv * saddleMatrixG Ahat Chat ρ β * U = Matrix.diagonal eig)
    {α Gnorm Gbar Abar Cbar Unorm UinvNorm γ : ℝ}
    (_hα : 0 < α) (hG : 0 ≤ Gnorm) (hGb : 0 ≤ Gbar)
    (hAbar_pos : 0 < Abar) (hU_pos : 0 < Unorm) (hUi_pos : 0 < UinvNorm)
    (hγ_pos : 0 < γ) (hγα : γ * α < 1)
    (heig_norm : ‖(1 : Matrix _ _ ℝ) - γ • Matrix.diagonal eig‖ ≤ 1 - γ * α)
    (hU : ‖U‖ ≤ Unorm) (hUinv : ‖Uinv‖ ≤ UinvNorm)
    (hG_le : ‖saddleMatrixG (N := N) Ahat Chat ρ β‖ ≤ Gnorm)
    (hGbar : ∀ p, ‖saddleMatrixGp (N := N) (Ap p) (Cp p) ρ β‖ ≤ Gbar)
    (hAbar : ∀ p, ‖Ap p‖ ≤ Abar) (hCbar : ∀ p, ‖Cp p‖ ≤ Cbar)
    (hρQ : Matrix.perronRoot (lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm
      (consensusRate W) ρ N M γ) < 1) :
    let Q := lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm
      (consensusRate W) ρ N M γ
    let σ := Matrix.perronRoot Q ^ ((1 : ℝ) / ((2 * M + 1 : ℕ) : ℝ))
    0 < σ ∧ σ < 1 ∧
      ∀ θInit wInit : Fin N → EuclideanSpace ℝ (Fin d), ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ t : ℕ, 1 ≤ t →
          ‖pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar t‖ ≤ C₀ * σ ^ t ∧
          consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t ≤ C₀ * σ ^ t := by
  set Q := lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm (consensusRate W) ρ N M γ
  set K : ℕ := 2 * M + 1
  set σ : ℝ := Matrix.perronRoot Q ^ ((1 : ℝ) / (K : ℝ))
  have hN1 : 1 ≤ N := NeZero.pos N
  have hM1 : 1 ≤ M := NeZero.pos M
  have hK1 : 1 ≤ K := by omega
  have hlam : 0 ≤ consensusRate W := by rw [consensusRate_def]; exact norm_nonneg _
  have hQ_prim : Q.IsPrimitive :=
    lyapunovDelayMatrix_isPrimitive hG hGb hAbar_pos hβ hU_pos hUi_pos hlam hρ
      hN1 hM1 hγ_pos hγα.le
  have hρ_pos : 0 < Matrix.perronRoot Q :=
    Matrix.perronRoot_pos_of_isIrreducible hQ_prim.isIrreducible
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hρ_pos _
  have hσ_lt : σ < 1 := Real.rpow_lt_one hρ_pos.le hρQ (div_pos one_pos hK_pos)
  refine ⟨hσ_pos, hσ_lt, fun θInit wInit ↦ ?_⟩
  let e := pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv
  have he_nn : ∀ t i, 0 ≤ e t i :=
    pdLyapunovVec_nonneg W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv
  have he_rec : ∀ t, K ≤ t → ∀ i, e (t + 1) i ≤ ∑ j, Q i j * delayedWindowMax e K t j :=
    fun t ht i ↦ pdLyapunovVec_succ_le hW Ap Cp bpi Ahat Chat bhat hρ hγ_pos.le hβ hbd
      hA hC hb θInit wInit θstar wstar hp hd U Uinv eig hUUinv hdiag hγα.le heig_norm
      hU hUinv hG_le hGbar hAbar hCbar ht i
  obtain ⟨_, _, C₀, hC₀_nn, hC₀_bd⟩ :=
    delayed_matrix_ineq_rpow_decay_from hK1 hQ_prim hρQ he_nn he_rec
  set C₁ : ℝ := max (Unorm * C₀) C₀
  have hC₁_nn : 0 ≤ C₁ := le_max_of_le_right hC₀_nn
  refine ⟨C₁, hC₁_nn, fun t ht ↦ ?_⟩
  have hσt_nn : 0 ≤ σ ^ t := pow_nonneg hσ_pos.le t
  have hv_le : ‖pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar t‖ ≤ C₁ * σ ^ t := by
    have hv_eq : pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar t =
        U.toEuclideanLin
          (pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t) := by
      rw [pdTransformedErrVec_def, ← toEuclideanLin_mul_apply_conv, hUUinv,
        toEuclideanLin_one_apply_conv]
    rw [hv_eq]
    have h1 := norm_toEuclideanLin_le_conv U
      (pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t)
    have h2 : ‖pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t‖ ≤
        C₀ * σ ^ t := by
      have hbd0 := hC₀_bd t ht 0
      dsimp only [e, σ] at hbd0 ⊢
      rw [pdLyapunovVec_zero] at hbd0
      exact hbd0
    calc ‖U.toEuclideanLin _‖
        ≤ ‖U‖ * ‖pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t‖ := h1
      _ ≤ Unorm * (C₀ * σ ^ t) := mul_le_mul hU h2 (norm_nonneg _) hU_pos.le
      _ = (Unorm * C₀) * σ ^ t := by ring
      _ ≤ C₁ * σ ^ t := mul_le_mul_of_nonneg_right (le_max_left _ _) hσt_nn
  have hc_le : consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t ≤ C₁ * σ ^ t := by
    have he1 : consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t ≤ C₀ * σ ^ t := by
      have hbd1 := hC₀_bd t ht 1
      dsimp only [e, σ] at hbd1 ⊢
      rw [pdLyapunovVec_one] at hbd1
      exact hbd1
    exact he1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hσt_nn)
  exact ⟨hv_le, hc_le⟩

private lemma decay_opt_of_lyapunov {N M d : ℕ} [NeZero N]
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    {ρ γ β σ C₀ C : ℝ} (hβ : 0 < β) (hσ_pos : 0 < σ) (hσ_lt : σ < 1)
    (pSeq : ℕ → Fin M) (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (hC₀_le : C₀ ^ 2 ≤ C)
    (hv : ∀ t : ℕ, 1 ≤ t →
      ‖pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar t‖ ≤ C₀ * σ ^ t)
    {t : ℕ} (ht : 1 ≤ t) :
    ‖avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t - θstar‖ ^ 2 +
      (β * N)⁻¹ * ∑ i : Fin N,
        ‖pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i - wstar i‖ ^ 2 ≤
      C * σ ^ t := by
  have hσt_nn : 0 ≤ σ ^ t := pow_nonneg hσ_pos.le t
  have hσt_le1 : σ ^ t ≤ 1 := pow_le_one₀ hσ_pos.le hσ_lt.le
  rw [← norm_pdErrVec_sq θstar wstar hβ, ← pdIterErrVec_def]
  have hsq : ‖pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar t‖ ^ 2 ≤
      (C₀ * σ ^ t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hv t ht) 2
  calc ‖pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar t‖ ^ 2
      ≤ (C₀ * σ ^ t) ^ 2 := hsq
    _ = C₀ ^ 2 * (σ ^ t * σ ^ t) := by ring
    _ ≤ C₀ ^ 2 * (σ ^ t * 1) := by gcongr
    _ = C₀ ^ 2 * σ ^ t := by ring
    _ ≤ C * σ ^ t := mul_le_mul_of_nonneg_right hC₀_le hσt_nn

private lemma decay_cons_of_lyapunov {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    {ρ γ β σ C₀ C : ℝ} (hσ_pos : 0 < σ)
    (pSeq : ℕ → Fin M) (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (hC₀_le : Real.sqrt (N : ℝ) * C₀ ≤ C)
    (hc : ∀ t : ℕ, 1 ≤ t →
      consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t ≤ C₀ * σ ^ t)
    {t : ℕ} (ht : 1 ≤ t) :
    (N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i -
        avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t‖ ≤
      C * σ ^ t := by
  have hσt_nn : 0 ≤ σ ^ t := pow_nonneg hσ_pos.le t
  have heq := (consensusError_le_avg_and_avg_le W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t).2
  calc (N : ℝ)⁻¹ * ∑ i : Fin N, _
      ≤ Real.sqrt (N : ℝ) * consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t := heq
    _ ≤ Real.sqrt (N : ℝ) * (C₀ * σ ^ t) :=
        mul_le_mul_of_nonneg_left (hc t ht) (Real.sqrt_nonneg _)
    _ = (Real.sqrt (N : ℝ) * C₀) * σ ^ t := by ring
    _ ≤ C * σ ^ t := mul_le_mul_of_nonneg_right hC₀_le hσt_nn

/-! ### 3. Theorem 1: Linear Convergence & Geometric Graph Rate -/

/-- **Theorem 1 (Part 1 — Global Linear Convergence)**: under bounded sample
delay (`IsBoundedSampleDelay`), full-rank empirical matrices (`HasFullRankEmpiricalMatrices`),
`consensusRate W < 1`, `0 ≤ ρ`, dual-to-primal ratio `β = dualStepRatio Ahat hCpos ρ`, and a
saddle point `(θstar, wstar)` of `primalDualObj`, there exists `γ_max > 0` such that for every
`γ ∈ (0, γ_max)` there is a contraction factor `σ ∈ (0, 1)` guaranteeing geometric decay `O(σ^t)`
of both the weighted primal-dual optimality error and average parameter consensus error. -/
theorem pdDistIAG_linear_convergence {N M d : ℕ} [NeZero N] [NeZero M] [NeZero d]
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (hlam : consensusRate W < 1)
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (hA : sampleAvgMat Ap = Ahat) (hC : sampleAvgMat Cp = Chat)
    (hb : ∀ i, sampleAvgLocalVec bpi i = bhat i)
    (hfr : HasFullRankEmpiricalMatrices Ahat Chat) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {pSeq : ℕ → Fin M} (hbd : IsBoundedSampleDelay pSeq)
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (hsad : ∀ θ w, primalDualObj Ap Cp bpi ρ θstar w ≤ primalDualObj Ap Cp bpi ρ θstar wstar ∧
      primalDualObj Ap Cp bpi ρ θstar wstar ≤ primalDualObj Ap Cp bpi ρ θ wstar) :
    let hCpos := ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2
    let β := dualStepRatio Ahat hCpos ρ
    ∃ γ_max > 0, ∀ γ ∈ Set.Ioo 0 γ_max, ∃ σ ∈ Set.Ioo 0 1,
      ∀ θInit wInit : Fin N → EuclideanSpace ℝ (Fin d), ∃ C : ℝ, 0 ≤ C ∧
        ∀ t : ℕ, 1 ≤ t →
          ‖avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t - θstar‖ ^ 2 +
            (β * N)⁻¹ * ∑ i : Fin N,
              ‖pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i - wstar i‖ ^ 2 ≤
            C * σ ^ t ∧
          (N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i -
              avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t‖ ≤
            C * σ ^ t := by
  obtain ⟨hAunit, hCpos⟩ := (hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr
  set β := dualStepRatio Ahat hCpos ρ
  have hβ : 0 < β := dualStepRatio_pos hAunit hCpos hρ
  obtain ⟨hp, hd⟩ :=
    (isSaddlePoint_primalDualObj_iff_centralGrad_zero hA hC hb hCpos hρ θstar wstar).mp hsad
  obtain ⟨hα_pos, hα_le_σmax, Unorm, UinvNorm, hU_pos, hUi_pos, hspec⟩ :=
    saddleMatrixG_isDiagonalizable_uniform hfr hρ
  obtain ⟨U, Uinv, eig, hUUinv, _, hdiag, hU, hUinv, heig_bd⟩ := hspec N
  set hM_psd := Matrix.posSemidef_quadOverLin Ahat hCpos.posSemidef
  set α : ℝ := (8 / 9 : ℝ) * hM_psd.isHermitian.minEigenvalue
  set σmax : ℝ := 8 * (hCpos.isHermitian.maxEigenvalue / hCpos.isHermitian.minEigenvalue) *
    (ρ + hM_psd.isHermitian.maxEigenvalue)
  have hσmax_pos : 0 < σmax := hα_pos.trans_le hα_le_σmax
  set Gnorm : ℝ := ‖saddleMatrixG (N := N) Ahat Chat ρ β‖
  set Gbar : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun p : Fin M ↦ ‖saddleMatrixGp (N := N) (Ap p) (Cp p) ρ β‖
  set Abar : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : Fin M ↦ ‖Ap p‖) + 1
  set Cbar : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : Fin M ↦ ‖Cp p‖)
  have hG_nn : 0 ≤ Gnorm := norm_nonneg _
  have hGbar_le : ∀ p, ‖saddleMatrixGp (N := N) (Ap p) (Cp p) ρ β‖ ≤ Gbar := fun p ↦
    Finset.le_sup' (fun q : Fin M ↦ ‖saddleMatrixGp (N := N) (Ap q) (Cp q) ρ β‖)
      (Finset.mem_univ p)
  have hGb_nn : 0 ≤ Gbar := (norm_nonneg _).trans (hGbar_le 0)
  have hAbar_le : ∀ p, ‖Ap p‖ ≤ Abar := fun p ↦
    (Finset.le_sup' (fun q : Fin M ↦ ‖Ap q‖) (Finset.mem_univ p)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hAbar_pos : 0 < Abar :=
    add_pos_of_nonneg_of_pos
      ((norm_nonneg (Ap 0)).trans (Finset.le_sup' (fun q : Fin M ↦ ‖Ap q‖) (Finset.mem_univ 0)))
      zero_lt_one
  have hCbar_le : ∀ p, ‖Cp p‖ ≤ Cbar := fun p ↦
    Finset.le_sup' (fun q : Fin M ↦ ‖Cp q‖) (Finset.mem_univ p)
  have hlam_nn : 0 ≤ consensusRate W := by rw [consensusRate_def]; exact norm_nonneg _
  obtain ⟨γ_max₀, hγ_max₀_pos, hγ_max₀⟩ := exists_stepsize_isPrimitive_and_perronRoot_lt_one
    (α := α) (Gnorm := Gnorm) (Gbar := Gbar) (Abar := Abar) (Cbar := Cbar) (β := β)
    (Unorm := Unorm) (UinvNorm := UinvNorm) (lam := consensusRate W) (ρ := ρ)
    (N := N) (M := M) hα_pos hG_nn hGb_nn hAbar_pos hβ hU_pos hUi_pos
    hlam_nn hlam hρ (NeZero.pos N) (NeZero.pos M)
  refine ⟨min γ_max₀ (1 / σmax), lt_min hγ_max₀_pos (one_div_pos.mpr hσmax_pos),
    fun γ ⟨hγ_pos, hγ_lt⟩ ↦ ?_⟩
  obtain ⟨hγα, hρQ⟩ := hγ_max₀ γ ⟨hγ_pos, hγ_lt.trans_le (min_le_left _ _)⟩
  have hγσ : γ * σmax ≤ 1 :=
    ((lt_div_iff₀ hσmax_pos).mp (by simpa [one_div] using hγ_lt.trans_le (min_le_right _ _))).le
  have heig_norm := norm_one_sub_smul_diagonal_le heig_bd hα_pos.le hγ_pos.le hγσ
  obtain ⟨hσ_pos, hσ_lt, hconv⟩ := convergence_of_perronRoot_lt_one hW Ap Cp bpi Ahat Chat bhat
    hA hC hb hρ hβ hbd θstar wstar hp hd U Uinv eig hUUinv hdiag hα_pos hG_nn hGb_nn
    hAbar_pos hU_pos hUi_pos hγ_pos hγα heig_norm hU hUinv le_rfl hGbar_le hAbar_le hCbar_le hρQ
  refine ⟨_, ⟨hσ_pos, hσ_lt⟩, fun θInit wInit ↦ ?_⟩
  obtain ⟨C₁, _, hbd_q⟩ := hconv θInit wInit
  refine ⟨max (C₁ ^ 2) (Real.sqrt (N : ℝ) * C₁), le_max_of_le_left (sq_nonneg C₁), fun t ht ↦
    ⟨decay_opt_of_lyapunov W Ap Cp bpi hβ hσ_pos hσ_lt pSeq θInit wInit θstar wstar
        (le_max_left _ _) (fun k hk ↦ (hbd_q k hk).1) ht,
      decay_cons_of_lyapunov W Ap Cp bpi hσ_pos pSeq θInit wInit
        (le_max_right _ _) (fun k hk ↦ (hbd_q k hk).2) ht⟩⟩

/-- **Asymptotic convergence corollary of Theorem 1 (`algorithm_betterProof.tex:308-315`)**:
under the hypotheses of `pdDistIAG_linear_convergence`, for sufficiently small primal step sizes
`γ ∈ (0, γ_max)` (with dual step size `β * γ`) and any initialization `(θInit, wInit)`, the
network-averaged primal iterate `avgPrimalParam`, every agent's local primal iterate `pdPrimal`,
and every agent's dual iterate `pdDual` converge to the primal-dual saddle point `(θstar, wstar)`
as `t → ∞`. -/
theorem pdDistIAG_tendsto_saddlePoint {N M d : ℕ} [NeZero N] [NeZero M] [NeZero d]
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (hlam : consensusRate W < 1)
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (hA : sampleAvgMat Ap = Ahat) (hC : sampleAvgMat Cp = Chat)
    (hb : ∀ i, sampleAvgLocalVec bpi i = bhat i)
    (hfr : HasFullRankEmpiricalMatrices Ahat Chat) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {pSeq : ℕ → Fin M} (hbd : IsBoundedSampleDelay pSeq)
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (hsad : ∀ θ w, primalDualObj Ap Cp bpi ρ θstar w ≤ primalDualObj Ap Cp bpi ρ θstar wstar ∧
      primalDualObj Ap Cp bpi ρ θstar wstar ≤ primalDualObj Ap Cp bpi ρ θ wstar) :
    let hCpos := ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2
    let β := dualStepRatio Ahat hCpos ρ
    ∃ γ_max > 0, ∀ γ ∈ Set.Ioo 0 γ_max,
      ∀ θInit wInit : Fin N → EuclideanSpace ℝ (Fin d),
        Filter.Tendsto
          (fun t ↦ avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t)
          Filter.atTop (nhds θstar) ∧
        (∀ i : Fin N, Filter.Tendsto
          (fun t ↦ pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i)
          Filter.atTop (nhds θstar)) ∧
        (∀ i : Fin N, Filter.Tendsto
          (fun t ↦ pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i)
          Filter.atTop (nhds (wstar i))) := by
  obtain ⟨hAunit, hCpos⟩ := (hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr
  set β := dualStepRatio Ahat hCpos ρ
  have hβ_pos : 0 < β := dualStepRatio_pos hAunit hCpos hρ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hβN_pos : 0 < β * (N : ℝ) := mul_pos hβ_pos hN_pos
  obtain ⟨γ_max, hγ_max_pos, hlin⟩ := pdDistIAG_linear_convergence hW hlam Ap Cp bpi Ahat Chat
    bhat hA hC hb hfr hρ hbd θstar wstar hsad
  refine ⟨γ_max, hγ_max_pos, fun γ hγ θInit wInit ↦ ?_⟩
  obtain ⟨σ, hσ, hinit⟩ := hlin γ hγ
  obtain ⟨C, _, hbound⟩ := hinit θInit wInit
  have hpow : Filter.Tendsto (fun t : ℕ ↦ σ ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hσ.1.le hσ.2
  have hCpow : Filter.Tendsto (fun t : ℕ ↦ C * σ ^ t) Filter.atTop (nhds 0) := by
    simpa using hpow.const_mul C
  have hsqrtC : Filter.Tendsto (fun t : ℕ ↦ Real.sqrt (C * σ ^ t)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hCpow
  have havg_norm : Filter.Tendsto
      (fun t ↦ ‖avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t - θstar‖)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩) hsqrtC
    have hdual_nn : 0 ≤ (β * N)⁻¹ * ∑ i : Fin N,
        ‖pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i - wstar i‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hβN_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsq : ‖avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t - θstar‖ ^ 2 ≤
        C * σ ^ t := by
      linarith [(hbound t ht).1]
    exact Real.le_sqrt_of_sq_le hsq
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr havg_norm, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hcons_lim : Filter.Tendsto
        (fun t : ℕ ↦ (N : ℝ) * (C * σ ^ t) + Real.sqrt (C * σ ^ t)) Filter.atTop (nhds 0) := by
      simpa using (hCpow.const_mul (N : ℝ)).add hsqrtC
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩) hcons_lim
    have hsum_le : ∑ j : Fin N,
        ‖pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t j -
          avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t‖ ≤
        (N : ℝ) * (C * σ ^ t) := by
      have h2 := (hbound t ht).2
      have hmul := mul_le_mul_of_nonneg_left h2 hN_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at hmul
    have hi_le : ‖pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i -
        avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t‖ ≤
        (N : ℝ) * (C * σ ^ t) :=
      (Finset.single_le_sum
        (f := fun j : Fin N ↦ ‖pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t j -
          avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t‖)
        (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)).trans hsum_le
    have hdual_nn : 0 ≤ (β * N)⁻¹ * ∑ j : Fin N,
        ‖pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t j - wstar j‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hβN_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have havg_le : ‖avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t - θstar‖ ≤
        Real.sqrt (C * σ ^ t) :=
      Real.le_sqrt_of_sq_le (by linarith [(hbound t ht).1])
    calc
      ‖pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i - θstar‖
          = ‖(pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i -
              avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t) +
            (avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t - θstar)‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ ‖pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i -
            avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t‖ +
          ‖avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t - θstar‖ :=
        norm_add_le _ _
      _ ≤ (N : ℝ) * (C * σ ^ t) + Real.sqrt (C * σ ^ t) := add_le_add hi_le havg_le
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hdual_lim : Filter.Tendsto
        (fun t : ℕ ↦ Real.sqrt ((β * (N : ℝ)) * (C * σ ^ t))) Filter.atTop (nhds 0) := by
      have hmul : Filter.Tendsto (fun t : ℕ ↦ (β * (N : ℝ)) * (C * σ ^ t))
          Filter.atTop (nhds 0) := by
        simpa using hCpow.const_mul (β * (N : ℝ))
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hmul
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩) hdual_lim
    have hsum_le : (β * (N : ℝ))⁻¹ * ∑ j : Fin N,
        ‖pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t j - wstar j‖ ^ 2 ≤ C * σ ^ t := by
      have h1 := (hbound t ht).1
      linarith [sq_nonneg ‖avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t - θstar‖]
    have hsum_scaled : ∑ j : Fin N,
        ‖pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t j - wstar j‖ ^ 2 ≤
        (β * (N : ℝ)) * (C * σ ^ t) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_le hβN_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hβN_pos.ne', one_mul] at hmul
    have hsq : ‖pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i - wstar i‖ ^ 2 ≤
        (β * (N : ℝ)) * (C * σ ^ t) :=
      (Finset.single_le_sum
        (f := fun j : Fin N ↦ ‖pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t j - wstar j‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsum_scaled
    exact Real.le_sqrt_of_sq_le hsq

private lemma mul_max_of_nonneg_conv {a b c : ℝ} (ha : 0 ≤ a) :
    a * max b c = max (a * b) (a * c) := by
  rcases le_total b c with hbc | hcb
  · rw [max_eq_right hbc, max_eq_right (mul_le_mul_of_nonneg_left hbc ha)]
  · rw [max_eq_left hcb, max_eq_left (mul_le_mul_of_nonneg_left hcb ha)]

/-- **Theorem 1 (Part 2 — Geometric Graph Rate)**: for fixed problem
quantities `(Ahat, Chat)` (`HasFullRankEmpiricalMatrices`), `0 ≤ ρ`, uniform sample bounds
`Abar > 0, Cbar ≥ 0`, and geometric connectivity parameter `c > 0`, there exist uniform positive
constants `cγ, cσ > 0` (independent of `N, M`) such that whenever `W ∈ doublyStochastic` has
`consensusRate W ≤ 1 - c / N`, setting `γ = cγ / max(N^2, M^2)` yields global linear convergence
at rate `σ ≤ 1 - cσ / max(M N^2, M^3)` for every `N, M ≥ 1`. -/
theorem pdDistIAG_geometric_graph_rate {d : ℕ} [NeZero d]
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (hfr : HasFullRankEmpiricalMatrices Ahat Chat)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {Abar Cbar c : ℝ}
    (hAbar_pos : 0 < Abar) (hCbar_nn : 0 ≤ Cbar) (hc : 0 < c) :
    let hCpos := ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2
    let β := dualStepRatio Ahat hCpos ρ
    ∃ cγ cσ : ℝ, 0 < cγ ∧ 0 < cσ ∧
      ∀ (N M : ℕ) [NeZero N] [NeZero M]
        (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
        (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
        (bhat : Fin N → EuclideanSpace ℝ (Fin d))
        {pSeq : ℕ → Fin M},
        W ∈ doublyStochastic ℝ (Fin N) →
        consensusRate W ≤ 1 - c / (N : ℝ) →
        sampleAvgMat Ap = Ahat →
        sampleAvgMat Cp = Chat →
        (∀ i, sampleAvgLocalVec bpi i = bhat i) →
        (∀ p, ‖Ap p‖ ≤ Abar) →
        (∀ p, ‖Cp p‖ ≤ Cbar) →
        IsBoundedSampleDelay pSeq →
        ∀ (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d)),
          (∀ θ w, primalDualObj Ap Cp bpi ρ θstar w ≤ primalDualObj Ap Cp bpi ρ θstar wstar ∧
            primalDualObj Ap Cp bpi ρ θstar wstar ≤ primalDualObj Ap Cp bpi ρ θ wstar) →
          let γ := cγ / max ((N : ℝ) ^ 2) ((M : ℝ) ^ 2)
          ∃ σ ∈ Set.Ioo 0 1,
            σ ≤ 1 - cσ / max ((M : ℝ) * (N : ℝ) ^ 2) ((M : ℝ) ^ 3) ∧
            ∀ θInit wInit : Fin N → EuclideanSpace ℝ (Fin d), ∃ C : ℝ, 0 ≤ C ∧
              ∀ t : ℕ, 1 ≤ t →
                ‖avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t - θstar‖ ^ 2 +
                  (β * N)⁻¹ * ∑ i : Fin N,
                    ‖pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i - wstar i‖ ^ 2 ≤
                  C * σ ^ t ∧
                (N : ℝ)⁻¹ * ∑ i : Fin N,
                  ‖pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i -
                    avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t‖ ≤
                  C * σ ^ t := by
  obtain ⟨hAunit, hCpos⟩ := (hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr
  set β := dualStepRatio Ahat hCpos ρ
  have hβ : 0 < β := dualStepRatio_pos hAunit hCpos hρ
  obtain ⟨hα_pos, hα_le_σmax, Unorm, UinvNorm, hU_pos, hUi_pos, hspec⟩ :=
    saddleMatrixG_isDiagonalizable_uniform hfr hρ
  set hM_psd := Matrix.posSemidef_quadOverLin Ahat hCpos.posSemidef
  set α : ℝ := (8 / 9 : ℝ) * hM_psd.isHermitian.minEigenvalue
  set σmax : ℝ := 8 * (hCpos.isHermitian.maxEigenvalue / hCpos.isHermitian.minEigenvalue) *
    (ρ + hM_psd.isHermitian.maxEigenvalue)
  have hσmax_pos : 0 < σmax := hα_pos.trans_le hα_le_σmax
  set Gnorm : ℝ := max ‖reducedSaddleMatrixG0 Ahat Chat ρ β‖ (|β| * ‖Chat‖)
  set Gbar : ℝ := |ρ| + Real.sqrt |β| * Abar + |β| * Cbar
  have hG_nn : 0 ≤ Gnorm := le_max_of_le_left (norm_nonneg _)
  have hGb_nn : 0 ≤ Gbar := by positivity
  obtain ⟨cγ, cσ₀, hcγ_pos, hcσ₀_pos, hcγ_cap, hcap⟩ :=
    perronRoot_le_one_sub_of_geometric_cap
      (α := α) (Gnorm := Gnorm) (Gbar := Gbar) (Abar := Abar) (Cbar := Cbar) (β := β)
      (Unorm := Unorm) (UinvNorm := UinvNorm) (ρ := ρ) (c := c) (γCap := 1 / σmax)
      hα_pos hG_nn hGb_nn hAbar_pos hCbar_nn hβ hU_pos hUi_pos hρ hc (one_div_pos.mpr hσmax_pos)
  refine ⟨cγ, cσ₀ / 3, hcγ_pos, by positivity, fun N M _ _ W Ap Cp bpi bhat pSeq
    hW hlam_le hA hC hb hAp_le hCp_le hbd θstar wstar hsad ↦ ?_⟩
  have hN1 : 1 ≤ N := NeZero.pos N
  have hM1 : 1 ≤ M := NeZero.pos M
  have hlam_nn : 0 ≤ consensusRate W := by rw [consensusRate_def]; exact norm_nonneg _
  obtain ⟨hγ_pos, hγα, hρQ_le⟩ := hcap N M hN1 hM1 (consensusRate W) hlam_nn hlam_le
  set R : ℝ := max ((N : ℝ) ^ 2) ((M : ℝ) ^ 2)
  set γ : ℝ := cγ / R
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hR1 : 1 ≤ R := le_trans (by nlinarith only [hN1r]) (le_max_left _ _)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hcσ₀_le_R : cσ₀ / R > 0 := div_pos hcσ₀_pos hR_pos
  have hρQ_lt : Matrix.perronRoot (lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm
      (consensusRate W) ρ N M γ) < 1 :=
    hρQ_le.trans_lt (sub_lt_self 1 hcσ₀_le_R)
  obtain ⟨hp, hd⟩ :=
    (isSaddlePoint_primalDualObj_iff_centralGrad_zero hA hC hb hCpos hρ θstar wstar).mp hsad
  obtain ⟨U, Uinv, eig, hUUinv, _, hdiag, hU, hUinv, heig_bd⟩ := hspec N
  have hγ_le_cap : γ ≤ 1 / σmax := (div_le_self hcγ_pos.le hR1).trans hcγ_cap
  have hγσ : γ * σmax ≤ 1 :=
    (le_div_iff₀ hσmax_pos).mp (by simpa [one_div] using hγ_le_cap)
  have heig_norm := norm_one_sub_smul_diagonal_le heig_bd hα_pos.le hγ_pos.le hγσ
  have hG_le : ‖saddleMatrixG (N := N) Ahat Chat ρ β‖ ≤ Gnorm :=
    saddleMatrixG_orth_norm Ahat Chat ρ β
  have hGbar_le : ∀ p, ‖saddleMatrixGp (N := N) (Ap p) (Cp p) ρ β‖ ≤ Gbar := fun p ↦ by
    refine (saddleMatrixGp_orth_norm_le (Ap p) (Cp p) ρ β).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (hAp_le p) (Real.sqrt_nonneg |β|)
    have h2 := mul_le_mul_of_nonneg_left (hCp_le p) (abs_nonneg β)
    dsimp only [Gbar]
    linarith
  obtain ⟨hσ_pos, hσ_lt, hconv⟩ := convergence_of_perronRoot_lt_one hW Ap Cp bpi Ahat Chat bhat
    hA hC hb hρ hβ hbd θstar wstar hp hd U Uinv eig hUUinv hdiag hα_pos hG_nn hGb_nn
    hAbar_pos hU_pos hUi_pos hγ_pos hγα heig_norm hU hUinv hG_le hGbar_le hAp_le hCp_le hρQ_lt
  set K : ℕ := 2 * M + 1
  set r : ℝ := Matrix.perronRoot (lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm
    (consensusRate W) ρ N M γ)
  set σ : ℝ := r ^ ((1 : ℝ) / (K : ℝ))
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hr_pos : 0 < r := by
    have hQ_prim := lyapunovDelayMatrix_isPrimitive (Cbar := Cbar) hG_nn hGb_nn hAbar_pos hβ
      hU_pos hUi_pos hlam_nn hρ hN1 hM1 hγ_pos hγα.le
    exact Matrix.perronRoot_pos_of_isIrreducible hQ_prim.isIrreducible
  set x : ℝ := cσ₀ / R
  have hx_pos : 0 < x := div_pos hcσ₀_pos hR_pos
  have hx_lt1 : x < 1 := by linarith [hρQ_le, hr_pos]
  have hx_div_le : x / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr (hx_lt1.le.trans hK_ge1)
  have hy_ge : (-2 : ℝ) ≤ -x / (K : ℝ) := by
    rw [neg_div]
    linarith [hx_div_le]
  have hbern : 1 - x ≤ (1 - x / (K : ℝ)) ^ K := by
    have hb := one_add_mul_le_pow hy_ge K
    have hid1 : 1 + (K : ℝ) * (-x / (K : ℝ)) = 1 - x := by field_simp; ring
    have hid2 : 1 + (-x / (K : ℝ)) = 1 - x / (K : ℝ) := by ring
    rw [hid1, hid2] at hb
    exact hb
  have hσK : σ ^ K = r := by
    rw [← Real.rpow_natCast σ K, show σ = r ^ ((1 : ℝ) / (K : ℝ)) from rfl,
      ← Real.rpow_mul hr_pos.le, one_div, inv_mul_cancel₀ hK_pos.ne', Real.rpow_one]
  have hσ_le_bern : σ ≤ 1 - x / (K : ℝ) := by
    have hrhs_nn : 0 ≤ 1 - x / (K : ℝ) := by linarith [hx_div_le]
    refine le_of_pow_le_pow_left₀ (by omega : K ≠ 0) hrhs_nn ?_
    exact hσK.symm ▸ hρQ_le.trans hbern
  have hMR_eq : (M : ℝ) * R = max ((M : ℝ) * (N : ℝ) ^ 2) ((M : ℝ) ^ 3) := by
    dsimp only [R]
    rw [mul_max_of_nonneg_conv (Nat.cast_nonneg M)]
    congr 1
    ring
  have hK_le_3M : (K : ℝ) ≤ 3 * (M : ℝ) := by
    have hk : (K : ℝ) = 2 * (M : ℝ) + 1 := by push_cast [K]; ring
    linarith [hM1r]
  have hcσ_div : (cσ₀ / 3) / max ((M : ℝ) * (N : ℝ) ^ 2) ((M : ℝ) ^ 3) ≤ x / (K : ℝ) := by
    rw [← hMR_eq]
    have hdenom_pos : 0 < R * (K : ℝ) := mul_pos hR_pos hK_pos
    have hdenom_le : R * (K : ℝ) ≤ R * (3 * (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hK_le_3M hR_pos.le
    calc (cσ₀ / 3) / ((M : ℝ) * R)
        = cσ₀ / (R * (3 * (M : ℝ))) := by ring
      _ ≤ cσ₀ / (R * (K : ℝ)) := div_le_div_of_nonneg_left hcσ₀_pos.le hdenom_pos hdenom_le
      _ = x / (K : ℝ) := by dsimp only [x]; ring
  have hrate : σ ≤ 1 - (cσ₀ / 3) / max ((M : ℝ) * (N : ℝ) ^ 2) ((M : ℝ) ^ 3) := by
    linarith
  refine ⟨σ, ⟨hσ_pos, hσ_lt⟩, hrate, fun θInit wInit ↦ ?_⟩
  obtain ⟨C₁, _, hbd_q⟩ := hconv θInit wInit
  refine ⟨max (C₁ ^ 2) (Real.sqrt (N : ℝ) * C₁), le_max_of_le_left (sq_nonneg C₁), fun t ht ↦
    ⟨decay_opt_of_lyapunov W Ap Cp bpi hβ hσ_pos hσ_lt pSeq θInit wInit θstar wstar
        (le_max_left _ _) (fun k hk ↦ (hbd_q k hk).1) ht,
      decay_cons_of_lyapunov W Ap Cp bpi hσ_pos pSeq θInit wInit
        (le_max_right _ _) (fun k hk ↦ (hbd_q k hk).2) ht⟩⟩

/-! ### 4. Joint MDP Non-Vacuity Witness -/

private noncomputable def witnessMDPKernel :
    Fin 2 → JointAction (fun _ : Fin 3 ↦ Fin 2) → Fin 2 → ℝ :=
  fun _ _ _ ↦ 1 / 2

private noncomputable def witnessPolicy :
    Matrix (Fin 2) (JointAction (fun _ : Fin 3 ↦ Fin 2)) ℝ :=
  Matrix.of fun _ _ ↦ 1 / 8

private def witnessReward : Fin 3 → Fin 2 → JointAction (fun _ : Fin 3 ↦ Fin 2) → ℝ :=
  fun i s _ ↦ if s = 0 then (i.val : ℝ) + 1 else 0

private noncomputable def witnessFeatures : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun s ↦ match s with
    | 0 => WithLp.toLp 2 ![1, 0]
    | 1 => WithLp.toLp 2 ![0, 1]

private def witnessStateSeq : Fin 3 → Fin 2 := fun k ↦
  match k with
  | 0 => 0
  | 1 => 1
  | 2 => 0

private lemma witnessFeatures_zero (k : Fin 2) :
    (witnessFeatures 0).ofLp k = if k = 0 then 1 else 0 := by
  fin_cases k <;> rfl

private lemma witnessFeatures_one (k : Fin 2) :
    (witnessFeatures 1).ofLp k = if k = 1 then 1 else 0 := by
  fin_cases k <;> rfl

private lemma witness_opNorm_le_of_mulVec_sq {A : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hsq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖A.toEuclideanLin x‖ ^ 2 ≤ (B * ‖x‖) ^ 2) :
    ‖A‖ ≤ B := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x ↦ ?_
  exact le_of_sq_le_sq (hsq x) (mul_nonneg hB (norm_nonneg x))

/-- **Joint MDP non-vacuity witness**: constructs an explicit `N = 3`, `M = 2`, `d = 2`, `|S| = 2`
multi-agent MDP (`IsMDPTransitionKernel`, `IsStochasticMatrix`, heterogeneous private local
rewards `R 0 ≠ R 1`), a 3-agent lazy-path weight matrix `W` with `W 0 2 = 0` and
`consensusRate W = 1 / 2 ≤ 1 - (1 / 2) / 3`, empirical samples `(Ap, Cp, bpi)` satisfying
`HasFullRankEmpiricalMatrices`, `cyclicalSampleSeq 2`, and a unique saddle point `(θstar, wstar)`
that jointly satisfy every hypothesis of both `pdDistIAG_linear_convergence` and
`pdDistIAG_geometric_graph_rate` and witness their convergence conclusions. -/
theorem pdDistIAG_nonvacuity_witness :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℝ)
      (P : Fin 2 → JointAction (fun _ : Fin 3 ↦ Fin 2) → Fin 2 → ℝ)
      (π : Matrix (Fin 2) (JointAction (fun _ : Fin 3 ↦ Fin 2)) ℝ)
      (R : Fin 3 → Fin 2 → JointAction (fun _ : Fin 3 ↦ Fin 2) → ℝ)
      (ϕ : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (sSeq : Fin 3 → Fin 2) (aSeq : Fin 2 → JointAction (fun _ : Fin 3 ↦ Fin 2))
      (θstar : EuclideanSpace ℝ (Fin 2)) (wstar : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      IsMDPTransitionKernel P ∧ IsStochasticMatrix π ∧ R 0 ≠ R 1 ∧
      W ∈ doublyStochastic ℝ (Fin 3) ∧ W 0 2 = 0 ∧ consensusRate W < 1 ∧
      consensusRate W ≤ 1 - (1 / 2 : ℝ) / (3 : ℕ) ∧
      ∃ (hfr : HasFullRankEmpiricalMatrices
          (sampleAvgMat (sampleMatrixA ϕ (1 / 2) sSeq))
          (sampleAvgMat (sampleMatrixC ϕ sSeq))),
        let Ap := sampleMatrixA ϕ (1 / 2) sSeq
        let Cp := sampleMatrixC ϕ sSeq
        let bpi := sampleLocalVecB ϕ R sSeq aSeq
        let hC := ((hasFullRankEmpiricalMatrices_iff
          (sampleAvgMat Ap) (sampleAvgMat Cp)).mp hfr).2
        let β := dualStepRatio (sampleAvgMat Ap) hC (1 / 2)
        (∀ p, ‖Ap p‖ ≤ 2) ∧
        (∀ p, ‖Cp p‖ ≤ 1) ∧
        IsBoundedSampleDelay (cyclicalSampleSeq 2) ∧
        (∀ θ w, primalDualObj Ap Cp bpi (1 / 2) θstar w ≤
            primalDualObj Ap Cp bpi (1 / 2) θstar wstar ∧
          primalDualObj Ap Cp bpi (1 / 2) θstar wstar ≤
            primalDualObj Ap Cp bpi (1 / 2) θ wstar) ∧
        (∃ γ_max > 0, ∀ γ ∈ Set.Ioo 0 γ_max, ∃ σ ∈ Set.Ioo 0 1,
          ∀ θInit wInit : Fin 3 → EuclideanSpace ℝ (Fin 2), ∃ C : ℝ, 0 ≤ C ∧
            ∀ t : ℕ, 1 ≤ t →
              ‖avgPrimalParam W Ap Cp bpi (1 / 2) γ (β * γ)
                  (cyclicalSampleSeq 2) θInit wInit t - θstar‖ ^ 2 +
                (β * 3)⁻¹ * ∑ i : Fin 3,
                  ‖pdDual W Ap Cp bpi (1 / 2) γ (β * γ)
                    (cyclicalSampleSeq 2) θInit wInit t i - wstar i‖ ^ 2 ≤
                C * σ ^ t ∧
              (3 : ℝ)⁻¹ * ∑ i : Fin 3,
                ‖pdPrimal W Ap Cp bpi (1 / 2) γ (β * γ)
                    (cyclicalSampleSeq 2) θInit wInit t i -
                  avgPrimalParam W Ap Cp bpi (1 / 2) γ (β * γ)
                    (cyclicalSampleSeq 2) θInit wInit t‖ ≤
                C * σ ^ t) ∧
        (∃ cγ cσ : ℝ, 0 < cγ ∧ 0 < cσ ∧
          let γ := cγ / max ((3 : ℝ) ^ 2) ((2 : ℝ) ^ 2)
          ∃ σ ∈ Set.Ioo 0 1,
            σ ≤ 1 - cσ / max ((2 : ℝ) * (3 : ℝ) ^ 2) ((2 : ℝ) ^ 3) ∧
            ∀ θInit wInit : Fin 3 → EuclideanSpace ℝ (Fin 2), ∃ C : ℝ, 0 ≤ C ∧
              ∀ t : ℕ, 1 ≤ t →
                ‖avgPrimalParam W Ap Cp bpi (1 / 2) γ (β * γ)
                    (cyclicalSampleSeq 2) θInit wInit t - θstar‖ ^ 2 +
                  (β * 3)⁻¹ * ∑ i : Fin 3,
                    ‖pdDual W Ap Cp bpi (1 / 2) γ (β * γ)
                      (cyclicalSampleSeq 2) θInit wInit t i - wstar i‖ ^ 2 ≤
                  C * σ ^ t ∧
                (3 : ℝ)⁻¹ * ∑ i : Fin 3,
                  ‖pdPrimal W Ap Cp bpi (1 / 2) γ (β * γ)
                      (cyclicalSampleSeq 2) θInit wInit t i -
                    avgPrimalParam W Ap Cp bpi (1 / 2) γ (β * γ)
                      (cyclicalSampleSeq 2) θInit wInit t‖ ≤
                  C * σ ^ t) := by
  obtain ⟨W, hW_ds, _, hW02, hrate, _, hrate_lt⟩ :=
    exists_nontrivial_doublyStochastic_consensusRate
  let aSeq : Fin 2 → JointAction (fun _ : Fin 3 ↦ Fin 2) := fun _ _ ↦ 0
  let Ap := sampleMatrixA witnessFeatures (1 / 2) witnessStateSeq
  let Cp := sampleMatrixC witnessFeatures witnessStateSeq
  let bpi := sampleLocalVecB witnessFeatures witnessReward witnessStateSeq aSeq
  let Ahat := sampleAvgMat Ap
  let Chat := sampleAvgMat Cp
  let bhat := fun i ↦ sampleAvgLocalVec bpi i
  have hP : IsMDPTransitionKernel witnessMDPKernel := by
    rw [isMDPTransitionKernel_iff]
    refine fun _ ↦ ⟨fun _ _ ↦ by norm_num [witnessMDPKernel], fun _ ↦ ?_⟩
    simp [witnessMDPKernel]
  have hπ : IsStochasticMatrix witnessPolicy := by
    rw [isStochasticMatrix_iff]
    refine ⟨fun _ _ ↦ by norm_num [witnessPolicy], fun _ ↦ ?_⟩
    simp only [witnessPolicy, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hR_ne : witnessReward 0 ≠ witnessReward 1 := by
    intro h0
    have hval := congrFun (congrFun h0 0) (fun _ ↦ 0)
    norm_num [witnessReward] at hval
  have hlam_geo : consensusRate W ≤ 1 - (1 / 2 : ℝ) / (3 : ℕ) := by
    rw [hrate]; norm_num
  have hAhat_eq : Ahat = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 1 / 2 | 0, 1 => -1 / 4
      | 1, 0 => -1 / 4 | 1, 1 => 1 / 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ahat, Ap, sampleAvgMat_apply, sampleMatrixA_def, witnessStateSeq,
        Matrix.vecMulVec_apply, witnessFeatures_zero, witnessFeatures_one,
        Fin.sum_univ_two] <;> norm_num
  let AhatInv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 8 / 3 | 0, 1 => 4 / 3
    | 1, 0 => 4 / 3 | 1, 1 => 8 / 3
  have hAhat_mul : Ahat * AhatInv = 1 := by
    rw [hAhat_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [AhatInv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hAhatInv_mul : AhatInv * Ahat = 1 := by
    rw [hAhat_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [AhatInv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hAunit : IsUnit Ahat := ⟨⟨Ahat, AhatInv, hAhat_mul, hAhatInv_mul⟩, rfl⟩
  have hChat_eq : Chat = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Chat, Cp, sampleAvgMat_apply, sampleMatrixC_def, witnessStateSeq,
        Matrix.vecMulVec_apply, witnessFeatures_zero, witnessFeatures_one,
        Fin.sum_univ_two]
  have hCpos : Chat.PosDef := by
    rw [hChat_eq]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hfr : HasFullRankEmpiricalMatrices Ahat Chat :=
    (hasFullRankEmpiricalMatrices_iff Ahat Chat).mpr ⟨hAunit, hCpos⟩
  have hAp_le : ∀ p, ‖Ap p‖ ≤ 2 := by
    intro p
    refine witness_opNorm_le_of_mulVec_sq (by norm_num) fun x ↦ ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have hp : p = 0 ∨ p = 1 := by omega
    rcases hp with rfl | rfl
    · have h0 : ((Ap 0).toEuclideanLin x).ofLp 0 = x.ofLp 0 - (1 / 2 : ℝ) * x.ofLp 1 := by
        simp [Ap, sampleMatrixA_def, witnessStateSeq, Matrix.vecMulVec_apply,
          witnessFeatures_zero, witnessFeatures_one, toLpLin_apply, mulVec, dotProduct,
          Fin.sum_univ_two]
        ring
      have h1 : ((Ap 0).toEuclideanLin x).ofLp 1 = 0 := by
        simp [Ap, sampleMatrixA_def, witnessStateSeq, Matrix.vecMulVec_apply,
          witnessFeatures_zero, toLpLin_apply, mulVec, dotProduct]
      rw [h0, h1]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1), sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    · have h0 : ((Ap 1).toEuclideanLin x).ofLp 0 = 0 := by
        simp [Ap, sampleMatrixA_def, witnessStateSeq, Matrix.vecMulVec_apply,
          witnessFeatures_one, toLpLin_apply, mulVec, dotProduct]
      have h1 : ((Ap 1).toEuclideanLin x).ofLp 1 = x.ofLp 1 - (1 / 2 : ℝ) * x.ofLp 0 := by
        simp [Ap, sampleMatrixA_def, witnessStateSeq, Matrix.vecMulVec_apply,
          witnessFeatures_zero, witnessFeatures_one, toLpLin_apply, mulVec, dotProduct,
          Fin.sum_univ_two]
        ring
      rw [h0, h1]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1), sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  have hCp_le : ∀ p, ‖Cp p‖ ≤ 1 := by
    intro p
    refine witness_opNorm_le_of_mulVec_sq zero_le_one fun x ↦ ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have hp : p = 0 ∨ p = 1 := by omega
    rcases hp with rfl | rfl
    · have h0 : ((Cp 0).toEuclideanLin x).ofLp 0 = x.ofLp 0 := by
        simp [Cp, sampleMatrixC_def, witnessStateSeq, Matrix.vecMulVec_apply,
          witnessFeatures_zero, toLpLin_apply, mulVec, dotProduct]
      have h1 : ((Cp 0).toEuclideanLin x).ofLp 1 = 0 := by
        simp [Cp, sampleMatrixC_def, witnessStateSeq, Matrix.vecMulVec_apply,
          witnessFeatures_zero, toLpLin_apply, mulVec, dotProduct]
      rw [h0, h1]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x.ofLp 1)]
    · have h0 : ((Cp 1).toEuclideanLin x).ofLp 0 = 0 := by
        simp [Cp, sampleMatrixC_def, witnessStateSeq, Matrix.vecMulVec_apply,
          witnessFeatures_one, toLpLin_apply, mulVec, dotProduct]
      have h1 : ((Cp 1).toEuclideanLin x).ofLp 1 = x.ofLp 1 := by
        simp [Cp, sampleMatrixC_def, witnessStateSeq, Matrix.vecMulVec_apply,
          witnessFeatures_one, toLpLin_apply, mulVec, dotProduct]
      rw [h0, h1]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x.ofLp 0)]
  have hbd := cyclicalSampleSeq_isBoundedSampleDelay 2
  obtain ⟨⟨θstar, wstar⟩, hsad, _⟩ :=
    existsUnique_saddlePoint_primalDualObj (Ap := Ap) (Cp := Cp) (bpi := bpi)
      rfl rfl (fun _ ↦ rfl) hfr (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hconv1 := pdDistIAG_linear_convergence hW_ds hrate_lt Ap Cp bpi Ahat Chat bhat
    rfl rfl (fun _ ↦ rfl) hfr (by norm_num) hbd θstar wstar hsad
  obtain ⟨cγ, cσ, hcγ_pos, hcσ_pos, hgeo⟩ := pdDistIAG_geometric_graph_rate
    Ahat Chat hfr (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 2)
  have hconv2 := hgeo 3 2 W Ap Cp bpi bhat hW_ds hlam_geo rfl rfl (fun _ ↦ rfl)
    hAp_le hCp_le hbd θstar wstar hsad
  refine ⟨W, witnessMDPKernel, witnessPolicy, witnessReward, witnessFeatures,
    witnessStateSeq, aSeq, θstar, wstar, hP, hπ, hR_ne, hW_ds, hW02, hrate_lt, hlam_geo,
    hfr, hAp_le, hCp_le, hbd, hsad, hconv1, cγ, cσ, hcγ_pos, hcσ_pos, hconv2⟩

end Papers.arxiv_1806_00877
