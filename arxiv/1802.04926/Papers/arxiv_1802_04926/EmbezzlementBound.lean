module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengfeng Ji, Debbie Leung, Thomas Vidick,
   "A three-player coherent state embezzlement game", arXiv:1802.04926,
   https://arxiv.org/abs/1802.04926, DOI: https://doi.org/10.22331/q-2020-10-26-349. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1802_04926.Defs
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.DensityMatrix.NoCloning
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.Entropy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Entropic embezzlement lower bound (`fact:emb`)

This module formalizes the entropic lower bound on approximate coherent state embezzlement
(Fact 7 / `fact:emb` of Ji, Leung, and Vidick, *A three-player coherent state embezzlement game*,
`arXiv:1802.04926`).

As documented in `Papers/arxiv_1802_04926/README.md` (`## Formalization Notes`), the literal
formula of Fact 7 in `main.tex` omits the target register dimension `n` inside the logarithm
(`log^2 (3 t)`), which fails for large `n` when `t = 1`. We formalize:
1. `fact_emb_literal_counterexample`: an explicit disproof of the literal `3 t` formula for
   `t = 1, n = 2^200 + 1` (for both base-2 and natural logarithms).
2. `fact_emb_repaired`: the sharp general lower bound with `logb 2 (n * t)` for all `n, t ≥ 1`.
3. `fact_emb_dim_le_three`: the exact literal `logb 2 (3 * t)` bound whenever `n ≤ 3` (covering
   the `n = 2` application in the proof of Lemma 8 / `lem:soundness`).
4. `bipartite_embezzlement_rank_bound`: a rank-sensitive bipartite embezzlement lower bound used
   directly in `Soundness.lean`.

## Main definitions

* `embInitState`, `embTargetState`: the initial state `|0, 0⟩ ⊗ |Ψ⟩` and target state `|φ⟩ ⊗ |Ψ⟩`
  in player register order `(Fin n × Fin t) × (Fin n × Fin t)`.

## Main results

* `vonNeumannEntropy_le_logb_rank`: `S(ρ) ≤ log₂(rank ρ)` for any density matrix `ρ`.
* `vonNeumannEntropy_sub_le_of_traceDistance_rank`: rank-sensitive Winter continuity inequality.
* `bipartite_embezzlement_fidelity_bound`, `bipartite_embezzlement_rank_bound`: bipartite
  fidelity and Schmidt-rank lower bounds for embezzling an e-bit with local contractions.
* `fact_emb_literal_counterexample`: disproof of the literal `3 t` denominator in Fact 7.
* `fact_emb_repaired`, `fact_emb_dim_le_three`: repaired Fact 7 for all `n, t ≥ 1` and exact
  `3 t` specialization for `n ≤ 3`.
-/

public section

namespace Papers.arxiv_1802_04926

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Rank-sensitive von Neumann entropy and Winter continuity -/

/-- Every density matrix has strictly positive rank. -/
private theorem rank_pos_of_isDensityMatrix {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) : 0 < ρ.rank := by
  classical
  by_contra h0
  have hr0 : ρ.rank = 0 := Nat.eq_zero_of_not_pos h0
  have hlin : LinearMap.range ρ.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
  have hzero : ρ = 0 := by
    ext i j
    have hj : ρ.mulVecLin (Pi.single j 1) ∈ LinearMap.range ρ.mulVecLin := ⟨Pi.single j 1, rfl⟩
    rw [hlin, Submodule.mem_bot] at hj
    simpa [Matrix.mulVec_single] using congrFun hj i
  have htr := hρ.trace_eq_one
  rw [hzero, Matrix.trace_zero] at htr
  norm_num at htr

/-- The von Neumann entropy of a density matrix is bounded above by `log₂(rank ρ)`. -/
theorem vonNeumannEntropy_le_logb_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropy ρ ≤ Real.logb 2 (ρ.rank : ℝ) := by
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  let lam : ι → ℝ := hH.eigenvalues
  have hlam_nonneg : ∀ i, 0 ≤ lam i := hρ.posSemidef.eigenvalues_nonneg
  have hlam_sum : ∑ i, lam i = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.one_re, Complex.re_sum] at hre
    exact hre.symm
  let S : Finset ι := Finset.univ.filter (fun i => 0 < lam i)
  have hS_sum : ∑ i ∈ S, lam i = 1 := by
    rw [← hlam_sum]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hlam_nonneg i)
  have hS_pos : 0 < S.card := by
    by_contra h0
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
    rw [hSe, Finset.sum_empty] at hS_sum
    norm_num at hS_sum
  have hS_card_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
  have hrank_ge : S.card ≤ ρ.rank := by
    let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
    let D : Matrix ι ι ℂ := diagonal (fun i => (lam i : ℂ))
    have hD_eq : D = Uᴴ * ρ * U := by
      have hspec := hH.spectral_theorem
      have hU_l : Uᴴ * U = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
      have hspec' : ρ = U * D * Uᴴ := by
        simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def,
          Matrix.star_eq_conjTranspose] using hspec
      calc D = 1 * D * 1 := by simp
        _ = (Uᴴ * U) * D * (Uᴴ * U) := by rw [hU_l]
        _ = Uᴴ * (U * D * Uᴴ) * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * ρ * U := by rw [← hspec']
    have hD_rank : D.rank = S.card := by
      rw [Matrix.rank_diagonal, ← Fintype.card_coe S]
      refine Fintype.card_congr
        { toFun := fun ⟨i, hi⟩ => ⟨i, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            have hne : lam i ≠ 0 := by simpa using hi
            exact lt_of_le_of_ne (hlam_nonneg i) hne.symm⟩
          invFun := fun ⟨i, hi⟩ => ⟨i, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Complex.ofReal_ne_zero.mpr hi.ne'⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [← hD_rank, hD_eq]
    exact (Matrix.rank_mul_le_left (Uᴴ * ρ) U).trans (Matrix.rank_mul_le_right Uᴴ ρ)
  have hlog_sum : ∑ i, Real.negMulLog (lam i) ≤ Real.log (S.card : ℝ) := by
    have hsum_eq : ∑ i, Real.negMulLog (lam i) = ∑ i ∈ S, Real.negMulLog (lam i) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      rw [le_antisymm hi (hlam_nonneg i), Real.negMulLog_zero]
    rw [hsum_eq]
    have hterm : ∀ i ∈ S,
        Real.negMulLog (lam i) - lam i * Real.log (S.card : ℝ) ≤ (S.card : ℝ)⁻¹ - lam i := by
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hpos : 0 < (lam i * (S.card : ℝ))⁻¹ := inv_pos.mpr (mul_pos hi hS_card_pos)
      have hlog := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_inv, Real.log_mul hi.ne' hS_card_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hi.le
      rw [mul_sub, mul_one, mul_inv, ← mul_assoc, mul_inv_cancel₀ hi.ne', one_mul] at hmul
      rw [Real.negMulLog_def]
      linarith
    have htot := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hS_sum, one_mul, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hS_card_pos.ne', hS_sum, sub_self] at htot
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [vonNeumannEntropy_eq_sum_eigenvalues hH, Real.logb]
  exact div_le_div_of_nonneg_right
    (hlog_sum.trans (Real.log_le_log hS_card_pos (Nat.cast_le.mpr hrank_ge))) hlog2.le

/-- Elementary bound `(1 + x) log (1 + x) ≤ x + x^2 / 2` for `x ≥ 0`. -/
private theorem one_add_mul_log_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) * Real.log (1 + x) ≤ x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => t + t ^ 2 / 2 - (1 + t) * Real.log (1 + t)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (t - Real.log (1 + t)) t := by
    intro t ht
    have h1t : (1 + t : ℝ) ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have h1 : HasDerivAt (fun s : ℝ => s + s ^ 2 / 2) (1 + t) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t ^ 1 / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      have hadd := (hasDerivAt_id' t).add hp
      convert hadd using 1; ring
    have h2 : HasDerivAt (fun s : ℝ => (1 + s) * Real.log (1 + s))
        (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
      exact ha.mul (ha.log h1t)
    have hsub := h1.sub h2
    have hsimp : (1 + t) - (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) =
        t - Real.log (1 + t) := by
      rw [one_mul, mul_one_div_cancel h1t]; ring
    rwa [hsimp] at hsub
  have hcont : ContinuousOn f (Set.Ici 0) := by
    have h1 : ContinuousOn (fun t : ℝ => t + t ^ 2 / 2) (Set.Ici 0) :=
      (continuous_id.add ((continuous_pow 2).div_const 2)).continuousOn
    have h2 : ContinuousOn (fun t : ℝ => 1 + t) (Set.Ici 0) :=
      (continuous_const.add continuous_id).continuousOn
    have h3 : ContinuousOn (fun t : ℝ => Real.log (1 + t)) (Set.Ici 0) :=
      h2.log fun t ht => by linarith [Set.mem_Ici.mp ht]
    exact h1.sub (h2.mul h3)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t ht).deriv]
      have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + t by linarith [Set.mem_Ioi.mp ht])
      linarith
  have h0 : f 0 ≤ f x := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simp only [f, add_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.log_one, mul_zero,
    sub_zero] at h0
  linarith

/-- Elementary bound `-x log x ≤ (log 2 + 1) / (2 e)` for `0 < x ≤ 1 / (2 e)`. -/
private theorem negMulLog_le_at_inv_two_exp {x : ℝ} (hx0 : 0 < x)
    (hx1 : x ≤ 1 / (2 * Real.exp 1)) :
    Real.negMulLog x ≤ (Real.log 2 + 1) / (2 * Real.exp 1) := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hbound_lt : 1 / (2 * Real.exp 1) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ he_pos (by linarith)
  have hmono : MonotoneOn Real.negMulLog (Set.Ioc 0 (Real.exp (-1))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.exp (-1)))
      Real.continuous_negMulLog.continuousOn ?_ ?_
    · intro t ht
      rw [interior_Ioc] at ht
      exact (Real.differentiableAt_negMulLog ht.1.ne').differentiableWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [Real.deriv_negMulLog ht.1.ne']
      have hlog : Real.log t ≤ -1 := by
        have h := Real.log_le_log ht.1 ht.2.le
        rwa [Real.log_exp] at h
      linarith
  have hle := hmono ⟨hx0, hx1.trans hbound_lt⟩ ⟨by positivity, hbound_lt⟩ hx1
  have heval : Real.negMulLog (1 / (2 * Real.exp 1)) = (Real.log 2 + 1) / (2 * Real.exp 1) := by
    rw [Real.negMulLog_def]
    dsimp only
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) he_pos.ne', Real.log_exp]
    ring
  rwa [heval] at hle

/-- The Winter continuity remainder satisfies `g(T) ≤ 3/4` on `(0, 1/(2e)]`. -/
theorem winter_g_le_three_quarters {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1 / (2 * Real.exp 1)) :
    ((1 + T) * Real.log (1 + T) - T * Real.log T) / Real.log 2 ≤ 3 / 4 := by
  have h1 := one_add_mul_log_one_add_le hT0.le
  have h2 := negMulLog_le_at_inv_two_exp hT0 hT1
  rw [Real.negMulLog_def] at h2
  dsimp only at h2
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hl2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have he_pos : 0 < Real.exp 1 := by linarith
  have hT_num : T ≤ 0.18394 :=
    hT1.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
  have h2_num : (Real.log 2 + 1) / (2 * Real.exp 1) ≤ 0.31145 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hnum : (1 + T) * Real.log (1 + T) - T * Real.log T ≤ 0.513 := by
    nlinarith only [h1, h2, hT0, hT_num, h2_num]
  rw [div_le_iff₀ (by linarith)]
  linarith

private theorem rank_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    (U * A * Uᴴ).rank = A.rank := by
  have hU_l : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hle1 : (U * A * Uᴴ).rank ≤ A.rank :=
    (Matrix.rank_mul_le_left (U * A) Uᴴ).trans (Matrix.rank_mul_le_right U A)
  have hle2 : A.rank ≤ (U * A * Uᴴ).rank := by
    have heq : A = Uᴴ * (U * A * Uᴴ) * U := by
      calc A = 1 * A * 1 := by simp
        _ = (Uᴴ * U) * A * (Uᴴ * U) := by rw [hU_l]
        _ = Uᴴ * (U * A * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [heq]
    exact (Matrix.rank_mul_le_left _ U).trans (Matrix.rank_mul_le_right Uᴴ _)
  exact le_antisymm hle1 hle2

private theorem posSemidef_diagonal_ofReal {ι : Type*} [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (diagonal (fun i => (d i : ℂ))).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact Complex.zero_le_real.mpr (hd i)

private theorem card_neg_eigenvalues_le_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ₁' ρ₂' : Matrix ι ι ℂ} (hρ₁' : ρ₁'.PosSemidef) (lam : ι → ℝ)
    (hdiff : ρ₁' - ρ₂' = diagonal (fun i => (lam i : ℂ))) :
    Fintype.card {i : ι // lam i < 0} ≤ ρ₂'.rank := by
  let S := {i : ι // lam i < 0}
  let embed : (S → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun v i => if h : lam i < 0 then v ⟨i, h⟩ else 0
      map_add' := fun u v => by ext i; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c v => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  let f : (S → ℂ) →ₗ[ℂ] LinearMap.range ρ₂'.mulVecLin :=
    LinearMap.codRestrict (LinearMap.range ρ₂'.mulVecLin) (ρ₂'.mulVecLin.comp embed)
      (fun v => ⟨embed v, rfl⟩)
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hzero : ρ₂' *ᵥ embed v = 0 := congrArg Subtype.val hv
    have h1 : 0 ≤ (star (embed v) ⬝ᵥ (ρ₁' *ᵥ embed v)).re :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ₁').2 (embed v))).1
    have hsub : star (embed v) ⬝ᵥ (ρ₁' *ᵥ embed v) =
        star (embed v) ⬝ᵥ (diagonal (fun i => (lam i : ℂ)) *ᵥ embed v) := by
      have heq : ρ₁' = ρ₂' + diagonal (fun i => (lam i : ℂ)) := eq_add_of_sub_eq' hdiff
      rw [heq, Matrix.add_mulVec, hzero, zero_add]
    have hdiag : (star (embed v) ⬝ᵥ (diagonal (fun i => (lam i : ℂ)) *ᵥ embed v)).re =
        ∑ i : S, lam i.1 * ‖v i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, mulVec_diagonal, Complex.re_sum]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun i => lam i < 0)))
        (fun i _ hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [embed, hi])]
      refine Finset.sum_bij (fun i hi => (⟨i, (Finset.mem_filter.mp hi).2⟩ : S))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun i hi => ?_)
      have hlt : lam i < 0 := (Finset.mem_filter.mp hi).2
      have hev : embed v i = v ⟨i, hlt⟩ := by simp [embed, hlt]
      rw [hev]
      have hmul : star (v ⟨i, hlt⟩) * ((lam i : ℂ) * v ⟨i, hlt⟩) =
          (lam i : ℂ) * (star (v ⟨i, hlt⟩) * v ⟨i, hlt⟩) := by ring
      rw [hmul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.re_ofReal_mul, Complex.ofReal_re]
    rw [hsub, hdiag] at h1
    have hterm_nonpos : ∀ i : S, lam i.1 * ‖v i‖ ^ 2 ≤ 0 := fun i =>
      mul_nonpos_of_nonpos_of_nonneg i.2.le (sq_nonneg _)
    have hall : ∀ i : S, lam i.1 * ‖v i‖ ^ 2 = 0 := by
      intro i
      by_contra hne
      have hlt : lam i.1 * ‖v i‖ ^ 2 < 0 := lt_of_le_of_ne (hterm_nonpos i) hne
      have hsum_lt : ∑ j : S, lam j.1 * ‖v j‖ ^ 2 < 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hrest : ∑ j ∈ Finset.univ.erase i, lam j.1 * ‖v j‖ ^ 2 ≤ 0 :=
          Finset.sum_nonpos fun j _ => hterm_nonpos j
        linarith
      linarith
    ext i
    have hsq : ‖v i‖ ^ 2 = 0 := (mul_eq_zero.mp (hall i)).resolve_left i.2.ne
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card] at hle
  exact hle

/-- Rank-sensitive Winter continuity inequality for von Neumann entropy:
`S(ρ₂) - S(ρ₁) ≤ T log₂(rank ρ₂) + g(T)` where `T = traceDistance ρ₁ ρ₂` and
`g(T) = ((1 + T) ln(1 + T) - T ln T) / ln 2`. -/
theorem vonNeumannEntropy_sub_le_of_traceDistance_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ₁ ρ₂ : Matrix ι ι ℂ} (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂)
    (hT : 0 < traceDistance ρ₁ ρ₂) :
    vonNeumannEntropy ρ₂ - vonNeumannEntropy ρ₁ ≤
      traceDistance ρ₁ ρ₂ * Real.logb 2 (ρ₂.rank : ℝ) +
        ((1 + traceDistance ρ₁ ρ₂) * Real.log (1 + traceDistance ρ₁ ρ₂) -
          traceDistance ρ₁ ρ₂ * Real.log (traceDistance ρ₁ ρ₂)) / Real.log 2 := by
  let T := traceDistance ρ₁ ρ₂
  let Δ := ρ₁ - ρ₂
  have hΔ : Δ.IsHermitian := hρ₁.posSemidef.isHermitian.sub hρ₂.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := hΔ.eigenvectorUnitary
  have hU : U ∈ unitaryGroup ι ℂ := hΔ.eigenvectorUnitary.2
  have hU_r : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hU_l : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  let lam : ι → ℝ := hΔ.eigenvalues
  let posP : ι → ℝ := fun i => max (lam i) 0
  let negP : ι → ℝ := fun i => max (-lam i) 0
  have hpos_nonneg : ∀ i, 0 ≤ posP i := fun i => le_max_right _ _
  have hneg_nonneg : ∀ i, 0 ≤ negP i := fun i => le_max_right _ _
  have hsub_pn : ∀ i, posP i - negP i = lam i := fun i => by
    dsimp only [posP, negP]
    rcases le_total (lam i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have hadd_pn : ∀ i, posP i + negP i = |lam i| := fun i => by
    dsimp only [posP, negP]; rcases le_total (lam i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  have hsum_lam : ∑ i, lam i = 0 := by
    have htr := hΔ.trace_eq_sum_eigenvalues
    have htr0 : Δ.trace = 0 := by
      simp [Δ, Matrix.trace_sub, hρ₁.trace_eq_one, hρ₂.trace_eq_one]
    rw [htr0] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.zero_re, Complex.re_sum] at hre
    exact hre.symm
  have hsum_abs : ∑ i, |lam i| = 2 * T := by
    have htn := hΔ.traceNorm_eq_sum_abs_eigenvalues
    have hTdef : T = Δ.traceNorm / 2 := rfl
    linarith
  have hsum_pos : ∑ i, posP i = T := by
    have h1 : (∑ i, posP i) - (∑ i, negP i) = 0 := by
      rw [← Finset.sum_sub_distrib]; simp_rw [hsub_pn]; exact hsum_lam
    have h2 : (∑ i, posP i) + (∑ i, negP i) = 2 * T := by
      rw [← Finset.sum_add_distrib]; simp_rw [hadd_pn]; exact hsum_abs
    linarith
  have hsum_neg : ∑ i, negP i = T := by
    have h1 : (∑ i, posP i) - (∑ i, negP i) = 0 := by
      rw [← Finset.sum_sub_distrib]; simp_rw [hsub_pn]; exact hsum_lam
    linarith
  let Dp : Matrix ι ι ℂ := diagonal (fun i => ((T⁻¹ * posP i : ℝ) : ℂ))
  let Dm : Matrix ι ι ℂ := diagonal (fun i => ((T⁻¹ * negP i : ℝ) : ℂ))
  let τp : Matrix ι ι ℂ := U * Dp * Uᴴ
  let τm : Matrix ι ι ℂ := U * Dm * Uᴴ
  have hτp : IsDensityMatrix τp := by
    refine ⟨?_, ?_⟩
    · have hDp : Dp.PosSemidef :=
        posSemidef_diagonal_ofReal _ fun i => mul_nonneg (inv_nonneg.mpr hT.le) (hpos_nonneg i)
      simpa [τp] using hDp.mul_mul_conjTranspose_same U
    · rw [Matrix.trace_mul_cycle, hU_l, Matrix.one_mul, Matrix.trace_diagonal]
      simp_rw [Complex.ofReal_mul]
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, hsum_pos, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hT.ne', Complex.ofReal_one]
  have hτm : IsDensityMatrix τm := by
    refine ⟨?_, ?_⟩
    · have hDm : Dm.PosSemidef :=
        posSemidef_diagonal_ofReal _ fun i => mul_nonneg (inv_nonneg.mpr hT.le) (hneg_nonneg i)
      simpa [τm] using hDm.mul_mul_conjTranspose_same U
    · rw [Matrix.trace_mul_cycle, hU_l, Matrix.one_mul, Matrix.trace_diagonal]
      simp_rw [Complex.ofReal_mul]
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, hsum_neg, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hT.ne', Complex.ofReal_one]
  have hcouple : ρ₁ + (T : ℂ) • τm = ρ₂ + (T : ℂ) • τp := by
    have hspec : Δ = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def,
        Matrix.star_eq_conjTranspose] using hΔ.spectral_theorem
    have hdiag_diff : (T : ℂ) • Dp - (T : ℂ) • Dm = diagonal (fun i => (lam i : ℂ)) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Dp, Dm, diagonal_apply]
      split_ifs
      · push_cast
        have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
        have hsub : (posP i : ℂ) - (negP i : ℂ) = (lam i : ℂ) := by exact_mod_cast hsub_pn i
        calc (T : ℂ) * ((T : ℂ)⁻¹ * (posP i : ℂ)) - (T : ℂ) * ((T : ℂ)⁻¹ * (negP i : ℂ))
            = ((T : ℂ) * (T : ℂ)⁻¹) * ((posP i : ℂ) - (negP i : ℂ)) := by ring
          _ = (lam i : ℂ) := by rw [mul_inv_cancel₀ hTne, one_mul, hsub]
      · simp
    have hΔ_eq : (T : ℂ) • τp - (T : ℂ) • τm = ρ₁ - ρ₂ := by
      change (T : ℂ) • (U * Dp * Uᴴ) - (T : ℂ) • (U * Dm * Uᴴ) = Δ
      rw [hspec, ← hdiag_diff]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    calc ρ₁ + (T : ℂ) • τm = ρ₂ + ((ρ₁ - ρ₂) + (T : ℂ) • τm) := by abel
      _ = ρ₂ + (((T : ℂ) • τp - (T : ℂ) • τm) + (T : ℂ) • τm) := by rw [← hΔ_eq]
      _ = ρ₂ + (T : ℂ) • τp := by abel
  have hτm_rank : τm.rank ≤ ρ₂.rank := by
    rw [rank_conj_unitary U hU Dm]
    have hDm_rank : Dm.rank = Fintype.card {i : ι // lam i < 0} := by
      rw [Matrix.rank_diagonal]
      refine Fintype.card_congr
        { toFun := fun ⟨i, hi⟩ => ⟨i, by
            have hne : T⁻¹ * negP i ≠ 0 := by simpa using hi
            have hneg_pos : 0 < negP i :=
              lt_of_le_of_ne (hneg_nonneg i) (fun h => hne (by simp [← h]))
            dsimp only [negP] at hneg_pos
            linarith [lt_max_iff.mp hneg_pos |>.resolve_right (lt_irrefl 0)]⟩
          invFun := fun ⟨i, hi⟩ => ⟨i, by
            have hneg : negP i = -lam i := max_eq_left (by linarith)
            exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (inv_ne_zero hT.ne') (by linarith))⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hDm_rank]
    let ρ₁' := Uᴴ * ρ₁ * U
    let ρ₂' := Uᴴ * ρ₂ * U
    have hρ₁' : ρ₁'.PosSemidef := by
      simpa [ρ₁'] using hρ₁.posSemidef.conjTranspose_mul_mul_same U
    have hdiff' : ρ₁' - ρ₂' = diagonal (fun i => (lam i : ℂ)) := by
      simpa [ρ₁', ρ₂', Δ, U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def,
        Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul]
        using hΔ.conjStarAlgAut_star_eigenvectorUnitary
    have hU' : Uᴴ ∈ unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact hU_r
    have hrank2 : ρ₂'.rank = ρ₂.rank := by
      simpa [ρ₂', conjTranspose_conjTranspose] using rank_conj_unitary Uᴴ hU' ρ₂
    rw [← hrank2]
    exact card_neg_eigenvalues_le_rank hρ₁' lam hdiff'
  have h1T_pos : 0 < 1 + T := by linarith
  let p_val : Bool → ℝ := fun b => if b then T / (1 + T) else 1 / (1 + T)
  have hp_nonneg : ∀ b, 0 ≤ p_val b := fun b => by cases b <;> dsimp only [p_val] <;> positivity
  have hp_sum : ∑ b : Bool, ENNReal.ofReal (p_val b) = 1 := by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (hp_nonneg true) (hp_nonneg false)]
    have h1 : p_val true + p_val false = 1 := by
      simp only [p_val, ite_true, Bool.false_eq_true, ite_false]
      field_simp [h1T_pos.ne']; ring
    rw [h1, ENNReal.ofReal_one]
  let p : PMF Bool := PMF.ofFintype (fun b => ENNReal.ofReal (p_val b)) hp_sum
  have hp_toReal : ∀ b, (p b).toReal = p_val b := fun b => by
    simp [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp_nonneg b)]
  let ens₁ : Bool → Matrix ι ι ℂ := fun b => if b then τm else ρ₁
  let ens₂ : Bool → Matrix ι ι ℂ := fun b => if b then τp else ρ₂
  have hens₁ : ∀ b, IsDensityMatrix (ens₁ b) := fun b => by cases b <;> assumption
  have hens₂ : ∀ b, IsDensityMatrix (ens₂ b) := fun b => by cases b <;> assumption
  have havg_eq : ∑ b : Bool, (p b).toReal • ens₁ b = ∑ b : Bool, (p b).toReal • ens₂ b := by
    simp only [Fintype.sum_bool, hp_toReal, p_val, ens₁, ens₂, Bool.false_eq_true, ite_true,
      ite_false]
    have hsc : ∀ (r : ℝ) (M : Matrix ι ι ℂ), r • M = (r : ℂ) • M := fun _ _ => rfl
    simp only [hsc]
    have hdiv : ∀ (a : ℝ), ((a / (1 + T) : ℝ) : ℂ) = ((1 + T : ℂ)⁻¹) * (a : ℂ) := fun a => by
      push_cast; ring
    rw [hdiv T, hdiv 1, Complex.ofReal_one, mul_one]
    simp_rw [mul_smul, ← smul_add]
    congr 1
    rw [add_comm ((T : ℂ) • τm), add_comm ((T : ℂ) • τp)]
    exact hcouple
  have hhol_nonneg := holevoInformation_nonneg p hens₂
  have hhol_le := holevoInformation_le_entropy p hens₁
  rw [holevoInformation] at hhol_nonneg hhol_le
  rw [havg_eq] at hhol_le
  have hent_p : Cslib.Probability.PMF.entropy p =
      ((1 + T) * Real.log (1 + T) - T * Real.log T) / ((1 + T) * Real.log 2) := by
    rw [Cslib.Probability.PMF.entropy_eq_sum, Fintype.sum_bool]
    simp only [hp_toReal, p_val, Bool.false_eq_true, ite_true, ite_false, Real.negMulLog_def]
    rw [Real.log_div hT.ne' h1T_pos.ne', Real.log_div one_ne_zero h1T_pos.ne', Real.log_one]
    field_simp [h1T_pos.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    ring
  simp only [Fintype.sum_bool, hp_toReal, p_val, ens₁, ens₂, Bool.false_eq_true, ite_true,
    ite_false] at hhol_nonneg hhol_le
  have hτp_ent : 0 ≤ vonNeumannEntropy τp := vonNeumannEntropy_nonneg hτp
  have hτm_ent : vonNeumannEntropy τm ≤ Real.logb 2 (ρ₂.rank : ℝ) :=
    (vonNeumannEntropy_le_logb_rank hτm).trans
      (Real.logb_le_logb_of_le (by norm_num)
        (Nat.cast_pos.mpr (rank_pos_of_isDensityMatrix hτm)) (Nat.cast_le.mpr hτm_rank))
  have hcomb : (1 / (1 + T)) * (vonNeumannEntropy ρ₂ - vonNeumannEntropy ρ₁) ≤
      (T / (1 + T)) * vonNeumannEntropy τm + Cslib.Probability.PMF.entropy p := by
    have hmul_nonneg : 0 ≤ (T / (1 + T)) * vonNeumannEntropy τp :=
      mul_nonneg (div_nonneg hT.le h1T_pos.le) hτp_ent
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb h1T_pos.le
  rw [hent_p] at hmul
  have h1 : (1 + T) * (1 / (1 + T) * (vonNeumannEntropy ρ₂ - vonNeumannEntropy ρ₁)) =
      vonNeumannEntropy ρ₂ - vonNeumannEntropy ρ₁ := by field_simp [h1T_pos.ne']
  have h2 : (1 + T) * (T / (1 + T) * vonNeumannEntropy τm +
      ((1 + T) * Real.log (1 + T) - T * Real.log T) / ((1 + T) * Real.log 2)) =
      T * vonNeumannEntropy τm +
        ((1 + T) * Real.log (1 + T) - T * Real.log T) / Real.log 2 := by
    field_simp [h1T_pos.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rw [h1, h2] at hmul
  have h3 : T * vonNeumannEntropy τm ≤ T * Real.logb 2 (ρ₂.rank : ℝ) :=
    mul_le_mul_of_nonneg_left hτm_ent hT.le
  linarith

/-! ### Contractions and Halmos unitary dilation -/

/-- A square complex matrix is a contraction in Euclidean operator norm iff `1 - Uᴴ * U` is
positive semidefinite. -/
theorem posSemidef_one_sub_conjTranspose_mul_of_opNorm_le_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : ∀ x : EuclideanSpace ℂ ι, ‖U.toEuclideanLin x‖ ≤ ‖x‖) :
    (1 - Uᴴ * U).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_one).sub (Matrix.posSemidef_conjTranspose_mul_self U).isHermitian, ?_⟩
  intro x
  let vx : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  have hsq : ‖U.toEuclideanLin vx‖ ^ 2 ≤ ‖vx‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hU vx) 2
  have hlhs : star x ⬝ᵥ (Uᴴ * U) *ᵥ x = ((‖U.toEuclideanLin vx‖ ^ 2 : ℝ) : ℂ) := by
    have h := EuclideanSpace.star_dotProduct_self_eq_norm_sq (U.toEuclideanLin vx)
    have heq : (U.toEuclideanLin vx).ofLp = U *ᵥ x := rfl
    rw [heq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← Complex.ofReal_pow] at h
    exact h
  have hrhs : star x ⬝ᵥ (1 : Matrix ι ι ℂ) *ᵥ x = ((‖vx‖ ^ 2 : ℝ) : ℂ) := by
    rw [one_mulVec, Complex.ofReal_pow]
    exact EuclideanSpace.star_dotProduct_self_eq_norm_sq vx
  rw [Matrix.sub_mulVec, dotProduct_sub, hrhs, hlhs, ← Complex.ofReal_sub]
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr hsq)

/-- If `1 - Uᴴ * U` is positive semidefinite, then so is `1 - U * Uᴴ`. -/
private theorem posSemidef_one_sub_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : (1 - Uᴴ * U).PosSemidef) :
    (1 - U * Uᴴ).PosSemidef := by
  have hop : ∀ x : EuclideanSpace ℂ ι, ‖U.toEuclideanLin x‖ ≤ ‖x‖ := by
    intro x
    have hx := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hU).2 x.ofLp
    rw [Matrix.sub_mulVec, one_mulVec, dotProduct_sub] at hx
    have h1 : star x.ofLp ⬝ᵥ x.ofLp = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]; exact EuclideanSpace.star_dotProduct_self_eq_norm_sq x
    have h2 : star x.ofLp ⬝ᵥ (Uᴴ * U) *ᵥ x.ofLp = ((‖U.toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) := by
      have h := EuclideanSpace.star_dotProduct_self_eq_norm_sq (U.toEuclideanLin x)
      have heq : (U.toEuclideanLin x).ofLp = U *ᵥ x.ofLp := rfl
      rw [heq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← Complex.ofReal_pow] at h
      exact h
    rw [h1, h2, ← Complex.ofReal_sub] at hx
    have hsub : 0 ≤ ‖x‖ ^ 2 - ‖U.toEuclideanLin x‖ ^ 2 := (Complex.le_def.mp hx).1
    nlinarith [norm_nonneg x, norm_nonneg (U.toEuclideanLin x)]
  have hopH : ∀ x : EuclideanSpace ℂ ι, ‖Uᴴ.toEuclideanLin x‖ ≤ ‖x‖ := by
    intro x
    by_cases hz : ‖Uᴴ.toEuclideanLin x‖ = 0
    · rw [hz]; exact norm_nonneg x
    · have hsq : ‖Uᴴ.toEuclideanLin x‖ ^ 2 ≤ ‖Uᴴ.toEuclideanLin x‖ * ‖x‖ := by
        have h1 : ((‖Uᴴ.toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) =
            inner ℂ x (U.toEuclideanLin (Uᴴ.toEuclideanLin x)) := by
          rw [Complex.ofReal_pow, ← EuclideanSpace.star_dotProduct_self_eq_norm_sq
              (Uᴴ.toEuclideanLin x), EuclideanSpace.inner_eq_star_dotProduct]
          have hL : (Uᴴ.toEuclideanLin x).ofLp = Uᴴ *ᵥ x.ofLp := rfl
          have hR : (U.toEuclideanLin (Uᴴ.toEuclideanLin x)).ofLp = U *ᵥ (Uᴴ *ᵥ x.ofLp) := rfl
          rw [hL, hR, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
            dotProduct_comm]
        have hre := congrArg Complex.re h1
        simp only [Complex.ofReal_re] at hre
        have hcs : (inner ℂ x (U.toEuclideanLin (Uᴴ.toEuclideanLin x))).re ≤
            ‖x‖ * ‖U.toEuclideanLin (Uᴴ.toEuclideanLin x)‖ :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        have hmul := mul_le_mul_of_nonneg_left (hop (Uᴴ.toEuclideanLin x)) (norm_nonneg x)
        linarith
      nlinarith [norm_nonneg (Uᴴ.toEuclideanLin x), lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)]
  simpa only [conjTranspose_conjTranspose] using
    posSemidef_one_sub_conjTranspose_mul_of_opNorm_le_one hopH

/-- Spectral matrix function `U * diagonal (f ∘ λ) * Uᴴ` for a Hermitian matrix. -/
private noncomputable def hermFn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix ι ι ℂ :=
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Uᴴ

private theorem hermFn_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) : (hermFn hA f).IsHermitian := by
  dsimp only [hermFn, Matrix.IsHermitian]
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases h : i = j <;> simp [h, eq_comm]

private theorem hermFn_mulVec_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) (i : ι) :
    hermFn hA f *ᵥ (hA.eigenvectorBasis i : ι → ℂ) =
      (f (hA.eigenvalues i) : ℂ) • (hA.eigenvectorBasis i : ι → ℂ) := by
  dsimp only [hermFn]
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  have hst : (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ (hA.eigenvectorBasis i : ι → ℂ) =
      Pi.single i 1 := by
    simpa [Matrix.star_eq_conjTranspose] using hA.star_eigenvectorUnitary_mulVec i
  rw [hst]
  have hmd : diagonal (fun j => (f (hA.eigenvalues j) : ℂ)) *ᵥ Pi.single i (1 : ℂ) =
      (f (hA.eigenvalues i) : ℂ) • Pi.single i (1 : ℂ) := by
    ext j; by_cases hj : j = i <;> simp [hj, mulVec_diagonal]
  rw [hmd, mulVec_smul, hA.eigenvectorUnitary_mulVec i]

private theorem hermFn_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : hermFn hA id = A := by
  simpa [hermFn, Unitary.conjStarAlgAut_apply, Function.comp_def,
    Matrix.star_eq_conjTranspose] using hA.spectral_theorem.symm

private noncomputable def psdSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : Matrix ι ι ℂ :=
  hermFn hA.isHermitian Real.sqrt

private theorem psdSqrt_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : psdSqrt hA * psdSqrt hA = A := by
  let hH := hA.isHermitian
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  let D : Matrix ι ι ℂ := diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ))
  have hU_l : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hmul : psdSqrt hA * psdSqrt hA = U * (D * D) * Uᴴ := by
    change (U * D * Uᴴ) * (U * D * Uᴴ) = U * (D * D) * Uᴴ
    calc (U * D * Uᴴ) * (U * D * Uᴴ) = U * D * (Uᴴ * U) * D * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmul]
  have hDD : D * D = diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
    dsimp only [D]
    rw [diagonal_mul_diagonal]
    congr 1; ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  rw [hDD]
  exact hermFn_id hH

/-- Intertwining identity `√(1 - U Uᴴ) U = U √(1 - Uᴴ U)` for any contraction `U`. -/
private theorem psdSqrt_intertwine {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hA : (1 - Uᴴ * U).PosSemidef) (hB : (1 - U * Uᴴ).PosSemidef) :
    psdSqrt hB * U = U * psdSqrt hA := by
  let A := 1 - Uᴴ * U
  let B := 1 - U * Uᴴ
  have hBU : B * U = U * A := by
    dsimp only [A, B]; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  let bA := hA.isHermitian.eigenvectorBasis
  let bB := hB.isHermitian.eigenvectorBasis
  have hentry : ∀ i j : ι,
      star (bB j : ι → ℂ) ⬝ᵥ ((psdSqrt hB * U - U * psdSqrt hA) *ᵥ (bA i : ι → ℂ)) = 0 := by
    intro i j
    let α := hA.isHermitian.eigenvalues i
    let β := hB.isHermitian.eigenvalues j
    let c : ℂ := star (bB j : ι → ℂ) ⬝ᵥ (U *ᵥ (bA i : ι → ℂ))
    have hAB : (β : ℂ) * c = (α : ℂ) * c := by
      have h1 : star (bB j : ι → ℂ) ⬝ᵥ ((B * U) *ᵥ (bA i : ι → ℂ)) = (β : ℂ) * c := by
        rw [← mulVec_mulVec, dotProduct_mulVec]
        have hBj : star (bB j : ι → ℂ) ᵥ* B = (β : ℂ) • star (bB j : ι → ℂ) := by
          have := congrArg star (hermFn_mulVec_eigenvector hB.isHermitian id j)
          rw [hermFn_id, star_mulVec, hB.isHermitian.eq, star_smul, Complex.star_def,
            Complex.conj_ofReal] at this
          simpa [β] using this
        rw [hBj, smul_dotProduct, smul_eq_mul]
      have h2 : star (bB j : ι → ℂ) ⬝ᵥ ((U * A) *ᵥ (bA i : ι → ℂ)) = (α : ℂ) * c := by
        have hAi := hermFn_mulVec_eigenvector hA.isHermitian id i
        rw [hermFn_id] at hAi
        rw [← mulVec_mulVec, hAi, mulVec_smul, dotProduct_smul, smul_eq_mul]
        rfl
      rw [← h1, hBU, h2]
    have hD1 : star (bB j : ι → ℂ) ⬝ᵥ ((psdSqrt hB * U) *ᵥ (bA i : ι → ℂ)) =
        (Real.sqrt β : ℂ) * c := by
      rw [← mulVec_mulVec, dotProduct_mulVec]
      have hDj : star (bB j : ι → ℂ) ᵥ* psdSqrt hB = (Real.sqrt β : ℂ) • star (bB j : ι → ℂ) := by
        have := congrArg star (hermFn_mulVec_eigenvector hB.isHermitian Real.sqrt j)
        rw [star_mulVec, (hermFn_isHermitian hB.isHermitian Real.sqrt).eq, star_smul,
          Complex.star_def, Complex.conj_ofReal] at this
        exact this
      rw [hDj, smul_dotProduct, smul_eq_mul]
    have hD2 : star (bB j : ι → ℂ) ⬝ᵥ ((U * psdSqrt hA) *ᵥ (bA i : ι → ℂ)) =
        (Real.sqrt α : ℂ) * c := by
      dsimp only [psdSqrt]
      rw [← mulVec_mulVec, hermFn_mulVec_eigenvector hA.isHermitian Real.sqrt i, mulVec_smul,
        dotProduct_smul, smul_eq_mul]
    rw [Matrix.sub_mulVec, dotProduct_sub, hD1, hD2]
    by_cases hαβ : α = β
    · simp [hαβ]
    · have hc0 : c = 0 := by
        have hsub : ((β : ℂ) - (α : ℂ)) * c = 0 := by linear_combination hAB
        have hne : (β : ℂ) - (α : ℂ) ≠ 0 := by
          intro h; apply hαβ; exact_mod_cast (sub_eq_zero.mp h).symm
        exact (mul_eq_zero.mp hsub).resolve_left hne
      simp [hc0]
  let M := psdSqrt hB * U - U * psdSqrt hA
  let UA : Matrix ι ι ℂ := hA.isHermitian.eigenvectorUnitary
  let UB : Matrix ι ι ℂ := hB.isHermitian.eigenvectorUnitary
  have hzero : UBᴴ * M * UA = 0 := by
    ext j i
    simp only [Matrix.zero_apply]
    have hmul : (UBᴴ * M * UA) j i = star (bB j : ι → ℂ) ⬝ᵥ (M *ᵥ (bA i : ι → ℂ)) := by
      have hcol : (M * UA) *ᵥ Pi.single i 1 = M *ᵥ (bA i : ι → ℂ) := by
        rw [← mulVec_mulVec, hA.isHermitian.eigenvectorUnitary_mulVec i]
      have hrow : (UBᴴ * (M * UA)) j i = (UBᴴ j) ⬝ᵥ ((M * UA) *ᵥ Pi.single i 1) := by
        rw [Matrix.mul_apply, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Matrix.mulVec_single]
      have hUBj : UBᴴ j = star (bB j : ι → ℂ) := by
        ext k
        simp [UB, bB, conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply]
      rw [Matrix.mul_assoc, hrow, hcol, hUBj]
    rw [hmul]
    exact hentry i j
  have hUB_r : UB * UBᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hB.isHermitian.eigenvectorUnitary.2
  have hUA_r : UA * UAᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.2
  have hM0 : M = 0 := by
    calc M = 1 * M * 1 := by simp
      _ = (UB * UBᴴ) * M * (UA * UAᴴ) := by rw [hUB_r, hUA_r]
      _ = UB * (UBᴴ * M * UA) * UAᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
  exact sub_eq_zero.mp hM0

private noncomputable def halmosUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : (1 - Uᴴ * U).PosSemidef) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  let hB := posSemidef_one_sub_mul_conjTranspose hU
  fun p q =>
    match p.1, q.1 with
    | false, false => U p.2 q.2
    | false, true => psdSqrt hB p.2 q.2
    | true, false => psdSqrt hU p.2 q.2
    | true, true => -Uᴴ p.2 q.2

private theorem halmosUnitary_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : (1 - Uᴴ * U).PosSemidef) :
    halmosUnitary hU ∈ unitaryGroup (Bool × ι) ℂ := by
  let hB := posSemidef_one_sub_mul_conjTranspose hU
  let DA := psdSqrt hU
  let DB := psdSqrt hB
  have hDA_H : DAᴴ = DA := (hermFn_isHermitian hU.isHermitian Real.sqrt).eq
  have hDB_H : DBᴴ = DB := (hermFn_isHermitian hB.isHermitian Real.sqrt).eq
  have hDA2 : DA * DA = 1 - Uᴴ * U := psdSqrt_mul_self hU
  have hDB2 : DB * DB = 1 - U * Uᴴ := psdSqrt_mul_self hB
  have hint : DB * U = U * DA := psdSqrt_intertwine hU hB
  have hintH : Uᴴ * DB = DA * Uᴴ := by
    have := congrArg conjTranspose hint
    simpa [conjTranspose_mul, hDA_H, hDB_H] using this
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [conjTranspose_apply]
  cases b₁ <;> cases b₂ <;>
    simp only [halmosUnitary, Matrix.one_apply, Prod.mk.injEq,
      Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, ite_false]
  · have h1 : (∑ k, star (U k i) * U k j) = (Uᴴ * U) i j := by
      simp [Matrix.mul_apply, conjTranspose_apply]
    have h2 : (∑ k, star (DA k i) * DA k j) = (DA * DA) i j := by
      calc (∑ k, star (DA k i) * DA k j) = (DAᴴ * DA) i j := by
            simp [Matrix.mul_apply, conjTranspose_apply]
        _ = (DA * DA) i j := by rw [hDA_H]
    rw [h1, h2, hDA2, ← Matrix.add_apply, add_comm, add_sub_cancel, Matrix.one_apply]
  · have h1 : (∑ k, star (U k i) * DB k j) = (Uᴴ * DB) i j := by
      simp [Matrix.mul_apply, conjTranspose_apply]
    have h2 : (∑ k, star (DA k i) * -(Uᴴ k j)) = -(DA * Uᴴ) i j := by
      simp only [mul_neg, Finset.sum_neg_distrib]
      congr 1
      calc (∑ k, star (DA k i) * Uᴴ k j) = (DAᴴ * Uᴴ) i j := by
            simp [Matrix.mul_apply, conjTranspose_apply]
        _ = (DA * Uᴴ) i j := by rw [hDA_H]
    rw [h1, h2, hintH, neg_add_cancel]
  · have h1 : (∑ k, star (DB k i) * U k j) = (DB * U) i j := by
      calc (∑ k, star (DB k i) * U k j) = (DBᴴ * U) i j := by
            simp [Matrix.mul_apply, conjTranspose_apply]
        _ = (DB * U) i j := by rw [hDB_H]
    have h2 : (∑ k, star (-(Uᴴ k i)) * DA k j) = -(U * DA) i j := by
      simp only [star_neg, neg_mul, Finset.sum_neg_distrib]
      congr 1; simp [Matrix.mul_apply]
    rw [h1, h2, hint, neg_add_cancel]
  · have h1 : (∑ k, star (DB k i) * DB k j) = (DB * DB) i j := by
      calc (∑ k, star (DB k i) * DB k j) = (DBᴴ * DB) i j := by
            simp [Matrix.mul_apply, conjTranspose_apply]
        _ = (DB * DB) i j := by rw [hDB_H]
    have h2 : (∑ k, star (-(Uᴴ k i)) * -(Uᴴ k j)) = (U * Uᴴ) i j := by
      simp only [star_neg, neg_mul, mul_neg, neg_neg]
      simp [Matrix.mul_apply]
    rw [h1, h2, hDB2, ← Matrix.add_apply, add_sub_cancel, Matrix.one_apply]

/-! ### Bipartite fidelity and Schmidt-rank lower bounds -/

private theorem norm_inner_le_rootFidelity_partialTraceRight {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] (ψ φ : EuclideanSpace ℂ (α × β)) :
    ‖inner ℂ ψ φ‖ ≤
      rootFidelity (partialTraceRight (pureState ψ)) (partialTraceRight (pureState φ)) := by
  classical
  by_cases h0 : inner ℂ ψ φ = 0
  · rw [h0, norm_zero]; exact rootFidelity_nonneg _ _
  · let z : ℂ := inner ℂ ψ φ / (‖inner ℂ ψ φ‖ : ℂ)
    have hz_norm : ‖z‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr h0),
        div_self (norm_ne_zero_iff.mpr h0)]
    let U : Matrix β β ℂ := z • (1 : Matrix β β ℂ)
    have hU : U ∈ unitaryGroup β ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      simp only [U, Matrix.star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.star_def,
        Complex.mul_conj', hz_norm, one_pow, Complex.ofReal_one, one_smul]
    have hact : WithLp.toLp 2 (((1 : Matrix α α ℂ) ⊗ₖ U) *ᵥ ψ.ofLp) = z • ψ := by
      ext ⟨a, b⟩
      dsimp only [U]
      rw [kronecker_smul, one_kronecker_one, smul_mulVec, one_mulVec]
      rfl
    have hle := inner_localUnitary_re_le_rootFidelity ψ φ U hU
    rw [hact, inner_smul_left] at hle
    have hval : ((starRingEnd ℂ) z * inner ℂ ψ φ).re = ‖inner ℂ ψ φ‖ := by
      dsimp only [z]
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_div, sq,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h0), Complex.ofReal_re]
    rwa [hval] at hle

private theorem pureState_mulVec_eq {ι κ : Type*} [Fintype ι]
    (A : Matrix κ ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    pureState (WithLp.toLp 2 (A *ᵥ ψ.ofLp)) = A * pureState ψ * Aᴴ := by
  ext i j
  simp only [pureState_apply, Matrix.mul_apply, mulVec, dotProduct, conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem partialTraceRight_pureState_kronecker_unitary {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (U : Matrix α α ℂ) {V : Matrix β β ℂ} (hV : V ∈ unitaryGroup β ℂ)
    (ψ : EuclideanSpace ℂ (α × β)) :
    partialTraceRight (pureState (WithLp.toLp 2 ((U ⊗ₖ V) *ᵥ ψ.ofLp))) =
      U * partialTraceRight (pureState ψ) * Uᴴ := by
  have hV_l : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  rw [pureState_mulVec_eq]
  ext a a'
  simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    conjTranspose_kronecker, kroneckerMap_apply, conjTranspose_apply]
  have hinner : ∀ b₁ b₂ : β, ∑ b : β, V b b₁ * star (V b b₂) = if b₂ = b₁ then 1 else 0 := by
    intro b₁ b₂
    have h := congrFun (congrFun hV_l b₂) b₁
    simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, mul_comm] using h
  calc ∑ b : β, ∑ x₁ : α, ∑ x₂ : β,
        (∑ y₁ : α, ∑ y₂ : β, U a y₁ * V b y₂ * pureState ψ (y₁, y₂) (x₁, x₂)) *
          (star (U a' x₁) * star (V b x₂))
      = ∑ x₁ : α, ∑ x₂ : β, ∑ y₁ : α, ∑ y₂ : β,
          U a y₁ * pureState ψ (y₁, y₂) (x₁, x₂) * star (U a' x₁) *
            (∑ b : β, V b y₂ * star (V b x₂)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ x₁ : α, ∑ x₂ : β, ∑ y₁ : α,
          U a y₁ * pureState ψ (y₁, x₂) (x₁, x₂) * star (U a' x₁) := by
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
          Finset.sum_congr rfl fun y₁ _ => ?_
        simp_rw [hinner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = ∑ x : α, (∑ y : α, U a y * ∑ b : β, pureState ψ (y, b) (x, b)) * star (U a' x) := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]

/-- General bipartite fidelity lower bound for approximate embezzlement with arbitrary local
contractions `U, V`, controlled by the rank `r` of `Tr_B(|ψ₂⟩⟨ψ₂|)`. -/
theorem bipartite_embezzlement_fidelity_bound {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {ψ₁ ψ₂ : EuclideanSpace ℂ (α × β)} (hψ₁ : ‖ψ₁‖ = 1) (hψ₂ : ‖ψ₂‖ = 1)
    {U : Matrix α α ℂ} {V : Matrix β β ℂ}
    (hU : (1 - Uᴴ * U).PosSemidef) (hV : (1 - Vᴴ * V).PosSemidef)
    {r : ℕ} (hr : (partialTraceRight (pureState ψ₂)).rank ≤ r)
    (hS : 1 ≤ vonNeumannEntropy (partialTraceRight (pureState ψ₂)) -
      vonNeumannEntropy (partialTraceRight (pureState ψ₁))) :
    min (1 / (4 * Real.exp 1 ^ 2))
        ((vonNeumannEntropy (partialTraceRight (pureState ψ₂)) -
          vonNeumannEntropy (partialTraceRight (pureState ψ₁))) ^ 2 /
          (16 * Real.logb 2 (r : ℝ) ^ 2)) ≤
      1 - ‖inner ℂ (WithLp.toLp 2 ((U ⊗ₖ V) *ᵥ ψ₁.ofLp)) ψ₂‖ ^ 2 := by
  let S := vonNeumannEntropy (partialTraceRight (pureState ψ₂)) -
    vonNeumannEntropy (partialTraceRight (pureState ψ₁))
  let WU := halmosUnitary hU
  let WV := halmosUnitary hV
  have hWU : WU ∈ unitaryGroup (Bool × α) ℂ := halmosUnitary_mem_unitaryGroup hU
  have hWV : WV ∈ unitaryGroup (Bool × β) ℂ := halmosUnitary_mem_unitaryGroup hV
  let embed : EuclideanSpace ℂ (α × β) → EuclideanSpace ℂ ((Bool × α) × (Bool × β)) :=
    fun v => WithLp.toLp 2 fun p =>
      if p.1.1 = false ∧ p.2.1 = false then v.ofLp (p.1.2, p.2.2) else 0
  have hembed_norm : ∀ v, ‖embed v‖ = ‖v‖ := by
    intro v
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fintype.sum_prod_type, embed]
  let ψ₁_ext : EuclideanSpace ℂ ((Bool × α) × (Bool × β)) :=
    WithLp.toLp 2 ((WU ⊗ₖ WV) *ᵥ (embed ψ₁).ofLp)
  let ψ₂_ext : EuclideanSpace ℂ ((Bool × α) × (Bool × β)) := embed ψ₂
  have hψ₁_ext_norm : ‖ψ₁_ext‖ = 1 := by
    have hWU_iso : WUᴴ * WU = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hWU
    have hWV_iso : WVᴴ * WV = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hWV
    have hK_iso : (WU ⊗ₖ WV)ᴴ * (WU ⊗ₖ WV) = 1 := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hWU_iso, hWV_iso, one_kronecker_one]
    rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hK_iso, hembed_norm, hψ₁]
  have hψ₂_ext_norm : ‖ψ₂_ext‖ = 1 := by rw [hembed_norm, hψ₂]
  have hinner_eq : inner ℂ ψ₁_ext ψ₂_ext =
      inner ℂ (WithLp.toLp 2 ((U ⊗ₖ V) *ᵥ ψ₁.ofLp)) ψ₂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, ψ₁_ext, ψ₂_ext, embed, Fintype.sum_prod_type,
      mulVec, kroneckerMap_apply]
    simp [WU, WV, halmosUnitary]
  let ρ₁ : Matrix (Bool × α) (Bool × α) ℂ := partialTraceRight (pureState ψ₁_ext)
  let ρ₂ : Matrix (Bool × α) (Bool × α) ℂ := partialTraceRight (pureState ψ₂_ext)
  have hρ₁_dm : IsDensityMatrix ρ₁ := (isDensityMatrix_pureState hψ₁_ext_norm).partialTraceRight
  have hρ₂_dm : IsDensityMatrix ρ₂ := (isDensityMatrix_pureState hψ₂_ext_norm).partialTraceRight
  have hket0 : ∀ b : Bool, ket0.ofLp b = if b = false then 1 else 0 := ket0_apply
  have hpt_embed : ∀ v : EuclideanSpace ℂ (α × β),
      partialTraceRight (pureState (embed v)) =
        pureState ket0 ⊗ₖ partialTraceRight (pureState v) := by
    intro v
    ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
    simp only [partialTraceRight_apply, pureState_apply, embed, Fintype.sum_prod_type,
      Fintype.sum_bool, kroneckerMap_apply, hket0]
    cases b₁ <;> cases b₂ <;> simp
  have hρ₁_eq : ρ₁ = WU * (pureState ket0 ⊗ₖ partialTraceRight (pureState ψ₁)) * WUᴴ := by
    dsimp only [ρ₁, ψ₁_ext]
    rw [partialTraceRight_pureState_kronecker_unitary WU hWV (embed ψ₁), hpt_embed]
  have hρ₂_eq : ρ₂ = pureState ket0 ⊗ₖ partialTraceRight (pureState ψ₂) := hpt_embed ψ₂
  have hS_eq : vonNeumannEntropy ρ₂ - vonNeumannEntropy ρ₁ = S := by
    have hWU_iso : WUᴴ * WU = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hWU
    have hdm0 : IsDensityMatrix (pureState ket0) := isDensityMatrix_pureState norm_ket0
    have hdm1 : IsDensityMatrix (partialTraceRight (pureState ψ₁)) :=
      (isDensityMatrix_pureState hψ₁).partialTraceRight
    have hdm2 : IsDensityMatrix (partialTraceRight (pureState ψ₂)) :=
      (isDensityMatrix_pureState hψ₂).partialTraceRight
    have hH1 : (pureState ket0 ⊗ₖ partialTraceRight (pureState ψ₁)).IsHermitian :=
      (hdm0.posSemidef.kronecker hdm1.posSemidef).isHermitian
    rw [hρ₁_eq, hρ₂_eq, vonNeumannEntropy_conj_isometry hWU_iso hH1,
      vonNeumannEntropy_kronecker hdm0 hdm2, vonNeumannEntropy_kronecker hdm0 hdm1,
      vonNeumannEntropy_pureState norm_ket0]
    ring
  have hρ₂_rank : ρ₂.rank ≤ r := by
    let P : Matrix (Bool × α) α ℂ := fun p a => if p.1 = false ∧ p.2 = a then 1 else 0
    have hfac : ρ₂ = P * partialTraceRight (pureState ψ₂) * Pᴴ := by
      rw [hρ₂_eq]
      ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
      simp only [Matrix.mul_apply, kroneckerMap_apply, pureState_apply, hket0, conjTranspose_apply]
      dsimp only [P]
      cases b₁ <;> cases b₂
      · simp only [true_and, ite_true, mul_one, star_one, one_mul]
        rw [Finset.sum_eq_single a₂ (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
        rw [Finset.sum_eq_single a₁ (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
        simp
      · simp
      · simp
      · simp
    rw [hfac]
    exact ((Matrix.rank_mul_le_left _ Pᴴ).trans (Matrix.rank_mul_le_right P _)).trans hr
  have hF_le : ‖inner ℂ (WithLp.toLp 2 ((U ⊗ₖ V) *ᵥ ψ₁.ofLp)) ψ₂‖ ≤ rootFidelity ρ₁ ρ₂ := by
    rw [← hinner_eq]
    exact norm_inner_le_rootFidelity_partialTraceRight ψ₁_ext ψ₂_ext
  have hT_le_sq : traceDistance ρ₁ ρ₂ ^ 2 ≤
      1 - ‖inner ℂ (WithLp.toLp 2 ((U ⊗ₖ V) *ᵥ ψ₁.ofLp)) ψ₂‖ ^ 2 := by
    have h1 := traceDistance_le_sqrt_one_sub_rootFidelity_sq hρ₁_dm hρ₂_dm
    have hT0 := traceDistance_nonneg ρ₁ ρ₂
    have hsq1 : traceDistance ρ₁ ρ₂ ^ 2 ≤ 1 - rootFidelity ρ₁ ρ₂ ^ 2 := by
      have hrf1 := rootFidelity_le_one hρ₁_dm hρ₂_dm
      have hrf0 := rootFidelity_nonneg ρ₁ ρ₂
      calc traceDistance ρ₁ ρ₂ ^ 2 ≤ Real.sqrt (1 - rootFidelity ρ₁ ρ₂ ^ 2) ^ 2 :=
            pow_le_pow_left₀ hT0 h1 2
        _ = 1 - rootFidelity ρ₁ ρ₂ ^ 2 := Real.sq_sqrt (by nlinarith)
    have hsq2 : ‖inner ℂ (WithLp.toLp 2 ((U ⊗ₖ V) *ᵥ ψ₁.ofLp)) ψ₂‖ ^ 2 ≤
        rootFidelity ρ₁ ρ₂ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hF_le 2
    linarith
  set T := traceDistance ρ₁ ρ₂
  by_cases hT_big : 1 / (2 * Real.exp 1) < T
  · refine (min_le_left _ _).trans ?_
    have hsq : (1 / (2 * Real.exp 1)) ^ 2 ≤ T ^ 2 :=
      pow_le_pow_left₀ (by positivity) hT_big.le 2
    have heq : (1 / (2 * Real.exp 1)) ^ 2 = 1 / (4 * Real.exp 1 ^ 2) := by ring
    linarith
  · push Not at hT_big
    have hT_pos : 0 < T := by
      by_contra h0
      have hT0 : T = 0 := le_antisymm (not_lt.mp h0) (traceDistance_nonneg ρ₁ ρ₂)
      have hEq : ρ₁ = ρ₂ := (traceDistance_eq_zero_iff ρ₁ ρ₂).mp hT0
      rw [hEq, sub_self] at hS_eq
      linarith [hS]
    have hw := vonNeumannEntropy_sub_le_of_traceDistance_rank hρ₁_dm hρ₂_dm hT_pos
    have hg := winter_g_le_three_quarters hT_pos hT_big
    rw [hS_eq] at hw
    have hrank_pos := rank_pos_of_isDensityMatrix hρ₂_dm
    have hlog_mono : Real.logb 2 (ρ₂.rank : ℝ) ≤ Real.logb 2 (r : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hrank_pos) (Nat.cast_le.mpr hρ₂_rank)
    have hS1 : 1 ≤ S := hS
    have hlog_pos : 0 < Real.logb 2 (r : ℝ) := by
      have h1 := vonNeumannEntropy_le_logb_rank hρ₂_dm
      have h2 := vonNeumannEntropy_nonneg hρ₁_dm
      linarith
    have hTS : S / 4 ≤ T * Real.logb 2 (r : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_mono hT_pos.le
      linarith
    have hT_ge : S / (4 * Real.logb 2 (r : ℝ)) ≤ T := by
      rw [div_le_iff₀ (by positivity)]; linarith
    refine (min_le_right _ _).trans ?_
    have hsq : (S / (4 * Real.logb 2 (r : ℝ))) ^ 2 ≤ T ^ 2 :=
      pow_le_pow_left₀ (by positivity) hT_ge 2
    have heq : (S / (4 * Real.logb 2 (r : ℝ))) ^ 2 = S ^ 2 / (16 * Real.logb 2 (r : ℝ) ^ 2) := by
      ring
    linarith

/-- Symmetric rank lower bound for approximate embezzlement of one e-bit by local unitaries
across cut `α : β`, controlled by `rank (Tr_A(|ψ₂⟩⟨ψ₂|)) ≤ r`. -/
theorem bipartite_embezzlement_rank_bound {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {ψ₁ ψ₂ : EuclideanSpace ℂ (α × β)} (hψ₁ : ‖ψ₁‖ = 1) (hψ₂ : ‖ψ₂‖ = 1)
    {U : Matrix α α ℂ} {V : Matrix β β ℂ}
    (hU : U ∈ unitaryGroup α ℂ) (hV : V ∈ unitaryGroup β ℂ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / (2 * Real.exp 1))
    (hclose : ‖WithLp.toLp 2 ((U ⊗ₖ V) *ᵥ ψ₁.ofLp) - ψ₂‖ ≤ δ)
    {r : ℕ} (hr : (partialTraceLeft (pureState ψ₂)).rank ≤ r)
    (hS : 1 ≤ vonNeumannEntropy (partialTraceLeft (pureState ψ₂)) -
      vonNeumannEntropy (partialTraceLeft (pureState ψ₁))) :
    Real.rpow 2 (1 / (4 * δ)) ≤ (r : ℝ) := by
  let sw : EuclideanSpace ℂ (α × β) → EuclideanSpace ℂ (β × α) :=
    fun v => WithLp.toLp 2 fun p => v.ofLp (p.2, p.1)
  have hsw_norm : ∀ v, ‖sw v‖ = ‖v‖ := by
    intro v
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Equiv.sum_comp (Equiv.prodComm β α) (fun p => ‖v.ofLp p‖ ^ 2)
  have hsw_pt : ∀ v, partialTraceRight (pureState (sw v)) = partialTraceLeft (pureState v) := by
    intro v; ext b b'; simp [partialTraceRight_apply, partialTraceLeft_apply, pureState_apply, sw]
  have hU_psd : (1 - Uᴴ * U).PosSemidef := by
    have hUl : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    rw [hUl, sub_self]; exact Matrix.PosSemidef.zero
  have hV_psd : (1 - Vᴴ * V).PosSemidef := by
    have hVl : Vᴴ * V = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
    rw [hVl, sub_self]; exact Matrix.PosSemidef.zero
  have hfb := bipartite_embezzlement_fidelity_bound (r := r) (hsw_norm ψ₁ ▸ hψ₁) (hsw_norm ψ₂ ▸ hψ₂)
    hV_psd hU_psd (by rw [hsw_pt]; exact hr) (by simpa only [hsw_pt] using hS)
  have hinner_sw : inner ℂ (WithLp.toLp 2 ((V ⊗ₖ U) *ᵥ (sw ψ₁).ofLp)) (sw ψ₂) =
      inner ℂ (WithLp.toLp 2 ((U ⊗ₖ V) *ᵥ ψ₁.ofLp)) ψ₂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, sw, Fintype.sum_prod_type, mulVec, kroneckerMap_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
  rw [hinner_sw] at hfb
  let x : EuclideanSpace ℂ (α × β) := WithLp.toLp 2 ((U ⊗ₖ V) *ᵥ ψ₁.ofLp)
  have hx_norm : ‖x‖ = 1 := by
    have hUl : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hVl : Vᴴ * V = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
    have hUV : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUl, hVl, one_kronecker_one]
    rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hUV, hψ₁]
  have hfid_le : 1 - ‖inner ℂ x ψ₂‖ ^ 2 ≤ δ ^ 2 := by
    have hexp : ‖x - ψ₂‖ ^ 2 = 2 - 2 * (inner ℂ x ψ₂).re := by
      rw [norm_sub_sq (𝕜 := ℂ), hx_norm, hψ₂]; simp only [RCLike.re_to_complex]; ring
    have hre : 1 - δ ^ 2 / 2 ≤ (inner ℂ x ψ₂).re := by
      have hsq : ‖x - ψ₂‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hclose 2
      linarith
    have hδ_lt_one : δ < 1 := hδ1.trans (by
      have he : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
      rw [div_lt_one (by positivity)]; linarith)
    have hre_nonneg : 0 ≤ 1 - δ ^ 2 / 2 := by nlinarith
    have hsq : (1 - δ ^ 2 / 2) ^ 2 ≤ ‖inner ℂ x ψ₂‖ ^ 2 :=
      pow_le_pow_left₀ hre_nonneg (hre.trans (Complex.re_le_norm _)) 2
    nlinarith [sq_nonneg (δ ^ 2)]
  have hδ2_lt : δ ^ 2 < 1 / (4 * Real.exp 1 ^ 2) := by
    have h1 : δ ^ 2 < (1 / (2 * Real.exp 1)) ^ 2 := by nlinarith [Real.exp_pos 1]
    have h2 : (1 / (2 * Real.exp 1)) ^ 2 = 1 / (4 * Real.exp 1 ^ 2) := by ring
    linarith
  have hS_ge : 1 ≤ vonNeumannEntropy (partialTraceRight (pureState (sw ψ₂))) -
      vonNeumannEntropy (partialTraceRight (pureState (sw ψ₁))) := by
    simpa only [hsw_pt] using hS
  have hS_sq : 1 ≤ (vonNeumannEntropy (partialTraceRight (pureState (sw ψ₂))) -
      vonNeumannEntropy (partialTraceRight (pureState (sw ψ₁)))) ^ 2 := by nlinarith
  have hmin_eq : (vonNeumannEntropy (partialTraceRight (pureState (sw ψ₂))) -
      vonNeumannEntropy (partialTraceRight (pureState (sw ψ₁)))) ^ 2 /
      (16 * Real.logb 2 (r : ℝ) ^ 2) ≤ δ ^ 2 := by
    rcases le_total (1 / (4 * Real.exp 1 ^ 2))
        ((vonNeumannEntropy (partialTraceRight (pureState (sw ψ₂))) -
          vonNeumannEntropy (partialTraceRight (pureState (sw ψ₁)))) ^ 2 /
          (16 * Real.logb 2 (r : ℝ) ^ 2)) with h | h
    · rw [min_eq_left h] at hfb; linarith
    · rw [min_eq_right h] at hfb; exact hfb.trans hfid_le
  have hr_pos_nat : 0 < (partialTraceLeft (pureState ψ₂)).rank :=
    rank_pos_of_isDensityMatrix (isDensityMatrix_pureState hψ₂).partialTraceLeft
  have hlog_pos : 0 < Real.logb 2 (r : ℝ) := by
    have h1 := vonNeumannEntropy_le_logb_rank (isDensityMatrix_pureState hψ₂).partialTraceLeft
    have h2 := vonNeumannEntropy_nonneg (isDensityMatrix_pureState hψ₁).partialTraceLeft
    have h3 : Real.logb 2 ((partialTraceLeft (pureState ψ₂)).rank : ℝ) ≤ Real.logb 2 (r : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hr_pos_nat) (Nat.cast_le.mpr hr)
    linarith [h1, h2, h3, hS]
  have hinv_le : 1 / (16 * Real.logb 2 (r : ℝ) ^ 2) ≤ δ ^ 2 :=
    (div_le_div_of_nonneg_right hS_sq (by positivity)).trans hmin_eq
  have hlog_ge : 1 / (4 * δ) ≤ Real.logb 2 (r : ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hinv_le ⊢
    by_contra hlt
    push Not at hlt
    have hlt' : 4 * δ * Real.logb 2 (r : ℝ) < 1 := by linarith
    have hpos : 0 < 4 * δ * Real.logb 2 (r : ℝ) := by positivity
    have hsq : (4 * δ * Real.logb 2 (r : ℝ)) ^ 2 < 1 := by nlinarith [hpos, hlt']
    have heq : (4 * δ * Real.logb 2 (r : ℝ)) ^ 2 = δ ^ 2 * (16 * Real.logb 2 (r : ℝ) ^ 2) := by
      ring
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hr_pos_nat hr)
  calc Real.rpow 2 (1 / (4 * δ))
      ≤ Real.rpow 2 (Real.logb 2 (r : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_ge
    _ = (r : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hr_pos

/-! ### Fact 7 (`fact:emb`): repaired bound, `n ≤ 3` specialization, and literal counterexample -/

/-- Initial product state `|0, 0⟩_{Fin n × Fin n} ⊗ |Ψ⟩_{Fin t × Fin t}` in player register order
`(Fin n × Fin t) × (Fin n × Fin t)`. -/
@[expose] noncomputable def embInitState {n t : ℕ} (hn : 0 < n)
    (Ψ : EuclideanSpace ℂ (Fin t × Fin t)) :
    EuclideanSpace ℂ ((Fin n × Fin t) × (Fin n × Fin t)) :=
  WithLp.toLp 2 fun p =>
    (if p.1.1 = ⟨0, hn⟩ ∧ p.2.1 = ⟨0, hn⟩ then (1 : ℂ) else 0) * Ψ.ofLp (p.1.2, p.2.2)

/-- Target product state `|φ⟩_{Fin n × Fin n} ⊗ |Ψ⟩_{Fin t × Fin t}` in player register order
`(Fin n × Fin t) × (Fin n × Fin t)`. -/
@[expose] noncomputable def embTargetState {n t : ℕ}
    (φ : EuclideanSpace ℂ (Fin n × Fin n)) (Ψ : EuclideanSpace ℂ (Fin t × Fin t)) :
    EuclideanSpace ℂ ((Fin n × Fin t) × (Fin n × Fin t)) :=
  WithLp.toLp 2 fun p => φ.ofLp (p.1.1, p.2.1) * Ψ.ofLp (p.1.2, p.2.2)

private theorem norm_embInitState {n t : ℕ} (hn : 0 < n)
    {Ψ : EuclideanSpace ℂ (Fin t × Fin t)} (hΨ : ‖Ψ‖ = 1) :
    ‖embInitState hn Ψ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ p : (Fin n × Fin t) × (Fin n × Fin t), ‖(embInitState hn Ψ).ofLp p‖ ^ 2 = 1 := by
    simp only [Fintype.sum_prod_type, embInitState, norm_mul, mul_pow]
    have h1 : ∀ a : Fin n, ∑ b : Fin t, ∑ a' : Fin n, ∑ b' : Fin t,
        ‖(if a = ⟨0, hn⟩ ∧ a' = ⟨0, hn⟩ then (1 : ℂ) else 0)‖ ^ 2 * ‖Ψ.ofLp (b, b')‖ ^ 2 =
        if a = ⟨0, hn⟩ then ∑ b : Fin t, ∑ b' : Fin t, ‖Ψ.ofLp (b, b')‖ ^ 2 else 0 := by
      intro a
      by_cases ha : a = ⟨0, hn⟩
      · simp only [ha, true_and, ite_true]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single ⟨0, hn⟩]
        · simp
        · intro a' _ ha'; simp [ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [ha, false_and, ite_false, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul,
          Finset.sum_const_zero]
    simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hΨ2 := congrArg (· ^ 2) hΨ
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fintype.sum_prod_type] at hΨ2
    simpa only [one_pow] using hΨ2
  rw [hsum, Real.sqrt_one]

private theorem norm_embTargetState {n t : ℕ}
    {φ : EuclideanSpace ℂ (Fin n × Fin n)} {Ψ : EuclideanSpace ℂ (Fin t × Fin t)}
    (hφ : ‖φ‖ = 1) (hΨ : ‖Ψ‖ = 1) :
    ‖embTargetState φ Ψ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ p : (Fin n × Fin t) × (Fin n × Fin t), ‖(embTargetState φ Ψ).ofLp p‖ ^ 2 = 1 := by
    simp only [Fintype.sum_prod_type, embTargetState, norm_mul, mul_pow]
    calc ∑ a : Fin n, ∑ b : Fin t, ∑ a' : Fin n, ∑ b' : Fin t,
            ‖φ.ofLp (a, a')‖ ^ 2 * ‖Ψ.ofLp (b, b')‖ ^ 2
        = (∑ a : Fin n, ∑ a' : Fin n, ‖φ.ofLp (a, a')‖ ^ 2) *
          (∑ b : Fin t, ∑ b' : Fin t, ‖Ψ.ofLp (b, b')‖ ^ 2) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
      _ = ‖φ‖ ^ 2 * ‖Ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Fintype.sum_prod_type, Fintype.sum_prod_type]
      _ = 1 := by rw [hφ, hΨ]; norm_num
  rw [hsum, Real.sqrt_one]

private theorem partialTraceRight_embInitState {n t : ℕ} (hn : 0 < n)
    (Ψ : EuclideanSpace ℂ (Fin t × Fin t)) :
    partialTraceRight (pureState (embInitState hn Ψ)) =
      pureState (WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℂ))) ⊗ₖ
        partialTraceRight (pureState Ψ) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [partialTraceRight_apply, pureState_apply, embInitState, kroneckerMap_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · by_cases h1 : a₁ = ⟨0, hn⟩ <;> by_cases h2 : a₂ = ⟨0, hn⟩ <;>
      simp [h1, h2]
  · intro a' _ ha'; simp [ha']
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem partialTraceRight_embTargetState {n t : ℕ}
    (φ : EuclideanSpace ℂ (Fin n × Fin n)) (Ψ : EuclideanSpace ℂ (Fin t × Fin t)) :
    partialTraceRight (pureState (embTargetState φ Ψ)) =
      partialTraceRight (pureState φ) ⊗ₖ partialTraceRight (pureState Ψ) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [partialTraceRight_apply, pureState_apply, embTargetState, kroneckerMap_apply,
    Fintype.sum_prod_type, star_mul']
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ => by ring

/-- Repaired Fact 7 (`fact:emb`): general embezzlement lower bound with `logb 2 (n * t)` for all
`n, t ≥ 1` and arbitrary contractions `U, V` on `ℂ^n ⊗ ℂ^t`. -/
theorem fact_emb_repaired {n t : ℕ} (hn : 0 < n) (_ht : 0 < t)
    (U V : Matrix (Fin n × Fin t) (Fin n × Fin t) ℂ)
    (hU : ∀ x : EuclideanSpace ℂ (Fin n × Fin t), ‖U.toEuclideanLin x‖ ≤ ‖x‖)
    (hV : ∀ x : EuclideanSpace ℂ (Fin n × Fin t), ‖V.toEuclideanLin x‖ ≤ ‖x‖)
    (φ : EuclideanSpace ℂ (Fin n × Fin n)) (hφ : ‖φ‖ = 1)
    (Ψ : EuclideanSpace ℂ (Fin t × Fin t)) (hΨ : ‖Ψ‖ = 1)
    (hS : 1 ≤ vonNeumannEntropy (partialTraceRight (pureState φ))) :
    let S := vonNeumannEntropy (partialTraceRight (pureState φ))
    min (1 / (4 * Real.exp 1 ^ 2)) (S ^ 2 / (16 * Real.logb 2 ((n * t : ℕ) : ℝ) ^ 2)) ≤
      1 - ‖inner ℂ (WithLp.toLp 2 ((U ⊗ₖ V) *ᵥ (embInitState hn Ψ).ofLp))
        (embTargetState φ Ψ)‖ ^ 2 := by
  intro S
  have hU_psd := posSemidef_one_sub_conjTranspose_mul_of_opNorm_le_one hU
  have hV_psd := posSemidef_one_sub_conjTranspose_mul_of_opNorm_le_one hV
  let e0 : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℂ))
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have : ∑ i : Fin n, ‖(Pi.single ⟨0, hn⟩ (1 : ℂ) : Fin n → ℂ) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    simpa [e0] using congrArg Real.sqrt this
  have hS_diff : vonNeumannEntropy (partialTraceRight (pureState (embTargetState φ Ψ))) -
      vonNeumannEntropy (partialTraceRight (pureState (embInitState hn Ψ))) = S := by
    rw [partialTraceRight_embTargetState, partialTraceRight_embInitState]
    have hdmφ := (isDensityMatrix_pureState hφ).partialTraceRight
    have hdmΨ := (isDensityMatrix_pureState hΨ).partialTraceRight
    have hdm0 := isDensityMatrix_pureState he0_norm
    rw [vonNeumannEntropy_kronecker hdmφ hdmΨ, vonNeumannEntropy_kronecker hdm0 hdmΨ,
      vonNeumannEntropy_pureState he0_norm]
    ring
  have hrank : (partialTraceRight (pureState (embTargetState φ Ψ))).rank ≤ n * t := by
    have h := Matrix.rank_le_card_height (partialTraceRight (pureState (embTargetState φ Ψ)))
    simpa only [Fintype.card_prod, Fintype.card_fin] using h
  have hfb := bipartite_embezzlement_fidelity_bound (norm_embInitState hn hΨ)
    (norm_embTargetState hφ hΨ) hU_psd hV_psd hrank (by rwa [hS_diff])
  simpa only [hS_diff] using hfb

/-- Exact literal Fact 7 (`fact:emb`) bound with `logb 2 (3 * t)` whenever `n ≤ 3` (which covers
the `n = 2` application in the proof of Lemma 8 / `lem:soundness`). -/
theorem fact_emb_dim_le_three {n t : ℕ} (hn : 0 < n) (hn3 : n ≤ 3) (ht : 0 < t)
    (U V : Matrix (Fin n × Fin t) (Fin n × Fin t) ℂ)
    (hU : ∀ x : EuclideanSpace ℂ (Fin n × Fin t), ‖U.toEuclideanLin x‖ ≤ ‖x‖)
    (hV : ∀ x : EuclideanSpace ℂ (Fin n × Fin t), ‖V.toEuclideanLin x‖ ≤ ‖x‖)
    (φ : EuclideanSpace ℂ (Fin n × Fin n)) (hφ : ‖φ‖ = 1)
    (Ψ : EuclideanSpace ℂ (Fin t × Fin t)) (hΨ : ‖Ψ‖ = 1)
    (hS : 1 ≤ vonNeumannEntropy (partialTraceRight (pureState φ))) :
    let S := vonNeumannEntropy (partialTraceRight (pureState φ))
    min (1 / (4 * Real.exp 1 ^ 2)) (S ^ 2 / (16 * Real.logb 2 ((3 * t : ℕ) : ℝ) ^ 2)) ≤
      1 - ‖inner ℂ (WithLp.toLp 2 ((U ⊗ₖ V) *ᵥ (embInitState hn Ψ).ofLp))
        (embTargetState φ Ψ)‖ ^ 2 := by
  intro S
  have hrep := fact_emb_repaired hn ht U V hU hV φ hφ Ψ hΨ hS
  have hnt_ge2 : (2 : ℝ) ≤ ((n * t : ℕ) : ℝ) := by
    have h1 : 1 ≤ Real.logb 2 (Fintype.card (Fin n)) :=
      hS.trans (vonNeumannEntropy_le_logb_card (isDensityMatrix_pureState hφ).partialTraceRight)
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1
      simp only [Fintype.card_fin, Nat.cast_one, Real.logb_one] at h1
      linarith
    exact_mod_cast Nat.le_trans hn2 (Nat.le_mul_of_pos_right n ht)
  have hlog_pos : 0 < Real.logb 2 ((n * t : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ Real.logb 2 ((n * t : ℕ) : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hnt_ge2
    linarith
  have hlog_le : Real.logb 2 ((n * t : ℕ) : ℝ) ≤ Real.logb 2 ((3 * t : ℕ) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (Nat.cast_le.mpr (Nat.mul_le_mul_right t hn3))
  have hdiv_le : S ^ 2 / (16 * Real.logb 2 ((3 * t : ℕ) : ℝ) ^ 2) ≤
      S ^ 2 / (16 * Real.logb 2 ((n * t : ℕ) : ℝ) ^ 2) := by
    refine div_le_div_of_nonneg_left (sq_nonneg S) (by positivity) ?_
    have hsq := pow_le_pow_left₀ hlog_pos.le hlog_le 2
    linarith
  exact (min_le_min_left _ hdiv_le).trans hrep

/-- Disproof of the literal `3 t` formula of Fact 7 (`main.tex:789-791`) when `n` is unrestricted:
for `t = 1` and `n = 2^200 + 1`, `U = V = 1`, `|Ψ⟩ = |0, 0⟩`, and
`|φ⟩ = √(1 - 1/100)|0, 0⟩ + ∑_{k=1}^{n-1} √((1/100)/(n-1))|k, k⟩`, we have `S ≥ 1`, while
`1 - |⟨φ|⟨Ψ|(U ⊗ V)|0, 0⟩|Ψ⟩|² = 1/100` is strictly smaller than both the base-2 and natural-log
versions of `min (1 / (4 e²), S² / (16 log² (3 t)))`. -/
theorem fact_emb_literal_counterexample :
    ∃ (n t : ℕ) (hn : 0 < n) (_ht : 0 < t)
      (U V : Matrix (Fin n × Fin t) (Fin n × Fin t) ℂ),
      (∀ x : EuclideanSpace ℂ (Fin n × Fin t), ‖U.toEuclideanLin x‖ ≤ ‖x‖) ∧
      (∀ x : EuclideanSpace ℂ (Fin n × Fin t), ‖V.toEuclideanLin x‖ ≤ ‖x‖) ∧
      ∃ (φ : EuclideanSpace ℂ (Fin n × Fin n)) (Ψ : EuclideanSpace ℂ (Fin t × Fin t)),
        ‖φ‖ = 1 ∧ ‖Ψ‖ = 1 ∧
        1 ≤ vonNeumannEntropy (partialTraceRight (pureState φ)) ∧
        1 - ‖inner ℂ (WithLp.toLp 2 ((U ⊗ₖ V) *ᵥ (embInitState hn Ψ).ofLp))
            (embTargetState φ Ψ)‖ ^ 2 <
          min (1 / (4 * Real.exp 1 ^ 2))
            (vonNeumannEntropy (partialTraceRight (pureState φ)) ^ 2 /
              (16 * Real.logb 2 ((3 * t : ℕ) : ℝ) ^ 2)) ∧
        1 - ‖inner ℂ (WithLp.toLp 2 ((U ⊗ₖ V) *ᵥ (embInitState hn Ψ).ofLp))
            (embTargetState φ Ψ)‖ ^ 2 <
          min (1 / (4 * Real.exp 1 ^ 2))
            (vonNeumannEntropy (partialTraceRight (pureState φ)) ^ 2 /
              (16 * Real.log ((3 * t : ℕ) : ℝ) ^ 2)) := by
  let M : ℕ := 2 ^ 200
  let n : ℕ := M + 1
  have hn : 0 < n := Nat.succ_pos M
  let i0 : Fin n := ⟨0, hn⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let δ : ℝ := 1 / 100
  let d : Fin n → ℝ := fun i => if i = i0 then 1 - δ else δ / (M : ℝ)
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i => by dsimp only [d]; split_ifs <;> positivity
  let φ : EuclideanSpace ℂ (Fin n × Fin n) :=
    WithLp.toLp 2 fun p => if p.1 = p.2 then ((Real.sqrt (d p.1) : ℝ) : ℂ) else 0
  let Ψ : EuclideanSpace ℂ (Fin 1 × Fin 1) := WithLp.toLp 2 fun _ => 1
  have hΨ : ‖Ψ‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [Ψ]
  have hsum_d : ∑ i : Fin n, d i = 1 := by
    rw [← Finset.add_sum_erase Finset.univ d (Finset.mem_univ i0)]
    have h0 : d i0 = 1 - δ := by simp [d]
    have hrest : ∑ i ∈ Finset.univ.erase i0, d i = δ := by
      have heq : ∀ i ∈ Finset.univ.erase i0, d i = δ / (M : ℝ) := fun i hi => by
        simp [d, Finset.ne_of_mem_erase hi]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_div_cancel₀ _ hM_pos.ne']
    rw [h0, hrest]; ring
  have hφ : ‖φ‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ p : Fin n × Fin n, ‖φ.ofLp p‖ ^ 2 = 1 := by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ i : Fin n, ∑ j : Fin n, ‖φ.ofLp (i, j)‖ ^ 2 = d i := fun i => by
        rw [Finset.sum_eq_single i]
        · simp [φ, Real.sq_sqrt (hd_nonneg i)]
        · intro j _ hj; simp [φ, hj.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]; exact hsum_d
    rw [hsum, Real.sqrt_one]
  have hptφ : partialTraceRight (pureState φ) = diagonal (fun i => (d i : ℂ)) := by
    ext i j
    simp only [partialTraceRight_apply, pureState_apply, diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      rw [Finset.sum_eq_single i]
      · simp only [φ, ite_true, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hd_nonneg i)]
      · intro k _ hk; simp [φ, hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hij, ite_false]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i = k
      · subst hik; simp [φ, Ne.symm hij]
      · simp [φ, hik]
  have hS_gt2 : 2 < vonNeumannEntropy (partialTraceRight (pureState φ)) := by
    rw [hptφ, vonNeumannEntropy_diagonal]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [lt_div_iff₀ hlog2]
    rw [← Finset.add_sum_erase Finset.univ (fun i => Real.negMulLog (d i)) (Finset.mem_univ i0)]
    have h0_nonneg : 0 ≤ Real.negMulLog (d i0) :=
      Real.negMulLog_nonneg (hd_nonneg _) (by simp [d, δ])
    have hrest : ∑ i ∈ Finset.univ.erase i0, Real.negMulLog (d i) =
        δ * (200 * Real.log 2 - Real.log δ) := by
      have heq : ∀ i ∈ Finset.univ.erase i0, Real.negMulLog (d i) =
          Real.negMulLog (δ / (M : ℝ)) := fun i hi => by simp [d, Finset.ne_of_mem_erase hi]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, Real.negMulLog_def]
      dsimp only
      rw [Real.log_div (by norm_num [δ]) hM_pos.ne']
      have hlogM : Real.log (M : ℝ) = 200 * Real.log 2 := by
        change Real.log ((2 ^ 200 : ℕ) : ℝ) = 200 * Real.log 2
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
      rw [hlogM]; field_simp [hM_pos.ne']; ring
    have hlogδ : Real.log δ < 0 := Real.log_neg (by norm_num [δ]) (by norm_num [δ])
    rw [hrest]
    dsimp only [δ] at hlogδ ⊢
    nlinarith [hlog2, h0_nonneg, hlogδ]
  have hinner : 1 -
    ‖inner ℂ (WithLp.toLp 2 (((1 : Matrix (Fin n × Fin 1) (Fin n × Fin 1) ℂ) ⊗ₖ 1) *ᵥ
      (embInitState hn Ψ).ofLp)) (embTargetState φ Ψ)‖ ^ 2 = 1 / 100 := by
    rw [one_kronecker_one, one_mulVec]
    have hval : inner ℂ (embInitState hn Ψ) (embTargetState φ Ψ) =
        ((Real.sqrt (1 - δ) : ℝ) : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, embInitState, embTargetState, Ψ, Fintype.sum_prod_type,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one]
      rw [Finset.sum_eq_single i0]
      · rw [Finset.sum_eq_single i0]
        · simp [φ, d, i0]
        · intro j _ hj
          have hj' : j ≠ 0 := by simpa [i0] using hj
          simp [hj']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi' : i ≠ 0 := by simpa [i0] using hi
        simp [hi']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num [δ])]
    norm_num [δ]
  refine ⟨n, 1, hn, Nat.one_pos, 1, 1,
    fun x => by simp, fun x => by simp, φ, Ψ, hφ, hΨ, by linarith, ?_, ?_⟩
  · rw [hinner]
    refine lt_min ?_ ?_
    · have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    · have hlog3_pos : 0 < Real.logb 2 ((3 * 1 : ℕ) : ℝ) :=
        Real.logb_pos (by norm_num) (by norm_num)
      have hlog3_lt2 : Real.logb 2 ((3 * 1 : ℕ) : ℝ) < 2 := by
        have h4 : Real.logb 2 (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]; norm_num
        have h3 : ((3 * 1 : ℕ) : ℝ) = 3 := by norm_num
        rw [h3]
        calc Real.logb 2 (3 : ℝ) < Real.logb 2 (4 : ℝ) :=
              Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
          _ = 2 := h4
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [hS_gt2, hlog3_pos, hlog3_lt2]
  · rw [hinner]
    refine lt_min ?_ ?_
    · have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    · have hlog3_pos : 0 < Real.log ((3 * 1 : ℕ) : ℝ) := Real.log_pos (by norm_num)
      have hlog3_lt2 : Real.log ((3 * 1 : ℕ) : ℝ) < 2 := by
        have h1 : Real.log ((3 * 1 : ℕ) : ℝ) < Real.log 4 :=
          Real.log_lt_log (by norm_num) (by norm_num)
        have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        have hl2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
        linarith
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [hS_gt2, hlog3_pos, hlog3_lt2]

end Papers.arxiv_1802_04926
