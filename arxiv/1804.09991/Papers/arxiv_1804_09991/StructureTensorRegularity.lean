module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Tovey, Martin Benning, Christoph
   Brune, Marinus J. Lagerwerf, Sean M. Collins, Rowan K. Leary, Paul A. Midgley, Carola-Bibiane
   Schoenlieb, "Directional Sinogram Inpainting for Limited Angle Tomography", arXiv:1804.09991
   (v2), https://arxiv.org/abs/1804.09991, DOI: https://doi.org/10.1088/1361-6420/aaf2fe.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_1804_09991.StructureTensor

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# C^1 Regularity of Directional Diffusion Tensors (Theorem 2.1, Remark 2.2 & Section 5.1)

This module proves Theorem 2.1, Remark 2.2, and the Section 5.1
weight regularity for `directionTensor` defined in `Papers.arxiv_1804_09991.StructureTensor`:

* `Papers.arxiv_1804_09991.tracelessPart`
* `Papers.arxiv_1804_09991.contDiff_one_directionTensor` (Theorem 2.1)
* `Papers.arxiv_1804_09991.contDiffOn_one_directionTensor`
* `Papers.arxiv_1804_09991.contDiff_one_directionTensor_of_sq_param` (Remark 2.2)
* `Papers.arxiv_1804_09991.paperWeight₁`, `Papers.arxiv_1804_09991.paperWeight₁_def`,
  `Papers.arxiv_1804_09991.paperWeight₂`, `Papers.arxiv_1804_09991.paperWeight₂_def`,
  `Papers.arxiv_1804_09991.paperWeight₁_eq_paperWeight₂_at_zero`,
  `Papers.arxiv_1804_09991.paperWeight₁_ge_pos`, `Papers.arxiv_1804_09991.paperWeight₂_ge_pos`,
  `Papers.arxiv_1804_09991.contDiff_one_directionTensor_paperWeights` (Section 5.1)
-/

@[expose] public section

namespace Papers.arxiv_1804_09991

open Filter Matrix Metric Set Topology
open scoped ContDiff RealInnerProductSpace Topology

section DirectionTensorRegularity

/-! ### 3. Regularity of the Direction Tensor (Theorem 2.1 & Remark 2.2) -/

/-- Traceless part `M - (tr(M) / 2) I₂`, which is linear and hence `C^∞` in `M`. -/
noncomputable def tracelessPart (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  M - (symmTrace M / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private abbrev Mat2 := Fin 2 → Fin 2 → ℝ

private noncomputable def symmTraceFn (X : Mat2) : ℝ := X 0 0 + X 1 1

private noncomputable def symmCoherenceSqFn (X : Mat2) : ℝ :=
  (X 0 0 - X 1 1) ^ 2 + 4 * X 0 1 ^ 2

private noncomputable def symmCoherenceFn (X : Mat2) : ℝ := Real.sqrt (symmCoherenceSqFn X)

private noncomputable def tracelessPartFn (X : Mat2) : Mat2 :=
  tracelessPart (Matrix.of X)

private lemma contDiff_mat2_entry (i j : Fin 2) :
    ContDiff ℝ ∞ (fun X : Mat2 ↦ X i j) :=
  ((contDiff_pi.1 ((contDiff_pi.1 contDiff_id) i)) j)

private lemma contDiff_symmTraceFn : ContDiff ℝ ∞ symmTraceFn := by
  unfold symmTraceFn
  exact (contDiff_mat2_entry 0 0).add (contDiff_mat2_entry 1 1)

private lemma contDiff_symmCoherenceSqFn : ContDiff ℝ ∞ symmCoherenceSqFn := by
  unfold symmCoherenceSqFn
  exact (((contDiff_mat2_entry 0 0).sub (contDiff_mat2_entry 1 1)).pow 2).add
    (contDiff_const.mul ((contDiff_mat2_entry 0 1).pow 2))

private def idMat2 : Mat2 := fun i j ↦ if i = j then 1 else 0

private lemma contDiff_tracelessPartFn : ContDiff ℝ ∞ tracelessPartFn := by
  have heq : tracelessPartFn = fun X : Mat2 ↦ X - (symmTraceFn X / 2) • idMat2 := by
    ext X i j
    fin_cases i <;> fin_cases j <;>
      simp [tracelessPartFn, tracelessPart, idMat2, symmTraceFn, symmTrace_def]
  rw [heq]
  exact contDiff_id.sub ((contDiff_symmTraceFn.div_const 2).smul contDiff_const)

private lemma continuous_symmCoherenceFn : Continuous symmCoherenceFn := by
  unfold symmCoherenceFn
  exact Real.continuous_sqrt.comp contDiff_symmCoherenceSqFn.continuous

private lemma abs_sub_le_symmCoherenceFn (X : Mat2) : |X 0 0 - X 1 1| ≤ symmCoherenceFn X := by
  have hsq : (X 0 0 - X 1 1) ^ 2 ≤ symmCoherenceFn X ^ 2 := by
    have := symmCoherence_sq (Matrix.of X)
    simp only [symmCoherenceFn, symmCoherenceSqFn, symmCoherence_def, symmCoherenceSq_def,
      Matrix.of_apply] at *
    nlinarith [sq_nonneg (X 0 1)]
  exact abs_le.2 (abs_le_of_sq_le_sq' hsq (symmCoherence_nonneg (Matrix.of X)))

private lemma two_mul_abs_off_le_symmCoherenceFn (X : Mat2) :
    2 * |X 0 1| ≤ symmCoherenceFn X := by
  have hsq : (2 * |X 0 1|) ^ 2 ≤ symmCoherenceFn X ^ 2 := by
    have := symmCoherence_sq (Matrix.of X)
    simp only [symmCoherenceFn, symmCoherenceSqFn, symmCoherence_def, symmCoherenceSq_def,
      Matrix.of_apply] at *
    rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (X 0 0 - X 1 1)]
  exact (le_abs_self (2 * |X 0 1|)).trans
    (abs_le.2 (abs_le_of_sq_le_sq' hsq (symmCoherence_nonneg (Matrix.of X))))

private lemma norm_tracelessPartFn_le_coherence {X : Mat2} (hX : (Matrix.of X).IsSymm) :
    ‖tracelessPartFn X‖ ≤ 2 * symmCoherenceFn X := by
  have hΔ : 0 ≤ symmCoherenceFn X := symmCoherence_nonneg (Matrix.of X)
  have habs1 := abs_sub_le_symmCoherenceFn X
  have habs2 := two_mul_abs_off_le_symmCoherenceFn X
  have h10 : X 1 0 = X 0 1 := (hX.apply 1 0).symm
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, tracelessPartFn, tracelessPart, Matrix.of_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, symmTrace_def, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, mul_one, mul_zero,
      sub_zero, Real.norm_eq_abs, h10]
  · have : X 0 0 - (X 0 0 + X 1 1) / 2 = (X 0 0 - X 1 1) / 2 := by ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · linarith [abs_nonneg (X 0 1)]
  · linarith [abs_nonneg (X 0 1)]
  · have : X 1 1 - (X 0 0 + X 1 1) / 2 = -(X 0 0 - X 1 1) / 2 := by ring
    rw [this, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

private lemma symmCoherenceFn_sq_le_eight_norm_sq {X₀ X : Mat2}
    (h0 : symmCoherenceFn X₀ = 0) :
    symmCoherenceFn X ^ 2 ≤ 8 * ‖X - X₀‖ ^ 2 := by
  have hsq0 : (X₀ 0 0 - X₀ 1 1) ^ 2 + 4 * X₀ 0 1 ^ 2 = 0 := by
    have := symmCoherence_sq (Matrix.of X₀)
    simp only [symmCoherenceFn, symmCoherenceSqFn, symmCoherence_def, symmCoherenceSq_def,
      Matrix.of_apply] at h0 this
    rw [h0] at this
    linarith
  have hd0 : X₀ 0 0 - X₀ 1 1 = 0 := by nlinarith [sq_nonneg (X₀ 0 1)]
  have ho0 : X₀ 0 1 = 0 := by nlinarith [sq_nonneg (X₀ 0 0 - X₀ 1 1)]
  have h00 : |X 0 0 - X₀ 0 0| ≤ ‖X - X₀‖ :=
    (norm_le_pi_norm ((X - X₀) 0) 0).trans (norm_le_pi_norm (X - X₀) 0)
  have h11 : |X 1 1 - X₀ 1 1| ≤ ‖X - X₀‖ :=
    (norm_le_pi_norm ((X - X₀) 1) 1).trans (norm_le_pi_norm (X - X₀) 1)
  have h01 : |X 0 1 - X₀ 0 1| ≤ ‖X - X₀‖ :=
    (norm_le_pi_norm ((X - X₀) 0) 1).trans (norm_le_pi_norm (X - X₀) 0)
  have hd : |X 0 0 - X 1 1| ≤ 2 * ‖X - X₀‖ := by
    have heq : X 0 0 - X 1 1 = (X 0 0 - X₀ 0 0) - (X 1 1 - X₀ 1 1) := by linarith
    rw [heq]; exact (abs_sub _ _).trans (by linarith)
  have ho : |X 0 1| ≤ ‖X - X₀‖ := by
    have heq : X 0 1 = X 0 1 - X₀ 0 1 := by linarith
    rw [heq]; exact h01
  change symmCoherence (Matrix.of X) ^ 2 ≤ 8 * ‖X - X₀‖ ^ 2
  rw [symmCoherence_sq]
  have hsq1 : (X 0 0 - X 1 1) ^ 2 ≤ 4 * ‖X - X₀‖ ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (X 0 0 - X 1 1), norm_nonneg (X - X₀)]
  have hsq2 : X 0 1 ^ 2 ≤ ‖X - X₀‖ ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (X 0 1), norm_nonneg (X - X₀)]
  simp only [Matrix.of_apply]
  linarith

private lemma norm_fderiv_symmCoherenceSqFn_le (X : Mat2) :
    ‖fderiv ℝ symmCoherenceSqFn X‖ ≤ 8 * symmCoherenceFn X := by
  have hΔ : 0 ≤ symmCoherenceFn X := symmCoherence_nonneg (Matrix.of X)
  have habs1 := abs_sub_le_symmCoherenceFn X
  have habs2 := two_mul_abs_off_le_symmCoherenceFn X
  let p0 : Mat2 →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : Mat2 →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  let q0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let q1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  let subL : Mat2 →L[ℝ] ℝ := q0.comp p0 - q1.comp p1
  let offL : Mat2 →L[ℝ] ℝ := q1.comp p0
  have heq : symmCoherenceSqFn = (⇑subL * ⇑subL) + (4 : ℝ) • (⇑offL * ⇑offL) := by
    ext T
    simp only [symmCoherenceSqFn, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, subL,
      offL, p0, p1, q0, q1, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    ring_nf
  have hf1 : HasFDerivAt (⇑subL * ⇑subL) ((2 * subL X) • subL) X := by
    have hmul := (subL.hasFDerivAt (x := X)).mul (subL.hasFDerivAt (x := X))
    convert hmul using 1
    ext H
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hf2 : HasFDerivAt ((4 : ℝ) • (⇑offL * ⇑offL)) ((8 * offL X) • offL) X := by
    have hmul := ((offL.hasFDerivAt (x := X)).mul (offL.hasFDerivAt (x := X))).const_smul (4 : ℝ)
    convert hmul using 1
    ext H
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hfd : fderiv ℝ symmCoherenceSqFn X = (2 * subL X) • subL + (8 * offL X) • offL := by
    rw [heq]
    exact (hf1.add hf2).fderiv
  rw [hfd]
  refine (ContinuousLinearMap.opNorm_le_iff (by positivity)).2 fun H ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs]
  have hH00 : |H 0 0| ≤ ‖H‖ := (norm_le_pi_norm (H 0) 0).trans (norm_le_pi_norm H 0)
  have hH11 : |H 1 1| ≤ ‖H‖ := (norm_le_pi_norm (H 1) 1).trans (norm_le_pi_norm H 1)
  have hH01 : |H 0 1| ≤ ‖H‖ := (norm_le_pi_norm (H 0) 1).trans (norm_le_pi_norm H 0)
  have hsubH : |subL H| ≤ 2 * ‖H‖ := by
    simp only [subL, p0, p1, q0, q1, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    exact (abs_sub _ _).trans (by linarith)
  have hoffH : |offL H| ≤ ‖H‖ := by
    simpa [offL, p0, q1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using hH01
  have hsubM : |subL X| ≤ symmCoherenceFn X := by simpa [subL, p0, p1, q0, q1] using habs1
  have hoffM : 2 * |offL X| ≤ symmCoherenceFn X := by simpa [offL, p0, q1] using habs2
  have ha1 : |2 * subL X * subL H| = 2 * |subL X| * |subL H| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ha2 : |8 * offL X * offL H| = 4 * (2 * |offL X|) * |offL H| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    ring
  calc
    |2 * subL X * subL H + 8 * offL X * offL H|
        ≤ |2 * subL X * subL H| + |8 * offL X * offL H| := abs_add_le _ _
    _ = 2 * |subL X| * |subL H| + 4 * (2 * |offL X|) * |offL H| := by rw [ha1, ha2]
    _ ≤ 2 * symmCoherenceFn X * (2 * ‖H‖) + 4 * symmCoherenceFn X * ‖H‖ := by gcongr
    _ = 8 * symmCoherenceFn X * ‖H‖ := by ring

private lemma norm_fderiv_symmCoherenceFn_le_four {X : Mat2}
    (hΔ : symmCoherenceFn X ≠ 0) :
    ‖fderiv ℝ symmCoherenceFn X‖ ≤ 4 := by
  have hpos : 0 < symmCoherenceFn X :=
    lt_of_le_of_ne (symmCoherence_nonneg (Matrix.of X)) (Ne.symm hΔ)
  have hsq_pos : 0 < symmCoherenceSqFn X := by
    have hsq := symmCoherence_sq (Matrix.of X)
    have : 0 < symmCoherenceFn X ^ 2 := sq_pos_of_pos hpos
    simp only [symmCoherenceFn, symmCoherence_def, symmCoherenceSq_def, symmCoherenceSqFn,
      Matrix.of_apply] at *
    linarith
  have hderiv_sq : HasFDerivAt symmCoherenceSqFn (fderiv ℝ symmCoherenceSqFn X) X :=
    (contDiff_symmCoherenceSqFn.differentiable (by simp) X).hasFDerivAt
  have hderiv_sqrt : HasDerivAt Real.sqrt (2 * symmCoherenceFn X)⁻¹ (symmCoherenceSqFn X) := by
    simpa [symmCoherenceFn] using Real.hasDerivAt_sqrt hsq_pos.ne'
  have hcomp : HasFDerivAt symmCoherenceFn
      ((2 * symmCoherenceFn X)⁻¹ • fderiv ℝ symmCoherenceSqFn X) X :=
    hderiv_sqrt.comp_hasFDerivAt X hderiv_sq
  rw [hcomp.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by positivity))]
  have hbound := norm_fderiv_symmCoherenceSqFn_le X
  calc
    (2 * symmCoherenceFn X)⁻¹ * ‖fderiv ℝ symmCoherenceSqFn X‖
        ≤ (2 * symmCoherenceFn X)⁻¹ * (8 * symmCoherenceFn X) := by gcongr
    _ = 4 := by field_simp; norm_num

private lemma isLittleO_norm_sq_sub (X₀ : Mat2) :
    (fun X : Mat2 ↦ ‖X - X₀‖ ^ 2) =o[𝓝 X₀] (fun X ↦ X - X₀) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds X₀ hc] with X hX
  rw [Metric.mem_ball, dist_eq_norm] at hX
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hX.le (norm_nonneg _)

/-- Local quadratic bound `|c(δ, σ) - c(0, σ)| ≤ M * δ²` for a `C²` function
with `∂₁ c(0, σ) = 0`. -/
private lemma local_quad_bound_of_deriv_zero {c : ℝ → ℝ → ℝ}
    (hc : ContDiff ℝ 2 (Function.uncurry c))
    (hodd : ∀ σ : ℝ, deriv (fun δ ↦ c δ σ) 0 = 0) (σ₀ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ σ : ℝ, |δ| ≤ 1 → |σ - σ₀| ≤ 1 → |c δ σ - c 0 σ| ≤ M * δ ^ 2 := by
  let D1_signed : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (Function.uncurry c) p ((1 : ℝ), (0 : ℝ))
  have hD1_cd : ContDiff ℝ 1 D1_signed :=
    (hc.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  let D2 : ℝ × ℝ → ℝ := fun p ↦ ‖fderiv ℝ D1_signed p ((1 : ℝ), (0 : ℝ))‖
  have hD2_cont : Continuous D2 :=
    ((hD1_cd.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.clm_apply
      continuous_const).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall ((0 : ℝ), σ₀) 2).exists_bound_of_continuousOn
    hD2_cont.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun δ σ hδ hσ ↦ ?_⟩
  have hf_cd : ContDiff ℝ 2 (fun u : ℝ ↦ c u σ) := hc.comp (contDiff_id.prodMk contDiff_const)
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := fun u : ℝ ↦ c u σ)
    (x := 0) (y := δ) (n := 1) fun t _ ↦ hf_cd.contDiffAt
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Nat.cast_one, inv_one, iteratedFDeriv_zero_apply, Nat.factorial_one,
    iteratedFDeriv_one_apply, smul_eq_mul, zero_add] at htay
  have hder1 : fderiv ℝ (fun u : ℝ ↦ c u σ) 0 δ = 0 := by
    have hd0 : HasDerivAt (fun u : ℝ ↦ c u σ) (deriv (fun u : ℝ ↦ c u σ) 0) 0 :=
      (hf_cd.differentiable (by simp) 0).hasDerivAt
    rw [hd0.hasFDerivAt.fderiv]
    simp [hodd σ]
  rw [hder1, mul_zero] at htay
  have hsub : c δ σ - c 0 σ =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ 1 •
        iteratedFDeriv ℝ 2 (fun u : ℝ ↦ c u σ) (0 + t • δ) (fun _ ↦ δ) := by
    calc
      c δ σ - c 0 σ
          = (1 * c 0 σ + 0 +
              1 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 1 *
                iteratedFDeriv ℝ 2 (fun u : ℝ ↦ c u σ) (0 + t • δ) (fun _ ↦ δ)) - c 0 σ := by
            simpa using congr_arg (fun z ↦ z - c 0 σ) htay
      _ = ∫ t in (0 : ℝ)..1, (1 - t) ^ 1 •
            iteratedFDeriv ℝ 2 (fun u : ℝ ↦ c u σ) (0 + t • δ) (fun _ ↦ δ) := by
            simp [smul_eq_mul]
  rw [hsub]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ ↦ (1 - t) ^ 1 •
      iteratedFDeriv ℝ 2 (fun u : ℝ ↦ c u σ) (0 + t • δ) (fun _ ↦ δ))
    (a := (0 : ℝ)) (b := 1) (C := max M₀ 0 * δ ^ 2) fun t ht ↦ ?_
  · simpa [sub_zero, abs_of_pos zero_lt_one] using hint
  · rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    have hmem : ((t * δ, σ) : ℝ × ℝ) ∈ Metric.closedBall ((0 : ℝ), σ₀) 2 := by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      have htd : |t * δ| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg ht0]; nlinarith [abs_nonneg δ]
      exact max_le (by linarith) (by linarith)
    have hD2_le : D2 (t * δ, σ) ≤ max M₀ 0 :=
      (le_abs_self _).trans ((hM₀ (t * δ, σ) hmem).trans (le_max_left _ _))
    have hf1_eq : ∀ u : ℝ, fderiv ℝ (fun w : ℝ ↦ c w σ) u δ = δ * D1_signed (u, σ) := by
      intro u
      have hfd : HasFDerivAt (Function.uncurry c) (fderiv ℝ (Function.uncurry c) (u, σ)) (u, σ) :=
        (hc.differentiable (by simp) (u, σ)).hasFDerivAt
      have hlin : HasFDerivAt (fun w : ℝ ↦ (w, σ)) (ContinuousLinearMap.inl ℝ ℝ ℝ) u :=
        (hasFDerivAt_id u).prodMk (hasFDerivAt_const σ u)
      have hcomp : HasFDerivAt (fun w : ℝ ↦ c w σ)
          (fderiv ℝ (Function.uncurry c) (u, σ) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ) u := by
        change HasFDerivAt (Function.uncurry c ∘ fun w : ℝ ↦ (w, σ)) _ u
        exact hfd.comp u hlin
      rw [hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, D1_signed]
      have hvec : (δ, (0 : ℝ)) = δ • ((1 : ℝ), (0 : ℝ)) := by simp
      rw [hvec, map_smul, smul_eq_mul]
    have hcomp_eq : iteratedFDeriv ℝ 2 (fun u : ℝ ↦ c u σ) (0 + t • δ) (fun _ ↦ δ) =
        δ ^ 2 * fderiv ℝ D1_signed (t * δ, σ) ((1 : ℝ), (0 : ℝ)) := by
      have hdiff1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 (fun u : ℝ ↦ c u σ)) (0 + t • δ) :=
        (hf_cd.iteratedFDeriv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
          (by simp) (0 + t • δ)
      rw [hdiff1.iteratedFDeriv_succ_apply_left']
      have htail : Fin.tail (fun _ : Fin 2 ↦ δ) = fun _ : Fin 1 ↦ δ := rfl
      simp only [zero_add, smul_eq_mul, htail, iteratedFDeriv_one_apply]
      have heq_fn : (fun y : ℝ ↦ fderiv ℝ (fun w : ℝ ↦ c w σ) y δ) =
          fun y : ℝ ↦ δ * (D1_signed ∘ fun z : ℝ ↦ (z, σ)) y := funext hf1_eq
      rw [heq_fn]
      have hfd := (hD1_cd.differentiable (by simp) (t * δ, σ)).hasFDerivAt
      have hlin : HasFDerivAt (fun y : ℝ ↦ (y, σ)) (ContinuousLinearMap.inl ℝ ℝ ℝ) (t * δ) :=
        (hasFDerivAt_id (t * δ)).prodMk (hasFDerivAt_const σ (t * δ))
      have hcomp : HasFDerivAt (fun y : ℝ ↦ δ * (D1_signed ∘ fun z : ℝ ↦ (z, σ)) y)
          (δ • (fderiv ℝ D1_signed (t * δ, σ) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ)) (t * δ) :=
        (hfd.comp (t * δ) hlin).const_mul δ
      rw [hcomp.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, smul_eq_mul]
      have hvec : (δ, (0 : ℝ)) = δ • ((1 : ℝ), (0 : ℝ)) := by simp
      rw [hvec, map_smul, smul_eq_mul]
      ring
    rw [norm_smul, Real.norm_eq_abs, pow_one, abs_of_nonneg (by linarith), hcomp_eq,
      norm_mul, Real.norm_eq_abs, abs_sq]
    have h1t : 1 - t ≤ 1 := by linarith
    have hD2_nonneg : 0 ≤ D2 (t * δ, σ) := norm_nonneg _
    calc
      (1 - t) * (δ ^ 2 * D2 (t * δ, σ)) ≤ 1 * (δ ^ 2 * max M₀ 0) := by gcongr
      _ = max M₀ 0 * δ ^ 2 := by ring

/-- Local Lipschitz bound `|g(δ, σ) - g(0, σ)| ≤ L * |δ|` for any `C¹` function `g : ℝ → ℝ → ℝ`. -/
private lemma local_lip_first_of_contDiff_one {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (σ₀ : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ δ σ : ℝ, |δ| ≤ 1 → |σ - σ₀| ≤ 1 → |g δ σ - g 0 σ| ≤ L * |δ| := by
  let D1 : ℝ × ℝ → ℝ := fun p ↦ ‖fderiv ℝ (Function.uncurry g) p ((1 : ℝ), (0 : ℝ))‖
  have hD1_cont : Continuous D1 :=
    ((hg.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.clm_apply
      continuous_const).norm
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall ((0 : ℝ), σ₀) 2).exists_bound_of_continuousOn
    hD1_cont.continuousOn
  refine ⟨max L₀ 0, le_max_right _ _, fun δ σ hδ hσ ↦ ?_⟩
  have hderiv_eq : ∀ t : ℝ,
      deriv (fun s : ℝ ↦ g (s * δ) σ) t =
        δ * fderiv ℝ (Function.uncurry g) (t * δ, σ) ((1 : ℝ), (0 : ℝ)) := by
    intro t
    have hfd : HasFDerivAt (Function.uncurry g)
        (fderiv ℝ (Function.uncurry g) (t * δ, σ)) (t * δ, σ) :=
      (hg.differentiable (by simp) (t * δ, σ)).hasFDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ (s * δ, σ)) (δ • ((1 : ℝ), (0 : ℝ))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s * δ) δ t := by
        simpa using (hasDerivAt_id t).mul_const δ
      have h2 : (δ, (0 : ℝ)) = δ • ((1 : ℝ), (0 : ℝ)) := by simp
      rw [← h2]
      exact h1.prodMk (hasDerivAt_const t σ)
    have hcomp : HasDerivAt (fun s ↦ g (s * δ) σ)
        ((fderiv ℝ (Function.uncurry g) (t * δ, σ)) (δ • ((1 : ℝ), (0 : ℝ)))) t := by
      change HasDerivAt (Function.uncurry g ∘ fun s : ℝ ↦ (s * δ, σ)) _ t
      exact hfd.comp_hasDerivAt t hlin
    rw [hcomp.deriv, map_smul, smul_eq_mul]
  have hint_cont : IntervalIntegrable
      (fun t : ℝ ↦ δ * fderiv ℝ (Function.uncurry g) (t * δ, σ) ((1 : ℝ), (0 : ℝ)))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul
      (((hg.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.comp
        ((continuous_id.mul continuous_const).prodMk continuous_const)).clm_apply continuous_const)
  have hftc := intervalIntegral.integral_deriv_eq_sub
    (f := fun t : ℝ ↦ g (t * δ) σ) (a := 0) (b := 1)
    (fun t _ ↦ (hg.differentiable (by simp) (t * δ, σ)).comp
      (g := Function.uncurry g) (f := fun s : ℝ ↦ (s * δ, σ)) t
      (((differentiable_id.mul_const δ).prodMk (differentiable_const σ)) t))
    (hint_cont.congr fun t _ ↦ (hderiv_eq t).symm)
  simp only [one_mul, zero_mul] at hftc
  rw [← hftc, intervalIntegral.integral_congr fun t _ ↦ hderiv_eq t]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ ↦ δ * fderiv ℝ (Function.uncurry g) (t * δ, σ) ((1 : ℝ), (0 : ℝ)))
    (a := (0 : ℝ)) (b := 1) (C := max L₀ 0 * |δ|) fun t ht ↦ ?_
  · rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs, abs_mul] at hint
    simpa [intervalIntegral.integral_const_mul, abs_mul, sub_zero, abs_of_pos zero_lt_one,
      Real.norm_eq_abs] using hint
  · rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    have hmem : ((t * δ, σ) : ℝ × ℝ) ∈ Metric.closedBall ((0 : ℝ), σ₀) 2 := by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      have htd : |t * δ| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg ht0]; nlinarith [abs_nonneg δ]
      exact max_le (by linarith) (by linarith)
    have hD1_le : D1 (t * δ, σ) ≤ max L₀ 0 :=
      (le_abs_self _).trans ((hL₀ (t * δ, σ) hmem).trans (le_max_left _ _))
    rw [norm_mul, Real.norm_eq_abs]
    calc
      |δ| * ‖fderiv ℝ (Function.uncurry g) (t * δ, σ) (1, 0)‖ = |δ| * D1 (t * δ, σ) := rfl
      _ ≤ |δ| * max L₀ 0 := mul_le_mul_of_nonneg_left hD1_le (abs_nonneg δ)
      _ = max L₀ 0 * |δ| := by ring

private noncomputable def symmPartFn (X : Mat2) : Mat2 := fun i j ↦ (1 / 2 : ℝ) * (X i j + X j i)

private lemma symmPartFn_eq_mat (X : Mat2) :
    (Matrix.of (symmPartFn X) : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 / 2 : ℝ) • (Matrix.of X + (Matrix.of X)ᵀ) := by
  ext i j; simp [symmPartFn]

private lemma symmPartFn_isSymm (X : Mat2) : (Matrix.of (symmPartFn X)).IsSymm := by
  ext i j; simp [symmPartFn, add_comm]

private noncomputable def symmPartCLM : Mat2 →L[ℝ] Mat2 :=
  { toLinearMap :=
      { toFun := symmPartFn
        map_add' := fun X Y ↦ by ext i j; simp [symmPartFn]; ring
        map_smul' := fun r X ↦ by ext i j; simp [symmPartFn]; ring }
    cont := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      have hi : Continuous (fun X : Mat2 ↦ X i j) := (continuous_apply j).comp (continuous_apply i)
      have hj : Continuous (fun X : Mat2 ↦ X j i) := (continuous_apply i).comp (continuous_apply j)
      exact continuous_const.mul (hi.add hj) }

private lemma norm_symmPartFn_le (X : Mat2) : ‖symmPartFn X‖ ≤ ‖X‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg X)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg X)]
  intro j
  dsimp [symmPartFn]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hij : |X i j| ≤ ‖X‖ := (norm_le_pi_norm (X i) j).trans (norm_le_pi_norm X i)
  have hji : |X j i| ≤ ‖X‖ := (norm_le_pi_norm (X j) i).trans (norm_le_pi_norm X j)
  have habs : |X i j + X j i| ≤ 2 * ‖X‖ := (abs_add_le _ _).trans (by linarith)
  linarith

private noncomputable def dirTensorFn (c₁ c₂ : ℝ → ℝ → ℝ) (X : Mat2) : Mat2 :=
  fun i j ↦ directionTensor c₁ c₂ (Matrix.of (symmPartFn X)) i j

private noncomputable def dirBaseFn (c₁ : ℝ → ℝ → ℝ) (X : Mat2) : Mat2 :=
  c₁ 0 (symmTraceFn (symmPartFn X)) • idMat2

private noncomputable def cohOfFn (X : Mat2) : ℝ := symmCoherenceFn (symmPartFn X)

private noncomputable def trOfFn (X : Mat2) : ℝ := symmTraceFn (symmPartFn X)

private noncomputable def tlOfFn (X : Mat2) : Mat2 := tracelessPartFn (symmPartFn X)

private lemma dirTensorFn_eq_algebraic {c₁ c₂ : ℝ → ℝ → ℝ}
    (hmatch : ∀ σ : ℝ, c₁ 0 σ = c₂ 0 σ) (X : Mat2) :
    dirTensorFn c₁ c₂ X =
      ((c₁ (cohOfFn X) (trOfFn X) + c₂ (cohOfFn X) (trOfFn X)) / 2) • idMat2 +
      (if cohOfFn X = 0 then 0
       else (c₁ (cohOfFn X) (trOfFn X) - c₂ (cohOfFn X) (trOfFn X)) / cohOfFn X) • tlOfFn X := by
  have h := directionTensor_eq_algebraic (symmPartFn_isSymm X) (hmatch (trOfFn X))
  ext i j
  have hij := congr_fun (congr_fun h i) j
  have hcoh : symmCoherence (Matrix.of (symmPartFn X)) = cohOfFn X := rfl
  have htr : symmTrace (Matrix.of (symmPartFn X)) = trOfFn X := rfl
  rw [hcoh, htr, Matrix.add_apply] at hij
  change dirTensorFn c₁ c₂ X i j =
    (((c₁ (cohOfFn X) (trOfFn X) + c₂ (cohOfFn X) (trOfFn X)) / 2) • idMat2) i j +
    ((if cohOfFn X = 0 then 0
      else (c₁ (cohOfFn X) (trOfFn X) - c₂ (cohOfFn X) (trOfFn X)) / cohOfFn X) • tlOfFn X) i j
  unfold dirTensorFn
  rw [hij]
  congr 1

private lemma contDiffAt_cohOfFn {X : Mat2} (hΔ : cohOfFn X ≠ 0) :
    ContDiffAt ℝ 2 cohOfFn X := by
  have hsq : symmCoherenceSqFn (symmPartFn X) ≠ 0 := by
    intro h0; apply hΔ; simp [cohOfFn, symmCoherenceFn, h0]
  exact (((contDiff_symmCoherenceSqFn.comp symmPartCLM.contDiff).contDiffAt).sqrt hsq).of_le
    (by simp)

private lemma contDiffAt_dirTensorFn_off {c₁ c₂ : ℝ → ℝ → ℝ}
    (hc₁ : ContDiff ℝ 2 (Function.uncurry c₁))
    (hc₂ : ContDiff ℝ 2 (Function.uncurry c₂))
    (hmatch : ∀ σ : ℝ, c₁ 0 σ = c₂ 0 σ)
    {X : Mat2} (hΔ : cohOfFn X ≠ 0) :
    ContDiffAt ℝ 2 (dirTensorFn c₁ c₂) X := by
  have hTr_cd : ContDiff ℝ ∞ trOfFn := contDiff_symmTraceFn.comp symmPartCLM.contDiff
  have hT_cd : ContDiff ℝ ∞ tlOfFn := contDiff_tracelessPartFn.comp symmPartCLM.contDiff
  have hc₁_cd :=
    hc₁.contDiffAt.comp X ((contDiffAt_cohOfFn hΔ).prodMk (hTr_cd.contDiffAt.of_le (by simp)))
  have hc₂_cd :=
    hc₂.contDiffAt.comp X ((contDiffAt_cohOfFn hΔ).prodMk (hTr_cd.contDiffAt.of_le (by simp)))
  have hquot_cd := (hc₁_cd.sub hc₂_cd).div (contDiffAt_cohOfFn hΔ) hΔ
  have hΔ_cont : Continuous cohOfFn := continuous_symmCoherenceFn.comp symmPartCLM.continuous
  have hOpen : {Y | cohOfFn Y ≠ 0} ∈ 𝓝 X := (isOpen_ne.preimage hΔ_cont).mem_nhds hΔ
  refine ContDiffAt.congr_of_eventuallyEq ?_ (by
    filter_upwards [hOpen] with Y hY; rw [dirTensorFn_eq_algebraic hmatch Y, ite_eq_right hY])
  exact (((hc₁_cd.add hc₂_cd).div_const 2).smul contDiffAt_const).add
    (hquot_cd.smul (hT_cd.contDiffAt.of_le (by simp)))

private lemma norm_fderiv_cohOfFn_le_four {X : Mat2} (hΔ : cohOfFn X ≠ 0) :
    ‖fderiv ℝ cohOfFn X‖ ≤ 4 := by
  have hd1 : HasFDerivAt symmCoherenceFn
      (fderiv ℝ symmCoherenceFn (symmPartFn X)) (symmPartFn X) := by
    have hsq : symmCoherenceSqFn (symmPartFn X) ≠ 0 := by
      intro h0; apply hΔ; simp [cohOfFn, symmCoherenceFn, h0]
    exact
      (((contDiff_symmCoherenceSqFn.contDiffAt).sqrt hsq).differentiableAt (by simp)).hasFDerivAt
  have hd2 : HasFDerivAt symmPartFn symmPartCLM X := symmPartCLM.hasFDerivAt
  change ‖fderiv ℝ (symmCoherenceFn ∘ symmPartFn) X‖ ≤ 4
  rw [(hd1.comp X hd2).fderiv]
  refine (ContinuousLinearMap.opNorm_le_iff (by positivity)).2 fun H ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  change ‖fderiv ℝ symmCoherenceFn (symmPartFn X) (symmPartFn H)‖ ≤ 4 * ‖H‖
  calc
    ‖fderiv ℝ symmCoherenceFn (symmPartFn X) (symmPartFn H)‖
        ≤ ‖fderiv ℝ symmCoherenceFn (symmPartFn X)‖ * ‖symmPartFn H‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ 4 * ‖H‖ := by
          gcongr
          · exact norm_fderiv_symmCoherenceFn_le_four hΔ
          · exact norm_symmPartFn_le H

private lemma hasFDerivAt_dirTensorFn_at_zero {c₁ c₂ : ℝ → ℝ → ℝ}
    (hc₁ : ContDiff ℝ 2 (Function.uncurry c₁))
    (hc₂ : ContDiff ℝ 2 (Function.uncurry c₂))
    (hmatch : ∀ σ : ℝ, c₁ 0 σ = c₂ 0 σ)
    (hodd₁ : ∀ σ : ℝ, deriv (fun δ ↦ c₁ δ σ) 0 = 0)
    (hodd₂ : ∀ σ : ℝ, deriv (fun δ ↦ c₂ δ σ) 0 = 0)
    {X₀ : Mat2} (hΔ₀ : cohOfFn X₀ = 0) :
    HasFDerivAt (dirTensorFn c₁ c₂) (fderiv ℝ (dirBaseFn c₁) X₀) X₀ := by
  have hc₁_zero : ContDiff ℝ 2 (fun σ : ℝ ↦ c₁ 0 σ) :=
    hc₁.comp (contDiff_const.prodMk contDiff_id)
  have hTr_cd : ContDiff ℝ ∞ trOfFn := contDiff_symmTraceFn.comp symmPartCLM.contDiff
  have hbase_cd : ContDiff ℝ 2 (dirBaseFn c₁) :=
    (hc₁_zero.comp (hTr_cd.of_le (by simp))).smul contDiff_const
  have hbase_at : HasFDerivAt (dirBaseFn c₁) (fderiv ℝ (dirBaseFn c₁) X₀) X₀ :=
    (hbase_cd.differentiable (by simp) X₀).hasFDerivAt
  obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := local_quad_bound_of_deriv_zero hc₁ hodd₁ (trOfFn X₀)
  obtain ⟨M₂, hM₂_nonneg, hM₂⟩ := local_quad_bound_of_deriv_zero hc₂ hodd₂ (trOfFn X₀)
  let oneM : Mat2 := idMat2
  have hΔ_cont : Continuous cohOfFn := continuous_symmCoherenceFn.comp symmPartCLM.continuous
  have ho : (fun X ↦ dirTensorFn c₁ c₂ X - dirBaseFn c₁ X) =o[𝓝 X₀] (fun X ↦ X - X₀) := by
    have hbigO : (fun X ↦ dirTensorFn c₁ c₂ X - dirBaseFn c₁ X) =O[𝓝 X₀]
        (fun X ↦ ‖X - X₀‖ ^ 2) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨(M₁ + M₂) * 8 * (‖oneM‖ + 2), ?_⟩
      simp only [Real.norm_of_nonneg (sq_nonneg _)]
      have hnhd1 : ∀ᶠ X in 𝓝 X₀, cohOfFn X < 1 :=
        (hΔ_cont.tendsto X₀).eventually (gt_mem_nhds (by simp [hΔ₀]))
      have hnhd2 : ∀ᶠ X in 𝓝 X₀, |trOfFn X - trOfFn X₀| < 1 :=
        ((continuous_abs.comp (hTr_cd.continuous.sub continuous_const)).tendsto X₀).eventually
          (gt_mem_nhds (by simp))
      filter_upwards [hnhd1, hnhd2] with X hXΔ hXTr
      have hΔ_nonneg : 0 ≤ cohOfFn X := symmCoherence_nonneg _
      have hΔ_le1 : |cohOfFn X| ≤ 1 := by rw [abs_of_nonneg hΔ_nonneg]; exact hXΔ.le
      have hTr_le1 : |trOfFn X - trOfFn X₀| ≤ 1 := hXTr.le
      rw [dirTensorFn_eq_algebraic hmatch X]
      dsimp [dirBaseFn, trOfFn]
      have hdiff_eq :
          ((c₁ (cohOfFn X) (symmTraceFn (symmPartFn X)) +
            c₂ (cohOfFn X) (symmTraceFn (symmPartFn X))) / 2) • oneM +
          (if cohOfFn X = 0 then 0
           else (c₁ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
                 c₂ (cohOfFn X) (symmTraceFn (symmPartFn X))) / cohOfFn X) • tlOfFn X -
          c₁ 0 (symmTraceFn (symmPartFn X)) • oneM =
          (((c₁ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
             c₁ 0 (symmTraceFn (symmPartFn X))) +
            (c₂ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
             c₂ 0 (symmTraceFn (symmPartFn X)))) / 2) • oneM +
          (if cohOfFn X = 0 then 0
           else (c₁ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
                 c₂ (cohOfFn X) (symmTraceFn (symmPartFn X))) / cohOfFn X) • tlOfFn X := by
        rw [hmatch (symmTraceFn (symmPartFn X))]; module
      rw [hdiff_eq]
      have hq1 := hM₁ (cohOfFn X) (symmTraceFn (symmPartFn X)) hΔ_le1 hTr_le1
      have hq2 := hM₂ (cohOfFn X) (symmTraceFn (symmPartFn X)) hΔ_le1 hTr_le1
      have hterm1 : |((c₁ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
           c₁ 0 (symmTraceFn (symmPartFn X))) +
          (c₂ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
           c₂ 0 (symmTraceFn (symmPartFn X)))) / 2| ≤ (M₁ + M₂) * cohOfFn X ^ 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := (abs_add_le _ _).trans (add_le_add hq1 hq2)
        nlinarith [sq_nonneg (cohOfFn X)]
      have hterm2 : ‖(if cohOfFn X = 0 then 0
           else (c₁ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
                 c₂ (cohOfFn X) (symmTraceFn (symmPartFn X))) / cohOfFn X) • tlOfFn X‖ ≤
          2 * (M₁ + M₂) * cohOfFn X ^ 2 := by
        by_cases hΔ : cohOfFn X = 0
        · simp [hΔ]
        · rw [ite_eq_right hΔ, norm_smul, Real.norm_eq_abs]
          have hΔ_pos : 0 < cohOfFn X := lt_of_le_of_ne hΔ_nonneg (Ne.symm hΔ)
          have hd_le : |c₁ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
              c₂ (cohOfFn X) (symmTraceFn (symmPartFn X))| ≤ (M₁ + M₂) * cohOfFn X ^ 2 := by
            have heq : c₁ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
                c₂ (cohOfFn X) (symmTraceFn (symmPartFn X)) =
                (c₁ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
                 c₁ 0 (symmTraceFn (symmPartFn X))) -
                (c₂ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
                 c₂ 0 (symmTraceFn (symmPartFn X))) := by
              simp [hmatch (symmTraceFn (symmPartFn X))]
            rw [heq]; exact (abs_sub _ _).trans (by linarith)
          have hq_le : |c₁ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
              c₂ (cohOfFn X) (symmTraceFn (symmPartFn X))| / cohOfFn X ≤
              (M₁ + M₂) * cohOfFn X := by rw [div_le_iff₀ hΔ_pos]; nlinarith
          rw [abs_div, abs_of_pos hΔ_pos]
          have htr : ‖tlOfFn X‖ ≤ 2 * cohOfFn X :=
            norm_tracelessPartFn_le_coherence (symmPartFn_isSymm X)
          calc
            (|c₁ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
              c₂ (cohOfFn X) (symmTraceFn (symmPartFn X))| / cohOfFn X) * ‖tlOfFn X‖
                ≤ ((M₁ + M₂) * cohOfFn X) * (2 * cohOfFn X) := by gcongr
            _ = 2 * (M₁ + M₂) * cohOfFn X ^ 2 := by ring
      have hsq8 : cohOfFn X ^ 2 ≤ 8 * ‖X - X₀‖ ^ 2 := by
        have h1 := symmCoherenceFn_sq_le_eight_norm_sq (X₀ := symmPartFn X₀) (X := symmPartFn X) hΔ₀
        have hsub : symmPartFn X - symmPartFn X₀ = symmPartFn (X - X₀) := by
          ext i j; simp [symmPartFn]; ring
        rw [hsub] at h1
        have h2 := norm_symmPartFn_le (X - X₀)
        dsimp [cohOfFn]
        nlinarith [norm_nonneg (symmPartFn (X - X₀)), norm_nonneg (X - X₀)]
      calc
        ‖(((c₁ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
             c₁ 0 (symmTraceFn (symmPartFn X))) +
            (c₂ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
             c₂ 0 (symmTraceFn (symmPartFn X)))) / 2) • oneM +
          (if cohOfFn X = 0 then 0
           else (c₁ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
                 c₂ (cohOfFn X) (symmTraceFn (symmPartFn X))) / cohOfFn X) • tlOfFn X‖
            ≤ ‖(((c₁ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
                 c₁ 0 (symmTraceFn (symmPartFn X))) +
                (c₂ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
                 c₂ 0 (symmTraceFn (symmPartFn X)))) / 2) • oneM‖ +
              ‖(if cohOfFn X = 0 then 0
               else (c₁ (cohOfFn X) (symmTraceFn (symmPartFn X)) -
                     c₂ (cohOfFn X) (symmTraceFn (symmPartFn X))) / cohOfFn X) • tlOfFn X‖ :=
                norm_add_le _ _
        _ ≤ (M₁ + M₂) * cohOfFn X ^ 2 * ‖oneM‖ + 2 * (M₁ + M₂) * cohOfFn X ^ 2 := by
              rw [norm_smul, Real.norm_eq_abs]; gcongr
        _ = (M₁ + M₂) * (‖oneM‖ + 2) * cohOfFn X ^ 2 := by ring
        _ ≤ (M₁ + M₂) * (‖oneM‖ + 2) * (8 * ‖X - X₀‖ ^ 2) := by gcongr
        _ = (M₁ + M₂) * 8 * (‖oneM‖ + 2) * ‖X - X₀‖ ^ 2 := by ring
    exact hbigO.trans_isLittleO (isLittleO_norm_sq_sub X₀)
  have hA_eq :
      dirTensorFn c₁ c₂ = fun X ↦ dirBaseFn c₁ X + (dirTensorFn c₁ c₂ X - dirBaseFn c₁ X) := by
    ext X; simp
  rw [hA_eq]
  have hzero_fd : HasFDerivAt (fun X : Mat2 ↦ dirTensorFn c₁ c₂ X - dirBaseFn c₁ X)
      (0 : Mat2 →L[ℝ] Mat2) X₀ := by
    rw [hasFDerivAt_iff_isLittleO]
    have h0 : dirTensorFn c₁ c₂ X₀ - dirBaseFn c₁ X₀ = 0 := by
      rw [dirTensorFn_eq_algebraic hmatch X₀, hΔ₀]
      simp only [ite_true, zero_smul, add_zero, dirBaseFn, trOfFn, hmatch]
      module
    simpa [h0] using ho
  simpa using hbase_at.add hzero_fd

private lemma contDiff_partial_fst {c : ℝ → ℝ → ℝ} (hc : ContDiff ℝ 2 (Function.uncurry c)) :
    ContDiff ℝ 1 (Function.uncurry fun u s ↦ deriv (fun w ↦ c w s) u) := by
  have hfd := hc.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have heq : (Function.uncurry fun u s ↦ deriv (fun w ↦ c w s) u) = fun p : ℝ × ℝ ↦
      fderiv ℝ (Function.uncurry c) p ((1 : ℝ), (0 : ℝ)) := by
    ext ⟨u, s⟩
    have hlin : HasFDerivAt (fun w : ℝ ↦ (w, s)) (ContinuousLinearMap.inl ℝ ℝ ℝ) u :=
      (hasFDerivAt_id u).prodMk (hasFDerivAt_const s u)
    have hfd_c : HasFDerivAt (Function.uncurry c) (fderiv ℝ (Function.uncurry c) (u, s)) (u, s) :=
      (hc.differentiable (by simp) (u, s)).hasFDerivAt
    have hcomp : HasFDerivAt (fun w : ℝ ↦ c w s)
        (fderiv ℝ (Function.uncurry c) (u, s) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ) u := by
      change HasFDerivAt (Function.uncurry c ∘ fun w : ℝ ↦ (w, s)) _ u
      exact hfd_c.comp u hlin
    rw [Function.uncurry, hcomp.hasDerivAt.deriv]; simp
  rw [heq]
  exact (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff (n := 1)).comp hfd)

private lemma contDiff_partial_snd {c : ℝ → ℝ → ℝ} (hc : ContDiff ℝ 2 (Function.uncurry c)) :
    ContDiff ℝ 1 (Function.uncurry fun u s ↦ deriv (fun w ↦ c u w) s) := by
  have hfd := hc.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have heq : (Function.uncurry fun u s ↦ deriv (fun w ↦ c u w) s) = fun p : ℝ × ℝ ↦
      fderiv ℝ (Function.uncurry c) p ((0 : ℝ), (1 : ℝ)) := by
    ext ⟨u, s⟩
    have hlin : HasFDerivAt (fun w : ℝ ↦ (u, w)) (ContinuousLinearMap.inr ℝ ℝ ℝ) s :=
      (hasFDerivAt_const u s).prodMk (hasFDerivAt_id s)
    have hfd_c : HasFDerivAt (Function.uncurry c) (fderiv ℝ (Function.uncurry c) (u, s)) (u, s) :=
      (hc.differentiable (by simp) (u, s)).hasFDerivAt
    have hcomp : HasFDerivAt (fun w : ℝ ↦ c u w)
        (fderiv ℝ (Function.uncurry c) (u, s) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) s := by
      change HasFDerivAt (Function.uncurry c ∘ fun w : ℝ ↦ (u, w)) _ s
      exact hfd_c.comp s hlin
    rw [Function.uncurry, hcomp.hasDerivAt.deriv]; simp
  rw [heq]
  exact (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff (n := 1)).comp hfd)

private lemma hasFDerivAt_comp_coh_tr {c : ℝ → ℝ → ℝ} (hc : ContDiff ℝ 2 (Function.uncurry c))
    {X : Mat2} (hΔ : cohOfFn X ≠ 0) :
    HasFDerivAt (fun Y ↦ c (cohOfFn Y) (trOfFn Y))
      (deriv (fun u ↦ c u (trOfFn X)) (cohOfFn X) • fderiv ℝ cohOfFn X +
       deriv (fun s ↦ c (cohOfFn X) s) (trOfFn X) • fderiv ℝ trOfFn X) X := by
  have hdΔ : HasFDerivAt cohOfFn (fderiv ℝ cohOfFn X) X :=
    ((contDiffAt_cohOfFn hΔ).differentiableAt (by simp)).hasFDerivAt
  have hdTr : HasFDerivAt trOfFn (fderiv ℝ trOfFn X) X :=
    ((contDiff_symmTraceFn.comp symmPartCLM.contDiff).differentiable (by simp) X).hasFDerivAt
  have hcd : HasFDerivAt (Function.uncurry c)
      (fderiv ℝ (Function.uncurry c) (cohOfFn X, trOfFn X)) (cohOfFn X, trOfFn X) :=
    (hc.differentiable (by simp) (cohOfFn X, trOfFn X)).hasFDerivAt
  refine (hcd.comp X (hdΔ.prodMk hdTr)).congr_fderiv ?_
  ext H
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, smul_eq_mul]
  have hp : (fderiv ℝ cohOfFn X H, fderiv ℝ trOfFn X H) =
      fderiv ℝ cohOfFn X H • ((1 : ℝ), (0 : ℝ)) +
      fderiv ℝ trOfFn X H • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hd1 : deriv (fun u ↦ c u (trOfFn X)) (cohOfFn X) =
      fderiv ℝ (Function.uncurry c) (cohOfFn X, trOfFn X) (1, 0) := by
    have hlin : HasFDerivAt (fun u : ℝ ↦ (u, trOfFn X))
        (ContinuousLinearMap.inl ℝ ℝ ℝ) (cohOfFn X) :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    have hc' : HasFDerivAt (fun u : ℝ ↦ c u (trOfFn X))
        (fderiv ℝ (Function.uncurry c) (cohOfFn X, trOfFn X) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ)
        (cohOfFn X) := by
      change HasFDerivAt (Function.uncurry c ∘ fun u : ℝ ↦ (u, trOfFn X)) _ (cohOfFn X)
      exact hcd.comp (cohOfFn X) hlin
    rw [hc'.hasDerivAt.deriv]; simp
  have hd2 : deriv (fun s ↦ c (cohOfFn X) s) (trOfFn X) =
      fderiv ℝ (Function.uncurry c) (cohOfFn X, trOfFn X) (0, 1) := by
    have hlin : HasFDerivAt (fun s : ℝ ↦ (cohOfFn X, s))
        (ContinuousLinearMap.inr ℝ ℝ ℝ) (trOfFn X) :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have hc' : HasFDerivAt (fun s : ℝ ↦ c (cohOfFn X) s)
        (fderiv ℝ (Function.uncurry c) (cohOfFn X, trOfFn X) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ)
        (trOfFn X) := by
      change HasFDerivAt (Function.uncurry c ∘ fun s : ℝ ↦ (cohOfFn X, s)) _ (trOfFn X)
      exact hcd.comp (trOfFn X) hlin
    rw [hc'.hasDerivAt.deriv]; simp
  rw [hp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hd1, hd2]
  ring

private lemma fderiv_trOfFn_const (X : Mat2) : fderiv ℝ trOfFn X = fderiv ℝ trOfFn 0 := by
  let p0 : Mat2 →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : Mat2 →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  let q0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let q1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  let Ltr : Mat2 →L[ℝ] ℝ := (q0.comp p0 + q1.comp p1).comp symmPartCLM
  have heq : trOfFn = Ltr := by
    ext Y; simp [trOfFn, symmTraceFn, symmPartFn, symmPartCLM, Ltr, p0, p1, q0, q1]
  simp [heq, Ltr.fderiv]

private lemma fderiv_tlOfFn_const (X : Mat2) : fderiv ℝ tlOfFn X = fderiv ℝ tlOfFn 0 := by
  let p0 : Mat2 →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : Mat2 →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  let q0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let q1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  let Ltr : Mat2 →L[ℝ] ℝ := (q0.comp p0 + q1.comp p1).comp symmPartCLM
  let L : Mat2 →L[ℝ] Mat2 := symmPartCLM - ((1 / 2 : ℝ) • Ltr).smulRight idMat2
  have heq : tlOfFn = L := by
    ext Y i j
    fin_cases i <;> fin_cases j <;>
      simp [tlOfFn, tracelessPartFn, tracelessPart, idMat2, L, Ltr, symmTrace_def, symmPartFn,
        symmPartCLM, p0, p1, q0, q1] <;> ring
  simp [heq, L.fderiv]

private lemma hasFDerivAt_inv_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (hx : f x ≠ 0) :
    HasFDerivAt (fun y ↦ (f y)⁻¹) ((-(f x ^ 2)⁻¹) • f') x :=
  (hasDerivAt_inv hx).comp_hasFDerivAt x hf

private lemma norm_fderiv_dirTensorFn_sub_dirBaseFn_le {c₁ c₂ : ℝ → ℝ → ℝ}
    (hc₁ : ContDiff ℝ 2 (Function.uncurry c₁))
    (hc₂ : ContDiff ℝ 2 (Function.uncurry c₂))
    (hmatch : ∀ σ : ℝ, c₁ 0 σ = c₂ 0 σ)
    (hodd₁ : ∀ σ : ℝ, deriv (fun δ ↦ c₁ δ σ) 0 = 0)
    (hodd₂ : ∀ σ : ℝ, deriv (fun δ ↦ c₂ δ σ) 0 = 0)
    (σ₀ : ℝ) {M₁ M₂ L₁ L₂ L₃ L₄ : ℝ}
    (hM₁_nonneg : 0 ≤ M₁) (hM₂_nonneg : 0 ≤ M₂)
    (hL₁_nonneg : 0 ≤ L₁) (hL₂_nonneg : 0 ≤ L₂) (hL₃_nonneg : 0 ≤ L₃) (hL₄_nonneg : 0 ≤ L₄)
    (hM₁ : ∀ δ σ : ℝ, |δ| ≤ 1 → |σ - σ₀| ≤ 1 → |c₁ δ σ - c₁ 0 σ| ≤ M₁ * δ ^ 2)
    (hM₂ : ∀ δ σ : ℝ, |δ| ≤ 1 → |σ - σ₀| ≤ 1 → |c₂ δ σ - c₂ 0 σ| ≤ M₂ * δ ^ 2)
    (hL₁ : ∀ δ σ : ℝ, |δ| ≤ 1 → |σ - σ₀| ≤ 1 →
      |deriv (fun w ↦ c₁ w σ) δ - deriv (fun w ↦ c₁ w σ) 0| ≤ L₁ * |δ|)
    (hL₂ : ∀ δ σ : ℝ, |δ| ≤ 1 → |σ - σ₀| ≤ 1 →
      |deriv (fun w ↦ c₂ w σ) δ - deriv (fun w ↦ c₂ w σ) 0| ≤ L₂ * |δ|)
    (hL₃ : ∀ δ σ : ℝ, |δ| ≤ 1 → |σ - σ₀| ≤ 1 →
      |deriv (fun w ↦ c₁ δ w - c₂ δ w) σ - deriv (fun w ↦ c₁ 0 w - c₂ 0 w) σ| ≤ L₃ * |δ|)
    (hL₄ : ∀ δ σ : ℝ, |δ| ≤ 1 → |σ - σ₀| ≤ 1 →
      |deriv (fun w ↦ c₁ δ w) σ - deriv (fun w ↦ c₁ 0 w) σ| ≤ L₄ * |δ|)
    {X : Mat2} (hΔ : cohOfFn X ≠ 0) (hΔ1 : cohOfFn X ≤ 1) (hTr1 : |trOfFn X - σ₀| ≤ 1) :
    ‖fderiv ℝ (dirTensorFn c₁ c₂) X - fderiv ℝ (dirBaseFn c₁) X‖ ≤
      (((L₁ + L₂) / 2 * 4 + (L₄ + L₃ / 2) * ‖fderiv ℝ trOfFn 0‖) * ‖idMat2‖ +
       ((L₁ + L₂ + (M₁ + M₂)) * 4 + L₃ * ‖fderiv ℝ trOfFn 0‖) * 2 +
       (M₁ + M₂) * ‖fderiv ℝ tlOfFn 0‖) * cohOfFn X := by
  have hΔ_pos : 0 < cohOfFn X := lt_of_le_of_ne (symmCoherence_nonneg _) (Ne.symm hΔ)
  have hΔ_le1 : |cohOfFn X| ≤ 1 := by rw [abs_of_pos hΔ_pos]; exact hΔ1
  have hdΔ : HasFDerivAt cohOfFn (fderiv ℝ cohOfFn X) X :=
    ((contDiffAt_cohOfFn hΔ).differentiableAt (by simp)).hasFDerivAt
  have hdTr : HasFDerivAt trOfFn (fderiv ℝ trOfFn X) X :=
    ((contDiff_symmTraceFn.comp symmPartCLM.contDiff).differentiable (by simp) X).hasFDerivAt
  have hdT : HasFDerivAt tlOfFn (fderiv ℝ tlOfFn X) X :=
    ((contDiff_tracelessPartFn.comp symmPartCLM.contDiff).differentiable (by simp) X).hasFDerivAt
  have hc₁_zero : ContDiff ℝ 2 (fun σ : ℝ ↦ c₁ 0 σ) :=
    hc₁.comp (contDiff_const.prodMk contDiff_id)
  have hbase_fd : HasFDerivAt (dirBaseFn c₁)
      ((deriv (fun s ↦ c₁ 0 s) (trOfFn X) • fderiv ℝ trOfFn X).smulRight idMat2) X :=
    ((hc₁_zero.differentiable (by simp) (trOfFn X)).hasDerivAt.comp_hasFDerivAt X hdTr).smul_const
      idMat2
  have hΔ_cont : Continuous cohOfFn := continuous_symmCoherenceFn.comp symmPartCLM.continuous
  have hOpen : {Y | cohOfFn Y ≠ 0} ∈ 𝓝 X := (isOpen_ne.preimage hΔ_cont).mem_nhds hΔ
  have hA_loc : dirTensorFn c₁ c₂ =ᶠ[𝓝 X] fun Y ↦
      ((c₁ (cohOfFn Y) (trOfFn Y) + c₂ (cohOfFn Y) (trOfFn Y)) / 2) • idMat2 +
      ((c₁ (cohOfFn Y) (trOfFn Y) - c₂ (cohOfFn Y) (trOfFn Y)) / cohOfFn Y) • tlOfFn Y := by
    filter_upwards [hOpen] with Y hY; rw [dirTensorFn_eq_algebraic hmatch Y, ite_eq_right hY]
  set δ := cohOfFn X
  set σ := trOfFn X
  let g₁ := fun u s ↦ deriv (fun w ↦ c₁ w s) u
  let g₂ := fun u s ↦ deriv (fun w ↦ c₂ w s) u
  let d := fun u s ↦ c₁ u s - c₂ u s
  let g₃ := fun u s ↦ deriv (fun w ↦ d u w) s
  let g₄ := fun u s ↦ deriv (fun w ↦ c₁ u w) s
  have hdiff3 : DifferentiableAt ℝ (fun w : ℝ ↦ c₁ δ w) σ :=
    (hc₁.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) σ
  have hdiff4 : DifferentiableAt ℝ (fun w : ℝ ↦ c₂ δ w) σ :=
    (hc₂.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) σ
  have hg3_eq : g₃ δ σ = deriv (fun w ↦ c₁ δ w) σ - deriv (fun w ↦ c₂ δ w) σ :=
    deriv_sub hdiff3 hdiff4
  have hsub12 : HasFDerivAt
      (fun Y ↦ c₁ (cohOfFn Y) (trOfFn Y) - c₂ (cohOfFn Y) (trOfFn Y))
      ((g₁ δ σ - g₂ δ σ) • fderiv ℝ cohOfFn X + g₃ δ σ • fderiv ℝ trOfFn X) X := by
    convert (hasFDerivAt_comp_coh_tr hc₁ hΔ).sub (hasFDerivAt_comp_coh_tr hc₂ hΔ) using 1
    ext H
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hg3_eq, g₁, g₂, δ, σ]
    ring
  have hadd12 : HasFDerivAt
      (fun Y ↦ c₁ (cohOfFn Y) (trOfFn Y) + c₂ (cohOfFn Y) (trOfFn Y))
      ((g₁ δ σ + g₂ δ σ) • fderiv ℝ cohOfFn X +
       (g₄ δ σ + (g₄ δ σ - g₃ δ σ)) • fderiv ℝ trOfFn X) X := by
    convert (hasFDerivAt_comp_coh_tr hc₁ hΔ).add (hasFDerivAt_comp_coh_tr hc₂ hΔ) using 1
    ext H
    simp only [add_apply, smul_apply, smul_eq_mul, hg3_eq, g₁, g₂, g₄, δ, σ]
    ring
  have hquot_fd : HasFDerivAt
      (fun Y ↦ (c₁ (cohOfFn Y) (trOfFn Y) - c₂ (cohOfFn Y) (trOfFn Y)) / cohOfFn Y)
      (((δ * (g₁ δ σ - g₂ δ σ) - d δ σ) / δ ^ 2) • fderiv ℝ cohOfFn X +
       (g₃ δ σ / δ) • fderiv ℝ trOfFn X) X := by
    have hdiv : HasFDerivAt
        (fun Y ↦ (c₁ (cohOfFn Y) (trOfFn Y) - c₂ (cohOfFn Y) (trOfFn Y)) * (cohOfFn Y)⁻¹) _ X :=
      hsub12.mul (hasFDerivAt_inv_real hdΔ hΔ)
    refine hdiv.congr_fderiv ?_
    ext H
    simp only [add_apply, smul_apply, smul_eq_mul, d, δ, σ]
    field_simp [hΔ]
    ring
  have hA_fd : HasFDerivAt (dirTensorFn c₁ c₂)
      ((((g₁ δ σ + g₂ δ σ) / 2) • fderiv ℝ cohOfFn X +
        ((g₄ δ σ + (g₄ δ σ - g₃ δ σ)) / 2) • fderiv ℝ trOfFn X).smulRight idMat2 +
       ((((δ * (g₁ δ σ - g₂ δ σ) - d δ σ) / δ ^ 2) • fderiv ℝ cohOfFn X +
         (g₃ δ σ / δ) • fderiv ℝ trOfFn X).smulRight (tlOfFn X) +
        (d δ σ / δ) • fderiv ℝ tlOfFn X)) X := by
    have hdivc : HasFDerivAt
        (fun Y ↦ (c₁ (cohOfFn Y) (trOfFn Y) + c₂ (cohOfFn Y) (trOfFn Y)) * (2 : ℝ)⁻¹) _ X :=
      hadd12.mul_const (2 : ℝ)⁻¹
    have h1 := hdivc.smul_const idMat2
    have h2 := hquot_fd.smul hdT
    refine ((h1.add h2).congr_fderiv ?_).congr_of_eventuallyEq hA_loc
    ext H i j
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, d, δ, σ]
    ring
  rw [hA_fd.fderiv, hbase_fd.fderiv]
  have hdΔ_norm : ‖fderiv ℝ cohOfFn X‖ ≤ 4 := norm_fderiv_cohOfFn_le_four hΔ
  have hT_norm : ‖tlOfFn X‖ ≤ 2 * δ := norm_tracelessPartFn_le_coherence (symmPartFn_isSymm X)
  have hg1 : |g₁ δ σ| ≤ L₁ * δ := by
    simpa [g₁, hodd₁ σ, abs_of_pos hΔ_pos] using hL₁ δ σ hΔ_le1 hTr1
  have hg2 : |g₂ δ σ| ≤ L₂ * δ := by
    simpa [g₂, hodd₂ σ, abs_of_pos hΔ_pos] using hL₂ δ σ hΔ_le1 hTr1
  have hg3 : |g₃ δ σ| ≤ L₃ * δ := by
    have hz : deriv (fun w ↦ c₁ 0 w - c₂ 0 w) σ = 0 := by
      have : (fun w ↦ c₁ 0 w - c₂ 0 w) = fun _ ↦ 0 := funext fun w ↦ sub_eq_zero.2 (hmatch w)
      simp [this]
    have h := hL₃ δ σ hΔ_le1 hTr1
    rw [hz, sub_zero, abs_of_pos hΔ_pos] at h
    exact h
  have hg4 : |g₄ δ σ - g₄ 0 σ| ≤ L₄ * δ := by
    simpa [g₄, abs_of_pos hΔ_pos] using hL₄ δ σ hΔ_le1 hTr1
  have hd_val : |d δ σ| ≤ (M₁ + M₂) * δ ^ 2 := by
    have heq : d δ σ = (c₁ δ σ - c₁ 0 σ) - (c₂ δ σ - c₂ 0 σ) := by simp [d, hmatch σ]
    rw [heq]
    calc
      |(c₁ δ σ - c₁ 0 σ) - (c₂ δ σ - c₂ 0 σ)|
          ≤ |c₁ δ σ - c₁ 0 σ| + |c₂ δ σ - c₂ 0 σ| := abs_sub _ _
      _ ≤ M₁ * δ ^ 2 + M₂ * δ ^ 2 := add_le_add (hM₁ δ σ hΔ_le1 hTr1) (hM₂ δ σ hΔ_le1 hTr1)
      _ = (M₁ + M₂) * δ ^ 2 := by ring
  have hq_val : |d δ σ / δ| ≤ (M₁ + M₂) * δ := by
    rw [abs_div, abs_of_pos hΔ_pos, div_le_iff₀ hΔ_pos]; nlinarith [hd_val]
  have hq_d1 : |(δ * (g₁ δ σ - g₂ δ σ) - d δ σ) / δ ^ 2| ≤ L₁ + L₂ + (M₁ + M₂) := by
    rw [abs_div, abs_of_nonneg (sq_nonneg δ), div_le_iff₀ (sq_pos_of_pos hΔ_pos)]
    have hnum : |δ * (g₁ δ σ - g₂ δ σ) - d δ σ| ≤ δ * ((L₁ + L₂) * δ) + (M₁ + M₂) * δ ^ 2 := by
      calc
        |δ * (g₁ δ σ - g₂ δ σ) - d δ σ|
            ≤ |δ * (g₁ δ σ - g₂ δ σ)| + |d δ σ| := abs_sub _ _
        _ = δ * |g₁ δ σ - g₂ δ σ| + |d δ σ| := by rw [abs_mul, abs_of_pos hΔ_pos]
        _ ≤ δ * ((L₁ + L₂) * δ) + (M₁ + M₂) * δ ^ 2 := by
              have : |g₁ δ σ - g₂ δ σ| ≤ (L₁ + L₂) * δ := (abs_sub _ _).trans (by linarith)
              gcongr
    nlinarith [sq_pos_of_pos hΔ_pos]
  have hq_d2 : |g₃ δ σ / δ| ≤ L₃ := by
    rw [abs_div, abs_of_pos hΔ_pos, div_le_iff₀ hΔ_pos]; exact hg3
  refine (ContinuousLinearMap.opNorm_le_iff (by positivity)).2 fun H ↦ ?_
  simp only [sub_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    fderiv_trOfFn_const, fderiv_tlOfFn_const]
  set fΔ := fderiv ℝ cohOfFn X H
  set fTr := fderiv ℝ trOfFn 0 H
  set fT := fderiv ℝ tlOfFn 0 H
  have hfΔ : |fΔ| ≤ 4 * ‖H‖ := by
    have := ContinuousLinearMap.le_opNorm (fderiv ℝ cohOfFn X) H
    rw [Real.norm_eq_abs] at this
    exact this.trans (by gcongr)
  have hfTr : |fTr| ≤ ‖fderiv ℝ trOfFn 0‖ * ‖H‖ := by
    have := ContinuousLinearMap.le_opNorm (fderiv ℝ trOfFn 0) H
    rwa [Real.norm_eq_abs] at this
  have hfT : ‖fT‖ ≤ ‖fderiv ℝ tlOfFn 0‖ * ‖H‖ := ContinuousLinearMap.le_opNorm _ H
  have hrearr :
      (((g₁ δ σ + g₂ δ σ) / 2 * fΔ +
        (g₄ δ σ + (g₄ δ σ - g₃ δ σ)) / 2 * fTr) • idMat2 +
       ((((δ * (g₁ δ σ - g₂ δ σ) - d δ σ) / δ ^ 2 * fΔ +
          g₃ δ σ / δ * fTr) • tlOfFn X) + (d δ σ / δ) • fT)) -
      (deriv (fun s ↦ c₁ 0 s) (trOfFn X) * fTr) • idMat2 =
      (((g₁ δ σ + g₂ δ σ) / 2 * fΔ +
        ((g₄ δ σ - g₄ 0 σ) - g₃ δ σ / 2) * fTr) • idMat2) +
      ((((δ * (g₁ δ σ - g₂ δ σ) - d δ σ) / δ ^ 2 * fΔ +
         g₃ δ σ / δ * fTr) • tlOfFn X) + (d δ σ / δ) • fT) := by
    dsimp [g₄, σ]; module
  rw [hrearr]
  have hs1 : |(g₁ δ σ + g₂ δ σ) / 2| ≤ (L₁ + L₂) / 2 * δ := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := (abs_add_le _ _).trans (add_le_add hg1 hg2); linarith
  have hs2 : |(g₄ δ σ - g₄ 0 σ) - g₃ δ σ / 2| ≤ (L₄ + L₃ / 2) * δ := by
    have hd2 : |g₃ δ σ / 2| ≤ L₃ / 2 * δ := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    exact (abs_sub _ _).trans (by linarith)
  have h1_nonneg : 0 ≤ ‖idMat2‖ := norm_nonneg _
  have hTr_nonneg : 0 ≤ ‖fderiv ℝ trOfFn 0‖ := norm_nonneg _
  have hb1 : ‖((g₁ δ σ + g₂ δ σ) / 2 * fΔ +
        ((g₄ δ σ - g₄ 0 σ) - g₃ δ σ / 2) * fTr) • idMat2‖ ≤
      (((L₁ + L₂) / 2 * 4 + (L₄ + L₃ / 2) * ‖fderiv ℝ trOfFn 0‖) *
        ‖idMat2‖) * δ * ‖H‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hsc : |(g₁ δ σ + g₂ δ σ) / 2 * fΔ + ((g₄ δ σ - g₄ 0 σ) - g₃ δ σ / 2) * fTr| ≤
        ((L₁ + L₂) / 2 * 4 + (L₄ + L₃ / 2) * ‖fderiv ℝ trOfFn 0‖) * δ * ‖H‖ := by
      calc
        |(g₁ δ σ + g₂ δ σ) / 2 * fΔ + ((g₄ δ σ - g₄ 0 σ) - g₃ δ σ / 2) * fTr|
            ≤ |(g₁ δ σ + g₂ δ σ) / 2| * |fΔ| + |(g₄ δ σ - g₄ 0 σ) - g₃ δ σ / 2| * |fTr| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ ((L₁ + L₂) / 2 * δ) * (4 * ‖H‖) +
            ((L₄ + L₃ / 2) * δ) * (‖fderiv ℝ trOfFn 0‖ * ‖H‖) := by gcongr
        _ = ((L₁ + L₂) / 2 * 4 + (L₄ + L₃ / 2) * ‖fderiv ℝ trOfFn 0‖) * δ * ‖H‖ := by ring
    calc
      |(g₁ δ σ + g₂ δ σ) / 2 * fΔ + ((g₄ δ σ - g₄ 0 σ) - g₃ δ σ / 2) * fTr| * ‖idMat2‖
          ≤ (((L₁ + L₂) / 2 * 4 + (L₄ + L₃ / 2) * ‖fderiv ℝ trOfFn 0‖) * δ * ‖H‖) *
              ‖idMat2‖ := by gcongr
      _ = (((L₁ + L₂) / 2 * 4 + (L₄ + L₃ / 2) * ‖fderiv ℝ trOfFn 0‖) *
            ‖idMat2‖) * δ * ‖H‖ := by ring
  have hb2 : ‖(((δ * (g₁ δ σ - g₂ δ σ) - d δ σ) / δ ^ 2 * fΔ +
         g₃ δ σ / δ * fTr) • tlOfFn X)‖ ≤
      ((L₁ + L₂ + (M₁ + M₂)) * 4 + L₃ * ‖fderiv ℝ trOfFn 0‖) * 2 * δ * ‖H‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hsc : |(δ * (g₁ δ σ - g₂ δ σ) - d δ σ) / δ ^ 2 * fΔ + g₃ δ σ / δ * fTr| ≤
        ((L₁ + L₂ + (M₁ + M₂)) * 4 + L₃ * ‖fderiv ℝ trOfFn 0‖) * ‖H‖ := by
      calc
        |(δ * (g₁ δ σ - g₂ δ σ) - d δ σ) / δ ^ 2 * fΔ + g₃ δ σ / δ * fTr|
            ≤ |(δ * (g₁ δ σ - g₂ δ σ) - d δ σ) / δ ^ 2| * |fΔ| + |g₃ δ σ / δ| * |fTr| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (L₁ + L₂ + (M₁ + M₂)) * (4 * ‖H‖) + L₃ * (‖fderiv ℝ trOfFn 0‖ * ‖H‖) := by gcongr
        _ = ((L₁ + L₂ + (M₁ + M₂)) * 4 + L₃ * ‖fderiv ℝ trOfFn 0‖) * ‖H‖ := by ring
    calc
      |(δ * (g₁ δ σ - g₂ δ σ) - d δ σ) / δ ^ 2 * fΔ + g₃ δ σ / δ * fTr| * ‖tlOfFn X‖
          ≤ (((L₁ + L₂ + (M₁ + M₂)) * 4 + L₃ * ‖fderiv ℝ trOfFn 0‖) * ‖H‖) * (2 * δ) := by gcongr
      _ = ((L₁ + L₂ + (M₁ + M₂)) * 4 + L₃ * ‖fderiv ℝ trOfFn 0‖) * 2 * δ * ‖H‖ := by ring
  have hb3 : ‖(d δ σ / δ) • fT‖ ≤ (M₁ + M₂) * ‖fderiv ℝ tlOfFn 0‖ * δ * ‖H‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |d δ σ / δ| * ‖fT‖ ≤ ((M₁ + M₂) * δ) * (‖fderiv ℝ tlOfFn 0‖ * ‖H‖) := by gcongr
      _ = (M₁ + M₂) * ‖fderiv ℝ tlOfFn 0‖ * δ * ‖H‖ := by ring
  calc
    ‖(((g₁ δ σ + g₂ δ σ) / 2 * fΔ +
        ((g₄ δ σ - g₄ 0 σ) - g₃ δ σ / 2) * fTr) • idMat2) +
      ((((δ * (g₁ δ σ - g₂ δ σ) - d δ σ) / δ ^ 2 * fΔ +
         g₃ δ σ / δ * fTr) • tlOfFn X) + (d δ σ / δ) • fT)‖
        ≤ ‖((g₁ δ σ + g₂ δ σ) / 2 * fΔ +
            ((g₄ δ σ - g₄ 0 σ) - g₃ δ σ / 2) * fTr) • idMat2‖ +
          (‖(((δ * (g₁ δ σ - g₂ δ σ) - d δ σ) / δ ^ 2 * fΔ +
             g₃ δ σ / δ * fTr) • tlOfFn X)‖ + ‖(d δ σ / δ) • fT‖) :=
          (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ (((L₁ + L₂) / 2 * 4 + (L₄ + L₃ / 2) * ‖fderiv ℝ trOfFn 0‖) *
          ‖idMat2‖) * δ * ‖H‖ +
        (((L₁ + L₂ + (M₁ + M₂)) * 4 + L₃ * ‖fderiv ℝ trOfFn 0‖) * 2 * δ * ‖H‖ +
         (M₁ + M₂) * ‖fderiv ℝ tlOfFn 0‖ * δ * ‖H‖) :=
          add_le_add hb1 (add_le_add hb2 hb3)
    _ = (((L₁ + L₂) / 2 * 4 + (L₄ + L₃ / 2) * ‖fderiv ℝ trOfFn 0‖) * ‖idMat2‖ +
         ((L₁ + L₂ + (M₁ + M₂)) * 4 + L₃ * ‖fderiv ℝ trOfFn 0‖) * 2 +
         (M₁ + M₂) * ‖fderiv ℝ tlOfFn 0‖) * δ * ‖H‖ := by ring

private lemma tendsto_fderiv_dirTensorFn_at_zero {c₁ c₂ : ℝ → ℝ → ℝ}
    (hc₁ : ContDiff ℝ 2 (Function.uncurry c₁))
    (hc₂ : ContDiff ℝ 2 (Function.uncurry c₂))
    (hmatch : ∀ σ : ℝ, c₁ 0 σ = c₂ 0 σ)
    (hodd₁ : ∀ σ : ℝ, deriv (fun δ ↦ c₁ δ σ) 0 = 0)
    (hodd₂ : ∀ σ : ℝ, deriv (fun δ ↦ c₂ δ σ) 0 = 0)
    {X₀ : Mat2} (hΔ₀ : cohOfFn X₀ = 0) :
    Tendsto
      (fun X ↦ if cohOfFn X = 0 then fderiv ℝ (dirBaseFn c₁) X else fderiv ℝ (dirTensorFn c₁ c₂) X)
      (𝓝 X₀) (𝓝 (fderiv ℝ (dirBaseFn c₁) X₀)) := by
  have hc₁_zero : ContDiff ℝ 2 (fun σ : ℝ ↦ c₁ 0 σ) :=
    hc₁.comp (contDiff_const.prodMk contDiff_id)
  have hTr_cd : ContDiff ℝ ∞ trOfFn := contDiff_symmTraceFn.comp symmPartCLM.contDiff
  have hbase_cd : ContDiff ℝ 2 (dirBaseFn c₁) :=
    (hc₁_zero.comp (hTr_cd.of_le (by simp))).smul contDiff_const
  have hΔ_cont : Continuous cohOfFn := continuous_symmCoherenceFn.comp symmPartCLM.continuous
  obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := local_quad_bound_of_deriv_zero hc₁ hodd₁ (trOfFn X₀)
  obtain ⟨M₂, hM₂_nonneg, hM₂⟩ := local_quad_bound_of_deriv_zero hc₂ hodd₂ (trOfFn X₀)
  obtain ⟨L₁, hL₁_nonneg, hL₁⟩ :=
    local_lip_first_of_contDiff_one (contDiff_partial_fst hc₁) (trOfFn X₀)
  obtain ⟨L₂, hL₂_nonneg, hL₂⟩ :=
    local_lip_first_of_contDiff_one (contDiff_partial_fst hc₂) (trOfFn X₀)
  obtain ⟨L₃, hL₃_nonneg, hL₃⟩ :=
    local_lip_first_of_contDiff_one
      (contDiff_partial_snd (c := fun u s ↦ c₁ u s - c₂ u s) (hc₁.sub hc₂)) (trOfFn X₀)
  obtain ⟨L₄, hL₄_nonneg, hL₄⟩ :=
    local_lip_first_of_contDiff_one (contDiff_partial_snd hc₁) (trOfFn X₀)
  have hbase_tendsto : Tendsto (fderiv ℝ (dirBaseFn c₁)) (𝓝 X₀) (𝓝 (fderiv ℝ (dirBaseFn c₁) X₀)) :=
    (hbase_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.tendsto X₀
  let C_tot : ℝ :=
    ((L₁ + L₂) / 2 * 4 + (L₄ + L₃ / 2) * ‖fderiv ℝ trOfFn 0‖) * ‖idMat2‖ +
    ((L₁ + L₂ + (M₁ + M₂)) * 4 + L₃ * ‖fderiv ℝ trOfFn 0‖) * 2 +
    (M₁ + M₂) * ‖fderiv ℝ tlOfFn 0‖ + 1
  have hC_pos : 0 < C_tot := by positivity
  have hdiff_zero : Tendsto
      (fun X ↦
        (if cohOfFn X = 0 then fderiv ℝ (dirBaseFn c₁) X else fderiv ℝ (dirTensorFn c₁ c₂) X) -
          fderiv ℝ (dirBaseFn c₁) X) (𝓝 X₀) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hnhd1 : ∀ᶠ X in 𝓝 X₀, cohOfFn X < min 1 (ε / C_tot) :=
      (hΔ_cont.tendsto X₀).eventually
        (gt_mem_nhds (by rw [hΔ₀]; exact lt_min one_pos (div_pos hε hC_pos)))
    have hnhd2 : ∀ᶠ X in 𝓝 X₀, |trOfFn X - trOfFn X₀| < 1 :=
      ((continuous_abs.comp (hTr_cd.continuous.sub continuous_const)).tendsto X₀).eventually
        (gt_mem_nhds (by simp))
    filter_upwards [hnhd1, hnhd2] with X hXΔ hXTr
    rw [dist_zero_right]
    by_cases hΔ : cohOfFn X = 0
    · simp [ite_eq_left hΔ, hε]
    · rw [ite_eq_right hΔ]
      have hΔ1 : cohOfFn X ≤ 1 := (hXΔ.trans_le (min_le_left _ _)).le
      have hbound := norm_fderiv_dirTensorFn_sub_dirBaseFn_le hc₁ hc₂ hmatch hodd₁ hodd₂
        (trOfFn X₀) hM₁_nonneg hM₂_nonneg hL₁_nonneg hL₂_nonneg hL₃_nonneg hL₄_nonneg
        hM₁ hM₂ hL₁ hL₂ hL₃ hL₄ hΔ hΔ1 hXTr.le
      have hΔ_nonneg : 0 ≤ cohOfFn X := symmCoherence_nonneg _
      have hC_le : (((L₁ + L₂) / 2 * 4 + (L₄ + L₃ / 2) * ‖fderiv ℝ trOfFn 0‖) * ‖idMat2‖ +
          ((L₁ + L₂ + (M₁ + M₂)) * 4 + L₃ * ‖fderiv ℝ trOfFn 0‖) * 2 +
          (M₁ + M₂) * ‖fderiv ℝ tlOfFn 0‖) * cohOfFn X ≤ C_tot * cohOfFn X := by
        dsimp [C_tot]; nlinarith
      calc
        ‖fderiv ℝ (dirTensorFn c₁ c₂) X - fderiv ℝ (dirBaseFn c₁) X‖
            ≤ C_tot * cohOfFn X := hbound.trans hC_le
        _ < C_tot * (ε / C_tot) :=
            mul_lt_mul_of_pos_left (hXΔ.trans_le (min_le_right _ _)) hC_pos
        _ = ε := mul_div_cancel₀ _ hC_pos.ne'
  simpa using hdiff_zero.add hbase_tendsto

/-- **Theorem 2.1 (`C¹` regularity on `2 × 2` matrices)**:
if `c₁, c₂ : ℝ → ℝ → ℝ` are `C²` with `c₁(0, σ) = c₂(0, σ)` and
`∂_Δ c₁(0, σ) = ∂_Δ c₂(0, σ) = 0` for all `σ`, then `M ↦ directionTensor c₁ c₂ ((1/2) • (M + Mᵀ))`
is `C¹` on `2 × 2` real matrices (`Fin 2 → Fin 2 → ℝ`). -/
theorem contDiff_one_directionTensor {c₁ c₂ : ℝ → ℝ → ℝ}
    (hc₁ : ContDiff ℝ 2 (Function.uncurry c₁))
    (hc₂ : ContDiff ℝ 2 (Function.uncurry c₂))
    (hmatch : ∀ σ : ℝ, c₁ 0 σ = c₂ 0 σ)
    (hodd₁ : ∀ σ : ℝ, deriv (fun δ ↦ c₁ δ σ) 0 = 0)
    (hodd₂ : ∀ σ : ℝ, deriv (fun δ ↦ c₂ δ σ) 0 = 0) :
    ContDiff ℝ 1
      (fun M : Fin 2 → Fin 2 → ℝ ↦
        (fun i j ↦ directionTensor c₁ c₂ ((1 / 2 : ℝ) • (Matrix.of M + (Matrix.of M)ᵀ)) i j)) := by
  let A' : Mat2 → Mat2 →L[ℝ] Mat2 :=
    fun X ↦ if cohOfFn X = 0 then fderiv ℝ (dirBaseFn c₁) X else fderiv ℝ (dirTensorFn c₁ c₂) X
  have hΔ_cont : Continuous cohOfFn := continuous_symmCoherenceFn.comp symmPartCLM.continuous
  have hgoal : ContDiff ℝ 1 (dirTensorFn c₁ c₂) := by
    refine contDiff_one_iff_hasFDerivAt.2 ⟨A', ?_, ?_⟩
    · rw [continuous_iff_continuousAt]
      intro X₀
      by_cases hΔ₀ : cohOfFn X₀ = 0
      · rw [ContinuousAt]
        dsimp [A']
        rw [ite_eq_left hΔ₀]
        exact tendsto_fderiv_dirTensorFn_at_zero hc₁ hc₂ hmatch hodd₁ hodd₂ hΔ₀
      · have hOpen : {Y | cohOfFn Y ≠ 0} ∈ 𝓝 X₀ := (isOpen_ne.preimage hΔ_cont).mem_nhds hΔ₀
        have hcongr : A' =ᶠ[𝓝 X₀] fderiv ℝ (dirTensorFn c₁ c₂) := by
          filter_upwards [hOpen] with Y hY; exact ite_eq_right hY
        exact (((contDiffAt_dirTensorFn_off hc₁ hc₂ hmatch hΔ₀).fderiv_right
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt).congr hcongr.symm
    · intro X₀
      by_cases hΔ₀ : cohOfFn X₀ = 0
      · dsimp [A']
        rw [ite_eq_left hΔ₀]
        exact hasFDerivAt_dirTensorFn_at_zero hc₁ hc₂ hmatch hodd₁ hodd₂ hΔ₀
      · dsimp [A']
        rw [ite_eq_right hΔ₀]
        exact
          ((contDiffAt_dirTensorFn_off hc₁ hc₂ hmatch hΔ₀).differentiableAt (by simp)).hasFDerivAt
  have hconv : (fun M : Fin 2 → Fin 2 → ℝ ↦
      (fun i j ↦ directionTensor c₁ c₂ ((1 / 2 : ℝ) • (Matrix.of M + (Matrix.of M)ᵀ)) i j)) =
      dirTensorFn c₁ c₂ := by
    ext M i j
    change directionTensor c₁ c₂ ((1 / 2 : ℝ) • (Matrix.of M + (Matrix.of M)ᵀ)) i j =
      directionTensor c₁ c₂ (Matrix.of (symmPartFn M)) i j
    rw [← symmPartFn_eq_mat M]
  rw [hconv]
  exact hgoal

/-- **Theorem 2.1 on `{M : Fin 2 → Fin 2 → ℝ | (Matrix.of M).IsSymm}`**: `directionTensor c₁ c₂` is
`C¹` on the subspace of symmetric `2 × 2` real matrices. -/
theorem contDiffOn_one_directionTensor {c₁ c₂ : ℝ → ℝ → ℝ}
    (hc₁ : ContDiff ℝ 2 (Function.uncurry c₁))
    (hc₂ : ContDiff ℝ 2 (Function.uncurry c₂))
    (hmatch : ∀ σ : ℝ, c₁ 0 σ = c₂ 0 σ)
    (hodd₁ : ∀ σ : ℝ, deriv (fun δ ↦ c₁ δ σ) 0 = 0)
    (hodd₂ : ∀ σ : ℝ, deriv (fun δ ↦ c₂ δ σ) 0 = 0) :
    ContDiffOn ℝ 1 (fun M : Fin 2 → Fin 2 → ℝ ↦ (fun i j ↦ directionTensor c₁ c₂ (Matrix.of M) i j))
      {M : Fin 2 → Fin 2 → ℝ | (Matrix.of M).IsSymm} := by
  refine (contDiff_one_directionTensor hc₁ hc₂ hmatch hodd₁ hodd₂).contDiffOn.congr fun M hM ↦ ?_
  have hsym : (1 / 2 : ℝ) • (Matrix.of M + (Matrix.of M)ᵀ) = Matrix.of M := by
    rw [hM.eq, ← two_smul ℝ (Matrix.of M), smul_smul]
    norm_num
  rw [hsym]

/-- **Remark 2.2 (`C¹` regularity under `Δ²`-parameterization)**:
if `c₁(Δ, Σ) = h₁(Δ², Σ)` and `c₂(Δ, Σ) = h₂(Δ², Σ)` where `h₁, h₂ : ℝ → ℝ → ℝ` are `C²`
with `h₁(0, σ) = h₂(0, σ)` for all `σ`, then `M ↦ directionTensor c₁ c₂ ((1/2) • (M + Mᵀ))` is
`C¹` on `2 × 2` real matrices. -/
theorem contDiff_one_directionTensor_of_sq_param {h₁ h₂ : ℝ → ℝ → ℝ}
    (hh₁ : ContDiff ℝ 2 (Function.uncurry h₁))
    (hh₂ : ContDiff ℝ 2 (Function.uncurry h₂))
    (hmatch : ∀ σ : ℝ, h₁ 0 σ = h₂ 0 σ) :
    ContDiff ℝ 1
      (fun M : Fin 2 → Fin 2 → ℝ ↦
        (fun i j ↦ directionTensor (fun δ σ ↦ h₁ (δ ^ 2) σ) (fun δ σ ↦ h₂ (δ ^ 2) σ)
          ((1 / 2 : ℝ) • (Matrix.of M + (Matrix.of M)ᵀ)) i j)) := by
  have hsq : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (p.1 ^ 2, p.2)) :=
    (contDiff_fst.pow 2).prodMk contDiff_snd
  have hc₁ : ContDiff ℝ 2 (Function.uncurry (fun δ σ ↦ h₁ (δ ^ 2) σ)) := hh₁.comp hsq
  have hc₂ : ContDiff ℝ 2 (Function.uncurry (fun δ σ ↦ h₂ (δ ^ 2) σ)) := hh₂.comp hsq
  have hodd : ∀ (h : ℝ → ℝ → ℝ), ContDiff ℝ 2 (Function.uncurry h) →
      ∀ σ : ℝ, deriv (fun δ ↦ h (δ ^ 2) σ) 0 = 0 := by
    intro h hh σ
    have h1 : ContDiff ℝ 2 (fun u : ℝ ↦ h u σ) := hh.comp (contDiff_id.prodMk contDiff_const)
    have hd_sq : HasDerivAt (fun δ : ℝ ↦ δ ^ 2) 0 0 := by
      convert (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ)) using 1
      · ext δ; simp [sq]
      · norm_num
    have hcomp := ((h1.differentiable (by simp) (0 ^ 2)).hasDerivAt).comp (0 : ℝ) hd_sq
    simpa [Function.comp_def] using hcomp.deriv
  exact contDiff_one_directionTensor hc₁ hc₂ (fun σ ↦ by simpa using hmatch σ)
    (hodd h₁ hh₁) (hodd h₂ hh₂)

/-! ### 4. Concrete Weight Functions from Section 5.1 -/

/-- First directional weight `c₁(Δ, Σ) = 10⁻⁶ + tanh(Σ) / (1 + β₃ Δ²)` from Section 5.1
(line 483 of `arXiv:1804.09991v2`). -/
noncomputable def paperWeight₁ (β₃ Δ S : ℝ) : ℝ :=
  (10 : ℝ) ^ (-6 : ℤ) + Real.tanh S / (1 + β₃ * Δ ^ 2)

theorem paperWeight₁_def (β₃ Δ S : ℝ) :
    paperWeight₁ β₃ Δ S = (10 : ℝ) ^ (-6 : ℤ) + Real.tanh S / (1 + β₃ * Δ ^ 2) := rfl

/-- Second directional weight `c₂(Δ, Σ) = 10⁻⁶ + tanh(Σ)` from Section 5.1
(line 483 of `arXiv:1804.09991v2`). -/
noncomputable def paperWeight₂ (_Δ S : ℝ) : ℝ :=
  (10 : ℝ) ^ (-6 : ℤ) + Real.tanh S

theorem paperWeight₂_def (Δ S : ℝ) :
    paperWeight₂ Δ S = (10 : ℝ) ^ (-6 : ℤ) + Real.tanh S := rfl

theorem paperWeight₁_eq_paperWeight₂_at_zero (β₃ S : ℝ) :
    paperWeight₁ β₃ 0 S = paperWeight₂ 0 S := by
  simp [paperWeight₁, paperWeight₂]

private lemma tanh_nonneg_of_nonneg {S : ℝ} (hS : 0 ≤ S) : 0 ≤ Real.tanh S := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  have h1 : 1 ≤ Real.exp S := Real.one_le_exp hS
  have h2 : Real.exp (-S) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  exact div_nonneg (by linarith) (Real.cosh_pos S).le

/-- Uniform strict positivity `c₁(Δ, Σ) ≥ 10⁻⁶ > 0` for `β₃ ≥ 0` and `Σ ≥ 0`. -/
theorem paperWeight₁_ge_pos {β₃ Δ S : ℝ} (hβ : 0 ≤ β₃) (hS : 0 ≤ S) :
    (10 : ℝ) ^ (-6 : ℤ) ≤ paperWeight₁ β₃ Δ S := by
  dsimp [paperWeight₁]
  have htanh := tanh_nonneg_of_nonneg hS
  have hden : 0 < 1 + β₃ * Δ ^ 2 := by positivity
  linarith [div_nonneg htanh hden.le]

/-- Uniform strict positivity `c₂(Δ, Σ) ≥ 10⁻⁶ > 0` for `Σ ≥ 0`. -/
theorem paperWeight₂_ge_pos {S : ℝ} (hS : 0 ≤ S) (Δ : ℝ) :
    (10 : ℝ) ^ (-6 : ℤ) ≤ paperWeight₂ Δ S := by
  dsimp [paperWeight₂]
  linarith [tanh_nonneg_of_nonneg hS]

private lemma contDiff_tanh : ContDiff ℝ ∞ Real.tanh := by
  have heq : Real.tanh =
      fun x : ℝ ↦ (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) := by
    ext x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp
  rw [heq]
  have hexp_neg : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.exp (-x)) := Real.contDiff_exp.comp contDiff_neg
  exact (Real.contDiff_exp.sub hexp_neg).div (Real.contDiff_exp.add hexp_neg) fun x ↦ by
    linarith [Real.exp_pos x, Real.exp_pos (-x)]

/-- For the concrete Section 5.1 weight functions (`β₃ ≥ 0`), `M ↦ directionTensor` is `C¹`
on symmetric `2 × 2` real matrices (and on all `2 × 2` real matrices via symmetrization). -/
theorem contDiff_one_directionTensor_paperWeights {β₃ : ℝ} (hβ : 0 ≤ β₃) :
    ContDiff ℝ 1
      (fun M : Fin 2 → Fin 2 → ℝ ↦
        (fun i j ↦ directionTensor (paperWeight₁ β₃) paperWeight₂
          ((1 / 2 : ℝ) • (Matrix.of M + (Matrix.of M)ᵀ)) i j)) := by
  have hc₁ : ContDiff ℝ 2 (Function.uncurry (paperWeight₁ β₃)) := by
    have hden : ∀ p : ℝ × ℝ, 1 + β₃ * p.1 ^ 2 ≠ 0 := fun p ↦ by positivity
    have hcd : ContDiff ℝ ∞ (Function.uncurry (paperWeight₁ β₃)) :=
      contDiff_const.add
        ((contDiff_tanh.comp contDiff_snd).div
          (contDiff_const.add (contDiff_const.mul (contDiff_fst.pow 2))) hden)
    exact hcd.of_le (by simp)
  have hc₂ : ContDiff ℝ 2 (Function.uncurry paperWeight₂) := by
    have hcd : ContDiff ℝ ∞ (Function.uncurry paperWeight₂) :=
      contDiff_const.add (contDiff_tanh.comp contDiff_snd)
    exact hcd.of_le (by simp)
  have hodd₁ : ∀ σ : ℝ, deriv (fun δ ↦ paperWeight₁ β₃ δ σ) 0 = 0 := by
    intro σ
    have hden : ∀ δ : ℝ, 1 + β₃ * δ ^ 2 ≠ 0 := fun δ ↦ by positivity
    have hden_d : HasDerivAt (fun δ : ℝ ↦ 1 + β₃ * δ ^ 2) 0 0 := by
      have hsq : HasDerivAt (fun δ : ℝ ↦ δ ^ 2) 0 0 := by
        convert (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ)) using 1
        · ext δ; simp [sq]
        · norm_num
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hsq.const_mul β₃) using 1
      ring
    have hquot_d : HasDerivAt (fun δ : ℝ ↦ Real.tanh σ / (1 + β₃ * δ ^ 2)) 0 0 := by
      convert (hden_d.inv (hden 0)).const_mul (Real.tanh σ) using 1
      · ext δ; simp [div_eq_mul_inv]
      · ring
    have htot_d : HasDerivAt (fun δ : ℝ ↦ paperWeight₁ β₃ δ σ) 0 0 := by
      convert (hasDerivAt_const (0 : ℝ) ((10 : ℝ) ^ (-6 : ℤ))).add hquot_d using 1
      · ext δ; simp [paperWeight₁]
      · ring
    exact htot_d.deriv
  have hodd₂ : ∀ σ : ℝ, deriv (fun δ ↦ paperWeight₂ δ σ) 0 = 0 := fun σ ↦ by
    simp [paperWeight₂]
  exact contDiff_one_directionTensor hc₁ hc₂ (paperWeight₁_eq_paperWeight₂_at_zero β₃) hodd₁ hodd₂

end DirectionTensorRegularity

end Papers.arxiv_1804_09991
