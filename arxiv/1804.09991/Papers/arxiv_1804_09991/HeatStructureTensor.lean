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
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1804_09991.StructureTensorRegularity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Gaussian Heat-Kernel Structure Tensor on `L¹(ℝ²)`

This module formalizes the genuine Gaussian heat-kernel mollification `d_ρ`, its gradient
`∇ d_ρ`, the structure tensor `M_d = (∇ d_ρ ∇ d_ρ^T)_σ`, and the direction tensor
`A_d = directionTensor c₁ c₂ M_d` on `L¹(ℝ²)` (`arXiv:1804.09991v2`, Section 2.3 and Appendix A),
using only standard Lean axioms:

1. **Gaussian heat kernel (`heatKernel`, `gradHeatKernel`)**: exact Fréchet derivative, `C^∞`
   smoothness, uniform `L^∞` bounds, and `L¹(ℝ²) ∩ L²(ℝ²)` membership for `heatKernel`,
   `gradHeatKernel`, and `fderiv ℝ (gradHeatKernel ρ)`.
2. **Mollified image and gradient on `L¹(ℝ²)` (`mollifiedImage`, `mollifiedGrad`)**:
   differentiation under the integral sign (`hasFDerivAt_mollifiedImage`), uniform bound
   `‖mollifiedGrad ρ d x‖ ≤ (2 / ρ) * ‖d‖`, `C¹` spatial regularity (`contDiff_one_mollifiedGrad`),
   and the bounded linear evaluation map `mollifiedGradEvalCLM`.
3. **Structure and direction tensors (`heatStructureTensor`, `heatDirectionTensor`)**:
   symmetry, nonnegativity of trace, `C^∞` regularity of `d ↦ heatStructureTensor ρ σ d x`, and
   Theorem 2.1 (`k = 1`, `contDiff_one_heatDirectionTensor`).
4. **Genuine `L¹(ℝ²)` counterexample for `k ≥ 2` (`σ > 0`)**:
   `not_contDiffAt_two_heatDirectionTensor_sq_coherence` and
   `not_contDiff_two_mul_sub_one_heatDirectionTensor_sq_coherence`.

Spatial `C¹` regularity and compact `C¹` convergence of `heatDirectionTensor` under weak `L²`
convergence (used for Theorem 3.1) are proved in
`Papers.arxiv_1804_09991.HeatStructureTensorConvergence`.
-/

public section

namespace Papers.arxiv_1804_09991

open Filter Matrix MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace Topology

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Mat2 := Fin 2 → Fin 2 → ℝ

/-! ### 1. Gaussian Heat Kernel and Decay Bounds -/

section HeatKernel

/-- Unnormalized 2D Gaussian heat kernel `K_ρ(x) = exp(-‖x‖² / (2 ρ²))` (`master.tex:183`). -/
noncomputable def heatKernel (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-(‖x‖ ^ 2) / (2 * ρ ^ 2))

theorem heatKernel_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    heatKernel ρ x = Real.exp (-(‖x‖ ^ 2) / (2 * ρ ^ 2)) := by rw [heatKernel]

/-- Spatial gradient `∇ K_ρ(x) = -(1 / ρ²) K_ρ(x) • x` of the Gaussian heat kernel. -/
noncomputable def gradHeatKernel (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (-(1 / ρ ^ 2) * heatKernel ρ x) • x

theorem gradHeatKernel_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradHeatKernel ρ x = (-(1 / ρ ^ 2) * heatKernel ρ x) • x := by rw [gradHeatKernel]

theorem heatKernel_pos (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : 0 < heatKernel ρ x :=
  Real.exp_pos _

theorem heatKernel_le_one (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : heatKernel ρ x ≤ 1 := by
  rw [heatKernel_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)

private lemma plane_norm_sq (x : Plane) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma norm_innerSL_le (v : Plane) : ‖innerSL ℝ v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v w

private noncomputable def planeEquivProd : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma planeEquivProd_measurePreserving :
    MeasurePreserving planeEquivProd (volume : Measure Plane) (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma planeEquivProd_symm_apply (p : ℝ × ℝ) :
    planeEquivProd.symm p = !₂[p.1, p.2] := by
  ext i; fin_cases i <;> rfl

private lemma integral_plane_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) :
    ∫ x : Plane, f x = ∫ p : ℝ × ℝ, f !₂[p.1, p.2] := by
  have hmp := planeEquivProd_measurePreserving.symm
  rw [← hmp.integral_comp']
  simp_rw [planeEquivProd_symm_apply]

private lemma integrable_plane_iff_prod {E : Type*} [NormedAddCommGroup E] (f : Plane → E) :
    Integrable f (volume : Measure Plane) ↔
      Integrable (fun p : ℝ × ℝ ↦ f !₂[p.1, p.2]) (volume : Measure (ℝ × ℝ)) := by
  have hmp := planeEquivProd_measurePreserving.symm
  have h := hmp.integrable_comp_emb planeEquivProd.symm.measurableEmbedding (g := f)
  simpa [Function.comp_def, planeEquivProd_symm_apply] using h.symm

theorem integrable_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-a * ‖x‖ ^ 2))
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  rw [integrable_plane_iff_prod]
  have heq : (fun p : ℝ × ℝ ↦ Real.exp (-a * ‖(!₂[p.1, p.2] : Plane)‖ ^ 2)) =
      fun p : ℝ × ℝ ↦ Real.exp (-a * p.1 ^ 2) * Real.exp (-a * p.2 ^ 2) := by
    ext ⟨u, v⟩; rw [plane_norm_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← Real.exp_add]
    congr 1; ring
  rw [heq]; exact (integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq ha)

private lemma mul_exp_neg_sq_le_one (u : ℝ) : u * Real.exp (-u ^ 2) ≤ 1 := by
  have h1 : u ≤ Real.exp (u ^ 2) := by nlinarith [sq_nonneg (u - 1), Real.add_one_le_exp (u ^ 2)]
  calc u * Real.exp (-u ^ 2) ≤ Real.exp (u ^ 2) * Real.exp (-u ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma sq_mul_exp_neg_sq_le_one (u : ℝ) : u ^ 2 * Real.exp (-u ^ 2) ≤ 1 := by
  have h2 : u ^ 2 ≤ Real.exp (u ^ 2) := by linarith [Real.add_one_le_exp (u ^ 2)]
  calc u ^ 2 * Real.exp (-u ^ 2) ≤ Real.exp (u ^ 2) * Real.exp (-u ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Exact Fréchet derivative of `heatKernel ρ`: `D(K_ρ)(x)(v) = ⟪∇ K_ρ(x), v⟫`. -/
theorem hasFDerivAt_heatKernel {ρ : ℝ} (hρ : ρ ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (heatKernel ρ) (innerSL ℝ (gradHeatKernel ρ x)) x := by
  have hsq : HasFDerivAt (fun y : Plane ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have heq : (fun y : Plane ↦ ‖y‖ ^ 2) = fun y : Plane ↦ inner ℝ y y :=
      funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
    rw [heq]
    refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
    ext v; simp [real_inner_comm]; ring
  have harg : HasFDerivAt (fun y : Plane ↦ -(‖y‖ ^ 2) / (2 * ρ ^ 2))
      ((-(1 / ρ ^ 2)) • innerSL ℝ x) x := by
    have hfun : (fun y : Plane ↦ -(‖y‖ ^ 2) / (2 * ρ ^ 2)) =
        fun y : Plane ↦ (-(‖y‖ ^ 2)) * (2 * ρ ^ 2)⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
    rw [hfun]
    refine ((hsq.neg).mul_const (2 * ρ ^ 2)⁻¹).congr_fderiv ?_
    ext v; simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, div_eq_mul_inv]
    field_simp [hρ]
  refine ((Real.hasDerivAt_exp (-(‖x‖ ^ 2) / (2 * ρ ^ 2))).comp_hasFDerivAt x harg).congr_fderiv ?_
  ext v
  simp only [heatKernel_def, gradHeatKernel_def, smul_apply, innerSL_apply_apply, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul]; ring

theorem contDiff_heatKernel (ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (heatKernel ρ) :=
  Real.contDiff_exp.comp (((contDiff_norm_sq ℝ).neg).div_const (2 * ρ ^ 2))

theorem contDiff_gradHeatKernel (ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (gradHeatKernel ρ) :=
  (contDiff_const.mul (contDiff_heatKernel ρ)).smul contDiff_id

theorem contDiff_fderiv_gradHeatKernel (ρ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (gradHeatKernel ρ)) :=
  (contDiff_gradHeatKernel ρ).fderiv_right (by simp)

private lemma hasFDerivAt_gradHeatKernel {ρ : ℝ} (hρ : ρ ≠ 0) (x : Plane) :
    HasFDerivAt (gradHeatKernel ρ)
      (((-(1 / ρ ^ 2) * heatKernel ρ x) • ContinuousLinearMap.id ℝ Plane) +
        ((-(1 / ρ ^ 2)) • innerSL ℝ (gradHeatKernel ρ x)).smulRight x) x := by
  have h := ((hasFDerivAt_heatKernel hρ x).const_mul (-(1 / ρ ^ 2))).smul (hasFDerivAt_id x)
  refine h.congr_fderiv ?_; ext v; simp

private lemma heatKernel_split {ρ : ℝ} (hρ : 0 < ρ) (x : Plane) :
    heatKernel ρ x = Real.exp (-(‖x‖ / (2 * ρ)) ^ 2) * Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2)) := by
  rw [heatKernel_def, ← Real.exp_add]; congr 1; field_simp [hρ.ne']; ring

theorem norm_gradHeatKernel_le_exp {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradHeatKernel ρ x‖ ≤ (2 / ρ) * Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2)) := by
  rw [gradHeatKernel_def, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / ρ ^ 2), abs_of_pos (heatKernel_pos ρ x),
    heatKernel_split hρ x]
  have hmul : ‖x‖ * Real.exp (-(‖x‖ / (2 * ρ)) ^ 2) ≤ 2 * ρ := by
    have := mul_le_mul_of_nonneg_left (mul_exp_neg_sq_le_one (‖x‖ / (2 * ρ)))
      (by positivity : (0 : ℝ) ≤ 2 * ρ)
    have hlhs : 2 * ρ * (‖x‖ / (2 * ρ) * Real.exp (-(‖x‖ / (2 * ρ)) ^ 2)) =
        ‖x‖ * Real.exp (-(‖x‖ / (2 * ρ)) ^ 2) := by field_simp [hρ.ne']
    linarith
  calc 1 / ρ ^ 2 * (Real.exp (-(‖x‖ / (2 * ρ)) ^ 2) * Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2))) * ‖x‖
      = 1 / ρ ^ 2 * (‖x‖ * Real.exp (-(‖x‖ / (2 * ρ)) ^ 2)) *
          Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2)) := by ring
    _ ≤ 1 / ρ ^ 2 * (2 * ρ) * Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2)) := by gcongr
    _ = (2 / ρ) * Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2)) := by field_simp [hρ.ne']

theorem norm_gradHeatKernel_le {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradHeatKernel ρ x‖ ≤ 2 / ρ := by
  have hexp : Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))
  exact (norm_gradHeatKernel_le_exp hρ x).trans (by nlinarith [div_pos two_pos hρ])

theorem norm_fderiv_gradHeatKernel_le_exp {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (gradHeatKernel ρ) x‖ ≤ (5 / ρ ^ 2) * Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2)) := by
  rw [(hasFDerivAt_gradHeatKernel hρ.ne' x).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, gradHeatKernel_def, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul]
  have hexp1 : Real.exp (-(‖x‖ / (2 * ρ)) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _))
  have hsq : ‖x‖ ^ 2 * Real.exp (-(‖x‖ / (2 * ρ)) ^ 2) ≤ 4 * ρ ^ 2 := by
    have := mul_le_mul_of_nonneg_left (sq_mul_exp_neg_sq_le_one (‖x‖ / (2 * ρ)))
      (by positivity : (0 : ℝ) ≤ 4 * ρ ^ 2)
    have hlhs : 4 * ρ ^ 2 * ((‖x‖ / (2 * ρ)) ^ 2 * Real.exp (-(‖x‖ / (2 * ρ)) ^ 2)) =
        ‖x‖ ^ 2 * Real.exp (-(‖x‖ / (2 * ρ)) ^ 2) := by field_simp [hρ.ne']; ring
    linarith
  have h1 : ‖(-(1 / ρ ^ 2) * heatKernel ρ x) • v‖ ≤
      (1 / ρ ^ 2) * Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2)) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity),
      abs_of_pos (heatKernel_pos ρ x), heatKernel_split hρ x]
    have : Real.exp (-(‖x‖ / (2 * ρ)) ^ 2) * Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2)) ≤
        Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2)) := by
      nlinarith [Real.exp_pos (-(‖x‖ ^ 2) / (4 * ρ ^ 2))]
    gcongr
  have h2 : ‖(-(1 / ρ ^ 2) * (-(1 / ρ ^ 2) * heatKernel ρ x * inner ℝ x v)) • x‖ ≤
      (4 / ρ ^ 2) * Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2)) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hcoeff : -(1 / ρ ^ 2) * (-(1 / ρ ^ 2) * heatKernel ρ x * inner ℝ x v) =
        (1 / ρ ^ 4) * heatKernel ρ x * inner ℝ x v := by ring
    rw [hcoeff, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ρ ^ 4),
      abs_of_pos (heatKernel_pos ρ x), heatKernel_split hρ x]
    have hinner := abs_real_inner_le_norm x v
    calc 1 / ρ ^ 4 * (Real.exp (-(‖x‖ / (2 * ρ)) ^ 2) * Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2))) *
            |inner ℝ x v| * ‖x‖
        ≤ 1 / ρ ^ 4 * (Real.exp (-(‖x‖ / (2 * ρ)) ^ 2) * Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2))) *
            (‖x‖ * ‖v‖) * ‖x‖ := by gcongr
      _ = 1 / ρ ^ 4 * (‖x‖ ^ 2 * Real.exp (-(‖x‖ / (2 * ρ)) ^ 2)) *
            Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2)) * ‖v‖ := by ring
      _ ≤ 1 / ρ ^ 4 * (4 * ρ ^ 2) * Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2)) * ‖v‖ := by gcongr
      _ = (4 / ρ ^ 2) * Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2)) * ‖v‖ := by field_simp [hρ.ne']
  calc ‖(-(1 / ρ ^ 2) * heatKernel ρ x) • v +
          (-(1 / ρ ^ 2) * (-(1 / ρ ^ 2) * heatKernel ρ x * inner ℝ x v)) • x‖
      ≤ ‖(-(1 / ρ ^ 2) * heatKernel ρ x) • v‖ +
          ‖(-(1 / ρ ^ 2) * (-(1 / ρ ^ 2) * heatKernel ρ x * inner ℝ x v)) • x‖ :=
        norm_add_le _ _
    _ ≤ (1 / ρ ^ 2) * Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2)) * ‖v‖ +
          (4 / ρ ^ 2) * Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2)) * ‖v‖ := add_le_add h1 h2
    _ = (5 / ρ ^ 2) * Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2)) * ‖v‖ := by ring

theorem norm_fderiv_gradHeatKernel_le {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (gradHeatKernel ρ) x‖ ≤ 5 / ρ ^ 2 := by
  have hexp : Real.exp (-(‖x‖ ^ 2) / (4 * ρ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))
  have h5 : (0 : ℝ) < 5 / ρ ^ 2 := div_pos (by norm_num) (sq_pos_of_pos hρ)
  exact (norm_fderiv_gradHeatKernel_le_exp hρ x).trans (by nlinarith)

theorem memLp_two_of_le_exp {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf_cont : Continuous f) {C a : ℝ} (ha : 0 < a)
    (hbound : ∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2)) :
    Integrable f (volume : Measure (EuclideanSpace ℝ (Fin 2))) ∧
      MemLp f 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨((integrable_exp_neg_mul_norm_sq ha).const_mul C).mono' hf_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound), ?_⟩
  rw [memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable]
  refine ((integrable_exp_neg_mul_norm_sq (by positivity : 0 < 2 * a)).const_mul (C ^ 2)).mono'
    (hf_cont.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2
  have hexp : (C * Real.exp (-a * ‖x‖ ^ 2)) ^ 2 = C ^ 2 * Real.exp (-(2 * a) * ‖x‖ ^ 2) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  linarith

private lemma heatKernel_int_and_memLp {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (heatKernel ρ) (volume : Measure Plane) ∧
      MemLp (heatKernel ρ) 2 (volume : Measure Plane) :=
  memLp_two_of_le_exp (contDiff_heatKernel ρ).continuous (C := 1) (a := 1 / (2 * ρ ^ 2))
    (by positivity) fun x ↦ by
      rw [Real.norm_of_nonneg (heatKernel_pos ρ x).le, heatKernel_def, one_mul]
      apply le_of_eq; congr 1; ring

private lemma gradHeatKernel_int_and_memLp {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (gradHeatKernel ρ) (volume : Measure Plane) ∧
      MemLp (gradHeatKernel ρ) 2 (volume : Measure Plane) :=
  memLp_two_of_le_exp (contDiff_gradHeatKernel ρ).continuous (C := 2 / ρ) (a := 1 / (4 * ρ ^ 2))
    (by positivity) fun x ↦ by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        norm_gradHeatKernel_le_exp hρ x

private lemma fderiv_gradHeatKernel_int_and_memLp {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fderiv ℝ (gradHeatKernel ρ)) (volume : Measure Plane) ∧
      MemLp (fderiv ℝ (gradHeatKernel ρ)) 2 (volume : Measure Plane) :=
  memLp_two_of_le_exp (contDiff_fderiv_gradHeatKernel ρ).continuous (C := 5 / ρ ^ 2)
    (a := 1 / (4 * ρ ^ 2)) (by positivity) fun x ↦ by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        norm_fderiv_gradHeatKernel_le_exp hρ x

theorem integrable_heatKernel {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (heatKernel ρ) (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (heatKernel_int_and_memLp hρ).1

theorem memLp_two_heatKernel {ρ : ℝ} (hρ : 0 < ρ) :
    MemLp (heatKernel ρ) 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (heatKernel_int_and_memLp hρ).2

theorem integrable_gradHeatKernel {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (gradHeatKernel ρ) (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (gradHeatKernel_int_and_memLp hρ).1

theorem memLp_two_gradHeatKernel {ρ : ℝ} (hρ : 0 < ρ) :
    MemLp (gradHeatKernel ρ) 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (gradHeatKernel_int_and_memLp hρ).2

theorem integrable_fderiv_gradHeatKernel {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fderiv ℝ (gradHeatKernel ρ)) (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (fderiv_gradHeatKernel_int_and_memLp hρ).1

theorem memLp_two_fderiv_gradHeatKernel {ρ : ℝ} (hρ : 0 < ρ) :
    MemLp (fderiv ℝ (gradHeatKernel ρ)) 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (fderiv_gradHeatKernel_int_and_memLp hρ).2

end HeatKernel

/-! ### 2. Mollified Image `d_ρ` and Gradient `∇ d_ρ` on `L¹(ℝ²)` -/

section MollifiedImage

/-- Gaussian-mollified image `d_ρ(x) = ∫ d(y) K_ρ(x - y) dy` for `d ∈ L¹(ℝ²)`. -/
noncomputable def mollifiedImage (ρ : ℝ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ y, (d : EuclideanSpace ℝ (Fin 2) → ℝ) y * heatKernel ρ (x - y)

theorem mollifiedImage_def (ρ : ℝ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    mollifiedImage ρ d x =
      ∫ y, (d : EuclideanSpace ℝ (Fin 2) → ℝ) y * heatKernel ρ (x - y) := by
  rw [mollifiedImage]

/-- Gradient `∇ d_ρ(x) = ∫ d(y) • ∇ K_ρ(x - y) dy` of the mollified image `d_ρ`. -/
noncomputable def mollifiedGrad (ρ : ℝ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∫ y, (d : EuclideanSpace ℝ (Fin 2) → ℝ) y • gradHeatKernel ρ (x - y)

theorem mollifiedGrad_def (ρ : ℝ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    mollifiedGrad ρ d x =
      ∫ y, (d : EuclideanSpace ℝ (Fin 2) → ℝ) y • gradHeatKernel ρ (x - y) := by
  rw [mollifiedGrad]

private lemma integrable_lp1 (d : Lp ℝ 1 (volume : Measure Plane)) :
    Integrable (d : Plane → ℝ) (volume : Measure Plane) :=
  memLp_one_iff_integrable.1 (Lp.memLp d)

private lemma integrable_mollifiedImage_integrand (ρ : ℝ)
    (d : Lp ℝ 1 (volume : Measure Plane)) (x : Plane) :
    Integrable (fun y : Plane ↦ (d : Plane → ℝ) y * heatKernel ρ (x - y)) :=
  (integrable_lp1 d).norm.mono'
    ((Lp.aestronglyMeasurable d).mul
      ((contDiff_heatKernel ρ).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ by
      rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos ρ _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (heatKernel_le_one ρ _))

theorem integrable_mollifiedGrad_integrand {ρ : ℝ} (hρ : 0 < ρ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (d : EuclideanSpace ℝ (Fin 2) → ℝ) y • gradHeatKernel ρ (x - y)) :=
  ((integrable_lp1 d).norm.mul_const (2 / ρ)).mono'
    ((Lp.aestronglyMeasurable d).smul
      ((contDiff_gradHeatKernel ρ).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_gradHeatKernel_le hρ _) (norm_nonneg _))

/-- Differentiation under the integral sign: `mollifiedGrad ρ d x` is genuinely the Fréchet
gradient `∇ d_ρ(x)` of `mollifiedImage ρ d`. -/
theorem hasFDerivAt_mollifiedImage {ρ : ℝ} (hρ : 0 < ρ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (mollifiedImage ρ d) (innerSL ℝ (mollifiedGrad ρ d x)) x := by
  let F : Plane → Plane → ℝ := fun z y ↦ (d : Plane → ℝ) y * heatKernel ρ (z - y)
  let F' : Plane → Plane → Plane →L[ℝ] ℝ :=
    fun z y ↦ (d : Plane → ℝ) y • innerSL ℝ (gradHeatKernel ρ (z - y))
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds x zero_lt_one)
    (Filter.Eventually.of_forall fun z ↦
      (integrable_mollifiedImage_integrand ρ d z).aestronglyMeasurable)
    (integrable_mollifiedImage_integrand ρ d x)
    ((Lp.aestronglyMeasurable d).smul
      ((innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).continuous.comp
        ((contDiff_gradHeatKernel ρ).continuous.comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y z _ ↦ by
      dsimp [F']; rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        ((norm_innerSL_le _).trans (norm_gradHeatKernel_le hρ _)) (norm_nonneg _))
    ((integrable_lp1 d).norm.mul_const (2 / ρ))
    (Filter.Eventually.of_forall fun y z _ ↦ by
      have hcomp := (hasFDerivAt_heatKernel hρ.ne' (z - y)).comp z ((hasFDerivAt_id z).sub_const y)
      simpa [F, F'] using hcomp.const_mul ((d : Plane → ℝ) y))
  have heq : (∫ y : Plane, F' x y) = innerSL ℝ (mollifiedGrad ρ d x) := by
    rw [mollifiedGrad_def]
    rw [← ContinuousLinearMap.integral_comp_comm (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ)
      (integrable_mollifiedGrad_integrand hρ d x)]
    congr 1; funext y
    exact (map_smul (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ) ((d : Plane → ℝ) y) _).symm
  rw [heq] at hres; exact hres

/-- Uniform pointwise bound `‖∇ d_ρ(x)‖ ≤ (2 / ρ) ‖d‖_{L¹}` independent of `x ∈ ℝ²`. -/
theorem norm_mollifiedGrad_le {ρ : ℝ} (hρ : 0 < ρ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖mollifiedGrad ρ d x‖ ≤ (2 / ρ) * ‖d‖ := by
  rw [mollifiedGrad_def]
  calc ‖∫ y : Plane, (d : Plane → ℝ) y • gradHeatKernel ρ (x - y)‖
      ≤ ∫ y : Plane, ‖(d : Plane → ℝ) y • gradHeatKernel ρ (x - y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : Plane, (2 / ρ) * ‖(d : Plane → ℝ) y‖ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_lp1 d).norm.const_mul (2 / ρ)) (Filter.Eventually.of_forall fun y ↦ by
            dsimp only; rw [norm_smul, mul_comm]
            exact mul_le_mul_of_nonneg_right (norm_gradHeatKernel_le hρ _) (norm_nonneg _))
    _ = (2 / ρ) * ∫ y : Plane, ‖(d : Plane → ℝ) y‖ := integral_const_mul _ _
    _ = (2 / ρ) * ‖d‖ := by rw [← L1.norm_eq_integral_norm]

theorem mollifiedGrad_add {ρ : ℝ} (hρ : 0 < ρ)
    (d₁ d₂ : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    mollifiedGrad ρ (d₁ + d₂) x = mollifiedGrad ρ d₁ x + mollifiedGrad ρ d₂ x := by
  rw [mollifiedGrad_def, mollifiedGrad_def, mollifiedGrad_def,
    ← integral_add (integrable_mollifiedGrad_integrand hρ d₁ x)
      (integrable_mollifiedGrad_integrand hρ d₂ x)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add d₁ d₂] with y hy
  simp only [hy, Pi.add_apply, add_smul]

theorem mollifiedGrad_smul {ρ : ℝ} (_hρ : 0 < ρ) (c : ℝ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    mollifiedGrad ρ (c • d) x = c • mollifiedGrad ρ d x := by
  rw [mollifiedGrad_def, mollifiedGrad_def, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c d] with y hy
  simp only [hy, Pi.smul_apply, smul_eq_mul, mul_smul]

/-- Evaluation of `∇ d_ρ(x)` as a continuous linear map `L¹(ℝ²) →L[ℝ] ℝ²`. -/
noncomputable def mollifiedGradEvalCLM {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun d ↦ mollifiedGrad ρ d x
      map_add' := fun d₁ d₂ ↦ mollifiedGrad_add hρ d₁ d₂ x
      map_smul' := fun c d ↦ mollifiedGrad_smul hρ c d x }
    (2 / ρ) (fun d ↦ norm_mollifiedGrad_le hρ d x)

@[simp]
theorem mollifiedGradEvalCLM_apply {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin 2))
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    mollifiedGradEvalCLM hρ x d = mollifiedGrad ρ d x := by
  rw [mollifiedGradEvalCLM]; rfl

theorem norm_mollifiedGradEvalCLM_le {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖mollifiedGradEvalCLM hρ x‖ ≤ 2 / ρ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem hasFDerivAt_mollifiedGrad {ρ : ℝ} (hρ : 0 < ρ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (mollifiedGrad ρ d)
      (∫ y : EuclideanSpace ℝ (Fin 2),
        (d : EuclideanSpace ℝ (Fin 2) → ℝ) y • fderiv ℝ (gradHeatKernel ρ) (x - y)) x := by
  let F : Plane → Plane → Plane := fun z y ↦ (d : Plane → ℝ) y • gradHeatKernel ρ (z - y)
  let F' : Plane → Plane → Plane →L[ℝ] Plane :=
    fun z y ↦ (d : Plane → ℝ) y • fderiv ℝ (gradHeatKernel ρ) (z - y)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds x zero_lt_one)
    (Filter.Eventually.of_forall fun z ↦
      (integrable_mollifiedGrad_integrand hρ d z).aestronglyMeasurable)
    (integrable_mollifiedGrad_integrand hρ d x)
    ((Lp.aestronglyMeasurable d).smul
      ((contDiff_fderiv_gradHeatKernel ρ).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y z _ ↦ by
      dsimp [F']; rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_fderiv_gradHeatKernel_le hρ _) (norm_nonneg _))
    ((integrable_lp1 d).norm.mul_const (5 / ρ ^ 2))
    (Filter.Eventually.of_forall fun y z _ ↦ by
      have hgrad : HasFDerivAt (gradHeatKernel ρ) (fderiv ℝ (gradHeatKernel ρ) (z - y)) (z - y) :=
        ((contDiff_gradHeatKernel ρ).differentiable (by simp) (z - y)).hasFDerivAt
      have hsub : HasFDerivAt (fun w : Plane ↦ w - y) (ContinuousLinearMap.id ℝ Plane) z :=
        (hasFDerivAt_id z).sub_const y
      have hcomp := (hgrad.comp z hsub).const_smul ((d : Plane → ℝ) y)
      exact hcomp.congr_fderiv (by simp [F']))

theorem contDiff_one_mollifiedGrad {ρ : ℝ} (hρ : 0 < ρ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ContDiff ℝ 1 (mollifiedGrad ρ d) := by
  refine contDiff_one_iff_hasFDerivAt.2
    ⟨fun x ↦ ∫ y : Plane, (d : Plane → ℝ) y • fderiv ℝ (gradHeatKernel ρ) (x - y), ?_,
      hasFDerivAt_mollifiedGrad hρ d⟩
  refine continuous_of_dominated
    (bound := fun y : Plane ↦ ‖(d : Plane → ℝ) y‖ * (5 / ρ ^ 2))
    (fun x ↦ (Lp.aestronglyMeasurable d).smul
      ((contDiff_fderiv_gradHeatKernel ρ).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun _ ↦ Filter.Eventually.of_forall fun y ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_fderiv_gradHeatKernel_le hρ _) (norm_nonneg _))
    ((integrable_lp1 d).norm.mul_const (5 / ρ ^ 2))
    (Filter.Eventually.of_forall fun y ↦
      ((contDiff_fderiv_gradHeatKernel ρ).continuous.comp
        (continuous_id.sub continuous_const)).const_smul ((d : Plane → ℝ) y))

end MollifiedImage

/-! ### 3. Structure Tensor `M_d`, Direction Tensor `A_d`, and Theorem 2.1 (`k = 1`) -/

section HeatStructureTensor

/-- Genuine Gaussian structure tensor `M_d(x) = (∇ d_ρ ∇ d_ρ^T)_σ(x)` (`master.tex:182`). -/
noncomputable def heatStructureTensor (ρ σ : ℝ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  if σ = 0 then vecOuter (mollifiedGrad ρ d x)
  else Matrix.of fun i j ↦
    ∫ y, heatKernel σ (x - y) *
      ((mollifiedGrad ρ d y).ofLp i * (mollifiedGrad ρ d y).ofLp j)

theorem heatStructureTensor_def (ρ σ : ℝ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    heatStructureTensor ρ σ d x =
      if σ = 0 then vecOuter (mollifiedGrad ρ d x)
      else Matrix.of fun i j ↦
        ∫ y, heatKernel σ (x - y) *
          ((mollifiedGrad ρ d y).ofLp i * (mollifiedGrad ρ d y).ofLp j) := by
  rw [heatStructureTensor]

/-- Direction tensor `A_d(x) = directionTensor c₁ c₂ (M_d(x))` (`master.tex:188`). -/
noncomputable def heatDirectionTensor (c₁ c₂ : ℝ → ℝ → ℝ) (ρ σ : ℝ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  directionTensor c₁ c₂ (heatStructureTensor ρ σ d x)

theorem heatDirectionTensor_def (c₁ c₂ : ℝ → ℝ → ℝ) (ρ σ : ℝ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    heatDirectionTensor c₁ c₂ ρ σ d x =
      directionTensor c₁ c₂ (heatStructureTensor ρ σ d x) := by
  rw [heatDirectionTensor]

theorem heatStructureTensor_isSymm (ρ σ : ℝ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (heatStructureTensor ρ σ d x).IsSymm := by
  ext i j; rw [heatStructureTensor_def]; split_ifs
  · simp [vecOuter_apply, mul_comm]
  · simp only [Matrix.transpose_apply, Matrix.of_apply]; congr 1; ext y; ring

theorem symmTrace_heatStructureTensor_nonneg (ρ : ℝ) {σ : ℝ} (_hσ : 0 ≤ σ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ symmTrace (heatStructureTensor ρ σ d x) := by
  refine symmTrace_nonneg_of_diag_nonneg ?_ ?_ <;>
  · rw [heatStructureTensor_def]; split_ifs
    · simp only [vecOuter_apply]; exact mul_self_nonneg _
    · simp only [Matrix.of_apply]
      exact integral_nonneg fun y ↦ mul_nonneg (heatKernel_pos σ _).le (mul_self_nonneg _)

theorem heatDirectionTensor_isSymm (c₁ c₂ : ℝ → ℝ → ℝ) (ρ σ : ℝ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (heatDirectionTensor c₁ c₂ ρ σ d x).IsSymm := by
  ext i j; simp [heatDirectionTensor_def, directionTensor_def, vecOuter_apply, mul_comm]

private lemma symm_half_add_transpose {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    (1 / 2 : ℝ) • (M + Mᵀ) = M := by
  rw [hM.eq, ← two_smul ℝ M, smul_smul]; norm_num

theorem integrable_heatStructureTensor_bilinear {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (d₁ d₂ : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      heatKernel σ (x - y) * ((mollifiedGrad ρ d₁ y).ofLp i * (mollifiedGrad ρ d₂ y).ofLp j)) := by
  have h1 : Continuous (fun y : Plane ↦ heatKernel σ (x - y)) :=
    (contDiff_heatKernel σ).continuous.comp (continuous_const.sub continuous_id)
  have h2 : Continuous (fun y : Plane ↦ (mollifiedGrad ρ d₁ y).ofLp i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp
      (contDiff_one_mollifiedGrad hρ d₁).continuous
  have h3 : Continuous (fun y : Plane ↦ (mollifiedGrad ρ d₂ y).ofLp j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).comp
      (contDiff_one_mollifiedGrad hρ d₂).continuous
  refine (((integrable_heatKernel hσ).comp_sub_left x).mul_const
    (((2 / ρ) * ‖d₁‖) * ((2 / ρ) * ‖d₂‖))).mono' (h1.mul (h2.mul h3)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (heatKernel_pos σ _).le]
  have hi : ‖(mollifiedGrad ρ d₁ y).ofLp i‖ ≤ (2 / ρ) * ‖d₁‖ :=
    (PiLp.norm_apply_le _ i).trans (norm_mollifiedGrad_le hρ d₁ y)
  have hj : ‖(mollifiedGrad ρ d₂ y).ofLp j‖ ≤ (2 / ρ) * ‖d₂‖ :=
    (PiLp.norm_apply_le _ j).trans (norm_mollifiedGrad_le hρ d₂ y)
  exact mul_le_mul_of_nonneg_left (mul_le_mul hi hj (norm_nonneg _) (by positivity))
    (heatKernel_pos σ _).le

/-- Smoothness (`C^∞`) of the map `d ↦ heatStructureTensor ρ σ d x` on `L¹(ℝ²)`
for `ρ > 0, σ ≥ 0`. -/
theorem contDiff_top_heatStructureTensor_eval {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 ≤ σ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ↦
        (fun i j ↦ heatStructureTensor ρ σ d x i j)) := by
  rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro j
  by_cases hσ0 : σ = 0
  · have heq : (fun d : Lp ℝ 1 (volume : Measure Plane) ↦ heatStructureTensor ρ σ d x i j) =
        fun d ↦ (mollifiedGradEvalCLM hρ x d).ofLp i * (mollifiedGradEvalCLM hρ x d).ofLp j := by
      ext d; simp [heatStructureTensor_def, hσ0, vecOuter_apply]
    rw [heq]
    have hpi : ∀ k : Fin 2, ContDiff ℝ (⊤ : ℕ∞)
        (fun d : Lp ℝ 1 (volume : Measure Plane) ↦ (mollifiedGradEvalCLM hρ x d).ofLp k) :=
      fun k ↦ (EuclideanSpace.proj k).contDiff.comp (mollifiedGradEvalCLM hρ x).contDiff
    exact (hpi i).mul (hpi j)
  · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
    let B : Lp ℝ 1 (volume : Measure Plane) × Lp ℝ 1 (volume : Measure Plane) → ℝ :=
      fun p ↦ ∫ y, heatKernel σ (x - y) *
        ((mollifiedGrad ρ p.1 y).ofLp i * (mollifiedGrad ρ p.2 y).ofLp j)
    have hB : IsBoundedBilinearMap ℝ B :=
      { add_left := fun d₁ d₂ d₃ ↦ by
          dsimp [B]
          rw [← integral_add (integrable_heatStructureTensor_bilinear hρ hσ_pos d₁ d₃ x i j)
            (integrable_heatStructureTensor_bilinear hρ hσ_pos d₂ d₃ x i j)]
          congr 1; ext y; rw [mollifiedGrad_add hρ d₁ d₂ y]; simp; ring
        smul_left := fun c d₁ d₂ ↦ by
          dsimp [B]; rw [← integral_const_mul]
          congr 1; ext y; rw [mollifiedGrad_smul hρ c d₁ y]; simp; ring
        add_right := fun d₁ d₂ d₃ ↦ by
          dsimp [B]
          rw [← integral_add (integrable_heatStructureTensor_bilinear hρ hσ_pos d₁ d₂ x i j)
            (integrable_heatStructureTensor_bilinear hρ hσ_pos d₁ d₃ x i j)]
          congr 1; ext y; rw [mollifiedGrad_add hρ d₂ d₃ y]; simp; ring
        smul_right := fun c d₁ d₂ ↦ by
          dsimp [B]; rw [← integral_const_mul]
          congr 1; ext y; rw [mollifiedGrad_smul hρ c d₂ y]; simp; ring
        bound := by
          let C := (∫ z : Plane, heatKernel σ z) * (2 / ρ) ^ 2 + 1
          have hI_nonneg : 0 ≤ ∫ z : Plane, heatKernel σ z :=
            integral_nonneg fun z ↦ (heatKernel_pos σ z).le
          refine ⟨C, by positivity, fun d₁ d₂ ↦ ?_⟩
          dsimp [B]
          have htr : ∫ y : Plane, heatKernel σ (x - y) = ∫ z : Plane, heatKernel σ z :=
            MeasureTheory.integral_sub_left_eq_self (heatKernel σ) volume x
          calc ‖∫ y : Plane, heatKernel σ (x - y) *
                  ((mollifiedGrad ρ d₁ y).ofLp i * (mollifiedGrad ρ d₂ y).ofLp j)‖
              ≤ ∫ y : Plane, ‖heatKernel σ (x - y) *
                  ((mollifiedGrad ρ d₁ y).ofLp i * (mollifiedGrad ρ d₂ y).ofLp j)‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ y : Plane, heatKernel σ (x - y) * (((2 / ρ) * ‖d₁‖) * ((2 / ρ) * ‖d₂‖)) :=
                integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                  (((integrable_heatKernel hσ_pos).comp_sub_left x).mul_const _)
                  (Filter.Eventually.of_forall fun y ↦ by
                    dsimp only; rw [norm_mul, norm_mul, Real.norm_of_nonneg (heatKernel_pos σ _).le]
                    have hi := (PiLp.norm_apply_le _ i).trans (norm_mollifiedGrad_le hρ d₁ y)
                    have hj := (PiLp.norm_apply_le _ j).trans (norm_mollifiedGrad_le hρ d₂ y)
                    exact mul_le_mul_of_nonneg_left
                      (mul_le_mul hi hj (norm_nonneg _) (by positivity)) (heatKernel_pos σ _).le)
            _ = (∫ z : Plane, heatKernel σ z) * (2 / ρ) ^ 2 * ‖d₁‖ * ‖d₂‖ := by
                rw [integral_mul_const, htr]; ring
            _ ≤ C * ‖d₁‖ * ‖d₂‖ := by
                have : (∫ z : Plane, heatKernel σ z) * (2 / ρ) ^ 2 ≤ C := by dsimp [C]; linarith
                gcongr }
    have heq : (fun d : Lp ℝ 1 (volume : Measure Plane) ↦ heatStructureTensor ρ σ d x i j) =
        fun d ↦ B (d, d) := by ext d; simp [B, heatStructureTensor_def, hσ0]
    rw [heq]; exact (hB.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.prodMk contDiff_id)

/-- **Theorem 2.1 (`k = 1`, `master.tex:205-213, 570-617`)**: for `ρ > 0`, `σ ≥ 0`, any `x ∈ ℝ²`,
and `C²` weights `c₁, c₂` satisfying `c₁(0, S) = c₂(0, S)` and `∂_Δ c₁(0, S) = ∂_Δ c₂(0, S) = 0`,
the genuine direction tensor map `d ↦ A_d(x)` is `C¹` on `L¹(ℝ²)`. -/
theorem contDiff_one_heatDirectionTensor {c₁ c₂ : ℝ → ℝ → ℝ} {ρ σ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 ≤ σ) (x : EuclideanSpace ℝ (Fin 2))
    (hc₁ : ContDiff ℝ 2 (Function.uncurry c₁))
    (hc₂ : ContDiff ℝ 2 (Function.uncurry c₂))
    (hmatch : ∀ S : ℝ, c₁ 0 S = c₂ 0 S)
    (hodd₁ : ∀ S : ℝ, deriv (fun δ ↦ c₁ δ S) 0 = 0)
    (hodd₂ : ∀ S : ℝ, deriv (fun δ ↦ c₂ δ S) 0 = 0) :
    ContDiff ℝ 1
      (fun d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ↦
        (fun i j ↦ heatDirectionTensor c₁ c₂ ρ σ d x i j)) := by
  have hcomp := (contDiff_one_directionTensor hc₁ hc₂ hmatch hodd₁ hodd₂).comp
    ((contDiff_top_heatStructureTensor_eval hρ hσ x).of_le (by simp))
  have heq :
      ((fun M : Mat2 ↦ fun i j ↦
        directionTensor c₁ c₂ ((1 / 2 : ℝ) • (Matrix.of M + (Matrix.of M)ᵀ)) i j) ∘
        fun d : Lp ℝ 1 (volume : Measure Plane) ↦ fun i j ↦ heatStructureTensor ρ σ d x i j) =
      fun d ↦ fun i j ↦ heatDirectionTensor c₁ c₂ ρ σ d x i j := by
    ext d i j
    simp only [Function.comp_apply, heatDirectionTensor_def]
    have hof : Matrix.of (fun a b ↦ heatStructureTensor ρ σ d x a b) =
        heatStructureTensor ρ σ d x := rfl
    rw [hof, symm_half_add_transpose (heatStructureTensor_isSymm ρ σ d x)]
  rwa [heq] at hcomp

end HeatStructureTensor

/-! ### 4. Genuine `L¹(ℝ²)` Counterexample to Theorem 2.1 for `k ≥ 2` (`σ > 0`) -/

section CounterexampleKGeTwo

private noncomputable def gauss1D (v t : ℝ) : ℝ :=
  Real.exp (-(t ^ 2) / (2 * v))

private lemma gauss1D_neg (v t : ℝ) : gauss1D v (-t) = gauss1D v t := by
  simp [gauss1D]

private lemma integrable_gauss1D {v : ℝ} (hv : 0 < v) :
    Integrable (gauss1D v) (volume : Measure ℝ) := by
  have heq : gauss1D v = fun t : ℝ ↦ Real.exp (-(1 / (2 * v)) * t ^ 2) := by
    ext t; simp only [gauss1D]; congr 1; ring
  rw [heq]; exact integrable_exp_neg_mul_sq (by positivity)

private lemma integral_odd_eq_zero {f : ℝ → ℝ} (hf : ∀ t, f (-t) = -f t) :
    ∫ t : ℝ, f t = 0 := by
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have h1 : ∫ t : ℝ, f (-t) = ∫ t : ℝ, f t := hmp.integral_comp' (g := f)
  have h2 : ∫ t : ℝ, f (-t) = -(∫ t : ℝ, f t) := by
    simp_rw [hf]; exact integral_neg f
  linarith

private lemma integrable_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ t * Real.exp (-a * t ^ 2)) (volume : Measure ℝ) := by
  have ha2 : 0 < a / 2 := by linarith
  have hs : 0 < Real.sqrt (a / 2) := Real.sqrt_pos.2 ha2
  have hcont : Continuous (fun t : ℝ ↦ t * Real.exp (-a * t ^ 2)) :=
    continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  refine ((integrable_exp_neg_mul_sq ha2).const_mul (1 / Real.sqrt (a / 2))).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hsplit : Real.exp (-a * t ^ 2) =
      Real.exp (-(Real.sqrt (a / 2) * |t|) ^ 2) * Real.exp (-(a / 2) * t ^ 2) := by
    rw [← Real.exp_add, mul_pow, Real.sq_sqrt ha2.le, sq_abs]; congr 1; ring
  have hle := mul_exp_neg_sq_le_one (Real.sqrt (a / 2) * |t|)
  rw [hsplit]
  calc |t| * (Real.exp (-(Real.sqrt (a / 2) * |t|) ^ 2) * Real.exp (-(a / 2) * t ^ 2))
      = (1 / Real.sqrt (a / 2)) *
          (Real.sqrt (a / 2) * |t| * Real.exp (-(Real.sqrt (a / 2) * |t|) ^ 2)) *
          Real.exp (-(a / 2) * t ^ 2) := by field_simp [hs.ne']
    _ ≤ (1 / Real.sqrt (a / 2)) * 1 * Real.exp (-(a / 2) * t ^ 2) := by gcongr
    _ = (1 / Real.sqrt (a / 2)) * Real.exp (-(a / 2) * t ^ 2) := by ring

private lemma integrable_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-a * t ^ 2)) (volume : Measure ℝ) := by
  have ha2 : 0 < a / 2 := by linarith
  have hcont : Continuous (fun t : ℝ ↦ t ^ 2 * Real.exp (-a * t ^ 2)) :=
    (continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  refine ((integrable_exp_neg_mul_sq ha2).const_mul (2 / a)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsplit : Real.exp (-a * t ^ 2) =
      Real.exp (-(Real.sqrt (a / 2) * t) ^ 2) * Real.exp (-(a / 2) * t ^ 2) := by
    rw [← Real.exp_add, mul_pow, Real.sq_sqrt ha2.le]; congr 1; ring
  have hle := sq_mul_exp_neg_sq_le_one (Real.sqrt (a / 2) * t)
  rw [hsplit]
  calc t ^ 2 * (Real.exp (-(Real.sqrt (a / 2) * t) ^ 2) * Real.exp (-(a / 2) * t ^ 2))
      = (2 / a) * ((Real.sqrt (a / 2) * t) ^ 2 * Real.exp (-(Real.sqrt (a / 2) * t) ^ 2)) *
          Real.exp (-(a / 2) * t ^ 2) := by
        rw [mul_pow, Real.sq_sqrt ha2.le]; field_simp [ha.ne']
    _ ≤ (2 / a) * 1 * Real.exp (-(a / 2) * t ^ 2) := by gcongr
    _ = (2 / a) * Real.exp (-(a / 2) * t ^ 2) := by ring

private lemma tendsto_mul_exp_neg_mul_sq_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ t * Real.exp (-a * t ^ 2)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun t : ℝ ↦ (a * t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop ha)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact mul_nonneg ht.le (Real.exp_pos _).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1 : a * t ^ 2 ≤ Real.exp (a * t ^ 2) := by linarith [Real.add_one_le_exp (a * t ^ 2)]
    have h2 : Real.exp (-a * t ^ 2) ≤ (a * t ^ 2)⁻¹ := by
      have : -a * t ^ 2 = -(a * t ^ 2) := by ring
      rw [this, Real.exp_neg]
      exact inv_anti₀ (by positivity) h1
    calc t * Real.exp (-a * t ^ 2) ≤ t * (a * t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left h2 ht.le
      _ = (a * t)⁻¹ := by field_simp [ha.ne', ht.ne']

private lemma tendsto_mul_exp_neg_mul_sq_atBot {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ t * Real.exp (-a * t ^ 2)) atBot (𝓝 0) := by
  have h := ((tendsto_mul_exp_neg_mul_sq_atTop ha).comp tendsto_neg_atBot_atTop).neg
  simpa [Function.comp_def] using h

private lemma integral_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-a * t ^ 2) =
      (1 / (2 * a)) * ∫ t : ℝ, Real.exp (-a * t ^ 2) := by
  let F : ℝ → ℝ := fun t ↦ -(1 / (2 * a)) * (t * Real.exp (-a * t ^ 2))
  let f' : ℝ → ℝ := fun t ↦
    t ^ 2 * Real.exp (-a * t ^ 2) - (1 / (2 * a)) * Real.exp (-a * t ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt F (f' t) t := fun t ↦ by
    have harg : HasDerivAt (fun u : ℝ ↦ -a * u ^ 2) (-a * (2 * t)) t := by
      simpa [mul_assoc] using (hasDerivAt_pow 2 t).const_mul (-a)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * u ^ 2))
        (Real.exp (-a * t ^ 2) * (-a * (2 * t))) t :=
      (Real.hasDerivAt_exp _).comp t harg
    have hmul := (hasDerivAt_id t).mul hexp
    refine (hmul.const_mul (-(1 / (2 * a)))).congr_deriv ?_
    dsimp [f']; field_simp [ha.ne']; ring
  have hf'_int : Integrable f' (volume : Measure ℝ) :=
    (integrable_sq_mul_exp_neg_mul_sq ha).sub ((integrable_exp_neg_mul_sq ha).const_mul _)
  have hbot : Tendsto F atBot (𝓝 0) := by
    simpa [F] using (tendsto_mul_exp_neg_mul_sq_atBot ha).const_mul (-(1 / (2 * a)))
  have htop : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (tendsto_mul_exp_neg_mul_sq_atTop ha).const_mul (-(1 / (2 * a)))
  have hzero : ∫ t : ℝ, f' t = 0 := by
    simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hf'_int hbot htop
  have hsub := integral_sub (integrable_sq_mul_exp_neg_mul_sq ha)
    ((integrable_exp_neg_mul_sq ha).const_mul (1 / (2 * a)))
  rw [integral_const_mul] at hsub
  change (∫ t : ℝ, t ^ 2 * Real.exp (-a * t ^ 2) - (1 / (2 * a)) * Real.exp (-a * t ^ 2)) = 0
    at hzero
  linarith

private lemma gauss1D_conv_split {r v : ℝ} (hr : 0 < r) (hv : 0 < v) (x u : ℝ) :
    gauss1D v u * gauss1D r (x - u) =
      Real.exp (-((r + v) / (2 * r * v)) * (u - v / (r + v) * x) ^ 2) * gauss1D (r + v) x := by
  have hrv : r + v ≠ 0 := by linarith
  simp only [gauss1D, ← Real.exp_add]
  congr 1; field_simp [hr.ne', hv.ne', hrv]; ring

private lemma integral_gauss1D_conv {r v : ℝ} (hr : 0 < r) (hv : 0 < v) (x : ℝ) :
    ∫ u : ℝ, gauss1D v u * gauss1D r (x - u) =
      Real.sqrt (2 * Real.pi * r * v / (r + v)) * gauss1D (r + v) x := by
  let c : ℝ := (r + v) / (2 * r * v)
  let μ : ℝ := v / (r + v) * x
  have hc : 0 < c := by positivity
  have h1 : ∀ u : ℝ, gauss1D v u * gauss1D r (x - u) =
      Real.exp (-c * (u - μ) ^ 2) * gauss1D (r + v) x := gauss1D_conv_split hr hv x
  simp_rw [h1, integral_mul_const]
  have htr : ∫ u : ℝ, Real.exp (-c * (u - μ) ^ 2) = ∫ w : ℝ, Real.exp (-c * w ^ 2) :=
    MeasureTheory.integral_sub_right_eq_self (fun w : ℝ ↦ Real.exp (-c * w ^ 2)) μ
  rw [htr, integral_gaussian c]
  have hpi : Real.pi / c = 2 * Real.pi * r * v / (r + v) := by
    have hrv : r + v ≠ 0 := by linarith
    dsimp [c]; field_simp [hr.ne', hv.ne', hrv]
  rw [hpi]

private lemma integral_grad_gauss1D_conv {r v : ℝ} (hr : 0 < r) (hv : 0 < v) (x : ℝ) :
    ∫ u : ℝ, gauss1D v u * (-(1 / r) * (x - u) * gauss1D r (x - u)) =
      -(1 / (r + v)) * x * Real.sqrt (2 * Real.pi * r * v / (r + v)) * gauss1D (r + v) x := by
  let c : ℝ := (r + v) / (2 * r * v)
  let μ : ℝ := v / (r + v) * x
  have hc : 0 < c := by positivity
  have hrv : r + v ≠ 0 := by linarith
  have hdecomp : ∀ u : ℝ,
      gauss1D v u * (-(1 / r) * (x - u) * gauss1D r (x - u)) =
        (-(1 / (r + v)) * x * gauss1D (r + v) x) * Real.exp (-c * (u - μ) ^ 2) +
        ((1 / r) * gauss1D (r + v) x) * ((u - μ) * Real.exp (-c * (u - μ) ^ 2)) := by
    intro u
    have hsp := gauss1D_conv_split hr hv x u
    have hlin : -(1 / r) * (x - u) = -(1 / (r + v)) * x + (1 / r) * (u - μ) := by
      dsimp [μ]; field_simp [hr.ne', hrv]; ring
    calc gauss1D v u * (-(1 / r) * (x - u) * gauss1D r (x - u))
        = -(1 / r) * (x - u) * (gauss1D v u * gauss1D r (x - u)) := by ring
      _ = (-(1 / (r + v)) * x + (1 / r) * (u - μ)) *
            (Real.exp (-c * (u - μ) ^ 2) * gauss1D (r + v) x) := by rw [hlin, hsp]
      _ = _ := by ring
  have hint1 : Integrable (fun u : ℝ ↦
      (-(1 / (r + v)) * x * gauss1D (r + v) x) * Real.exp (-c * (u - μ) ^ 2)) :=
    ((integrable_exp_neg_mul_sq hc).comp_sub_right μ).const_mul _
  have hint2 : Integrable (fun u : ℝ ↦
      ((1 / r) * gauss1D (r + v) x) * ((u - μ) * Real.exp (-c * (u - μ) ^ 2))) :=
    ((integrable_mul_exp_neg_mul_sq hc).comp_sub_right μ).const_mul _
  simp_rw [hdecomp]
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
  have htr1 : ∫ u : ℝ, Real.exp (-c * (u - μ) ^ 2) = ∫ w : ℝ, Real.exp (-c * w ^ 2) :=
    MeasureTheory.integral_sub_right_eq_self (fun w : ℝ ↦ Real.exp (-c * w ^ 2)) μ
  have htr2 : ∫ u : ℝ, (u - μ) * Real.exp (-c * (u - μ) ^ 2) =
      ∫ w : ℝ, w * Real.exp (-c * w ^ 2) :=
    MeasureTheory.integral_sub_right_eq_self (fun w : ℝ ↦ w * Real.exp (-c * w ^ 2)) μ
  have hodd : ∫ w : ℝ, w * Real.exp (-c * w ^ 2) = 0 :=
    integral_odd_eq_zero fun w ↦ by simp
  rw [htr1, htr2, hodd, mul_zero, add_zero, integral_gaussian c]
  have hpi : Real.pi / c = 2 * Real.pi * r * v / (r + v) := by
    dsimp [c]; field_simp [hr.ne', hv.ne', hrv]
  rw [hpi]; ring

private noncomputable def sepGauss (v₁ v₂ : ℝ) (y : Plane) : ℝ :=
  gauss1D v₁ (y.ofLp 0) * gauss1D v₂ (y.ofLp 1)

private lemma memLp_one_sepGauss {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    MemLp (sepGauss v₁ v₂) 1 (volume : Measure Plane) := by
  rw [memLp_one_iff_integrable, integrable_plane_iff_prod]
  exact (integrable_gauss1D hv₁).mul_prod (integrable_gauss1D hv₂)

private noncomputable def sepGaussLp {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    Lp ℝ 1 (volume : Measure Plane) :=
  (memLp_one_sepGauss hv₁ hv₂).toLp (sepGauss v₁ v₂)

private lemma mollifiedGrad_sepGaussLp_zero {ρ v₁ v₂ : ℝ}
    (hρ : 0 < ρ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (x : Plane) :
    (mollifiedGrad ρ (sepGaussLp hv₁ hv₂) x).ofLp 0 =
      -(1 / (ρ ^ 2 + v₁)) * x.ofLp 0 *
        Real.sqrt (2 * Real.pi * ρ ^ 2 * v₁ / (ρ ^ 2 + v₁)) *
        Real.sqrt (2 * Real.pi * ρ ^ 2 * v₂ / (ρ ^ 2 + v₂)) *
        gauss1D (ρ ^ 2 + v₁) (x.ofLp 0) * gauss1D (ρ ^ 2 + v₂) (x.ofLp 1) := by
  rw [mollifiedGrad_def]
  change (EuclideanSpace.proj (0 : Fin 2))
    (∫ y : Plane, (sepGaussLp hv₁ hv₂ : Plane → ℝ) y • gradHeatKernel ρ (x - y)) = _
  rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (0 : Fin 2))
    (integrable_mollifiedGrad_integrand hρ (sepGaussLp hv₁ hv₂) x)]
  have hae : (∫ y : Plane, (EuclideanSpace.proj (0 : Fin 2))
      ((sepGaussLp hv₁ hv₂ : Plane → ℝ) y • gradHeatKernel ρ (x - y))) =
      ∫ y : Plane, sepGauss v₁ v₂ y * (gradHeatKernel ρ (x - y)).ofLp 0 := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_one_sepGauss hv₁ hv₂).coeFn_toLp] with y hy
    simp [sepGaussLp, hy]
  rw [hae, integral_plane_eq_prod]
  have hfac : ∀ p : ℝ × ℝ,
      sepGauss v₁ v₂ !₂[p.1, p.2] * (gradHeatKernel ρ (x - !₂[p.1, p.2])).ofLp 0 =
        (gauss1D v₁ p.1 * (-(1 / ρ ^ 2) * (x.ofLp 0 - p.1) * gauss1D (ρ ^ 2) (x.ofLp 0 - p.1))) *
        (gauss1D v₂ p.2 * gauss1D (ρ ^ 2) (x.ofLp 1 - p.2)) := by
    intro ⟨u, w⟩
    have hk : heatKernel ρ (x - !₂[u, w]) =
        gauss1D (ρ ^ 2) (x.ofLp 0 - u) * gauss1D (ρ ^ 2) (x.ofLp 1 - w) := by
      rw [heatKernel_def, plane_norm_sq, gauss1D, gauss1D, ← Real.exp_add]
      congr 1; simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring
    simp only [sepGauss, gradHeatKernel_def, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hk]
    ring
  simp_rw [hfac]
  rw [Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul
      (f := fun u : ℝ ↦
        gauss1D v₁ u * (-(1 / ρ ^ 2) * (x.ofLp 0 - u) * gauss1D (ρ ^ 2) (x.ofLp 0 - u)))
      (g := fun w : ℝ ↦ gauss1D v₂ w * gauss1D (ρ ^ 2) (x.ofLp 1 - w)),
    integral_grad_gauss1D_conv (sq_pos_of_pos hρ) hv₁ (x.ofLp 0),
    integral_gauss1D_conv (sq_pos_of_pos hρ) hv₂ (x.ofLp 1)]
  ring

private lemma mollifiedGrad_sepGaussLp_one {ρ v₁ v₂ : ℝ}
    (hρ : 0 < ρ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (x : Plane) :
    (mollifiedGrad ρ (sepGaussLp hv₁ hv₂) x).ofLp 1 =
      -(1 / (ρ ^ 2 + v₂)) * x.ofLp 1 *
        Real.sqrt (2 * Real.pi * ρ ^ 2 * v₁ / (ρ ^ 2 + v₁)) *
        Real.sqrt (2 * Real.pi * ρ ^ 2 * v₂ / (ρ ^ 2 + v₂)) *
        gauss1D (ρ ^ 2 + v₁) (x.ofLp 0) * gauss1D (ρ ^ 2 + v₂) (x.ofLp 1) := by
  rw [mollifiedGrad_def]
  change (EuclideanSpace.proj (1 : Fin 2))
    (∫ y : Plane, (sepGaussLp hv₁ hv₂ : Plane → ℝ) y • gradHeatKernel ρ (x - y)) = _
  rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (1 : Fin 2))
    (integrable_mollifiedGrad_integrand hρ (sepGaussLp hv₁ hv₂) x)]
  have hae : (∫ y : Plane, (EuclideanSpace.proj (1 : Fin 2))
      ((sepGaussLp hv₁ hv₂ : Plane → ℝ) y • gradHeatKernel ρ (x - y))) =
      ∫ y : Plane, sepGauss v₁ v₂ y * (gradHeatKernel ρ (x - y)).ofLp 1 := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_one_sepGauss hv₁ hv₂).coeFn_toLp] with y hy
    simp [sepGaussLp, hy]
  rw [hae, integral_plane_eq_prod]
  have hfac : ∀ p : ℝ × ℝ,
      sepGauss v₁ v₂ !₂[p.1, p.2] * (gradHeatKernel ρ (x - !₂[p.1, p.2])).ofLp 1 =
        (gauss1D v₁ p.1 * gauss1D (ρ ^ 2) (x.ofLp 0 - p.1)) *
        (gauss1D v₂ p.2 * (-(1 / ρ ^ 2) * (x.ofLp 1 - p.2) * gauss1D (ρ ^ 2) (x.ofLp 1 -
          p.2))) := by
    intro ⟨u, w⟩
    have hk : heatKernel ρ (x - !₂[u, w]) =
        gauss1D (ρ ^ 2) (x.ofLp 0 - u) * gauss1D (ρ ^ 2) (x.ofLp 1 - w) := by
      rw [heatKernel_def, plane_norm_sq, gauss1D, gauss1D, ← Real.exp_add]
      congr 1; simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring
    simp only [sepGauss, gradHeatKernel_def, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hk]
    ring
  simp_rw [hfac]
  rw [Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul
      (f := fun u : ℝ ↦ gauss1D v₁ u * gauss1D (ρ ^ 2) (x.ofLp 0 - u))
      (g := fun w : ℝ ↦
        gauss1D v₂ w * (-(1 / ρ ^ 2) * (x.ofLp 1 - w) * gauss1D (ρ ^ 2) (x.ofLp 1 - w))),
    integral_gauss1D_conv (sq_pos_of_pos hρ) hv₁ (x.ofLp 0),
    integral_grad_gauss1D_conv (sq_pos_of_pos hρ) hv₂ (x.ofLp 1)]
  ring

private lemma hasDerivAt_quad_add_mul_abs (a b t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ a * z ^ 2 + b * (z * |z|)) (2 * a * t + 2 * b * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun z : ℝ ↦ a * z ^ 2 + b * (z * |z|)) =ᶠ[𝓝 t]
        fun z : ℝ ↦ (a - b) * z ^ 2 := by
      filter_upwards [Iio_mem_nhds ht] with z hz
      rw [abs_of_neg hz]; ring
    have hd : HasDerivAt (fun z : ℝ ↦ (a - b) * z ^ 2) ((a - b) * (2 * t)) t := by
      convert (hasDerivAt_pow 2 t).const_mul (a - b) using 1; ring
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg ht]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : ∀ z : ℝ, z ≠ 0 →
        z⁻¹ • (a * (0 + z) ^ 2 + b * ((0 + z) * |0 + z|) -
          (a * 0 ^ 2 + b * (0 * |0|))) = a * z + b * |z| := fun z hz ↦ by
      simp only [zero_add, smul_eq_mul]; field_simp [hz]; ring
    have htend : Tendsto (fun z : ℝ ↦ a * z + b * |z|) (𝓝[≠] 0) (𝓝 (2 * a * 0 + 2 * b * |0|)) := by
      have hc : Continuous (fun z : ℝ ↦ a * z + b * |z|) :=
        (continuous_const.mul continuous_id).add (continuous_const.mul continuous_abs)
      have h0 : 2 * a * 0 + 2 * b * |0| = a * 0 + b * |0| := by simp
      rw [h0]
      exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact htend.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hslope z hz).symm)
  · have hev : (fun z : ℝ ↦ a * z ^ 2 + b * (z * |z|)) =ᶠ[𝓝 t]
        fun z : ℝ ↦ (a + b) * z ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with z hz
      rw [abs_of_pos hz]; ring
    have hd : HasDerivAt (fun z : ℝ ↦ (a + b) * z ^ 2) ((a + b) * (2 * t)) t := by
      convert (hasDerivAt_pow 2 t).const_mul (a + b) using 1; ring
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos ht]; ring

private lemma not_contDiffAt_two_quad_add_mul_abs {a b : ℝ} (hb : b ≠ 0) :
    ¬ ContDiffAt ℝ 2 (fun t : ℝ ↦ a * t ^ 2 + b * (t * |t|)) 0 := by
  intro h
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ (fun t : ℝ ↦ a * t ^ 2 + b * (t * |t|))) 0 :=
    h.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hderiv_cd : ContDiffAt ℝ 1 (deriv (fun t : ℝ ↦ a * t ^ 2 + b * (t * |t|))) 0 := by
    have heq : deriv (fun t : ℝ ↦ a * t ^ 2 + b * (t * |t|)) =
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘
          fderiv ℝ (fun t : ℝ ↦ a * t ^ 2 + b * (t * |t|)) := by
      ext t; rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0 hfd
  have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ 2 * a * t + 2 * b * |t|) 0 := by
    have heq : deriv (fun t : ℝ ↦ a * t ^ 2 + b * (t * |t|)) =
        fun t : ℝ ↦ 2 * a * t + 2 * b * |t| :=
      funext fun t ↦ (hasDerivAt_quad_add_mul_abs a b t).deriv
    rw [← heq]
    exact hderiv_cd.differentiableAt (by simp)
  have hlin : DifferentiableAt ℝ (fun t : ℝ ↦ 2 * a * t) 0 :=
    (differentiableAt_id).const_mul (2 * a)
  have habs_mul : DifferentiableAt ℝ (fun t : ℝ ↦ 2 * b * |t|) 0 := by
    have heq : (fun t : ℝ ↦ 2 * b * |t|) =
        fun t : ℝ ↦ (2 * a * t + 2 * b * |t|) - 2 * a * t := by ext t; ring
    rw [heq]; exact hdiff.sub hlin
  have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have h2b : (2 * b) ≠ 0 := mul_ne_zero two_ne_zero hb
    have heq : (abs : ℝ → ℝ) = fun t : ℝ ↦ (2 * b)⁻¹ * (2 * b * |t|) := by
      ext t; field_simp [h2b]
    rw [heq]; exact habs_mul.const_mul (2 * b)⁻¹
  exact not_differentiableAt_abs_zero habs

private lemma iteratedDeriv_odd_sq_zero {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv (2 * j - 1) (fun δ : ℝ ↦ δ ^ 2) 0 = 0 := by
  have hd1 : iteratedDeriv 1 (fun δ : ℝ ↦ δ ^ 2) = fun δ : ℝ ↦ 2 * δ := by
    ext δ
    rw [iteratedDeriv_one, (hasDerivAt_pow 2 δ).deriv]
    simp
  have hd2 : iteratedDeriv 2 (fun δ : ℝ ↦ δ ^ 2) = fun _ : ℝ ↦ (2 : ℝ) := by
    rw [iteratedDeriv_succ, hd1]
    ext δ; exact ((hasDerivAt_id' δ).const_mul (2 : ℝ)).deriv.trans (mul_one 2)
  have hd3 : iteratedDeriv 3 (fun δ : ℝ ↦ δ ^ 2) = fun _ : ℝ ↦ (0 : ℝ) := by
    rw [iteratedDeriv_succ, hd2]
    ext δ; exact deriv_const δ (2 : ℝ)
  have hd_ge3 : ∀ m : ℕ, iteratedDeriv (m + 3) (fun δ : ℝ ↦ δ ^ 2) = fun _ : ℝ ↦ (0 : ℝ) := by
    intro m; induction m with
    | zero => exact hd3
    | succ k ih =>
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, iteratedDeriv_succ, ih]
      ext δ; exact deriv_const δ (0 : ℝ)
  rcases eq_or_lt_of_le hj with rfl | hgt
  · simp
  · have hsplit : 2 * j - 1 = (2 * j - 4) + 3 := by omega
    rw [hsplit, hd_ge3]

/-- **Genuine `L¹(ℝ²)` counterexample to Theorem 2.1 for `k ≥ 2` (`σ > 0`)**:
the smooth weights `c₁(Δ, Σ) = Δ²` and `c₂(Δ, Σ) = 0` satisfy every smoothness, matching, and
odd-order derivative hypothesis of Theorem 2.1 for all `k ≥ 1`, yet for every `ρ > 0` and `σ > 0`
there exist explicit Gaussian images `d₁, d₂ ∈ L¹(ℝ²)` such that
`t ↦ heatDirectionTensor c₁ c₂ ρ σ (d₁ + t • d₂) 0 0 0` is not `C²` at `t = 0`. -/
theorem not_contDiffAt_two_heatDirectionTensor_sq_coherence {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    let c₁ : ℝ → ℝ → ℝ := fun δ _ ↦ δ ^ 2
    let c₂ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry c₁) ∧
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry c₂) ∧
    (∀ S : ℝ, c₁ 0 S = c₂ 0 S) ∧
    (∀ (j : ℕ) (S : ℝ), 1 ≤ j →
      iteratedDeriv (2 * j - 1) (fun δ ↦ c₁ δ S) 0 = 0 ∧
      iteratedDeriv (2 * j - 1) (fun δ ↦ c₂ δ S) 0 = 0) ∧
    ∃ d₁ d₂ : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      ¬ ContDiffAt ℝ 2 (fun t : ℝ ↦ heatDirectionTensor c₁ c₂ ρ σ (d₁ + t • d₂) 0 0 0) 0 := by
  intro c₁ c₂
  refine ⟨contDiff_fst.pow 2, contDiff_const, fun _ ↦ by simp [c₁, c₂], ?_, ?_⟩
  · intro j S hj
    refine ⟨iteratedDeriv_odd_sq_zero hj, ?_⟩
    have h0 : iteratedDeriv (2 * j - 1) (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 := by
      have hm : 2 * j - 1 = (2 * j - 2) + 1 := by omega
      rw [hm, iteratedDeriv_succ']
      have hderiv0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ : ℝ ↦ (0 : ℝ) := by
        ext x; exact deriv_const x (0 : ℝ)
      rw [hderiv0]
      clear hj hm hderiv0
      induction (2 * j - 2) with
      | zero => simp
      | succ n ih =>
        rw [iteratedDeriv_succ']
        have hderiv0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ : ℝ ↦ (0 : ℝ) := by
          ext x; exact deriv_const x (0 : ℝ)
        rw [hderiv0]; exact ih
    exact h0
  · have h1 : (0 : ℝ) < 1 := zero_lt_one
    have h2 : (0 : ℝ) < 2 := by norm_num
    let d₁ : Lp ℝ 1 (volume : Measure Plane) := sepGaussLp h1 h1
    let d₂ : Lp ℝ 1 (volume : Measure Plane) :=
      sepGaussLp h2 h1 + (-1 : ℝ) • sepGaussLp h1 h2
    refine ⟨d₁, d₂, ?_⟩
    let r : ℝ := ρ ^ 2
    let s : ℝ := σ ^ 2
    let p : ℝ := r + 1
    let q : ℝ := r + 2
    have hr : 0 < r := sq_pos_of_pos hρ
    have hs : 0 < s := sq_pos_of_pos hσ
    have hp : 0 < p := by positivity
    have hq : 0 < q := by positivity
    let k₁ : ℝ := Real.sqrt (2 * Real.pi * r * 1 / p)
    let k₂ : ℝ := Real.sqrt (2 * Real.pi * r * 2 / q)
    have hk₁ : 0 < k₁ := Real.sqrt_pos.2 (by positivity)
    have hk₂ : 0 < k₂ := Real.sqrt_pos.2 (by positivity)
    let u : Plane → ℝ := fun y ↦ (mollifiedGrad ρ d₁ y).ofLp 0
    let w : Plane → ℝ := fun y ↦ (mollifiedGrad ρ d₂ y).ofLp 0
    have hu_eq : ∀ y : Plane, u y =
        -(k₁ ^ 2 / p) * y.ofLp 0 * gauss1D p (y.ofLp 0) * gauss1D p (y.ofLp 1) := fun y ↦ by
      dsimp [u, d₁]
      rw [mollifiedGrad_sepGaussLp_zero hρ h1 h1 y]
      dsimp [k₁, p, r]; ring
    have hu1_eq : ∀ y : Plane, (mollifiedGrad ρ d₁ y).ofLp 1 = u !₂[y.ofLp 1, y.ofLp 0] := by
      intro y; dsimp [d₁]
      rw [mollifiedGrad_sepGaussLp_one hρ h1 h1 y, hu_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp [k₁, p, r]; ring
    have hw_eq : ∀ y : Plane, w y =
        k₁ * k₂ * y.ofLp 0 *
          ((1 / p) * gauss1D p (y.ofLp 0) * gauss1D q (y.ofLp 1) -
           (1 / q) * gauss1D q (y.ofLp 0) * gauss1D p (y.ofLp 1)) := fun y ↦ by
      dsimp [w, d₂]
      rw [mollifiedGrad_add hρ, mollifiedGrad_smul hρ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [mollifiedGrad_sepGaussLp_zero hρ h2 h1 y, mollifiedGrad_sepGaussLp_zero hρ h1 h2 y]
      dsimp [k₁, k₂, p, q, r]; ring
    have hw1_eq : ∀ y : Plane, (mollifiedGrad ρ d₂ y).ofLp 1 = -w !₂[y.ofLp 1, y.ofLp 0] := by
      intro y; dsimp [d₂]
      rw [mollifiedGrad_add hρ, mollifiedGrad_smul hρ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [mollifiedGrad_sepGaussLp_one hρ h2 h1 y, mollifiedGrad_sepGaussLp_one hρ h1 h2 y, hw_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp [k₁, k₂, p, q, r]; ring
    let B : ℝ := ∫ y : Plane, heatKernel σ (-y) * (u y * w y)
    have hB_neg : B < 0 := by
      let αp : ℝ := 1 / (2 * s) + 1 / p
      let αq : ℝ := 1 / (2 * s) + 1 / (2 * p) + 1 / (2 * q)
      have hαp : 0 < αp := by positivity
      have hαq : 0 < αq := by positivity
      have hprod_p : ∀ t : ℝ, gauss1D s t * gauss1D p t * gauss1D p t =
          Real.exp (-αp * t ^ 2) := fun t ↦ by
        simp only [gauss1D, ← Real.exp_add]; congr 1
        dsimp [αp]; field_simp [hs.ne', hp.ne']; ring
      have hprod_q : ∀ t : ℝ, gauss1D s t * gauss1D p t * gauss1D q t =
          Real.exp (-αq * t ^ 2) := fun t ↦ by
        simp only [gauss1D, ← Real.exp_add]; congr 1
        dsimp [αq]; field_simp [hs.ne', hp.ne', hq.ne']; ring
      have hB_split : B = -(k₁ ^ 3 * k₂ / p) *
          ((1 / p) * (∫ t : ℝ, t ^ 2 * Real.exp (-αp * t ^ 2)) *
              (∫ t : ℝ, Real.exp (-αq * t ^ 2)) -
           (1 / q) * (∫ t : ℝ, t ^ 2 * Real.exp (-αq * t ^ 2)) *
              (∫ t : ℝ, Real.exp (-αp * t ^ 2))) := by
        dsimp [B]
        rw [integral_plane_eq_prod]
        have hpt : ∀ z : ℝ × ℝ,
            heatKernel σ (-!₂[z.1, z.2]) * (u !₂[z.1, z.2] * w !₂[z.1, z.2]) =
              -(k₁ ^ 3 * k₂ / p) *
                (((1 / p) * (z.1 ^ 2 * Real.exp (-αp * z.1 ^ 2)) * Real.exp (-αq * z.2 ^ 2)) -
                 ((1 / q) * (z.1 ^ 2 * Real.exp (-αq * z.1 ^ 2)) *
                   Real.exp (-αp * z.2 ^ 2))) := by
          intro ⟨y0, y1⟩
          have hkσ : heatKernel σ (-!₂[y0, y1]) = gauss1D s y0 * gauss1D s y1 := by
            rw [heatKernel_def, norm_neg, plane_norm_sq, gauss1D, gauss1D, ← Real.exp_add]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            congr 1; dsimp [s]; ring
          rw [hkσ, hu_eq, hw_eq]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          calc gauss1D s y0 * gauss1D s y1 *
              (-(k₁ ^ 2 / p) * y0 * gauss1D p y0 * gauss1D p y1 *
                (k₁ * k₂ * y0 *
                  (1 / p * gauss1D p y0 * gauss1D q y1 -
                   1 / q * gauss1D q y0 * gauss1D p y1)))
              = -(k₁ ^ 3 * k₂ / p) *
                  ((1 / p) * (y0 ^ 2 * (gauss1D s y0 * gauss1D p y0 * gauss1D p y0)) *
                      (gauss1D s y1 * gauss1D p y1 * gauss1D q y1) -
                   (1 / q) * (y0 ^ 2 * (gauss1D s y0 * gauss1D p y0 * gauss1D q y0)) *
                      (gauss1D s y1 * gauss1D p y1 * gauss1D p y1)) := by ring
            _ = _ := by rw [hprod_p y0, hprod_q y1, hprod_q y0, hprod_p y1]
        simp_rw [hpt]
        rw [integral_const_mul]
        have hi1 : Integrable (fun z : ℝ × ℝ ↦
            (1 / p) * (z.1 ^ 2 * Real.exp (-αp * z.1 ^ 2)) * Real.exp (-αq * z.2 ^ 2)) := by
          have := ((integrable_sq_mul_exp_neg_mul_sq hαp).const_mul (1 / p)).mul_prod
            (integrable_exp_neg_mul_sq hαq)
          exact this
        have hi2 : Integrable (fun z : ℝ × ℝ ↦
            (1 / q) * (z.1 ^ 2 * Real.exp (-αq * z.1 ^ 2)) * Real.exp (-αp * z.2 ^ 2)) := by
          have := ((integrable_sq_mul_exp_neg_mul_sq hαq).const_mul (1 / q)).mul_prod
            (integrable_exp_neg_mul_sq hαp)
          exact this
        rw [integral_sub hi1 hi2, Measure.volume_eq_prod,
          MeasureTheory.integral_prod_mul
            (f := fun u : ℝ ↦ 1 / p * (u ^ 2 * Real.exp (-αp * u ^ 2)))
            (g := fun w : ℝ ↦ Real.exp (-αq * w ^ 2)),
          MeasureTheory.integral_prod_mul
            (f := fun u : ℝ ↦ 1 / q * (u ^ 2 * Real.exp (-αq * u ^ 2)))
            (g := fun w : ℝ ↦ Real.exp (-αp * w ^ 2)),
          integral_const_mul, integral_const_mul]
      rw [hB_split, integral_sq_mul_exp_neg_mul_sq hαp, integral_sq_mul_exp_neg_mul_sq hαq]
      have hIp : 0 < ∫ t : ℝ, Real.exp (-αp * t ^ 2) := by
        rw [integral_gaussian αp]; exact Real.sqrt_pos.2 (div_pos Real.pi_pos hαp)
      have hIq : 0 < ∫ t : ℝ, Real.exp (-αq * t ^ 2) := by
        rw [integral_gaussian αq]; exact Real.sqrt_pos.2 (div_pos Real.pi_pos hαq)
      have hdiff : 0 < 1 / (p * αp) - 1 / (q * αq) := by
        have hlt : p * αp < q * αq := by
          have h1' : p * αp = p / (2 * s) + 1 := by dsimp [αp]; field_simp [hs.ne', hp.ne']
          have h2' : q * αq = q / (2 * s) + q / (2 * p) + 1 / 2 := by
            dsimp [αq]; field_simp [hs.ne', hp.ne', hq.ne']
          have hqp : q - p = 1 := by dsimp [p, q]; ring
          have hsub : q * αq - p * αp = 1 / (2 * s) + 1 / (2 * p) := by
            rw [h1', h2']
            have hs' : q / (2 * s) - p / (2 * s) = 1 / (2 * s) := by
              rw [← sub_div, hqp]
            have hp' : q / (2 * p) - 1 / 2 = 1 / (2 * p) := by
              have hdiv : q / (2 * p) - 1 / 2 = (q - p) / (2 * p) := by field_simp [hp.ne']
              rw [hdiv, hqp]
            linarith
          have hpos : 0 < 1 / (2 * s) + 1 / (2 * p) := by positivity
          linarith
        have hpa : 0 < p * αp := mul_pos hp hαp
        have hqa : 0 < q * αq := mul_pos hq hαq
        have := (one_div_lt_one_div hqa hpa).2 hlt
        linarith
      have hfac : (1 / p) * ((1 / (2 * αp)) * ∫ t : ℝ, Real.exp (-αp * t ^ 2)) *
            (∫ t : ℝ, Real.exp (-αq * t ^ 2)) -
          (1 / q) * ((1 / (2 * αq)) * ∫ t : ℝ, Real.exp (-αq * t ^ 2)) *
            (∫ t : ℝ, Real.exp (-αp * t ^ 2)) =
          (1 / 2) * (∫ t : ℝ, Real.exp (-αp * t ^ 2)) * (∫ t : ℝ, Real.exp (-αq * t ^ 2)) *
            (1 / (p * αp) - 1 / (q * αq)) := by simp only [one_div, mul_inv]; ring
      rw [hfac]
      have hpos1 : 0 < k₁ ^ 3 * k₂ / p := by positivity
      have hpos2 : 0 < (1 / 2) * (∫ t : ℝ, Real.exp (-αp * t ^ 2)) *
          (∫ t : ℝ, Real.exp (-αq * t ^ 2)) * (1 / (p * αp) - 1 / (q * αq)) := by positivity
      nlinarith
    have hB_ne : B ≠ 0 := hB_neg.ne
    have hM01 : ∀ t : ℝ, heatStructureTensor ρ σ (d₁ + t • d₂) 0 0 1 = 0 := by
      intro t
      simp only [heatStructureTensor_def, hσ.ne', ↓reduceIte, Matrix.of_apply, zero_sub]
      rw [integral_plane_eq_prod]
      let F : ℝ × ℝ → ℝ := fun z ↦ heatKernel σ (-!₂[z.1, z.2]) *
        ((mollifiedGrad ρ (d₁ + t • d₂) !₂[z.1, z.2]).ofLp 0 *
         (mollifiedGrad ρ (d₁ + t • d₂) !₂[z.1, z.2]).ofLp 1)
      change ∫ z : ℝ × ℝ, F z = 0
      have hlin : ∀ z : Plane, mollifiedGrad ρ (d₁ + t • d₂) z =
          mollifiedGrad ρ d₁ z + t • mollifiedGrad ρ d₂ z := fun z ↦ by
        rw [mollifiedGrad_add hρ, mollifiedGrad_smul hρ]
      have hoddF : ∀ z : ℝ × ℝ, F (-z.1, z.2) = -F z := by
        intro ⟨y0, y1⟩
        dsimp [F]
        rw [hlin !₂[-y0, y1], hlin !₂[y0, y1]]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hk : heatKernel σ (-!₂[-y0, y1]) = heatKernel σ (-!₂[y0, y1]) := by
          simp only [heatKernel_def, norm_neg, plane_norm_sq, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_sq]
        have hu_odd : u !₂[-y0, y1] = -u !₂[y0, y1] := by
          rw [hu_eq, hu_eq]; simp [gauss1D_neg]
        have hw_odd : w !₂[-y0, y1] = -w !₂[y0, y1] := by
          rw [hw_eq, hw_eq]; simp [gauss1D_neg]
        have hu1_ev : (mollifiedGrad ρ d₁ !₂[-y0, y1]).ofLp 1 =
            (mollifiedGrad ρ d₁ !₂[y0, y1]).ofLp 1 := by
          rw [hu1_eq, hu1_eq, hu_eq, hu_eq]; simp [gauss1D_neg]
        have hw1_ev : (mollifiedGrad ρ d₂ !₂[-y0, y1]).ofLp 1 =
            (mollifiedGrad ρ d₂ !₂[y0, y1]).ofLp 1 := by
          rw [hw1_eq, hw1_eq, hw_eq, hw_eq]; simp [gauss1D_neg]
        change heatKernel σ (-!₂[-y0, y1]) *
          ((u !₂[-y0, y1] + t * w !₂[-y0, y1]) *
           ((mollifiedGrad ρ d₁ !₂[-y0, y1]).ofLp 1 +
            t * (mollifiedGrad ρ d₂ !₂[-y0, y1]).ofLp 1)) =
          -(heatKernel σ (-!₂[y0, y1]) *
            ((u !₂[y0, y1] + t * w !₂[y0, y1]) *
             ((mollifiedGrad ρ d₁ !₂[y0, y1]).ofLp 1 +
              t * (mollifiedGrad ρ d₂ !₂[y0, y1]).ofLp 1)))
        rw [hk, hu_odd, hw_odd, hu1_ev, hw1_ev]
        ring
      have hmp : MeasurePreserving
          ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ))
          (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) :=
        (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
      have h1' : ∫ z : ℝ × ℝ, F (-z.1, z.2) = ∫ z : ℝ × ℝ, F z :=
        hmp.integral_comp' (g := F)
      have h2' : ∫ z : ℝ × ℝ, F (-z.1, z.2) = -(∫ z : ℝ × ℝ, F z) := by
        simp_rw [hoddF]; exact integral_neg F
      linarith
    have hMdiff : ∀ t : ℝ,
        heatStructureTensor ρ σ (d₁ + t • d₂) 0 0 0 -
        heatStructureTensor ρ σ (d₁ + t • d₂) 0 1 1 = 4 * B * t := by
      intro t
      have h11 : heatStructureTensor ρ σ (d₁ + t • d₂) 0 1 1 =
          ∫ y : Plane, heatKernel σ (-y) * ((u y - t * w y) * (u y - t * w y)) := by
        simp only [heatStructureTensor_def, hσ.ne', ↓reduceIte, Matrix.of_apply, zero_sub]
        rw [integral_plane_eq_prod, integral_plane_eq_prod]
        have hmp : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ))
            (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) :=
          Measure.measurePreserving_swap
        rw [← hmp.integral_comp']
        congr 1; ext ⟨y0, y1⟩
        have hpc : MeasurableEquiv.prodComm (y0, y1) = (y1, y0) := rfl
        rw [hpc]
        rw [mollifiedGrad_add hρ, mollifiedGrad_smul hρ]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hu1_eq, hw1_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hk : heatKernel σ (-!₂[y1, y0]) = heatKernel σ (-!₂[y0, y1]) := by
          simp only [heatKernel_def, norm_neg, plane_norm_sq, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          congr 2; ring
        rw [hk]; ring
      have h00 : heatStructureTensor ρ σ (d₁ + t • d₂) 0 0 0 =
          ∫ y : Plane, heatKernel σ (-y) * ((u y + t * w y) * (u y + t * w y)) := by
        simp only [heatStructureTensor_def, hσ.ne', ↓reduceIte, Matrix.of_apply, zero_sub]
        congr 1; ext y
        rw [mollifiedGrad_add hρ, mollifiedGrad_smul hρ]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rfl
      have hint00 : Integrable (fun y : Plane ↦
          heatKernel σ (-y) * ((u y + t * w y) * (u y + t * w y))) := by
        have h := integrable_heatStructureTensor_bilinear hρ hσ (d₁ + t • d₂) (d₁ + t • d₂) 0 0 0
        refine h.congr (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only [zero_sub]
        rw [mollifiedGrad_add hρ, mollifiedGrad_smul hρ]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rfl
      have hint11 : Integrable (fun y : Plane ↦
          heatKernel σ (-y) * ((u y - t * w y) * (u y - t * w y))) := by
        have h := integrable_heatStructureTensor_bilinear hρ hσ (d₁ + (-t) • d₂) (d₁ + (-t) • d₂)
          0 0 0
        refine h.congr (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only [zero_sub]
        rw [mollifiedGrad_add hρ, mollifiedGrad_smul hρ]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change heatKernel σ (-y) * ((u y + -t * w y) * (u y + -t * w y)) = _
        ring
      rw [h00, h11, ← integral_sub hint00 hint11]
      have hsub : (fun y : Plane ↦
          heatKernel σ (-y) * ((u y + t * w y) * (u y + t * w y)) -
          heatKernel σ (-y) * ((u y - t * w y) * (u y - t * w y))) =
          fun y : Plane ↦ (4 * t) * (heatKernel σ (-y) * (u y * w y)) := by
        ext y; ring
      rw [hsub, integral_const_mul]; dsimp [B]; ring
    have hformula : (fun t : ℝ ↦ heatDirectionTensor c₁ c₂ ρ σ (d₁ + t • d₂) 0 0 0) =
        fun t : ℝ ↦ 8 * B ^ 2 * t ^ 2 + (8 * |B| * B) * (t * |t|) := by
      ext t
      set M := heatStructureTensor ρ σ (d₁ + t • d₂) 0
      have hsymm : M.IsSymm := heatStructureTensor_isSymm ρ σ (d₁ + t • d₂) 0
      have hcoh : symmCoherence M = 4 * |B| * |t| := by
        have h01 : M 0 1 = 0 := hM01 t
        have hdiff : M 0 0 - M 1 1 = 4 * B * t := hMdiff t
        rw [symmCoherence_def, symmCoherenceSq_def, hdiff, h01]
        have hsq : (4 * B * t) ^ 2 + 4 * 0 ^ 2 = (4 * |B| * |t|) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring
        rw [hsq, Real.sqrt_sq (by positivity)]
      rw [heatDirectionTensor_def, directionTensor_eq_algebraic hsymm (by simp [c₁, c₂])]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, c₁, c₂, add_zero, sub_zero, symmTrace_def]
      have hdiag : M 0 0 - (M 0 0 + M 1 1) / 2 = 2 * B * t := by
        have := hMdiff t; linarith
      rw [hdiag, hcoh]
      by_cases ht : t = 0
      · subst ht; simp
      · have hne : 4 * |B| * |t| ≠ 0 := by
          have : 0 < |B| := abs_pos.2 hB_ne
          have : 0 < |t| := abs_pos.2 ht
          positivity
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        have hsq : (4 * |B| * |t|) ^ 2 / 2 = 8 * B ^ 2 * t ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
        have hdiv : (4 * |B| * |t|) ^ 2 / (4 * |B| * |t|) = 4 * |B| * |t| := by
          field_simp [hne]
        rw [hsq, hdiv]; ring
    rw [hformula]
    exact not_contDiffAt_two_quad_add_mul_abs (by
      have : 0 < |B| := abs_pos.2 hB_ne
      exact mul_ne_zero (mul_ne_zero (by norm_num) this.ne') hB_ne)

/-- **Disproof of Theorem 2.1 for every `k ≥ 2` on `L¹(ℝ²)` (`σ > 0`)**:
for `c₁(Δ, Σ) = Δ²` and `c₂(Δ, Σ) = 0`, the genuine direction tensor map
`d ↦ heatDirectionTensor c₁ c₂ ρ σ d 0` on `L¹(ℝ²)` is not `C^{2k - 1}` for any `k ≥ 2`. -/
theorem not_contDiff_two_mul_sub_one_heatDirectionTensor_sq_coherence {ρ σ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) {k : ℕ} (hk : 2 ≤ k) :
    ¬ ContDiff ℝ (2 * k - 1 : ℕ)
      (fun d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ↦
        (fun i j ↦ heatDirectionTensor (fun δ _ ↦ δ ^ 2) (fun _ _ ↦ 0) ρ σ d 0 i j)) := by
  obtain ⟨_, _, _, _, d₁, d₂, hnot⟩ := not_contDiffAt_two_heatDirectionTensor_sq_coherence hρ hσ
  intro hcd
  have h2 : ContDiff ℝ 2
      (fun d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ↦
        (fun i j ↦ heatDirectionTensor (fun δ _ ↦ δ ^ 2) (fun _ _ ↦ 0) ρ σ d 0 i j)) :=
    hcd.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * k - 1))
  have h00 : ContDiff ℝ 2
      (fun d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ↦
        heatDirectionTensor (fun δ _ ↦ δ ^ 2) (fun _ _ ↦ 0) ρ σ d 0 0 0) :=
    (contDiff_pi.1 ((contDiff_pi.1 h2) 0)) 0
  have hline : ContDiff ℝ 2
      (fun t : ℝ ↦ d₁ + t • d₂) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  exact hnot (h00.comp hline).contDiffAt

end CounterexampleKGeTwo

end Papers.arxiv_1804_09991
