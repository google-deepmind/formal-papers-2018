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
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_1804_09991.HeatStructureTensor

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.UniformSpace.Compact

/-!
# Spatial `C¹` Regularity and Compact `C¹` Convergence of the Heat Direction Tensor

This module establishes the spatial `C¹` regularity and compact `C¹` convergence properties of the
Gaussian heat-kernel structure and direction tensors defined in
`Papers.arxiv_1804_09991.HeatStructureTensor` (`arXiv:1804.09991v2`, Section 3), using only
standard Lean axioms:

1. **Spatial `C¹` regularity**:
   `contDiff_one_heatStructureTensor_space` and `contDiff_one_heatDirectionTensor_space`.
2. **Compact `C¹` convergence from weak `L²` convergence**:
   `tendstoUniformlyOn_heatDirectionTensor_C1_of_weak_L2` (used for Theorem 3.1).
-/

public section

namespace Papers.arxiv_1804_09991

open Filter Matrix MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace Topology

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Mat2 := Fin 2 → Fin 2 → ℝ

section SpatialRegularityAndConvergence

private lemma plane_norm_sq (x : Plane) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma norm_innerSL_le (v : Plane) : ‖innerSL ℝ v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v w

private lemma integrable_lp1 (d : Lp ℝ 1 (volume : Measure Plane)) :
    Integrable (d : Plane → ℝ) (volume : Measure Plane) :=
  memLp_one_iff_integrable.1 (Lp.memLp d)

private lemma symm_half_add_transpose {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    (1 / 2 : ℝ) • (M + Mᵀ) = M := by
  rw [hM.eq, ← two_smul ℝ M, smul_smul]; norm_num

private lemma exp_neg_sub_le_ball {a : ℝ} (ha : 0 < a) {x x₀ y : Plane}
    (hx : x ∈ Metric.closedBall x₀ 1) :
    Real.exp (-a * ‖x - y‖ ^ 2) ≤ Real.exp a * Real.exp (-(a / 2) * ‖x₀ - y‖ ^ 2) := by
  have hdist : ‖x₀ - x‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hx; exact hx
  have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (x₀ - x) (x - y)
  have hsq : ‖x₀ - y‖ ^ 2 / 2 - 1 ≤ ‖x - y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x₀ - x‖ - ‖x - y‖), norm_nonneg (x₀ - y), norm_nonneg (x₀ - x),
      norm_nonneg (x - y)]
  rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)

private lemma norm_gradHeatKernel_ball_le {σ : ℝ} (hσ : 0 < σ) {x x₀ y : Plane}
    (hx : x ∈ Metric.closedBall x₀ 1) :
    ‖gradHeatKernel σ (x - y)‖ ≤
      (2 / σ) * (Real.exp (1 / (4 * σ ^ 2)) *
        Real.exp (-(1 / (8 * σ ^ 2)) * ‖x₀ - y‖ ^ 2)) := by
  have hgrad := norm_gradHeatKernel_le_exp hσ (x - y)
  have ha : (0 : ℝ) < 1 / (4 * σ ^ 2) := by positivity
  have hexp := exp_neg_sub_le_ball ha (y := y) hx
  have h1 : -(‖x - y‖ ^ 2) / (4 * σ ^ 2) = -(1 / (4 * σ ^ 2)) * ‖x - y‖ ^ 2 := by ring
  have h2 : -(1 / (4 * σ ^ 2) / 2) * ‖x₀ - y‖ ^ 2 = -(1 / (8 * σ ^ 2)) * ‖x₀ - y‖ ^ 2 := by ring
  rw [h1] at hgrad; rw [h2] at hexp
  exact hgrad.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

private lemma hasFDerivAt_heatStructureTensor_entry_pos {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (d : Lp ℝ 1 (volume : Measure Plane)) (i j : Fin 2) (x : Plane) :
    HasFDerivAt (fun z ↦ heatStructureTensor ρ σ d z i j)
      (∫ y : Plane, ((mollifiedGrad ρ d y).ofLp i * (mollifiedGrad ρ d y).ofLp j) •
        innerSL ℝ (gradHeatKernel σ (x - y))) x := by
  let g : Plane → ℝ := fun y ↦ (mollifiedGrad ρ d y).ofLp i * (mollifiedGrad ρ d y).ofLp j
  have hg_cont : Continuous g :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp
      (contDiff_one_mollifiedGrad hρ d).continuous).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).comp
      (contDiff_one_mollifiedGrad hρ d).continuous)
  have hg_bound : ∀ y : Plane, ‖g y‖ ≤ ((2 / ρ) * ‖d‖) ^ 2 := fun y ↦ by
    dsimp [g]; rw [abs_mul, sq]
    have hi : |(mollifiedGrad ρ d y).ofLp i| ≤ (2 / ρ) * ‖d‖ :=
      (PiLp.norm_apply_le _ i).trans (norm_mollifiedGrad_le hρ d y)
    have hj : |(mollifiedGrad ρ d y).ofLp j| ≤ (2 / ρ) * ‖d‖ :=
      (PiLp.norm_apply_le _ j).trans (norm_mollifiedGrad_le hρ d y)
    exact mul_le_mul hi hj (abs_nonneg _) (by positivity)
  let F : Plane → Plane → ℝ := fun z y ↦ heatKernel σ (z - y) * g y
  let F' : Plane → Plane → Plane →L[ℝ] ℝ :=
    fun z y ↦ g y • innerSL ℝ (gradHeatKernel σ (z - y))
  let bound : Plane → ℝ := fun y ↦ ((2 / ρ) * ‖d‖) ^ 2 *
    ((2 / σ) * (Real.exp (1 / (4 * σ ^ 2)) * Real.exp (-(1 / (8 * σ ^ 2)) * ‖x - y‖ ^ 2)))
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds x zero_lt_one)
    (Filter.Eventually.of_forall fun z ↦
      (integrable_heatStructureTensor_bilinear hρ hσ d d z i j).aestronglyMeasurable)
    (integrable_heatStructureTensor_bilinear hρ hσ d d x i j)
    (hg_cont.aestronglyMeasurable.smul
      ((innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).continuous.comp
        ((contDiff_gradHeatKernel σ).continuous.comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y z hz ↦ by
      dsimp [F', bound]; rw [norm_smul]
      exact mul_le_mul (hg_bound y)
        ((norm_innerSL_le _).trans
          (norm_gradHeatKernel_ball_le hσ (Metric.ball_subset_closedBall hz)))
        (norm_nonneg _) (by positivity))
    ((((integrable_exp_neg_mul_norm_sq (by positivity : (0 : ℝ) < 1 / (8 * σ ^ 2))).comp_sub_left x)
      |>.const_mul _).const_mul _ |>.const_mul _)
    (Filter.Eventually.of_forall fun y z _ ↦ by
      have hcomp := (hasFDerivAt_heatKernel hσ.ne' (z - y)).comp z ((hasFDerivAt_id z).sub_const y)
      simpa [F, F', mul_comm] using hcomp.mul_const (g y))
  have hfun : (fun z ↦ heatStructureTensor ρ σ d z i j) = fun z ↦ ∫ y, F z y := by
    ext z; simp [F, g, heatStructureTensor_def, hσ.ne']
  rw [hfun]; exact hres

/-- Spatial `C¹` regularity of `x ↦ heatStructureTensor ρ σ d x` for `ρ > 0, σ ≥ 0`. -/
theorem contDiff_one_heatStructureTensor_space {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 ≤ σ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ContDiff ℝ 1 (fun x ↦ (fun i j ↦ heatStructureTensor ρ σ d x i j)) := by
  rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro j
  by_cases hσ0 : σ = 0
  · have heq : (fun x : Plane ↦ heatStructureTensor ρ σ d x i j) =
        fun x ↦ (EuclideanSpace.proj i (mollifiedGrad ρ d x)) *
          (EuclideanSpace.proj j (mollifiedGrad ρ d x)) := by
      ext x; simp [heatStructureTensor_def, hσ0, vecOuter_apply]
    rw [heq]
    exact (((EuclideanSpace.proj i).contDiff (n := 1)).comp (contDiff_one_mollifiedGrad hρ d)).mul
      (((EuclideanSpace.proj j).contDiff (n := 1)).comp (contDiff_one_mollifiedGrad hρ d))
  · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
    refine contDiff_one_iff_hasFDerivAt.2
      ⟨fun x ↦ ∫ y : Plane, ((mollifiedGrad ρ d y).ofLp i * (mollifiedGrad ρ d y).ofLp j) •
        innerSL ℝ (gradHeatKernel σ (x - y)), ?_,
        hasFDerivAt_heatStructureTensor_entry_pos hρ hσ_pos d i j⟩
    rw [continuous_iff_continuousAt]; intro x₀
    let bound : Plane → ℝ := fun y ↦ ((2 / ρ) * ‖d‖) ^ 2 *
      ((2 / σ) * (Real.exp (1 / (4 * σ ^ 2)) * Real.exp (-(1 / (8 * σ ^ 2)) * ‖x₀ - y‖ ^ 2)))
    refine continuousAt_of_dominated (bound := bound)
      (Filter.Eventually.of_forall fun _ ↦
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp
          (contDiff_one_mollifiedGrad hρ d).continuous).mul
         ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).comp
          (contDiff_one_mollifiedGrad hρ d).continuous)).aestronglyMeasurable.smul
        (((innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).continuous.comp
          ((contDiff_gradHeatKernel σ).continuous.comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable))
      (by
        filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with z hz
        refine Filter.Eventually.of_forall fun y ↦ ?_
        dsimp [bound]; rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hi : |(mollifiedGrad ρ d y).ofLp i| ≤ (2 / ρ) * ‖d‖ :=
          (PiLp.norm_apply_le _ i).trans (norm_mollifiedGrad_le hρ d y)
        have hj : |(mollifiedGrad ρ d y).ofLp j| ≤ (2 / ρ) * ‖d‖ :=
          (PiLp.norm_apply_le _ j).trans (norm_mollifiedGrad_le hρ d y)
        have hmul : |(mollifiedGrad ρ d y).ofLp i| * |(mollifiedGrad ρ d y).ofLp j| ≤
            ((2 / ρ) * ‖d‖) ^ 2 := by
          rw [sq]; exact mul_le_mul hi hj (abs_nonneg _) (by positivity)
        exact mul_le_mul hmul ((norm_innerSL_le _).trans (norm_gradHeatKernel_ball_le hσ_pos hz))
          (norm_nonneg _) (by positivity))
      ((((integrable_exp_neg_mul_norm_sq (by positivity : (0 : ℝ) < 1 / (8 * σ ^ 2))).comp_sub_left
        x₀) |>.const_mul _).const_mul _ |>.const_mul _)
      (Filter.Eventually.of_forall fun y ↦
        (((innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).continuous.comp
          ((contDiff_gradHeatKernel σ).continuous.comp
            (continuous_id.sub continuous_const))).const_smul
          ((mollifiedGrad ρ d y).ofLp i * (mollifiedGrad ρ d y).ofLp j)).continuousAt)

/-- Spatial `C¹` regularity of each entry `x ↦ heatDirectionTensor c₁ c₂ ρ σ d x i j`. -/
theorem contDiff_one_heatDirectionTensor_space {c₁ c₂ : ℝ → ℝ → ℝ} {ρ σ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 ≤ σ)
    (d : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (hc₁ : ContDiff ℝ 2 (Function.uncurry c₁))
    (hc₂ : ContDiff ℝ 2 (Function.uncurry c₂))
    (hmatch : ∀ S : ℝ, c₁ 0 S = c₂ 0 S)
    (hodd₁ : ∀ S : ℝ, deriv (fun δ ↦ c₁ δ S) 0 = 0)
    (hodd₂ : ∀ S : ℝ, deriv (fun δ ↦ c₂ δ S) 0 = 0)
    (i j : Fin 2) :
    ContDiff ℝ 1 (fun x ↦ heatDirectionTensor c₁ c₂ ρ σ d x i j) := by
  have hcomp := (contDiff_one_directionTensor hc₁ hc₂ hmatch hodd₁ hodd₂).comp
    (contDiff_one_heatStructureTensor_space hρ hσ d)
  have heq :
      ((fun M : Mat2 ↦ fun a b ↦
        directionTensor c₁ c₂ ((1 / 2 : ℝ) • (Matrix.of M + (Matrix.of M)ᵀ)) a b) ∘
        fun x : Plane ↦ fun a b ↦ heatStructureTensor ρ σ d x a b) =
      fun x ↦ fun a b ↦ heatDirectionTensor c₁ c₂ ρ σ d x a b := by
    ext x a b
    simp only [Function.comp_apply, heatDirectionTensor_def]
    have hof : Matrix.of (fun u v ↦ heatStructureTensor ρ σ d x u v) =
        heatStructureTensor ρ σ d x := rfl
    rw [hof, symm_half_add_transpose (heatStructureTensor_isSymm ρ σ d x)]
  rw [heq] at hcomp
  exact (contDiff_pi.1 ((contDiff_pi.1 hcomp) i)) j

private lemma memLp_two_translate {f : Plane → ℝ} (hf_cont : Continuous f)
    {C a : ℝ} (ha : 0 < a) (hbound : ∀ z : Plane, |f z| ≤ C * Real.exp (-a * ‖z‖ ^ 2))
    (x : Plane) :
    MemLp (fun y : Plane ↦ f (x - y)) 2 (volume : Measure Plane) :=
  (memLp_two_of_le_exp hf_cont ha
    (by simpa [Real.norm_eq_abs] using hbound)).2.comp_measurePreserving
    (Measure.measurePreserving_sub_left volume x)

private lemma continuous_translate_toLp {f : Plane → ℝ} (hf_cont : Continuous f)
    {C a : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hbound : ∀ z : Plane, |f z| ≤ C * Real.exp (-a * ‖z‖ ^ 2)) :
    Continuous (fun x : Plane ↦
      (memLp_two_translate hf_cont ha hbound x).toLp (fun y : Plane ↦ f (x - y))) := by
  let hmem := memLp_two_translate hf_cont ha hbound
  rw [continuous_iff_continuousAt]; intro x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun x : Plane ↦
      ∫ y : Plane, (f (x - y) - f (x₀ - y)) ^ 2) (𝓝 x₀) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ y : Plane, (f (x₀ - y) - f (x₀ - y)) ^ 2 := by simp
    rw [h0]
    let bound : Plane → ℝ := fun y ↦ 4 * C ^ 2 * Real.exp (2 * a) * Real.exp (-a * ‖x₀ - y‖ ^ 2)
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Filter.Eventually.of_forall fun _ ↦
        (((hf_cont.comp (continuous_const.sub continuous_id)).sub
          (hf_cont.comp (continuous_const.sub continuous_id))).pow 2).aestronglyMeasurable)
      (by
        filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
        refine Filter.Eventually.of_forall fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hb : ∀ z ∈ Metric.closedBall x₀ 1,
            |f (z - y)| ≤ C * Real.exp a * Real.exp (-(a / 2) * ‖x₀ - y‖ ^ 2) := fun z hz ↦
          (hbound (z - y)).trans
            ((mul_le_mul_of_nonneg_left (exp_neg_sub_le_ball ha hz) hC).trans_eq (by ring))
        have hsub : |f (x - y) - f (x₀ - y)| ≤
            2 * C * Real.exp a * Real.exp (-(a / 2) * ‖x₀ - y‖ ^ 2) :=
          (abs_sub _ _).trans
            (by linarith [hb x hx, hb x₀ (Metric.mem_closedBall_self zero_le_one)])
        have hsq_le : (f (x - y) - f (x₀ - y)) ^ 2 ≤
            (2 * C * Real.exp a * Real.exp (-(a / 2) * ‖x₀ - y‖ ^ 2)) ^ 2 := by
          rw [← sq_abs (f (x - y) - f (x₀ - y))]
          exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
        have h1' : (Real.exp a) ^ 2 = Real.exp (2 * a) := by rw [← Real.exp_nat_mul]; simp
        have h2' : (Real.exp (-(a / 2) * ‖x₀ - y‖ ^ 2)) ^ 2 = Real.exp (-a * ‖x₀ - y‖ ^ 2) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hsimp : (2 * C * Real.exp a * Real.exp (-(a / 2) * ‖x₀ - y‖ ^ 2)) ^ 2 = bound y := by
          dsimp [bound]
          calc (2 * C * Real.exp a * Real.exp (-(a / 2) * ‖x₀ - y‖ ^ 2)) ^ 2
              = 4 * C ^ 2 * (Real.exp a) ^ 2 *
                  (Real.exp (-(a / 2) * ‖x₀ - y‖ ^ 2)) ^ 2 := by ring
            _ = 4 * C ^ 2 * Real.exp (2 * a) * Real.exp (-a * ‖x₀ - y‖ ^ 2) := by rw [h1', h2']
        linarith)
      (((integrable_exp_neg_mul_norm_sq ha).comp_sub_left x₀).const_mul _)
      (Filter.Eventually.of_forall fun y ↦
        (((hf_cont.comp (continuous_id.sub continuous_const)).sub continuous_const).pow
          2).continuousAt)
  have hnorm_eq : ∀ x : Plane,
      ‖(hmem x).toLp (fun y ↦ f (x - y)) - (hmem x₀).toLp (fun y ↦ f (x₀ - y))‖ =
        Real.sqrt (∫ y : Plane, (f (x - y) - f (x₀ - y)) ^ 2) := by
    intro x
    have hsq_norm :
        ‖(hmem x).toLp (fun y ↦ f (x - y)) - (hmem x₀).toLp (fun y ↦ f (x₀ - y))‖ ^ 2 =
          ∫ y : Plane, (f (x - y) - f (x₀ - y)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hmem x).toLp _) ((hmem x₀).toLp _),
        (hmem x).coeFn_toLp, (hmem x₀).coeFn_toLp] with y hsub hx1 hx0
      simp only [Pi.sub_apply] at hsub
      rw [hsub, hx1, hx0, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [← hsq_norm, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hnorm_eq]
  change Tendsto (Real.sqrt ∘ fun x : Plane ↦ ∫ y : Plane, (f (x - y) - f (x₀ - y)) ^ 2)
    (𝓝 x₀) (𝓝 0)
  simpa using (Real.continuous_sqrt.tendsto 0).comp hsq

private lemma tendstoUniformlyOn_integral_translate_of_weak_L2
    {f : Plane → ℝ} (hf_cont : Continuous f)
    {C a : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hbound : ∀ z : Plane, |f z| ≤ C * Real.exp (-a * ‖z‖ ^ 2))
    {w : ℕ → Lp ℝ 2 (volume : Measure Plane)} {w₀ : Lp ℝ 2 (volume : Measure Plane)}
    {R : ℝ} (hw_bound : ∀ n, ‖w n‖ ≤ R)
    (hw_weak : ∀ g : Lp ℝ 2 (volume : Measure Plane),
      Tendsto (fun n ↦ inner ℝ g (w n)) atTop (𝓝 (inner ℝ g w₀)))
    {K : Set Plane} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n x ↦ ∫ y : Plane, (w n : Plane → ℝ) y * f (x - y))
      (fun x ↦ ∫ y : Plane, (w₀ : Plane → ℝ) y * f (x - y)) atTop K := by
  let hmem := memLp_two_translate hf_cont ha hbound
  let Φ : Plane → Lp ℝ 2 (volume : Measure Plane) := fun x ↦ (hmem x).toLp (fun y ↦ f (x - y))
  have hΦ_uc := hK.uniformContinuousOn_of_continuous
    (continuous_translate_toLp hf_cont ha hC hbound).continuousOn
  have hinner_eq : ∀ (u : Lp ℝ 2 (volume : Measure Plane)) (x : Plane),
      ∫ y : Plane, (u : Plane → ℝ) y * f (x - y) = inner ℝ (Φ x) u := by
    intro u x; rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hmem x).coeFn_toLp] with y hy
    rw [hy, real_inner_eq_re_inner, RCLike.re_to_real]; simp [mul_comm]
  simp_rw [hinner_eq]
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let M := max (max R ‖w₀‖) 0 + 1
  have hM_pos : 0 < M := by positivity
  have hR_le : R ≤ M := by dsimp [M]; linarith [le_max_left R ‖w₀‖, le_max_left (max R ‖w₀‖) 0]
  have hw0_le : ‖w₀‖ ≤ M := by
    dsimp [M]; linarith [le_max_right R ‖w₀‖, le_max_left (max R ‖w₀‖) 0]
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.uniformContinuousOn_iff.1 hΦ_uc) (ε / (4 * M)) (by positivity)
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image
    (c := fun c ↦ Metric.ball c δ) (fun c _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion₂.2 ⟨x, hx, Metric.mem_ball_self hδ_pos⟩)
  have hfin_tend : ∀ᶠ n in atTop,
      ∀ c ∈ t, dist (inner ℝ (Φ c) w₀) (inner ℝ (Φ c) (w n)) < ε / 2 :=
    ht_fin.eventually_all.2 fun c _ ↦ by
      filter_upwards [(Metric.tendsto_nhds.1 (hw_weak (Φ c))) (ε / 2) (by linarith)] with n hn
      rwa [dist_comm]
  filter_upwards [hfin_tend] with n hn x hx
  obtain ⟨c, hc_mem, hxc⟩ := mem_iUnion₂.1 (ht_cov hx)
  have hΦ_dist : ‖Φ x - Φ c‖ < ε / (4 * M) := by
    simpa [dist_eq_norm] using hδ x hx c (ht_sub hc_mem) (Metric.mem_ball.1 hxc)
  have ht1 : |inner ℝ (Φ x - Φ c) w₀| ≤ ‖Φ x - Φ c‖ * M :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hw0_le (norm_nonneg _))
  have ht3 : |inner ℝ (Φ x - Φ c) (w n)| ≤ ‖Φ x - Φ c‖ * M :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((hw_bound n).trans hR_le) (norm_nonneg _))
  have ht2 : |inner ℝ (Φ c) w₀ - inner ℝ (Φ c) (w n)| < ε / 2 := by
    simpa [Real.dist_eq] using hn c hc_mem
  have hdecomp : inner ℝ (Φ x) w₀ - inner ℝ (Φ x) (w n) =
      inner ℝ (Φ x - Φ c) w₀ + (inner ℝ (Φ c) w₀ - inner ℝ (Φ c) (w n)) -
        inner ℝ (Φ x - Φ c) (w n) := by rw [inner_sub_left, inner_sub_left]; ring
  have hmul_lt : ‖Φ x - Φ c‖ * M < ε / 4 :=
    (mul_lt_mul_of_pos_right hΦ_dist hM_pos).trans_eq (by field_simp [hM_pos.ne'])
  rw [Real.dist_eq, hdecomp]
  have htri : |inner ℝ (Φ x - Φ c) w₀ + (inner ℝ (Φ c) w₀ - inner ℝ (Φ c) (w n)) -
      inner ℝ (Φ x - Φ c) (w n)| ≤
      |inner ℝ (Φ x - Φ c) w₀| + |inner ℝ (Φ c) w₀ - inner ℝ (Φ c) (w n)| +
        |inner ℝ (Φ x - Φ c) (w n)| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

private lemma tendstoUniformlyOn_mollifiedGrad_of_weak_L2 {ρ : ℝ} (hρ : 0 < ρ)
    {w : ℕ → Lp ℝ 2 (volume : Measure Plane)} {w₀ : Lp ℝ 2 (volume : Measure Plane)}
    {w1 : ℕ → Lp ℝ 1 (volume : Measure Plane)} {w1₀ : Lp ℝ 1 (volume : Measure Plane)}
    (hae : ∀ n, (w1 n : Plane → ℝ) =ᵐ[volume] (w n : Plane → ℝ))
    (hae₀ : (w1₀ : Plane → ℝ) =ᵐ[volume] (w₀ : Plane → ℝ))
    {R : ℝ} (hw_bound : ∀ n, ‖w n‖ ≤ R)
    (hw_weak : ∀ g : Lp ℝ 2 (volume : Measure Plane),
      Tendsto (fun n ↦ inner ℝ g (w n)) atTop (𝓝 (inner ℝ g w₀)))
    {K : Set Plane} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ mollifiedGrad ρ (w1 n) x) (fun x ↦ mollifiedGrad ρ w1₀ x)
      atTop K ∧
    TendstoUniformlyOn (fun n x ↦ fderiv ℝ (mollifiedGrad ρ (w1 n)) x)
      (fun x ↦ fderiv ℝ (mollifiedGrad ρ w1₀) x) atTop K := by
  constructor
  · have hcoord : ∀ i : Fin 2, TendstoUniformlyOn
        (fun n x ↦ (mollifiedGrad ρ (w1 n) x).ofLp i)
        (fun x ↦ (mollifiedGrad ρ w1₀ x).ofLp i) atTop K := by
      intro i
      have hconv := tendstoUniformlyOn_integral_translate_of_weak_L2
        (f := fun z : Plane ↦ (gradHeatKernel ρ z).ofLp i)
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp
          (contDiff_gradHeatKernel ρ).continuous)
        (C := 2 / ρ) (a := 1 / (4 * ρ ^ 2)) (by positivity) (by positivity)
        (fun z ↦ by
          have h1 := (PiLp.norm_apply_le (gradHeatKernel ρ z) i).trans
            (norm_gradHeatKernel_le_exp hρ z)
          simpa [Real.norm_eq_abs, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1)
        hw_bound hw_weak hK
      have heq_d : ∀ (d : Lp ℝ 1 (volume : Measure Plane)) (u : Lp ℝ 2 (volume : Measure Plane)),
          (d : Plane → ℝ) =ᵐ[volume] (u : Plane → ℝ) → ∀ x : Plane,
          (mollifiedGrad ρ d x).ofLp i =
            ∫ y : Plane, (u : Plane → ℝ) y * (gradHeatKernel ρ (x - y)).ofLp i := by
        intro d u hdu x
        rw [mollifiedGrad_def]
        change (EuclideanSpace.proj i)
          (∫ y : Plane, (d : Plane → ℝ) y • gradHeatKernel ρ (x - y)) = _
        rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i)
          (integrable_mollifiedGrad_integrand hρ d x)]
        refine integral_congr_ae ?_
        filter_upwards [hdu] with y hy; simp [hy]
      have h1 : (fun n x ↦ (mollifiedGrad ρ (w1 n) x).ofLp i) =
          fun n x ↦ ∫ y : Plane, (w n : Plane → ℝ) y * (gradHeatKernel ρ (x - y)).ofLp i := by
        ext n x; exact heq_d (w1 n) (w n) (hae n) x
      have h2 : (fun x ↦ (mollifiedGrad ρ w1₀ x).ofLp i) =
          fun x ↦ ∫ y : Plane, (w₀ : Plane → ℝ) y * (gradHeatKernel ρ (x - y)).ofLp i := by
        ext x; exact heq_d w1₀ w₀ hae₀ x
      rw [h1, h2]; exact hconv
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 (hcoord 0)) (ε / 2) (by linarith),
      (Metric.tendstoUniformlyOn_iff.1 (hcoord 1)) (ε / 2) (by linarith)] with n hn0 hn1 x hx
    rw [dist_eq_norm]
    have hsq : ‖mollifiedGrad ρ w1₀ x - mollifiedGrad ρ (w1 n) x‖ ^ 2 < ε ^ 2 := by
      rw [plane_norm_sq]
      have s0 : ((mollifiedGrad ρ w1₀ x - mollifiedGrad ρ (w1 n) x).ofLp 0) ^ 2 < (ε / 2) ^ 2 := by
        rw [PiLp.sub_apply, ← sq_abs]
        have d0 : |(mollifiedGrad ρ w1₀ x).ofLp 0 - (mollifiedGrad ρ (w1 n) x).ofLp 0| <
            ε / 2 := by
          simpa [Real.dist_eq] using hn0 x hx
        exact sq_lt_sq' (by linarith [abs_nonneg ((mollifiedGrad ρ w1₀ x).ofLp 0 -
          (mollifiedGrad ρ (w1 n) x).ofLp 0)]) d0
      have s1 : ((mollifiedGrad ρ w1₀ x - mollifiedGrad ρ (w1 n) x).ofLp 1) ^ 2 < (ε / 2) ^ 2 := by
        rw [PiLp.sub_apply, ← sq_abs]
        have d1 : |(mollifiedGrad ρ w1₀ x).ofLp 1 - (mollifiedGrad ρ (w1 n) x).ofLp 1| <
            ε / 2 := by
          simpa [Real.dist_eq] using hn1 x hx
        exact sq_lt_sq' (by linarith [abs_nonneg ((mollifiedGrad ρ w1₀ x).ofLp 1 -
          (mollifiedGrad ρ (w1 n) x).ofLp 1)]) d1
      nlinarith
    nlinarith [norm_nonneg (mollifiedGrad ρ w1₀ x - mollifiedGrad ρ (w1 n) x)]
  · have hentry : ∀ i j : Fin 2, TendstoUniformlyOn
        (fun n x ↦ (fderiv ℝ (mollifiedGrad ρ (w1 n)) x (EuclideanSpace.single j 1)).ofLp i)
        (fun x ↦ (fderiv ℝ (mollifiedGrad ρ w1₀) x (EuclideanSpace.single j 1)).ofLp i)
        atTop K := by
      intro i j
      let e_j : Plane := EuclideanSpace.single j (1 : ℝ)
      let f_ij : Plane → ℝ := fun z ↦ (fderiv ℝ (gradHeatKernel ρ) z e_j).ofLp i
      have hf_bound : ∀ z : Plane,
          |f_ij z| ≤ (5 / ρ ^ 2) * Real.exp (-(1 / (4 * ρ ^ 2)) * ‖z‖ ^ 2) := fun z ↦ by
        have h1 : |f_ij z| ≤ ‖fderiv ℝ (gradHeatKernel ρ) z e_j‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i
        have h2 : ‖fderiv ℝ (gradHeatKernel ρ) z e_j‖ ≤ ‖fderiv ℝ (gradHeatKernel ρ) z‖ * 1 := by
          have hej : ‖e_j‖ = 1 := by simp [e_j]
          simpa [hej] using ContinuousLinearMap.le_opNorm (fderiv ℝ (gradHeatKernel ρ) z) e_j
        have h3 := norm_fderiv_gradHeatKernel_le_exp hρ z
        have heq_e : -(‖z‖ ^ 2) / (4 * ρ ^ 2) = -(1 / (4 * ρ ^ 2)) * ‖z‖ ^ 2 := by ring
        rw [heq_e] at h3; linarith
      have hconv := tendstoUniformlyOn_integral_translate_of_weak_L2
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp
          ((contDiff_fderiv_gradHeatKernel ρ).continuous.clm_apply continuous_const))
        (by positivity) (by positivity) hf_bound hw_bound hw_weak hK
      let evCLM : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
        (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Plane e_j)
      have heq_d : ∀ (d : Lp ℝ 1 (volume : Measure Plane)) (u : Lp ℝ 2 (volume : Measure Plane)),
          (d : Plane → ℝ) =ᵐ[volume] (u : Plane → ℝ) → ∀ x : Plane,
          (fderiv ℝ (mollifiedGrad ρ d) x e_j).ofLp i =
            ∫ y : Plane, (u : Plane → ℝ) y * f_ij (x - y) := by
        intro d u hdu x
        have hint : Integrable (fun y : Plane ↦
            (d : Plane → ℝ) y • fderiv ℝ (gradHeatKernel ρ) (x - y)) :=
          ((integrable_lp1 d).norm.mul_const (5 / ρ ^ 2)).mono'
            ((Lp.aestronglyMeasurable d).smul
              ((contDiff_fderiv_gradHeatKernel ρ).continuous.comp
                (continuous_const.sub continuous_id)).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun y ↦ by
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_left (norm_fderiv_gradHeatKernel_le hρ _) (norm_nonneg _))
        rw [(hasFDerivAt_mollifiedGrad hρ d x).fderiv]
        change evCLM (∫ y : Plane, (d : Plane → ℝ) y • fderiv ℝ (gradHeatKernel ρ) (x - y)) = _
        rw [← ContinuousLinearMap.integral_comp_comm evCLM hint]
        refine integral_congr_ae ?_
        filter_upwards [hdu] with y hy; simp [evCLM, f_ij, hy]
      have h1 : (fun n x ↦ (fderiv ℝ (mollifiedGrad ρ (w1 n)) x e_j).ofLp i) =
          fun n x ↦ ∫ y : Plane, (w n : Plane → ℝ) y * f_ij (x - y) := by
        ext n x; exact heq_d (w1 n) (w n) (hae n) x
      have h2 : (fun x ↦ (fderiv ℝ (mollifiedGrad ρ w1₀) x e_j).ofLp i) =
          fun x ↦ ∫ y : Plane, (w₀ : Plane → ℝ) y * f_ij (x - y) := by
        ext x; exact heq_d w1₀ w₀ hae₀ x
      change TendstoUniformlyOn (fun n x ↦ (fderiv ℝ (mollifiedGrad ρ (w1 n)) x e_j).ofLp i)
        (fun x ↦ (fderiv ℝ (mollifiedGrad ρ w1₀) x e_j).ofLp i) atTop K
      rw [h1, h2]; exact hconv
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 (hentry 0 0)) (ε / 8) (by linarith),
      (Metric.tendstoUniformlyOn_iff.1 (hentry 0 1)) (ε / 8) (by linarith),
      (Metric.tendstoUniformlyOn_iff.1 (hentry 1 0)) (ε / 8) (by linarith),
      (Metric.tendstoUniformlyOn_iff.1 (hentry 1 1)) (ε / 8) (by linarith)]
      with n hn00 hn01 hn10 hn11 x hx
    rw [dist_eq_norm]
    let L : Plane →L[ℝ] Plane :=
      fderiv ℝ (mollifiedGrad ρ w1₀) x - fderiv ℝ (mollifiedGrad ρ (w1 n)) x
    have hcol : ∀ j : Fin 2, ‖L (EuclideanSpace.single j 1)‖ ≤ ε / 4 := fun j ↦ by
      have a0 : |(L (EuclideanSpace.single j 1)).ofLp 0| < ε / 8 := by
        fin_cases j
        · simpa [L, Real.dist_eq] using hn00 x hx
        · simpa [L, Real.dist_eq] using hn01 x hx
      have a1 : |(L (EuclideanSpace.single j 1)).ofLp 1| < ε / 8 := by
        fin_cases j
        · simpa [L, Real.dist_eq] using hn10 x hx
        · simpa [L, Real.dist_eq] using hn11 x hx
      have hsq : ‖L (EuclideanSpace.single j 1)‖ ^ 2 ≤ (ε / 4) ^ 2 := by
        rw [plane_norm_sq]
        have s0 : (L (EuclideanSpace.single j 1)).ofLp 0 ^ 2 ≤ (ε / 8) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a0.le 2
        have s1 : (L (EuclideanSpace.single j 1)).ofLp 1 ^ 2 ≤ (ε / 8) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a1.le 2
        nlinarith
      nlinarith [norm_nonneg (L (EuclideanSpace.single j 1))]
    have hL_le : ‖L‖ ≤ ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound L (by linarith) fun v ↦ ?_
      have hv : v = v.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          v.ofLp 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext k; fin_cases k <;> simp [EuclideanSpace.single]
      have hv0 : |v.ofLp 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
      have hv1 : |v.ofLp 1| ≤ ‖v‖ := PiLp.norm_apply_le v 1
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
      calc ‖v.ofLp 0 • L (EuclideanSpace.single 0 1) +
              v.ofLp 1 • L (EuclideanSpace.single 1 1)‖
          ≤ |v.ofLp 0| * ‖L (EuclideanSpace.single 0 1)‖ +
            |v.ofLp 1| * ‖L (EuclideanSpace.single 1 1)‖ := by
            simpa [norm_smul, Real.norm_eq_abs] using norm_add_le
              (v.ofLp 0 • L (EuclideanSpace.single 0 1)) (v.ofLp 1 • L (EuclideanSpace.single 1 1))
        _ ≤ ‖v‖ * (ε / 4) + ‖v‖ * (ε / 4) := by gcongr <;> [exact hcol 0; exact hcol 1]
        _ = ε / 2 * ‖v‖ := by ring
    linarith

private lemma tendstoUniformlyOn_conv_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : Plane → E} (hk_int : Integrable k (volume : Measure Plane))
    {g : ℕ → Plane → ℝ} {g₀ : Plane → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg_cont : ∀ n, Continuous (g n)) (hg0_cont : Continuous g₀)
    (hg_bound : ∀ n y, |g n y| ≤ M) (hg0_bound : ∀ y, |g₀ y| ≤ M)
    (hg_unif : ∀ R : ℝ, TendstoUniformlyOn g g₀ atTop (Metric.closedBall (0 : Plane) R))
    {K : Set Plane} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n x ↦ ∫ y : Plane, g n y • k (x - y))
      (fun x ↦ ∫ y : Plane, g₀ y • k (x - y)) atTop K := by
  obtain ⟨R_K, hR_K⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  have htail : Tendsto (fun R : ℝ ↦ ∫ z in (Metric.closedBall (0 : Plane) R)ᶜ, ‖k z‖)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Plane, (0 : ℝ) := by simp
    rw [h0]
    simp_rw [← integral_indicator isClosed_closedBall.isOpen_compl.measurableSet]
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖k z‖)
      (Filter.Eventually.of_forall fun _ ↦
        hk_int.norm.aestronglyMeasurable.indicator isClosed_closedBall.isOpen_compl.measurableSet)
      (Filter.Eventually.of_forall fun R ↦ Filter.Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ (Metric.closedBall (0 : Plane) R)ᶜ <;> simp [hz, norm_nonneg])
      hk_int.norm
      (Filter.Eventually.of_forall fun z ↦ tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_ge_atTop ‖z‖] with R hR
        have hz : z ∈ Metric.closedBall (0 : Plane) R := by simpa [Metric.mem_closedBall] using hR
        simp [hz]))
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hI_nonneg : 0 ≤ ∫ z : Plane, ‖k z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hM1 : 0 < 2 * M + 1 := by linarith
  obtain ⟨R₀, hR₀⟩ :=
    (Metric.tendsto_nhds.1 htail (ε / (4 * (2 * M + 1))) (by positivity)).exists
  have hR₀_lt : ∫ z in (Metric.closedBall (0 : Plane) R₀)ᶜ, ‖k z‖ < ε / (4 * (2 * M + 1)) := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg
      isClosed_closedBall.isOpen_compl.measurableSet fun _ _ ↦ norm_nonneg _)] at hR₀
  let B := Metric.closedBall (0 : Plane) (max R_K 0 + max R₀ 0)
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 (hg_unif (max R_K 0 + max R₀ 0)))
    (ε / (2 * ((∫ z : Plane, ‖k z‖) + 1))) (by positivity)] with n hn x hx
  have hx_norm : ‖x‖ ≤ max R_K 0 := by
    have := Metric.mem_closedBall.1 (hR_K hx); rw [dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hk_shift_meas :
      AEStronglyMeasurable (fun y : Plane ↦ k (x - y)) (volume : Measure Plane) :=
    hk_int.aestronglyMeasurable.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have hint_g : ∀ {h : Plane → ℝ}, Continuous h → (∀ y, |h y| ≤ M) →
      Integrable (fun y : Plane ↦ h y • k (x - y)) := fun hc hb ↦
    (hk_int.norm.comp_sub_left x |>.const_mul M).mono' (hc.aestronglyMeasurable.smul hk_shift_meas)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _))
  have hint_n := hint_g (hg_cont n) (hg_bound n)
  have hint_0 := hint_g hg0_cont hg0_bound
  rw [dist_eq_norm, ← integral_sub hint_0 hint_n]
  have hsub_eq : (fun y : Plane ↦ g₀ y • k (x - y) - g n y • k (x - y)) =
      fun y ↦ (g₀ y - g n y) • k (x - y) := funext fun y ↦ (sub_smul _ _ _).symm
  rw [hsub_eq]
  have hint_diff : Integrable (fun y : Plane ↦ ‖(g₀ y - g n y) • k (x - y)‖) := by
    simpa only [Pi.sub_apply, sub_smul] using (hint_0.sub hint_n).norm
  have hpart1 : ∫ y in B, ‖(g₀ y - g n y) • k (x - y)‖ < ε / 2 := by
    have htr : ∫ y : Plane, ‖k (x - y)‖ = ∫ z : Plane, ‖k z‖ :=
      MeasureTheory.integral_sub_left_eq_self (fun z ↦ ‖k z‖) volume x
    have hle_B := setIntegral_le_integral (s := B) (hk_int.norm.comp_sub_left x)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    have hden : (0 : ℝ) < (∫ z : Plane, ‖k z‖) + 1 := by linarith
    calc ∫ y in B, ‖(g₀ y - g n y) • k (x - y)‖
        ≤ ∫ y in B, (ε / (2 * ((∫ z : Plane, ‖k z‖) + 1))) * ‖k (x - y)‖ :=
          setIntegral_mono_on hint_diff.integrableOn
            ((hk_int.norm.comp_sub_left x).const_mul _).integrableOn hB_meas fun y hy ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (hn y hy).le)
              (norm_nonneg _)
      _ = (ε / (2 * ((∫ z : Plane, ‖k z‖) + 1))) * ∫ y in B, ‖k (x - y)‖ :=
          integral_const_mul _ _
      _ ≤ (ε / (2 * ((∫ z : Plane, ‖k z‖) + 1))) * (∫ z : Plane, ‖k z‖) := by
          rw [← htr]; exact mul_le_mul_of_nonneg_left hle_B (by positivity)
      _ < (ε / (2 * ((∫ z : Plane, ‖k z‖) + 1))) * ((∫ z : Plane, ‖k z‖) + 1) := by
          gcongr; linarith
      _ = ε / 2 := by field_simp [hden.ne']
  have hpart2 : ∫ y in Bᶜ, ‖(g₀ y - g n y) • k (x - y)‖ < ε / 2 := by
    have hsub_compl :
        Bᶜ ⊆ (fun y ↦ x - y) ⁻¹' (Metric.closedBall (0 : Plane) R₀)ᶜ := fun y hy ↦ by
      simp only [B, mem_preimage, mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
        not_le] at hy ⊢
      have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        simpa [sub_add_cancel] using (norm_add_le x (y - x)).trans_eq (by rw [norm_sub_rev])
      linarith [le_max_left R₀ 0]
    have hch := (Measure.measurePreserving_sub_left volume x).setIntegral_preimage_emb
      (Homeomorph.subLeft x).measurableEmbedding (fun z ↦ ‖k z‖)
      (Metric.closedBall (0 : Plane) R₀)ᶜ
    have hmono := setIntegral_mono_set (hk_int.norm.comp_sub_left x).integrableOn
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun y hy ↦ hsub_compl hy)
    have h0 : 0 ≤ ∫ z in (Metric.closedBall (0 : Plane) R₀)ᶜ, ‖k z‖ :=
      setIntegral_nonneg isClosed_closedBall.isOpen_compl.measurableSet
        fun _ _ ↦ norm_nonneg (k _)
    calc ∫ y in Bᶜ, ‖(g₀ y - g n y) • k (x - y)‖
        ≤ ∫ y in Bᶜ, (2 * M) * ‖k (x - y)‖ :=
          setIntegral_mono_on hint_diff.integrableOn
            ((hk_int.norm.comp_sub_left x).const_mul _).integrableOn hB_meas.compl fun y _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right
              ((abs_sub _ _).trans (by linarith [hg0_bound y, hg_bound n y])) (norm_nonneg _)
      _ = (2 * M) * ∫ y in Bᶜ, ‖k (x - y)‖ := integral_const_mul _ _
      _ ≤ (2 * M) * ∫ z in (Metric.closedBall (0 : Plane) R₀)ᶜ, ‖k z‖ := by
          rw [← hch]; exact mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ (2 * M + 1) * ∫ z in (Metric.closedBall (0 : Plane) R₀)ᶜ, ‖k z‖ := by gcongr; linarith
      _ < (2 * M + 1) * (ε / (4 * (2 * M + 1))) := by gcongr
      _ = ε / 4 := by field_simp [hM1.ne']
      _ < ε / 2 := by linarith
  calc ‖∫ y : Plane, (g₀ y - g n y) • k (x - y)‖
      ≤ ∫ y : Plane, ‖(g₀ y - g n y) • k (x - y)‖ := norm_integral_le_integral_norm _
    _ = (∫ y in B, ‖(g₀ y - g n y) • k (x - y)‖) +
        (∫ y in Bᶜ, ‖(g₀ y - g n y) • k (x - y)‖) := (integral_add_compl hB_meas hint_diff).symm
    _ < ε := by linarith

private lemma tendstoUniformlyOn_smul_of_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set Plane} (hK : IsCompact K)
    {a : ℕ → Plane → ℝ} {a₀ : Plane → ℝ} {b : ℕ → Plane → E} {b₀ : Plane → E}
    (ha₀ : Continuous a₀) (hb₀ : Continuous b₀)
    (ha : TendstoUniformlyOn a a₀ atTop K) (hb : TendstoUniformlyOn b b₀ atTop K) :
    TendstoUniformlyOn (fun n x ↦ a n x • b n x) (fun x ↦ a₀ x • b₀ x) atTop K := by
  obtain ⟨Ma, hMa⟩ := hK.exists_bound_of_continuousOn ha₀.continuousOn
  obtain ⟨Mb, hMb⟩ := hK.exists_bound_of_continuousOn hb₀.continuousOn
  let M := max (max Ma Mb) 0 + 1
  have hM_pos : 0 < M := by positivity
  have hMa' : ∀ x ∈ K, |a₀ x| ≤ M := fun x hx ↦
    (hMa x hx).trans (by dsimp [M]; linarith [le_max_left Ma Mb, le_max_left (max Ma Mb) 0])
  have hMb' : ∀ x ∈ K, ‖b₀ x‖ ≤ M := fun x hx ↦
    (hMb x hx).trans (by dsimp [M]; linarith [le_max_right Ma Mb, le_max_left (max Ma Mb) 0])
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 ha) (min 1 (ε / (2 * M))) (by positivity),
    (Metric.tendstoUniformlyOn_iff.1 hb) (ε / (2 * (M + 1))) (by positivity)] with n hna hnb x hx
  rw [dist_eq_norm]
  have hdecomp : a₀ x • b₀ x - a n x • b n x =
      (a₀ x - a n x) • b₀ x + a n x • (b₀ x - b n x) := by module
  rw [hdecomp]
  have da : |a₀ x - a n x| < min 1 (ε / (2 * M)) := by simpa [Real.dist_eq] using hna x hx
  have db : ‖b₀ x - b n x‖ < ε / (2 * (M + 1)) := by simpa [dist_eq_norm] using hnb x hx
  have han : |a n x| ≤ M + 1 := by
    have := abs_sub_abs_le_abs_sub (a n x) (a₀ x)
    rw [abs_sub_comm] at this
    linarith [hMa' x hx, da.trans_le (min_le_left _ _)]
  have ht1 : ‖(a₀ x - a n x) • b₀ x‖ < ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |a₀ x - a n x| * ‖b₀ x‖ ≤ |a₀ x - a n x| * M :=
            mul_le_mul_of_nonneg_left (hMb' x hx) (abs_nonneg _)
      _ < (ε / (2 * M)) * M :=
            mul_lt_mul_of_pos_right (da.trans_le (min_le_right _ _)) hM_pos
      _ = ε / 2 := by field_simp [hM_pos.ne']
  have ht2 : ‖a n x • (b₀ x - b n x)‖ < ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hM1 : 0 < M + 1 := by linarith
    calc |a n x| * ‖b₀ x - b n x‖ ≤ (M + 1) * ‖b₀ x - b n x‖ :=
            mul_le_mul_of_nonneg_right han (norm_nonneg _)
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left db hM1
      _ = ε / 2 := by field_simp [hM1.ne']
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma tendstoUniformlyOn_comp_C1 {F : Mat2 → Mat2} (hF : ContDiff ℝ 1 F)
    {M : ℕ → Plane → Mat2} {M₀ : Plane → Mat2}
    (hM_diff : ∀ n, ContDiff ℝ 1 (M n)) (hM0_diff : ContDiff ℝ 1 M₀)
    {K : Set Plane} (hK : IsCompact K)
    (hval : TendstoUniformlyOn M M₀ atTop K)
    (hder : TendstoUniformlyOn (fun n x ↦ fderiv ℝ (M n) x) (fun x ↦ fderiv ℝ M₀ x) atTop K) :
    TendstoUniformlyOn (fun n x ↦ F (M n x)) (fun x ↦ F (M₀ x)) atTop K ∧
    TendstoUniformlyOn (fun n x ↦ fderiv ℝ (fun z ↦ F (M n z)) x)
      (fun x ↦ fderiv ℝ (fun z ↦ F (M₀ z)) x) atTop K := by
  obtain ⟨R_M, hR_M⟩ := hK.exists_bound_of_continuousOn hM0_diff.continuous.continuousOn
  let B := Metric.closedBall (0 : Mat2) (max R_M 0 + 1)
  have hB_comp : IsCompact B := isCompact_closedBall _ _
  have hM_in_B : ∀ᶠ n in atTop, ∀ x ∈ K, M n x ∈ B := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hval) 1 zero_lt_one] with n hn x hx
    simp only [B, Metric.mem_closedBall, dist_zero_right]
    have h0 : ‖M₀ x‖ ≤ max R_M 0 := (hR_M x hx).trans (le_max_left _ _)
    have h1 : ‖M n x - M₀ x‖ < 1 := by
      simpa [dist_eq_norm, norm_sub_rev] using hn x hx
    have htri : ‖M n x‖ ≤ ‖M n x - M₀ x‖ + ‖M₀ x‖ := by
      simpa [sub_add_cancel] using norm_add_le (M n x - M₀ x) (M₀ x)
    linarith
  have hM0_in_B : ∀ x ∈ K, M₀ x ∈ B := fun x hx ↦ by
    simp only [B, Metric.mem_closedBall, dist_zero_right]
    linarith [hR_M x hx, le_max_left R_M 0]
  constructor
  · have hF_uc := hB_comp.uniformContinuousOn_of_continuous hF.continuous.continuousOn
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.uniformContinuousOn_iff.1 hF_uc) ε hε
    filter_upwards [hM_in_B, (Metric.tendstoUniformlyOn_iff.1 hval) δ hδ_pos]
      with n hnB hnv x hx
    exact hδ (M₀ x) (hM0_in_B x hx) (M n x) (hnB x hx) (hnv x hx)
  · have hDF_cont : Continuous (fderiv ℝ F) :=
      (hF.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
    have hDF_uc := hB_comp.uniformContinuousOn_of_continuous hDF_cont.continuousOn
    obtain ⟨LF, hLF⟩ := hB_comp.exists_bound_of_continuousOn hDF_cont.continuousOn
    obtain ⟨LM, hLM⟩ := hK.exists_bound_of_continuousOn
      ((hM0_diff.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.continuousOn)
    let L := max (max LF LM) 0 + 1
    have hL_pos : 0 < L := by positivity
    have hLF' : ∀ X ∈ B, ‖fderiv ℝ F X‖ ≤ L := fun X hX ↦
      (hLF X hX).trans (by dsimp [L]; linarith [le_max_left LF LM, le_max_left (max LF LM) 0])
    have hLM' : ∀ x ∈ K, ‖fderiv ℝ M₀ x‖ ≤ L := fun x hx ↦
      (hLM x hx).trans (by dsimp [L]; linarith [le_max_right LF LM, le_max_left (max LF LM) 0])
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.uniformContinuousOn_iff.1 hDF_uc) (ε / (2 * (L + 1)))
      (by positivity)
    filter_upwards [hM_in_B, (Metric.tendstoUniformlyOn_iff.1 hval) δ hδ_pos,
      (Metric.tendstoUniformlyOn_iff.1 hder) (min 1 (ε / (2 * L))) (by positivity)]
      with n hnB hnv hnd x hx
    have hfd_n : fderiv ℝ (fun z ↦ F (M n z)) x = (fderiv ℝ F (M n x)).comp (fderiv ℝ (M n) x) :=
      (((hF.differentiable (by simp) (M n x)).hasFDerivAt).comp x
        ((hM_diff n).differentiable (by simp) x).hasFDerivAt).fderiv
    have hfd_0 : fderiv ℝ (fun z ↦ F (M₀ z)) x = (fderiv ℝ F (M₀ x)).comp (fderiv ℝ M₀ x) :=
      (((hF.differentiable (by simp) (M₀ x)).hasFDerivAt).comp x
        (hM0_diff.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [dist_eq_norm, hfd_n, hfd_0]
    have hdecomp : (fderiv ℝ F (M₀ x)).comp (fderiv ℝ M₀ x) -
        (fderiv ℝ F (M n x)).comp (fderiv ℝ (M n) x) =
        (fderiv ℝ F (M₀ x)).comp (fderiv ℝ M₀ x - fderiv ℝ (M n) x) +
        (fderiv ℝ F (M₀ x) - fderiv ℝ F (M n x)).comp (fderiv ℝ (M n) x) := by
      ext v; simp
    rw [hdecomp]
    have hd_lt : ‖fderiv ℝ M₀ x - fderiv ℝ (M n) x‖ < min 1 (ε / (2 * L)) := by
      simpa [dist_eq_norm] using hnd x hx
    have hMn_le : ‖fderiv ℝ (M n) x‖ ≤ L + 1 := by
      have htri :
          ‖fderiv ℝ (M n) x‖ ≤ ‖fderiv ℝ M₀ x - fderiv ℝ (M n) x‖ + ‖fderiv ℝ M₀ x‖ := by
        simpa [sub_add_cancel] using
          (norm_add_le (fderiv ℝ (M n) x - fderiv ℝ M₀ x) (fderiv ℝ M₀ x)).trans_eq
            (by rw [norm_sub_rev])
      linarith [hLM' x hx, hd_lt.trans_le (min_le_left _ _)]
    have hDF_lt : ‖fderiv ℝ F (M₀ x) - fderiv ℝ F (M n x)‖ < ε / (2 * (L + 1)) := by
      simpa [dist_eq_norm] using hδ (M₀ x) (hM0_in_B x hx) (M n x) (hnB x hx) (hnv x hx)
    have ht1 : ‖(fderiv ℝ F (M₀ x)).comp (fderiv ℝ M₀ x - fderiv ℝ (M n) x)‖ < ε / 2 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt (by
        calc ‖fderiv ℝ F (M₀ x)‖ * ‖fderiv ℝ M₀ x - fderiv ℝ (M n) x‖
            ≤ L * ‖fderiv ℝ M₀ x - fderiv ℝ (M n) x‖ :=
              mul_le_mul_of_nonneg_right (hLF' (M₀ x) (hM0_in_B x hx)) (norm_nonneg _)
          _ < L * (ε / (2 * L)) :=
              mul_lt_mul_of_pos_left (hd_lt.trans_le (min_le_right _ _)) hL_pos
          _ = ε / 2 := by field_simp [hL_pos.ne'])
    have ht2 : ‖(fderiv ℝ F (M₀ x) - fderiv ℝ F (M n x)).comp (fderiv ℝ (M n) x)‖ < ε / 2 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt (by
        have hL1 : 0 < L + 1 := by linarith
        calc ‖fderiv ℝ F (M₀ x) - fderiv ℝ F (M n x)‖ * ‖fderiv ℝ (M n) x‖
            ≤ ‖fderiv ℝ F (M₀ x) - fderiv ℝ F (M n x)‖ * (L + 1) :=
              mul_le_mul_of_nonneg_left hMn_le (norm_nonneg _)
          _ < (ε / (2 * (L + 1))) * (L + 1) := mul_lt_mul_of_pos_right hDF_lt hL1
          _ = ε / 2 := by field_simp [hL1.ne'])
    exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Compact `C¹` convergence of `A_{w_n} → A_{w₀}` from weak `L²` convergence** (used for
Theorem 3.1): if `w_n ⇀ w₀` weakly in `L²(ℝ²)` with bounded `L²` and `L¹` norms, then for every
compact `K ⊆ ℝ²` and every entry `(i, j)`, both `A_{w_n}(·)_{ij}` and its spatial Fréchet
derivative converge uniformly on `K` to `A_{w₀}(·)_{ij}` and its Fréchet derivative. -/
theorem tendstoUniformlyOn_heatDirectionTensor_C1_of_weak_L2
    {c₁ c₂ : ℝ → ℝ → ℝ} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 ≤ σ)
    (hc₁ : ContDiff ℝ 2 (Function.uncurry c₁))
    (hc₂ : ContDiff ℝ 2 (Function.uncurry c₂))
    (hmatch : ∀ S : ℝ, c₁ 0 S = c₂ 0 S)
    (hodd₁ : ∀ S : ℝ, deriv (fun δ ↦ c₁ δ S) 0 = 0)
    (hodd₂ : ∀ S : ℝ, deriv (fun δ ↦ c₂ δ S) 0 = 0)
    {w : ℕ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))}
    {w₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))}
    {w1 : ℕ → Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2)))}
    {w1₀ : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2)))}
    (hae : ∀ n, (w1 n : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      (w n : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hae₀ : (w1₀ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      (w₀ : EuclideanSpace ℝ (Fin 2) → ℝ))
    {R R1 : ℝ} (hw_bound : ∀ n, ‖w n‖ ≤ R) (hw1_bound : ∀ n, ‖w1 n‖ ≤ R1)
    (hw_weak : ∀ g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      Tendsto (fun n ↦ inner ℝ g (w n)) atTop (𝓝 (inner ℝ g w₀)))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (i j : Fin 2) :
    TendstoUniformlyOn
      (fun n x ↦ heatDirectionTensor c₁ c₂ ρ σ (w1 n) x i j)
      (fun x ↦ heatDirectionTensor c₁ c₂ ρ σ w1₀ x i j) atTop K ∧
    TendstoUniformlyOn
      (fun n x ↦ fderiv ℝ (fun z ↦ heatDirectionTensor c₁ c₂ ρ σ (w1 n) z i j) x)
      (fun x ↦ fderiv ℝ (fun z ↦ heatDirectionTensor c₁ c₂ ρ σ w1₀ z i j) x) atTop K := by
  have hM_entry : ∀ a b : Fin 2,
      TendstoUniformlyOn (fun n x ↦ heatStructureTensor ρ σ (w1 n) x a b)
        (fun x ↦ heatStructureTensor ρ σ w1₀ x a b) atTop K ∧
      TendstoUniformlyOn (fun n x ↦ fderiv ℝ (fun z ↦ heatStructureTensor ρ σ (w1 n) z a b) x)
        (fun x ↦ fderiv ℝ (fun z ↦ heatStructureTensor ρ σ w1₀ z a b) x) atTop K := by
    intro a b
    by_cases hσ0 : σ = 0
    · obtain ⟨hval, hder⟩ :=
        tendstoUniformlyOn_mollifiedGrad_of_weak_L2 hρ hae hae₀ hw_bound hw_weak hK
      have hval_k : ∀ k : Fin 2, TendstoUniformlyOn
          (fun n x ↦ (mollifiedGrad ρ (w1 n) x).ofLp k)
          (fun x ↦ (mollifiedGrad ρ w1₀ x).ofLp k) atTop K := fun k ↦ by
        rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
        filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hval) ε hε] with n hn x hx
        have := PiLp.norm_apply_le (mollifiedGrad ρ w1₀ x - mollifiedGrad ρ (w1 n) x) k
        simpa [Real.dist_eq, dist_eq_norm] using this.trans_lt (hn x hx)
      have hder_k : ∀ k : Fin 2, TendstoUniformlyOn
          (fun n x ↦ fderiv ℝ (fun z ↦ (mollifiedGrad ρ (w1 n) z).ofLp k) x)
          (fun x ↦ fderiv ℝ (fun z ↦ (mollifiedGrad ρ w1₀ z).ofLp k) x) atTop K := fun k ↦ by
        have hfd : ∀ (d : Lp ℝ 1 (volume : Measure Plane)) (x : Plane),
            fderiv ℝ (fun z ↦ (mollifiedGrad ρ d z).ofLp k) x =
              (EuclideanSpace.proj k).comp (fderiv ℝ (mollifiedGrad ρ d) x) := fun d x ↦
          (((EuclideanSpace.proj k : Plane →L[ℝ] ℝ).hasFDerivAt).comp x
            ((contDiff_one_mollifiedGrad hρ d).differentiable (by simp) x).hasFDerivAt).fderiv
        simp_rw [hfd]
        rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
        filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hder) ε hε] with n hn x hx
        rw [dist_eq_norm, ← ContinuousLinearMap.comp_sub]
        have hproj : ‖(EuclideanSpace.proj k : Plane →L[ℝ] ℝ)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
            simpa using PiLp.norm_apply_le v k
        calc ‖(EuclideanSpace.proj k).comp
                (fderiv ℝ (mollifiedGrad ρ w1₀) x - fderiv ℝ (mollifiedGrad ρ (w1 n)) x)‖
            ≤ ‖(EuclideanSpace.proj k : Plane →L[ℝ] ℝ)‖ *
              ‖fderiv ℝ (mollifiedGrad ρ w1₀) x - fderiv ℝ (mollifiedGrad ρ (w1 n)) x‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * ‖fderiv ℝ (mollifiedGrad ρ w1₀) x - fderiv ℝ (mollifiedGrad ρ (w1 n)) x‖ :=
              mul_le_mul_of_nonneg_right hproj (norm_nonneg _)
          _ < ε := by simpa [dist_eq_norm] using hn x hx
      have heq_s : ∀ (d : Lp ℝ 1 (volume : Measure Plane)) (x : Plane),
          heatStructureTensor ρ σ d x a b =
            (mollifiedGrad ρ d x).ofLp a * (mollifiedGrad ρ d x).ofLp b := fun d x ↦ by
        simp [heatStructureTensor_def, hσ0, vecOuter_apply]
      have hcont_k : ∀ k : Fin 2, Continuous (fun x ↦ (mollifiedGrad ρ w1₀ x).ofLp k) := fun k ↦
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) k).comp
          (contDiff_one_mollifiedGrad hρ w1₀).continuous
      have hcont_dk : ∀ k : Fin 2,
          Continuous (fun x ↦ fderiv ℝ (fun z ↦ (mollifiedGrad ρ w1₀ z).ofLp k) x) := fun k ↦
        ((((EuclideanSpace.proj k : Plane →L[ℝ] ℝ).contDiff (n := 1)).comp
          (contDiff_one_mollifiedGrad hρ w1₀)).fderiv_right
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      constructor
      · simp_rw [heq_s]
        simpa [smul_eq_mul] using tendstoUniformlyOn_smul_of_compact hK (hcont_k a) (hcont_k b)
          (hval_k a) (hval_k b)
      · have hfd_prod : ∀ (d : Lp ℝ 1 (volume : Measure Plane)) (x : Plane),
            fderiv ℝ (fun z ↦ heatStructureTensor ρ σ d z a b) x =
              (mollifiedGrad ρ d x).ofLp a •
                fderiv ℝ (fun z ↦ (mollifiedGrad ρ d z).ofLp b) x +
              (mollifiedGrad ρ d x).ofLp b •
                fderiv ℝ (fun z ↦ (mollifiedGrad ρ d z).ofLp a) x := by
          intro d x
          have hf1 : HasFDerivAt (fun z ↦ (mollifiedGrad ρ d z).ofLp a)
              (fderiv ℝ (fun z ↦ (mollifiedGrad ρ d z).ofLp a) x) x :=
            ((((EuclideanSpace.proj a : Plane →L[ℝ] ℝ).contDiff (n := 1)).comp
              (contDiff_one_mollifiedGrad hρ d)).differentiable (by simp) x).hasFDerivAt
          have hf2 : HasFDerivAt (fun z ↦ (mollifiedGrad ρ d z).ofLp b)
              (fderiv ℝ (fun z ↦ (mollifiedGrad ρ d z).ofLp b) x) x :=
            ((((EuclideanSpace.proj b : Plane →L[ℝ] ℝ).contDiff (n := 1)).comp
              (contDiff_one_mollifiedGrad hρ d)).differentiable (by simp) x).hasFDerivAt
          have heq_f : (fun z ↦ heatStructureTensor ρ σ d z a b) =
              fun z ↦ (mollifiedGrad ρ d z).ofLp a * (mollifiedGrad ρ d z).ofLp b :=
            funext (heq_s d)
          rw [heq_f]
          exact (hf1.mul hf2).fderiv
        simp_rw [hfd_prod]
        exact (tendstoUniformlyOn_smul_of_compact hK (hcont_k a) (hcont_dk b) (hval_k a)
            (hder_k b)).add
          (tendstoUniformlyOn_smul_of_compact hK (hcont_k b) (hcont_dk a) (hval_k b) (hder_k a))
    · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
      let g : ℕ → Plane → ℝ := fun n y ↦
        (mollifiedGrad ρ (w1 n) y).ofLp a * (mollifiedGrad ρ (w1 n) y).ofLp b
      let g₀ : Plane → ℝ := fun y ↦
        (mollifiedGrad ρ w1₀ y).ofLp a * (mollifiedGrad ρ w1₀ y).ofLp b
      let M := ((2 / ρ) * max (max R1 ‖w1₀‖) 0) ^ 2
      have hM : 0 ≤ M := sq_nonneg _
      have hg_cont : ∀ n, Continuous (g n) := fun n ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) a).comp
          (contDiff_one_mollifiedGrad hρ (w1 n)).continuous).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) b).comp
          (contDiff_one_mollifiedGrad hρ (w1 n)).continuous)
      have hg0_cont : Continuous g₀ :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) a).comp
          (contDiff_one_mollifiedGrad hρ w1₀).continuous).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) b).comp
          (contDiff_one_mollifiedGrad hρ w1₀).continuous)
      have hbd : ∀ (d : Lp ℝ 1 (volume : Measure Plane)), ‖d‖ ≤ max (max R1 ‖w1₀‖) 0 →
          ∀ y : Plane, |(mollifiedGrad ρ d y).ofLp a * (mollifiedGrad ρ d y).ofLp b| ≤ M := by
        intro d hd y; rw [abs_mul]; dsimp [M]; rw [sq]
        have h1 : ∀ k : Fin 2,
            |(mollifiedGrad ρ d y).ofLp k| ≤ (2 / ρ) * max (max R1 ‖w1₀‖) 0 :=
          fun k ↦ ((PiLp.norm_apply_le _ k).trans (norm_mollifiedGrad_le hρ d y)).trans
            (mul_le_mul_of_nonneg_left hd (by positivity))
        exact mul_le_mul (h1 a) (h1 b) (abs_nonneg _) (by positivity)
      have hg_bound : ∀ n y, |g n y| ≤ M := fun n y ↦
        hbd (w1 n) ((hw1_bound n).trans ((le_max_left R1 ‖w1₀‖).trans (le_max_left _ 0))) y
      have hg0_bound : ∀ y, |g₀ y| ≤ M := fun y ↦
        hbd w1₀ ((le_max_right R1 ‖w1₀‖).trans (le_max_left _ 0)) y
      have hg_unif : ∀ R' : ℝ,
          TendstoUniformlyOn g g₀ atTop (Metric.closedBall (0 : Plane) R') := fun R' ↦ by
        have hval := (tendstoUniformlyOn_mollifiedGrad_of_weak_L2 hρ hae hae₀ hw_bound hw_weak
          (isCompact_closedBall (0 : Plane) R')).1
        have hk : ∀ k : Fin 2, TendstoUniformlyOn
            (fun n y ↦ (mollifiedGrad ρ (w1 n) y).ofLp k)
            (fun y ↦ (mollifiedGrad ρ w1₀ y).ofLp k) atTop (Metric.closedBall (0 : Plane) R') :=
          fun k ↦ by
            rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
            filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hval) ε hε] with n hn y hy
            simpa [Real.dist_eq, dist_eq_norm] using
              (PiLp.norm_apply_le (mollifiedGrad ρ w1₀ y - mollifiedGrad ρ (w1 n) y) k).trans_lt
                (hn y hy)
        have hca := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) a).comp
          (contDiff_one_mollifiedGrad hρ w1₀).continuous
        have hcb := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) b).comp
          (contDiff_one_mollifiedGrad hρ w1₀).continuous
        simpa [g, g₀, smul_eq_mul] using tendstoUniformlyOn_smul_of_compact
          (isCompact_closedBall (0 : Plane) R') hca hcb (hk a) (hk b)
      constructor
      · have h1 := tendstoUniformlyOn_conv_kernel (integrable_heatKernel hσ_pos) hM hg_cont
          hg0_cont hg_bound hg0_bound hg_unif hK
        have heq_v : ∀ (d : Lp ℝ 1 (volume : Measure Plane)) (x : Plane),
            heatStructureTensor ρ σ d x a b =
              ∫ y : Plane, ((mollifiedGrad ρ d y).ofLp a * (mollifiedGrad ρ d y).ofLp b) •
                heatKernel σ (x - y) := fun d x ↦ by
          simp only [heatStructureTensor_def, hσ0, ↓reduceIte, Matrix.of_apply, smul_eq_mul]
          congr 1; ext y; ring
        simpa only [heq_v, g, g₀] using h1
      · have hk_int : Integrable (fun z : Plane ↦ innerSL ℝ (gradHeatKernel σ z)) :=
          (integrable_gradHeatKernel hσ_pos).norm.mono'
            ((innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).continuous.comp
              (contDiff_gradHeatKernel σ).continuous).aestronglyMeasurable
            (Filter.Eventually.of_forall fun z ↦ norm_innerSL_le _)
        have h2 := tendstoUniformlyOn_conv_kernel hk_int hM hg_cont hg0_cont hg_bound hg0_bound
          hg_unif hK
        have heq_fd : ∀ (d : Lp ℝ 1 (volume : Measure Plane)) (x : Plane),
            fderiv ℝ (fun z ↦ heatStructureTensor ρ σ d z a b) x =
              ∫ y : Plane, ((mollifiedGrad ρ d y).ofLp a * (mollifiedGrad ρ d y).ofLp b) •
                innerSL ℝ (gradHeatKernel σ (x - y)) := fun d x ↦
          (hasFDerivAt_heatStructureTensor_entry_pos hρ hσ_pos d a b x).fderiv
        simpa only [heq_fd, g, g₀] using h2
  have hM_val : TendstoUniformlyOn
      (fun n x ↦ (fun a b ↦ heatStructureTensor ρ σ (w1 n) x a b))
      (fun x ↦ (fun a b ↦ heatStructureTensor ρ σ w1₀ x a b)) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 (hM_entry 0 0).1) ε hε,
      (Metric.tendstoUniformlyOn_iff.1 (hM_entry 0 1).1) ε hε,
      (Metric.tendstoUniformlyOn_iff.1 (hM_entry 1 0).1) ε hε,
      (Metric.tendstoUniformlyOn_iff.1 (hM_entry 1 1).1) ε hε] with n h00 h01 h10 h11 x hx
    rw [dist_eq_norm, pi_norm_lt_iff hε]; intro a; rw [pi_norm_lt_iff hε]; intro b
    fin_cases a <;> fin_cases b
    · simpa [Real.dist_eq] using h00 x hx
    · simpa [Real.dist_eq] using h01 x hx
    · simpa [Real.dist_eq] using h10 x hx
    · simpa [Real.dist_eq] using h11 x hx
  have hM_der : TendstoUniformlyOn
      (fun n x ↦ fderiv ℝ (fun z ↦ (fun a b ↦ heatStructureTensor ρ σ (w1 n) z a b)) x)
      (fun x ↦ fderiv ℝ (fun z ↦ (fun a b ↦ heatStructureTensor ρ σ w1₀ z a b)) x) atTop K := by
    let p : Fin 2 → Fin 2 → Mat2 →L[ℝ] ℝ := fun a b ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) b).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) a)
    have hproj_fd : ∀ (d : Lp ℝ 1 (volume : Measure Plane)) (x : Plane) (a b : Fin 2),
        (p a b).comp (fderiv ℝ (fun z ↦ fun u v ↦ heatStructureTensor ρ σ d z u v) x) =
          fderiv ℝ (fun z ↦ heatStructureTensor ρ σ d z a b) x := fun d x a b ↦
      (((p a b).hasFDerivAt).comp x
        ((contDiff_one_heatStructureTensor_space hρ hσ d).differentiable
          (by simp) x).hasFDerivAt).fderiv.symm
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 (hM_entry 0 0).2) (ε / 2) (by linarith),
      (Metric.tendstoUniformlyOn_iff.1 (hM_entry 0 1).2) (ε / 2) (by linarith),
      (Metric.tendstoUniformlyOn_iff.1 (hM_entry 1 0).2) (ε / 2) (by linarith),
      (Metric.tendstoUniformlyOn_iff.1 (hM_entry 1 1).2) (ε / 2) (by linarith)]
      with n h00 h01 h10 h11 x hx
    rw [dist_eq_norm]
    have hle : ‖fderiv ℝ (fun z ↦ fun a b ↦ heatStructureTensor ρ σ w1₀ z a b) x -
        fderiv ℝ (fun z ↦ fun a b ↦ heatStructureTensor ρ σ (w1 n) z a b) x‖ ≤ ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v ↦ ?_
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro a
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro b
      have heval : ((fderiv ℝ (fun z ↦ fun u v ↦ heatStructureTensor ρ σ w1₀ z u v) x -
          fderiv ℝ (fun z ↦ fun u v ↦ heatStructureTensor ρ σ (w1 n) z u v) x) v) a b =
          (fderiv ℝ (fun z ↦ heatStructureTensor ρ σ w1₀ z a b) x -
            fderiv ℝ (fun z ↦ heatStructureTensor ρ σ (w1 n) z a b) x) v := by
        have := congr_arg (fun L : Plane →L[ℝ] ℝ ↦ L v)
          (by rw [ContinuousLinearMap.comp_sub, hproj_fd w1₀ x a b, hproj_fd (w1 n) x a b] :
            (p a b).comp (fderiv ℝ (fun z ↦ fun u v ↦ heatStructureTensor ρ σ w1₀ z u v) x -
              fderiv ℝ (fun z ↦ fun u v ↦ heatStructureTensor ρ σ (w1 n) z u v) x) =
            fderiv ℝ (fun z ↦ heatStructureTensor ρ σ w1₀ z a b) x -
              fderiv ℝ (fun z ↦ heatStructureTensor ρ σ (w1 n) z a b) x)
        simpa [p] using this
      rw [heval]
      refine (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      fin_cases a <;> fin_cases b
      · exact (by simpa [dist_eq_norm] using h00 x hx : _ < ε / 2).le
      · exact (by simpa [dist_eq_norm] using h01 x hx : _ < ε / 2).le
      · exact (by simpa [dist_eq_norm] using h10 x hx : _ < ε / 2).le
      · exact (by simpa [dist_eq_norm] using h11 x hx : _ < ε / 2).le
    linarith
  let F : Mat2 → Mat2 := fun M a b ↦
    directionTensor c₁ c₂ ((1 / 2 : ℝ) • (Matrix.of M + (Matrix.of M)ᵀ)) a b
  obtain ⟨hF_val, hF_der⟩ := tendstoUniformlyOn_comp_C1 (F := F)
    (contDiff_one_directionTensor hc₁ hc₂ hmatch hodd₁ hodd₂)
    (fun n ↦ contDiff_one_heatStructureTensor_space hρ hσ (w1 n))
    (contDiff_one_heatStructureTensor_space hρ hσ w1₀) hK hM_val hM_der
  have hFeq : ∀ (d : Lp ℝ 1 (volume : Measure Plane)) (x : Plane),
      F (fun a b ↦ heatStructureTensor ρ σ d x a b) =
        fun a b ↦ heatDirectionTensor c₁ c₂ ρ σ d x a b := fun d x ↦ by
    ext a b; dsimp only [F]; rw [heatDirectionTensor_def]
    have hof : Matrix.of (fun u v ↦ heatStructureTensor ρ σ d x u v) =
        heatStructureTensor ρ σ d x := rfl
    rw [hof, symm_half_add_transpose (heatStructureTensor_isSymm ρ σ d x)]
  simp_rw [hFeq] at hF_val hF_der
  constructor
  · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hF_val) ε hε] with n hn x hx
    have h1 := (norm_le_pi_norm _ j).trans (norm_le_pi_norm
      ((fun a b ↦ heatDirectionTensor c₁ c₂ ρ σ w1₀ x a b) -
       (fun a b ↦ heatDirectionTensor c₁ c₂ ρ σ (w1 n) x a b)) i)
    simpa [Real.dist_eq, dist_eq_norm] using h1.trans_lt (hn x hx)
  · let pij : Mat2 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) i)
    have hpij_norm : ‖pij‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦ by
      simpa [pij] using (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
    have hproj : ∀ (d : Lp ℝ 1 (volume : Measure Plane)) (x : Plane),
        fderiv ℝ (fun z ↦ heatDirectionTensor c₁ c₂ ρ σ d z i j) x =
          pij.comp (fderiv ℝ (fun z ↦ fun a b ↦ heatDirectionTensor c₁ c₂ ρ σ d z a b) x) :=
      fun d x ↦
        (pij.hasFDerivAt.comp x
          ((contDiff_pi.2 fun a ↦ contDiff_pi.2 fun b ↦
            contDiff_one_heatDirectionTensor_space hρ hσ d hc₁ hc₂ hmatch hodd₁ hodd₂
              a b).differentiable (by simp) x).hasFDerivAt).fderiv
    simp_rw [hproj]
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hF_der) ε hε] with n hn x hx
    rw [dist_eq_norm, ← ContinuousLinearMap.comp_sub]
    calc ‖pij.comp (fderiv ℝ (fun z a b ↦ heatDirectionTensor c₁ c₂ ρ σ w1₀ z a b) x -
            fderiv ℝ (fun z a b ↦ heatDirectionTensor c₁ c₂ ρ σ (w1 n) z a b) x)‖
        ≤ ‖pij‖ * ‖fderiv ℝ (fun z a b ↦ heatDirectionTensor c₁ c₂ ρ σ w1₀ z a b) x -
            fderiv ℝ (fun z a b ↦ heatDirectionTensor c₁ c₂ ρ σ (w1 n) z a b) x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖fderiv ℝ (fun z a b ↦ heatDirectionTensor c₁ c₂ ρ σ w1₀ z a b) x -
            fderiv ℝ (fun z a b ↦ heatDirectionTensor c₁ c₂ ρ σ (w1 n) z a b) x‖ :=
          mul_le_mul_of_nonneg_right hpij_norm (norm_nonneg _)
      _ < ε := by simpa [dist_eq_norm] using hn x hx

end SpatialRegularityAndConvergence

end Papers.arxiv_1804_09991
