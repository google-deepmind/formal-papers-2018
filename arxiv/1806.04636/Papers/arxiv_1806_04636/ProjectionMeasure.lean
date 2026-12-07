module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilel Selmi, "Multifractal dimensions for
   projections of measures", arXiv:1806.04636, https://arxiv.org/abs/1806.04636, DOI:
   https://doi.org/10.5269/bspm.44913. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Measure.Support

/-!
# Orthogonal Projections, Projected Measures, and Convolution Kernels

Formalization of the Section 4 projection subspaces, pushforward measures, Grassmannian and radial
convolution kernels, Fubini projection identity, and spherical layer-cake formula from Bilel Selmi,
*Multifractal dimensions for projections of measures* (`arXiv:1806.04636v2`,
`main.tex`, lines 1032–1088), proved under standard Lean axioms.

## Source correspondence

- `main.tex:1032-1053`: `grassmannSubspace`, `orthProjMap`, `projectedMeasure`,
  `support_projectedMeasure`, `integral_projectedMeasure`.
- `main.tex:1054-1088`: `grassmannKernel`, `radialKernel`, `grassmannConv`, `radialConv`,
  `grassmannConv_eq_integral_projectedMeasure`, `radialConv_eq_integral_Ioi`.

## Formalization notes

None.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1806_04636

/-! ### 1. Subspaces, Orthogonal Projections, and Projected Measures -/

section Projections

/-- The `m`-dimensional subspace `V ⊆ ℝⁿ` corresponding to `P ∈ G_{n,m}`. -/
noncomputable def grassmannSubspace {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range P.1.toLinearMap

theorem grassmannSubspace_def {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    grassmannSubspace P = LinearMap.range P.1.toLinearMap := by rfl

theorem finrank_grassmannSubspace {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    Module.finrank ℝ (grassmannSubspace P) = m :=
  finrank_range_of_mem_projectionGrassmannian P.2

@[simp]
theorem starProjection_grassmannSubspace {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    (grassmannSubspace P).starProjection = P.1 :=
  starProjection_range_eq_self_of_mem_projectionGrassmannian P.2

/-- The orthogonal projection `π_V : ℝⁿ →L[ℝ] V` onto `V = grassmannSubspace P`. -/
noncomputable def orthProjMap {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] grassmannSubspace P :=
  (grassmannSubspace P).orthogonalProjectionOnto

theorem orthProjMap_def {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    orthProjMap P = (grassmannSubspace P).orthogonalProjectionOnto := by rfl

@[simp, grind =]
theorem coe_orthProjMap_apply {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    (x : EuclideanSpace ℝ (Fin n)) :
    (orthProjMap P x : EuclideanSpace ℝ (Fin n)) = P.1 x := by
  rw [orthProjMap_def, Submodule.coe_orthogonalProjectionOnto_apply,
    starProjection_grassmannSubspace]

@[grind =]
theorem norm_orthProjMap {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    (x : EuclideanSpace ℝ (Fin n)) : ‖orthProjMap P x‖ = ‖P.1 x‖ := by
  rw [← Submodule.norm_coe (orthProjMap P x), coe_orthProjMap_apply]

@[simp]
theorem dist_orthProjMap {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    (x y : EuclideanSpace ℝ (Fin n)) :
    dist (orthProjMap P x) (orthProjMap P y) = ‖P.1 (x - y)‖ := by
  rw [dist_eq_norm, ← map_sub, norm_orthProjMap]

/-- The projected measure `μ_V = μ.map (orthProjMap P)` on `V = grassmannSubspace P`. -/
noncomputable def projectedMeasure {n m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    Measure (grassmannSubspace P) := μ.map (orthProjMap P)

theorem projectedMeasure_def {n m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    projectedMeasure μ P = μ.map (orthProjMap P) := by rfl

@[simp]
theorem projectedMeasure_apply {n m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    {A : Set (grassmannSubspace P)} (hA : MeasurableSet A) :
    projectedMeasure μ P A = μ (orthProjMap P ⁻¹' A) := by
  rw [projectedMeasure_def, Measure.map_apply (orthProjMap P).continuous.measurable hA]

instance instIsFiniteMeasureProjectedMeasure {n m : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ]
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    IsFiniteMeasure (projectedMeasure μ P) :=
  ⟨by rw [projectedMeasure_apply μ P MeasurableSet.univ, preimage_univ]; exact measure_lt_top μ _⟩

instance instIsProbabilityMeasureProjectedMeasure {n m : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    IsProbabilityMeasure (projectedMeasure μ P) := by
  rw [projectedMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (orthProjMap P).continuous.measurable.aemeasurable).2 inferInstance

theorem projectedMeasure_closedBall {n m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    projectedMeasure μ P (Metric.closedBall (orthProjMap P x) r) =
      μ {y | ‖P.1 (y - x)‖ ≤ r} := by
  rw [projectedMeasure_apply μ P measurableSet_closedBall]; congr 1; ext y; simp [mem_closedBall]

theorem projectedMeasure_real_closedBall {n m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r) =
      μ.real {y | ‖P.1 (y - x)‖ ≤ r} := by
  simp [Measure.real, projectedMeasure_closedBall]

theorem support_projectedMeasure {n m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hK : IsCompact (Measure.support μ))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    (projectedMeasure μ P).support = orthProjMap P '' Measure.support μ ∧
      IsCompact (projectedMeasure μ P).support := by
  have heq : (projectedMeasure μ P).support = orthProjMap P '' Measure.support μ := by
    rw [projectedMeasure_def, Measure.support_map_eq_closure_image μ Measure.support_mem_ae
      (orthProjMap P).continuous]
    exact (hK.image (orthProjMap P).continuous).isClosed.closure_eq
  exact ⟨heq, heq ▸ hK.image (orthProjMap P).continuous⟩

theorem integral_projectedMeasure {n m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    {f : grassmannSubspace P → ℝ} (hf : Integrable f (projectedMeasure μ P)) :
    ∫ y, f y ∂projectedMeasure μ P = ∫ x, f (orthProjMap P x) ∂μ := by
  rw [projectedMeasure_def,
    integral_map (orthProjMap P).continuous.measurable.aemeasurable hf.aestronglyMeasurable]

theorem integral_projectedMeasure_of_continuous {n m : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ]
    (hK : IsCompact (Measure.support μ))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    {f : grassmannSubspace P → ℝ} (hf : Continuous f) :
    ∫ y, f y ∂projectedMeasure μ P = ∫ x, f (orthProjMap P x) ∂μ := by
  have hint : IntegrableOn f (projectedMeasure μ P).support (projectedMeasure μ P) :=
    hf.continuousOn.integrableOn_compact (support_projectedMeasure μ hK P).2
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
    (Filter.eventually_mem_set.mpr Measure.support_mem_ae)] at hint
  exact integral_projectedMeasure μ P hint

end Projections

/-! ### 2. Grassmannian and Radial Kernels, Convolutions, Fubini, and Layer Cake -/

section KernelsAndConvolutions

/-- Grassmannian projection kernel `\overline{\phi}_r^m(x)`. -/
noncomputable def grassmannKernel (n m : ℕ) (hm : m ≤ n) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (grassmannianMeasure n m hm).real {P | ‖P.1 x‖ ≤ r}

theorem grassmannKernel_def (n m : ℕ) (hm : m ≤ n) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    grassmannKernel n m hm r x = (grassmannianMeasure n m hm).real {P | ‖P.1 x‖ ≤ r} := by rfl

theorem grassmannKernel_nonneg (n m : ℕ) (hm : m ≤ n) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ grassmannKernel n m hm r x := ENNReal.toReal_nonneg

theorem grassmannKernel_le_one (n m : ℕ) (hm : m ≤ n) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    grassmannKernel n m hm r x ≤ 1 := by
  rw [grassmannKernel_def]; exact (measureReal_mono (subset_univ _)).trans_eq (by simp)

theorem grassmannKernel_eq_one_of_norm_le {n m : ℕ} (hm : m ≤ n) {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ r) : grassmannKernel n m hm r x = 1 := by
  have huniv : {P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m | ‖P.1 x‖ ≤ r} = univ :=
    eq_univ_of_forall fun P ↦ ((P.1.le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg x)
        (norm_le_one_of_mem_projectionGrassmannian P.2))).trans hx
  rw [grassmannKernel_def, huniv]; simp

/-- Joint closedness of the projection-norm condition `‖P x‖ ≤ r` on `ℝⁿ × G_{n,m}`. -/
theorem isClosed_pair_norm_apply_le (n m : ℕ) (r : ℝ) :
    IsClosed {p : EuclideanSpace ℝ (Fin n) ×
      projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m | ‖p.2.1 p.1‖ ≤ r} :=
  isClosed_le ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanSpace ℝ (Fin n))).isBoundedBilinearMap.continuous.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst) |>.norm) continuous_const

theorem measurable_grassmannKernel (n m : ℕ) (hm : m ≤ n) (r : ℝ) :
    Measurable (grassmannKernel n m hm r) := by
  rw [show grassmannKernel n m hm r = fun x ↦
      ((grassmannianMeasure n m hm) (Prod.mk x ⁻¹'
        {p | ‖p.2.1 p.1‖ ≤ r})).toReal from funext fun _ ↦ rfl]
  exact (measurable_measure_prodMk_left (ν := grassmannianMeasure n m hm)
    (isClosed_pair_norm_apply_le n m r).measurableSet).ennreal_toReal

/-- Radial convolution kernel `\phi_r^m(x) = \min\{1, r^m |x|^{-m}\}` (extended by `1` on
`‖x‖ ≤ r`). -/
noncomputable def radialKernel {n : ℕ} (m : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖x‖ ≤ r then 1 else (r / ‖x‖) ^ m

theorem radialKernel_def {n : ℕ} (m : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    radialKernel m r x = if ‖x‖ ≤ r then 1 else (r / ‖x‖) ^ m := by rfl

@[simp]
theorem radialKernel_zero {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    radialKernel m r (0 : EuclideanSpace ℝ (Fin n)) = 1 := by simp [radialKernel_def, hr]

theorem radialKernel_eq_one_of_norm_le {n : ℕ} (m : ℕ) {r : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ r) : radialKernel m r x = 1 := by simp [radialKernel_def, hx]

theorem radialKernel_eq_min {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    radialKernel m r x = min 1 (r ^ m * ‖x‖ ^ (-(m : ℝ))) := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [radialKernel_def, Real.rpow_neg hnx.le, Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow]
  by_cases h : ‖x‖ ≤ r
  · simp [h, one_le_pow₀ ((one_le_div hnx).mpr h)]
  · simp [h, pow_le_one₀ (div_nonneg hr hnx.le) ((div_le_one hnx).mpr (lt_of_not_ge h).le)]

theorem radialKernel_nonneg {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ radialKernel m r x := by
  rw [radialKernel_def]; split_ifs
  · exact zero_le_one
  · exact pow_nonneg (div_nonneg hr (norm_nonneg x)) m

theorem radialKernel_le_one {n : ℕ} (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin n)) : radialKernel m r x ≤ 1 := by
  rw [radialKernel_def]; split_ifs with h
  · exact le_rfl
  · have hnx : 0 < ‖x‖ := lt_of_le_of_lt hr (lt_of_not_ge h)
    exact pow_le_one₀ (div_nonneg hr hnx.le) ((div_le_one hnx).mpr (lt_of_not_ge h).le)

theorem radialKernel_mono {n : ℕ} (m : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂)
    (x : EuclideanSpace ℝ (Fin n)) : radialKernel m r₁ x ≤ radialKernel m r₂ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hr₁, hr₁.trans h]
  · rw [radialKernel_eq_min m hr₁ hx, radialKernel_eq_min m (hr₁.trans h) hx]
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hr₁ h m) (Real.rpow_nonneg (norm_nonneg x) _))

theorem measurable_radialKernel {n : ℕ} (m : ℕ) (r : ℝ) :
    Measurable (radialKernel (n := n) m r) := by
  rw [show radialKernel (n := n) m r = fun x ↦ if ‖x‖ ≤ r then 1 else (r / ‖x‖) ^ m from
    funext fun x ↦ radialKernel_def m r x]
  exact Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet measurable_const
    ((measurable_const.div continuous_norm.measurable).pow_const m)

/-- Convolution `μ * \overline{\phi}_r^m(x)`. -/
noncomputable def grassmannConv {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (m : ℕ) (hm : m ≤ n) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, grassmannKernel n m hm r (x - y) ∂μ

theorem grassmannConv_def {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (m : ℕ) (hm : m ≤ n) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    grassmannConv μ m hm r x = ∫ y, grassmannKernel n m hm r (x - y) ∂μ := by rfl

/-- Convolution `μ * \phi_r^m(x)`. -/
noncomputable def radialConv {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (m : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, radialKernel m r (x - y) ∂μ

theorem radialConv_def {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (m : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    radialConv μ m r x = ∫ y, radialKernel m r (x - y) ∂μ := by rfl

theorem integrable_radialKernel_sub {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure μ] (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ radialKernel m r (x - y)) μ :=
  Integrable.of_bound
    ((measurable_radialKernel m r).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (radialKernel_nonneg m hr _)]; exact radialKernel_le_one m hr _)

theorem integrable_grassmannKernel_sub {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure μ] (m : ℕ) (hm : m ≤ n) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ grassmannKernel n m hm r (x - y)) μ :=
  Integrable.of_bound
    ((measurable_grassmannKernel n m hm r).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (grassmannKernel_nonneg n m hm r _)]
      exact grassmannKernel_le_one n m hm r _)

theorem radialConv_nonneg {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ radialConv μ m r x := by
  rw [radialConv_def]; exact integral_nonneg fun y ↦ radialKernel_nonneg m hr (x - y)

theorem radialConv_le_one {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin n)) :
    radialConv μ m r x ≤ 1 := by
  rw [radialConv_def]
  exact (integral_mono (integrable_radialKernel_sub μ m hr x) (integrable_const 1)
    fun y ↦ radialKernel_le_one m hr (x - y)).trans_eq (by simp)

theorem radialConv_mono {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure μ] (m : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂)
    (x : EuclideanSpace ℝ (Fin n)) : radialConv μ m r₁ x ≤ radialConv μ m r₂ x := by
  rw [radialConv_def, radialConv_def]
  exact integral_mono (integrable_radialKernel_sub μ m hr₁ x)
    (integrable_radialKernel_sub μ m (hr₁.trans h) x) fun y ↦ radialKernel_mono m hr₁ h (x - y)

/-- **Fubini projection average** (Section 4, `main.tex:1076-1078`):
`μ * \overline{\phi}_r^m(x) = ∫_{G_{n,m}} \mu_V(B(\pi_V(x), r))\,d\gamma_{n,m}(V)`. -/
theorem grassmannConv_eq_integral_projectedMeasure {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ]
    (m : ℕ) (hm : m ≤ n) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    grassmannConv μ m hm r x =
      ∫ P, (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r)
        ∂grassmannianMeasure n m hm := by
  let S : Set (EuclideanSpace ℝ (Fin n) ×
      projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) := {p | ‖p.2.1 (x - p.1)‖ ≤ r}
  have hS_meas : MeasurableSet S :=
    (isClosed_le ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n))).isBoundedBilinearMap.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_const.sub continuous_fst))).norm continuous_const).measurableSet
  have hf : Integrable (S.indicator (fun _ ↦ (1 : ℝ)))
      (μ.prod (grassmannianMeasure n m hm)) :=
    Integrable.of_bound (measurable_const.indicator hS_meas).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun p ↦ by by_cases hp : p ∈ S <;> simp [hp])
  have hLHS : grassmannConv μ m hm r x =
      ∫ p, S.indicator (fun _ ↦ (1 : ℝ)) p ∂(μ.prod (grassmannianMeasure n m hm)) := by
    rw [integral_prod _ hf, grassmannConv_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    have heq : (fun P ↦ S.indicator (fun _ ↦ (1 : ℝ)) (y, P)) =
        (Prod.mk y ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) := rfl
    rw [heq, integral_indicator (hS_meas.preimage measurable_prodMk_left),
      setIntegral_const, smul_eq_mul, mul_one, grassmannKernel_def]; rfl
  have hRHS : (∫ P, (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r)
        ∂grassmannianMeasure n m hm) =
      ∫ p, S.indicator (fun _ ↦ (1 : ℝ)) p ∂(μ.prod (grassmannianMeasure n m hm)) := by
    rw [integral_prod_symm _ hf]
    refine integral_congr_ae (Filter.Eventually.of_forall fun P ↦ ?_); dsimp only
    have hpre : (fun y ↦ (y, P)) ⁻¹' S = {y | ‖P.1 (y - x)‖ ≤ r} := by
      ext y; simp [S, norm_sub_rev]
    have heq : (fun y ↦ S.indicator (fun _ ↦ (1 : ℝ)) (y, P)) =
        ((fun y ↦ (y, P)) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) := rfl
    rw [heq, integral_indicator (hS_meas.preimage measurable_prodMk_right),
      setIntegral_const, smul_eq_mul, mul_one, hpre, projectedMeasure_real_closedBall]
  exact hLHS.trans hRHS.symm

/-- Tail Lebesgue integral of `m * u^(-(m+1))` on `(a, ∞)`. -/
theorem lintegral_rpow_neg_succ_Ioi {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    ∫⁻ u in Set.Ioi a, ENNReal.ofReal ((m : ℝ) * u ^ (-((m : ℝ) + 1))) =
      ENNReal.ofReal (a ^ (-(m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hp : -((m : ℝ) + 1) < -1 := by linarith
  have heq : ∫ u in Set.Ioi a, (m : ℝ) * u ^ (-((m : ℝ) + 1)) = a ^ (-(m : ℝ)) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hp ha,
      show -((m : ℝ) + 1) + 1 = -(m : ℝ) by ring]
    field_simp [hm_pos.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioi_rpow_of_lt hp ha).const_mul _)]
  · rw [heq]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg hm_pos.le (Real.rpow_nonneg (ha.trans hu).le _)

/-- Extended-nonnegative spherical layer-cake formula for `radialKernel`. -/
theorem lintegral_radialKernel_sub_eq {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure μ] {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y, ENNReal.ofReal (radialKernel m r (x - y)) ∂μ =
      ENNReal.ofReal ((m : ℝ) * r ^ m) *
        ∫⁻ u in Set.Ioi r, ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) *
          μ (Metric.closedBall x u) := by
  let S₁ : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {p | p.1 ∈ Metric.closedBall x p.2}
  let f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ≥0∞ := fun y u ↦
    S₁.indicator (fun p ↦ ENNReal.ofReal ((m : ℝ) * p.2 ^ (-((m : ℝ) + 1)))) (y, u)
  have hclosed₁ : IsClosed S₁ := isClosed_le (continuous_fst.dist continuous_const) continuous_snd
  have hclosed₂ : IsClosed {p : ℝ × EuclideanSpace ℝ (Fin n) | p.2 ∈ Metric.closedBall x p.1} :=
    isClosed_le (continuous_snd.dist continuous_const) continuous_fst
  have hf_meas : Measurable (Function.uncurry f) :=
    (measurable_const.mul (measurable_snd.pow_const _)).ennreal_ofReal.indicator
      hclosed₁.measurableSet
  have hswap := lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Set.Ioi r))
    hf_meas.aemeasurable
  have hLHS : ∫⁻ y, ∫⁻ u in Set.Ioi r, f y u ∂volume ∂μ =
      (ENNReal.ofReal (r ^ m))⁻¹ * ∫⁻ y, ENNReal.ofReal (radialKernel m r (x - y)) ∂μ := by
    have hrm_pos : 0 < r ^ m := pow_pos hr m
    have hmeas_y : Measurable (fun y ↦ ENNReal.ofReal (radialKernel m r (x - y))) :=
      ((measurable_radialKernel m r).comp (measurable_const.sub measurable_id)).ennreal_ofReal
    rw [← lintegral_const_mul _ hmeas_y]
    refine lintegral_congr fun y ↦ ?_
    let a : ℝ := max r ‖x - y‖
    have ha : 0 < a := lt_of_lt_of_le hr (le_max_left _ _)
    have hdiff : (Set.Ioi r ∩ {u | y ∈ Metric.closedBall x u} : Set ℝ) =ᵐ[volume]
        Set.Ioi a := by
      have hae : ∀ᵐ u : ℝ ∂volume, u ≠ ‖x - y‖ := by
        simp [ae_iff]
      filter_upwards [hae] with u hu
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Metric.mem_closedBall,
        dist_eq_norm, norm_sub_rev y x, a, max_lt_iff]
      constructor
      · rintro ⟨hur, hyu⟩
        exact ⟨hur, lt_of_le_of_ne hyu hu.symm⟩
      · rintro ⟨hur, hyu⟩
        exact ⟨hur, hyu.le⟩
    have hind : ∫⁻ u in Set.Ioi r, f y u = ENNReal.ofReal (a ^ (-(m : ℝ))) := by
      have hfun : (Set.Ioi r).indicator (f y) =
          (Set.Ioi r ∩ {u | y ∈ Metric.closedBall x u}).indicator
            (fun u ↦ ENNReal.ofReal ((m : ℝ) * u ^ (-((m : ℝ) + 1)))) := by
        ext u
        by_cases hu : u ∈ Set.Ioi r
        · by_cases hy : y ∈ Metric.closedBall x u
          · rw [Set.indicator_of_mem (s := Set.Ioi r) hu,
              Set.indicator_of_mem (s := Set.Ioi r ∩ _) ⟨hu, hy⟩]
            exact Set.indicator_of_mem (show (y, u) ∈ S₁ from hy) _
          · rw [Set.indicator_of_mem (s := Set.Ioi r) hu,
              Set.indicator_of_notMem (s := Set.Ioi r ∩ _) (fun h ↦ hy h.2)]
            exact Set.indicator_of_notMem (show (y, u) ∉ S₁ from hy) _
        · rw [Set.indicator_of_notMem (s := Set.Ioi r) hu,
            Set.indicator_of_notMem (s := Set.Ioi r ∩ _) (fun h ↦ hu h.1)]
      have hmeas_set : MeasurableSet (Set.Ioi r ∩ {u | y ∈ Metric.closedBall x u}) :=
        measurableSet_Ioi.inter
          (measurableSet_le measurable_const measurable_id :
            MeasurableSet {u : ℝ | y ∈ Metric.closedBall x u})
      rw [← lintegral_indicator measurableSet_Ioi, hfun, lintegral_indicator hmeas_set,
        Measure.restrict_congr_set hdiff, lintegral_rpow_neg_succ_Ioi hm ha]
    rw [hind, ← ENNReal.ofReal_inv_of_pos hrm_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hrm_pos.le)]
    congr 1
    by_cases hxy : ‖x - y‖ ≤ r
    · simp [a, hxy, radialKernel_eq_one_of_norm_le m hxy, Real.rpow_neg hr.le]
    · have hlt : r < ‖x - y‖ := lt_of_not_ge hxy
      rw [show a = ‖x - y‖ from max_eq_right hlt.le, radialKernel_def]
      simp only [hxy, ite_false, Real.rpow_neg (lt_trans hr hlt).le, Real.rpow_natCast,
        div_eq_mul_inv, mul_pow, inv_pow]
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hr.ne'), one_mul]
  have hmeas_u : Measurable (fun u : ℝ ↦
      ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) * μ (Metric.closedBall x u)) :=
    (measurable_id.pow_const _).ennreal_ofReal.mul
      (measurable_measure_prodMk_left (ν := μ) hclosed₂.measurableSet)
  have hRHS : ∫⁻ u in Set.Ioi r, ∫⁻ y, f y u ∂μ = ENNReal.ofReal (m : ℝ) *
      ∫⁻ u in Set.Ioi r, ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) * μ (Metric.closedBall x u) := by
    rw [← lintegral_const_mul _ hmeas_u]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hfy : (fun y ↦ f y u) = (Metric.closedBall x u).indicator
        (fun _ ↦ ENNReal.ofReal ((m : ℝ) * u ^ (-((m : ℝ) + 1)))) := rfl
    rw [hfy, lintegral_indicator measurableSet_closedBall, setLIntegral_const,
      ENNReal.ofReal_mul (Nat.cast_nonneg m), mul_assoc]
  rw [hswap, hRHS] at hLHS
  have hrm0 : ENNReal.ofReal (r ^ m) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr m)).ne'
  calc ∫⁻ y, ENNReal.ofReal (radialKernel m r (x - y)) ∂μ
      = ENNReal.ofReal (r ^ m) * ((ENNReal.ofReal (r ^ m))⁻¹ *
          ∫⁻ y, ENNReal.ofReal (radialKernel m r (x - y)) ∂μ) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hrm0 ENNReal.ofReal_ne_top, one_mul]
    _ = ENNReal.ofReal ((m : ℝ) * r ^ m) *
          ∫⁻ u in Set.Ioi r, ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) *
            μ (Metric.closedBall x u) := by
        rw [← hLHS, ← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hr m).le, mul_comm (r ^ m)]

/-- Layer-cake / spherical integral identity for `radialConv`. -/
theorem radialConv_eq_integral_Ioi {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure μ] {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) :
    radialConv μ m r x =
      (m : ℝ) * r ^ m *
        ∫ u in Set.Ioi r, u ^ (-((m : ℝ) + 1)) * μ.real (Metric.closedBall x u) := by
  have hclosed : IsClosed {p : ℝ × EuclideanSpace ℝ (Fin n) | p.2 ∈ Metric.closedBall x p.1} :=
    isClosed_le (continuous_snd.dist continuous_const) continuous_fst
  have hmeas_ball : Measurable fun u : ℝ ↦ μ.real (Metric.closedBall x u) :=
    (measurable_measure_prodMk_left (ν := μ) hclosed.measurableSet).ennreal_toReal
  have hp : -((m : ℝ) + 1) < -1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-((m : ℝ) + 1)) * μ.real (Metric.closedBall x u))
      (Set.Ioi r) := by
    refine ((integrableOn_Ioi_rpow_of_lt hp hr).mul_const (μ.real Set.univ)).mono'
      ((measurable_id.pow_const _).mul hmeas_ball).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hr.trans hu).le _) measureReal_nonneg)]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _))
      (Real.rpow_nonneg (hr.trans hu).le _)
  have hLHS : ENNReal.ofReal (radialConv μ m r x) =
      ∫⁻ y, ENNReal.ofReal (radialKernel m r (x - y)) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (integrable_radialKernel_sub μ m hr.le x)
      (Filter.Eventually.of_forall fun y ↦ radialKernel_nonneg m hr.le (x - y))
  have hRHS : ENNReal.ofReal ((m : ℝ) * r ^ m *
        ∫ u in Set.Ioi r, u ^ (-((m : ℝ) + 1)) * μ.real (Metric.closedBall x u)) =
      ENNReal.ofReal ((m : ℝ) * r ^ m) *
        ∫⁻ u in Set.Ioi r, ENNReal.ofReal (u ^ (-((m : ℝ) + 1))) *
          μ (Metric.closedBall x u) := by
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hint]
    · congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hr.trans hu).le _),
        Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (Real.rpow_nonneg (hr.trans hu).le _) measureReal_nonneg
  exact (ENNReal.ofReal_eq_ofReal_iff (radialConv_nonneg μ m hr.le x)
    (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (Real.rpow_nonneg (hr.trans hu).le _) measureReal_nonneg))).mp
    (hLHS.trans (lintegral_radialKernel_sub_eq μ hm hr x) |>.trans hRHS.symm)

end KernelsAndConvolutions

end Papers.arxiv_1806_04636

end
