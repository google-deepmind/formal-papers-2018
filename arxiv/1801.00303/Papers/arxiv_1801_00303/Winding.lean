module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Galvin, "An elementary proof of an
   isoperimetric inequality for paths with finite $p$-variation", arXiv:1801.00303v1,
   https://arxiv.org/abs/1801.00303. Original paper copyright (c) 2016-2018 George Galvin
   (August 2016 manuscript, submitted 2017-12-31), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1801_00303.Defs
public import TauCeti.Topology.Circle.Degree

/-!
# Unit Direction Map, Angle Lifts, and Planar Winding Number

Unit direction map `unitDirection`, continuous angle lifts `IsAngleLift`, induced circle paths and
loops `directionCirclePath` and `directionCircleLoop`, existence and lift independence of total
angle change, the planar winding number `planarWindingNumber`, identification with topological
circle degree `Circle.degree`, dog-on-a-leash perturbation invariance, local constancy off the
curve trace, and Borel measurability, formalized from George Galvin, *An elementary proof of an
isoperimetric inequality for paths with finite $p$-variation* (`arXiv:1801.00303v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1801_00303.unitDirection`, `Papers.arxiv_1801_00303.unitDirection_def`,
  `Papers.arxiv_1801_00303.norm_unitDirection`,
  `Papers.arxiv_1801_00303.planeEquivComplex_unitDirection`: unit direction vector from a
  reference point to a planar curve and its complex identification.
- `Papers.arxiv_1801_00303.IsAngleLift`, `Papers.arxiv_1801_00303.isAngleLift_def`,
  `Papers.arxiv_1801_00303.isAngleLift_iff`, `Papers.arxiv_1801_00303.exists_isAngleLift`,
  `Papers.arxiv_1801_00303.angleLift_sub_eq`,
  `Papers.arxiv_1801_00303.angleLift_sub_div_two_pi_eq`: continuous angle lifts on `[0, 1]`,
  existence for continuous paths avoiding `z`, and independence of normalized total angle change.
- `Papers.arxiv_1801_00303.directionCirclePt`,
  `Papers.arxiv_1801_00303.coe_directionCirclePt`,
  `Papers.arxiv_1801_00303.ne_of_notMem_image_Icc`,
  `Papers.arxiv_1801_00303.directionCirclePath`,
  `Papers.arxiv_1801_00303.coe_directionCirclePath_apply`,
  `Papers.arxiv_1801_00303.directionCircleLoop`,
  `Papers.arxiv_1801_00303.coe_directionCircleLoop_apply`: induced points, paths, and loops in
  `Circle` for planar curves avoiding `z`.
- `Papers.arxiv_1801_00303.planarWindingNumber`,
  `Papers.arxiv_1801_00303.planarWindingNumber_def`,
  `Papers.arxiv_1801_00303.planarWindingNumber_of_mem`,
  `Papers.arxiv_1801_00303.planarWindingNumber_of_not_continuousOn`,
  `Papers.arxiv_1801_00303.planarWindingNumber_eq_angleChange_div`,
  `Papers.arxiv_1801_00303.planarWindingNumber_eq_of_isAngleLift`,
  `Papers.arxiv_1801_00303.planarWindingNumber_eq_degree`,
  `Papers.arxiv_1801_00303.exists_int_planarWindingNumber`,
  `Papers.arxiv_1801_00303.planarWindingNumber_const`,
  `Papers.arxiv_1801_00303.planarWindingNumber_congr`,
  `Papers.arxiv_1801_00303.planarWindingNumber_add_const`,
  `Papers.arxiv_1801_00303.planarWindingNumber_sub_const`,
  `Papers.arxiv_1801_00303.planarWindingNumber_eq_of_norm_sub_lt`: planar winding number,
  angle-lift and integer-degree formulas, invariance under congruence and translation, and
  dog-on-a-leash perturbation stability.
- `Papers.arxiv_1801_00303.eventually_planarWindingNumber_eq`,
  `Papers.arxiv_1801_00303.isLocallyConstant_planarWindingNumber_restrict`,
  `Papers.arxiv_1801_00303.continuousOn_planarWindingNumber_compl`,
  `Papers.arxiv_1801_00303.measurable_planarWindingNumber`: local constancy off the curve trace,
  continuity on the complement, and Borel measurability on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Corresponds to Definition 2.4 of `arXiv:1801.00303v1` (`GalvinWindingNumber.tex` lines 104–113):
`unitDirection`, `IsAngleLift`, `exists_isAngleLift`, `angleLift_sub_div_two_pi_eq`,
`planarWindingNumber`, and `planarWindingNumber_eq_of_isAngleLift`, together with degree,
perturbation, local constancy, and measurability properties used in Sections 2 and 3.
-/

public section

open Filter MeasureTheory Set
open scoped Topology unitInterval

namespace Papers.arxiv_1801_00303

/-! ### 1. Unit direction map and continuous angle lifts -/

/-- The unit direction vector `(γ t - z) / ‖γ t - z‖` in `EuclideanSpace ℝ (Fin 2)` from `z`
toward `γ t`. -/
noncomputable def unitDirection (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ‖γ t - z‖⁻¹ • (γ t - z)

/-- Explicit unfolding of `unitDirection`. -/
theorem unitDirection_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : unitDirection γ z t = ‖γ t - z‖⁻¹ • (γ t - z) := by rfl

/-- When `γ t ≠ z`, `unitDirection γ z t` has Euclidean norm `1`. -/
theorem norm_unitDirection {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {z : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (hne : γ t ≠ z) : ‖unitDirection γ z t‖ = 1 := by
  have hpos : 0 < ‖γ t - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [unitDirection_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- Image of `unitDirection γ z t` under `planeEquivComplex`. -/
theorem planeEquivComplex_unitDirection (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planeEquivComplex (unitDirection γ z t) =
      (planeEquivComplex (γ t) - planeEquivComplex z) /
        ‖planeEquivComplex (γ t) - planeEquivComplex z‖ := by
  rw [unitDirection_def, map_smul, map_sub, ← LinearIsometryEquiv.norm_map planeEquivComplex,
    map_sub, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

/-- Predicate that `θ : ℝ → ℝ` is a continuous angle lift of `unitDirection γ z` on `[0, 1]`,
satisfying `unitDirection γ z t = (cos (θ t), sin (θ t))` for all `t ∈ Set.Icc 0 1`. -/
def IsAngleLift (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2))
    (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Icc 0 1) ∧
    ∀ t ∈ Icc 0 1, unitDirection γ z t = planeVec (Real.cos (θ t)) (Real.sin (θ t))

/-- Explicit unfolding of `IsAngleLift`. -/
theorem isAngleLift_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2))
    (θ : ℝ → ℝ) :
    IsAngleLift γ z θ ↔
      ContinuousOn θ (Icc 0 1) ∧
        ∀ t ∈ Icc 0 1, unitDirection γ z t = planeVec (Real.cos (θ t)) (Real.sin (θ t)) :=
  Iff.rfl

/-- Simp characterization of `IsAngleLift γ z θ`. -/
@[simp, grind =]
theorem isAngleLift_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {z : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → ℝ} :
    IsAngleLift γ z θ ↔
      ContinuousOn θ (Icc 0 1) ∧
        ∀ t ∈ Icc 0 1, unitDirection γ z t = planeVec (Real.cos (θ t)) (Real.sin (θ t)) :=
  Iff.rfl

private lemma planeVec_cos_sin_eq_iff_exp_eq {v : EuclideanSpace ℝ (Fin 2)} {φ : ℝ} :
    v = planeVec (Real.cos φ) (Real.sin φ) ↔ planeEquivComplex v = (Circle.exp φ : ℂ) := by
  rw [← planeEquivComplex.injective.eq_iff, planeEquivComplex_planeVec, Circle.coe_exp,
    Complex.exp_ofReal_mul_I]

/-! ### 2. Induced circle paths, loops, and lift existence -/

/-- Unit circle point corresponding to `(v - z) / ‖v - z‖` for `v ≠ z`. -/
noncomputable def directionCirclePt (v z : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ z) : Circle :=
  ⟨planeEquivComplex (‖v - z‖⁻¹ • (v - z)), mem_sphere_zero_iff_norm.mpr <| by
    rw [LinearIsometryEquiv.norm_map]; exact norm_unitDirection (γ := fun _ ↦ v) (t := 0) hv⟩

/-- Complex coercion of `directionCirclePt v z hv` as the normalized complex difference. -/
@[simp]
theorem coe_directionCirclePt (v z : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ z) :
    (directionCirclePt v z hv : ℂ) =
      (planeEquivComplex v - planeEquivComplex z) /
        ‖planeEquivComplex v - planeEquivComplex z‖ :=
  planeEquivComplex_unitDirection (fun _ ↦ v) z 0

/-- Pointwise avoidance `γ t ≠ z` on `[0, 1]` from `z ∉ γ '' Set.Icc 0 1`. -/
theorem ne_of_notMem_image_Icc {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ γ '' Icc 0 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    γ t ≠ z :=
  fun heq ↦ hz ⟨t, ht, heq⟩

/-- Canonical `Path` in `Circle` induced by `t ↦ unitDirection γ z t` for a continuous planar path
`γ` on `[0, 1]` avoiding `z`. -/
noncomputable def directionCirclePath {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousOn γ (Icc 0 1)) (hz : z ∉ γ '' Icc 0 1) :
    Path (directionCirclePt (γ 0) z (ne_of_notMem_image_Icc hz (left_mem_Icc.mpr zero_le_one)))
      (directionCirclePt (γ 1) z
        (ne_of_notMem_image_Icc hz (right_mem_Icc.mpr zero_le_one))) where
  toFun t := directionCirclePt (γ t) z (ne_of_notMem_image_Icc hz t.2)
  continuous_toFun := by
    have hγc : Continuous (fun t : I ↦ γ t) := continuousOn_iff_continuous_domRestrict.mp hcont
    have hsub : Continuous (fun t : I ↦ γ t - z) := hγc.sub continuous_const
    have hne : ∀ t : I, ‖γ t - z‖ ≠ 0 := fun t ↦
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne_of_notMem_image_Icc hz t.2))
    exact Continuous.subtype_mk
      (planeEquivComplex.continuous.comp ((hsub.norm.inv₀ hne).smul hsub)) _
  source' := rfl
  target' := rfl

/-- Complex coercion of `directionCirclePath hcont hz t` equals
`planeEquivComplex (unitDirection γ z t)`. -/
@[simp]
theorem coe_directionCirclePath_apply {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousOn γ (Icc 0 1)) (hz : z ∉ γ '' Icc 0 1)
    (t : I) :
    (directionCirclePath hcont hz t : ℂ) = planeEquivComplex (unitDirection γ z t) := by
  rfl

/-- Canonical closed loop `Path x x` in `Circle` induced by a continuous closed planar curve `γ`
(`γ 0 = γ 1`) on `[0, 1]` avoiding `z`. -/
noncomputable def directionCircleLoop {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousOn γ (Icc 0 1)) (hclosed : γ 0 = γ 1)
    (hz : z ∉ γ '' Icc 0 1) :
    Path (directionCirclePt (γ 0) z (ne_of_notMem_image_Icc hz (left_mem_Icc.mpr zero_le_one)))
      (directionCirclePt (γ 0) z (ne_of_notMem_image_Icc hz (left_mem_Icc.mpr zero_le_one))) where
  toFun t := directionCirclePath hcont hz t
  continuous_toFun := (directionCirclePath hcont hz).continuous
  source' := rfl
  target' := Circle.ext <| by
    change planeEquivComplex (unitDirection γ z 1) = planeEquivComplex (unitDirection γ z 0)
    simp only [unitDirection_def, hclosed]

/-- Complex coercion of `directionCircleLoop hcont hclosed hz t` equals
`planeEquivComplex (unitDirection γ z t)`. -/
@[simp]
theorem coe_directionCircleLoop_apply {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousOn γ (Icc 0 1)) (hclosed : γ 0 = γ 1)
    (hz : z ∉ γ '' Icc 0 1) (t : I) :
    (directionCircleLoop hcont hclosed hz t : ℂ) = planeEquivComplex (unitDirection γ z t) := by
  rfl

/-- Existence of a continuous angle lift `θ : ℝ → ℝ` on `[0, 1]` for any continuous planar path
`γ` on `[0, 1]` avoiding `z`. -/
theorem exists_isAngleLift {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {z : EuclideanSpace ℝ (Fin 2)}
    (hcont : ContinuousOn γ (Icc 0 1)) (hz : z ∉ γ '' Icc 0 1) :
    ∃ θ : ℝ → ℝ, IsAngleLift γ z θ := by
  obtain ⟨Θ, hΘ⟩ := Circle.exists_lift (directionCirclePath hcont hz)
  refine ⟨fun t ↦ Θ (projIcc 0 1 zero_le_one t),
    (Θ.continuous.comp continuous_projIcc).continuousOn, fun t ht ↦ ?_⟩
  rw [planeVec_cos_sin_eq_iff_exp_eq]
  dsimp only
  rw [projIcc_of_mem zero_le_one ht, hΘ ⟨t, ht⟩, coe_directionCirclePath_apply]

/-- Any two continuous angle lifts `θ₁, θ₂` of `unitDirection γ z` on `[0, 1]` have identical
total angle change `θ₁ 1 - θ₁ 0 = θ₂ 1 - θ₂ 0`. -/
theorem angleLift_sub_eq {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {z : EuclideanSpace ℝ (Fin 2)}
    {θ₁ θ₂ : ℝ → ℝ} (h₁ : IsAngleLift γ z θ₁) (h₂ : IsAngleLift γ z θ₂) :
    θ₁ 1 - θ₁ 0 = θ₂ 1 - θ₂ 0 := by
  have hG₁ : Continuous ((Icc 0 1).domRestrict θ₁) :=
    continuousOn_iff_continuous_domRestrict.mp h₁.1
  have hG₂ : Continuous ((Icc 0 1).domRestrict θ₂) :=
    continuousOn_iff_continuous_domRestrict.mp h₂.1
  have hexp : ∀ t : I, Circle.exp (θ₁ t) = Circle.exp (θ₂ t) := fun t ↦ Circle.ext <| by
    rw [← planeVec_cos_sin_eq_iff_exp_eq.mp (h₁.2 t t.2),
      ← planeVec_cos_sin_eq_iff_exp_eq.mp (h₂.2 t t.2)]
  obtain ⟨c, hc⟩ := Circle.exists_forall_eq_add_of_exp_eq hG₁ hG₂ hexp
  have hc1 : θ₁ 1 = θ₂ 1 + c := hc 1
  have hc0 : θ₁ 0 = θ₂ 0 + c := hc 0
  linarith

/-- Lift independence of the normalized angle change `(θ 1 - θ 0) / (2 * π)` across all continuous
angle lifts of `unitDirection γ z` on `[0, 1]`. -/
theorem angleLift_sub_div_two_pi_eq {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)} {θ₁ θ₂ : ℝ → ℝ}
    (h₁ : IsAngleLift γ z θ₁) (h₂ : IsAngleLift γ z θ₂) :
    (θ₁ 1 - θ₁ 0) / (2 * Real.pi) = (θ₂ 1 - θ₂ 0) / (2 * Real.pi) := by
  rw [angleLift_sub_eq h₁ h₂]

/-! ### 3. Planar winding number, degree bridge, and perturbation invariance -/

/-- Planar winding number `η(γ, z)` of a curve `γ : ℝ → EuclideanSpace ℝ (Fin 2)` around `z`,
defined as `Circle.angleChange (directionCirclePath hcont hz) / (2 * π)` when `γ` is continuous on
`[0, 1]` and `z ∉ γ '' Set.Icc 0 1`, and guarded by `0` otherwise. -/
noncomputable def planarWindingNumber (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  @dite ℝ (ContinuousOn γ (Icc 0 1) ∧ z ∉ γ '' Icc 0 1) (Classical.propDecidable _)
    (fun h ↦ Circle.angleChange (directionCirclePath h.1 h.2) / (2 * Real.pi))
    (fun _ ↦ 0)

/-- Explicit unfolding of `planarWindingNumber`. -/
theorem planarWindingNumber_def (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) :
    planarWindingNumber γ z =
      @dite ℝ (ContinuousOn γ (Icc 0 1) ∧ z ∉ γ '' Icc 0 1) (Classical.propDecidable _)
        (fun h ↦ Circle.angleChange (directionCirclePath h.1 h.2) / (2 * Real.pi))
        (fun _ ↦ 0) := by
  rfl

/-- On the trace `γ '' Set.Icc 0 1`, `planarWindingNumber γ z` vanishes. -/
@[simp]
theorem planarWindingNumber_of_mem {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ γ '' Icc 0 1) :
    planarWindingNumber γ z = 0 := by
  rw [planarWindingNumber_def]; split_ifs with h
  · exact (h.2 hz).elim
  · rfl

/-- When `γ` is not continuous on `[0, 1]`, `planarWindingNumber γ z` vanishes. -/
@[simp]
theorem planarWindingNumber_of_not_continuousOn {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcont : ¬ ContinuousOn γ (Icc 0 1)) (z : EuclideanSpace ℝ (Fin 2)) :
    planarWindingNumber γ z = 0 := by
  rw [planarWindingNumber_def]; split_ifs with h
  · exact (hcont h.1).elim
  · rfl

/-- For `γ` continuous on `[0, 1]` and `z ∉ γ '' Set.Icc 0 1`, `planarWindingNumber γ z` equals
`Circle.angleChange (directionCirclePath hcont hz) / (2 * π)`. -/
theorem planarWindingNumber_eq_angleChange_div {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousOn γ (Icc 0 1)) (hz : z ∉ γ '' Icc 0 1) :
    planarWindingNumber γ z =
      Circle.angleChange (directionCirclePath hcont hz) / (2 * Real.pi) := by
  rw [planarWindingNumber_def]; split_ifs with h
  · rfl
  · exact (h ⟨hcont, hz⟩).elim

/-- Angle-lift characterization of `planarWindingNumber`: for any continuous angle lift `θ` of
`unitDirection γ z` on `[0, 1]`, `planarWindingNumber γ z = (θ 1 - θ 0) / (2 * π)`. -/
theorem planarWindingNumber_eq_of_isAngleLift {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} (hcont : ContinuousOn γ (Icc 0 1))
    (hz : z ∉ γ '' Icc 0 1) (hθ : IsAngleLift γ z θ) :
    planarWindingNumber γ z = (θ 1 - θ 0) / (2 * Real.pi) := by
  rw [planarWindingNumber_eq_angleChange_div hcont hz]
  have hΘ_cont : Continuous ((Icc 0 1).domRestrict θ) :=
    continuousOn_iff_continuous_domRestrict.mp hθ.1
  have hΘ_exp : ∀ t : I, Circle.exp ((Icc 0 1).domRestrict θ t) =
      directionCirclePath hcont hz t := fun t ↦
    Circle.ext (planeVec_cos_sin_eq_iff_exp_eq.mp (hθ.2 t t.2)).symm
  rw [Circle.angleChange_eq_sub (directionCirclePath hcont hz) hΘ_cont hΘ_exp]
  rfl

/-- For a continuous closed planar curve (`γ 0 = γ 1`) avoiding `z`, `planarWindingNumber γ z`
equals the integer topological degree `Circle.degree (directionCircleLoop hcont hclosed hz)`. -/
theorem planarWindingNumber_eq_degree {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousOn γ (Icc 0 1)) (hclosed : γ 0 = γ 1)
    (hz : z ∉ γ '' Icc 0 1) :
    planarWindingNumber γ z = (Circle.degree (directionCircleLoop hcont hclosed hz) : ℝ) := by
  rw [planarWindingNumber_eq_angleChange_div hcont hz]
  have hcongr : Circle.angleChange (directionCirclePath hcont hz) =
      Circle.angleChange (directionCircleLoop hcont hclosed hz) :=
    Circle.angleChange_congr _ _ fun _ ↦ rfl
  rw [hcongr, Circle.angleChange_eq_degree_mul, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']

/-- For any continuous closed planar curve (`γ 0 = γ 1`), `planarWindingNumber γ z` is an integer
at every point `z : EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_int_planarWindingNumber {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcont : ContinuousOn γ (Icc 0 1)) (hclosed : γ 0 = γ 1) (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ k : ℤ, planarWindingNumber γ z = (k : ℝ) := by
  by_cases hz : z ∈ γ '' Icc 0 1
  · exact ⟨0, by simp [planarWindingNumber_of_mem hz]⟩
  · exact ⟨Circle.degree (directionCircleLoop hcont hclosed hz),
      planarWindingNumber_eq_degree hcont hclosed hz⟩

/-- A constant curve has zero winding number everywhere in the plane. -/
@[simp]
theorem planarWindingNumber_const (c z : EuclideanSpace ℝ (Fin 2)) :
    planarWindingNumber (fun _ ↦ c) z = 0 := by
  by_cases hz : z ∈ (fun _ : ℝ ↦ c) '' Icc 0 1
  · exact planarWindingNumber_of_mem hz
  · have hdeg : Circle.degree (directionCircleLoop continuousOn_const rfl hz) =
        Circle.degree (Path.refl _) := Circle.degree_congr _ _ fun _ ↦ rfl
    rw [planarWindingNumber_eq_degree continuousOn_const rfl hz, hdeg, Circle.degree_refl,
      Int.cast_zero]

/-- `planarWindingNumber` depends only on the values of the curve on `Set.Icc 0 1`. -/
theorem planarWindingNumber_congr {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : EqOn γ₁ γ₂ (Icc 0 1)) (z : EuclideanSpace ℝ (Fin 2)) :
    planarWindingNumber γ₁ z = planarWindingNumber γ₂ z := by
  by_cases hcont₁ : ContinuousOn γ₁ (Icc 0 1)
  · have hcont₂ : ContinuousOn γ₂ (Icc 0 1) := hcont₁.congr h.symm
    by_cases hz₁ : z ∈ γ₁ '' Icc 0 1
    · rw [planarWindingNumber_of_mem hz₁, planarWindingNumber_of_mem (h.image_eq ▸ hz₁)]
    · have hz₂ : z ∉ γ₂ '' Icc 0 1 := h.image_eq ▸ hz₁
      rw [planarWindingNumber_eq_angleChange_div hcont₁ hz₁,
        planarWindingNumber_eq_angleChange_div hcont₂ hz₂]
      refine congrArg (· / (2 * Real.pi)) (Circle.angleChange_congr _ _ fun t ↦ Circle.ext ?_)
      simp only [coe_directionCirclePath_apply, unitDirection_def, h t.2]
  · have hcont₂ : ¬ ContinuousOn γ₂ (Icc 0 1) := fun hc₂ ↦ hcont₁ (hc₂.congr h)
    rw [planarWindingNumber_of_not_continuousOn hcont₁,
      planarWindingNumber_of_not_continuousOn hcont₂]

/-- Translating a planar path by `+ c` shifts `planarWindingNumber` to `z - c`. -/
@[simp]
theorem planarWindingNumber_add_const (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (c z : EuclideanSpace ℝ (Fin 2)) :
    planarWindingNumber (fun t ↦ γ t + c) z = planarWindingNumber γ (z - c) := by
  have himg : z ∈ (fun t ↦ γ t + c) '' Icc 0 1 ↔ z - c ∈ γ '' Icc 0 1 :=
    ⟨fun ⟨t, ht, htz⟩ ↦ ⟨t, ht, eq_sub_iff_add_eq.mpr htz⟩,
      fun ⟨t, ht, htz⟩ ↦ ⟨t, ht, eq_sub_iff_add_eq.mp htz⟩⟩
  have hcont_iff : ContinuousOn (fun t ↦ γ t + c) (Icc 0 1) ↔ ContinuousOn γ (Icc 0 1) :=
    ⟨fun hc ↦ (hc.sub continuousOn_const).congr fun t _ ↦ (add_sub_cancel_right (γ t) c).symm,
      fun hc ↦ hc.add continuousOn_const⟩
  by_cases hcont : ContinuousOn γ (Icc 0 1)
  · by_cases hz : z - c ∈ γ '' Icc 0 1
    · rw [planarWindingNumber_of_mem (himg.mpr hz), planarWindingNumber_of_mem hz]
    · have hz' : z ∉ (fun t ↦ γ t + c) '' Icc 0 1 := mt himg.mp hz
      rw [planarWindingNumber_eq_angleChange_div (hcont_iff.mpr hcont) hz',
        planarWindingNumber_eq_angleChange_div hcont hz]
      refine congrArg (· / (2 * Real.pi)) (Circle.angleChange_congr _ _ fun t ↦ Circle.ext ?_)
      simp only [coe_directionCirclePath_apply, unitDirection_def]
      have hsub : γ t + c - z = γ t - (z - c) := by abel
      rw [hsub]
  · rw [planarWindingNumber_of_not_continuousOn (mt hcont_iff.mp hcont),
      planarWindingNumber_of_not_continuousOn hcont]

/-- Translating a planar path by `- c` shifts `planarWindingNumber` to `z + c`. -/
@[simp]
theorem planarWindingNumber_sub_const (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (c z : EuclideanSpace ℝ (Fin 2)) :
    planarWindingNumber (fun t ↦ γ t - c) z = planarWindingNumber γ (z + c) := by
  simpa only [sub_eq_add_neg, neg_neg] using planarWindingNumber_add_const γ (-c) z

/-- **Dog-on-a-leash invariance of `planarWindingNumber`.** If `γ₀, γ₁` are continuous closed
paths on `[0, 1]` and `‖γ₀ t - γ₁ t‖ < ‖γ₁ t - z‖` for all `t ∈ Set.Icc 0 1`, then `γ₀` and `γ₁`
have the same winding number around `z`. -/
theorem planarWindingNumber_eq_of_norm_sub_lt {γ₀ γ₁ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)} (hcont₀ : ContinuousOn γ₀ (Icc 0 1))
    (hcont₁ : ContinuousOn γ₁ (Icc 0 1)) (hclosed₀ : γ₀ 0 = γ₀ 1) (hclosed₁ : γ₁ 0 = γ₁ 1)
    (hlt : ∀ t ∈ Icc 0 1, ‖γ₀ t - γ₁ t‖ < ‖γ₁ t - z‖) :
    planarWindingNumber γ₀ z = planarWindingNumber γ₁ z := by
  have hz₁ : z ∉ γ₁ '' Icc 0 1 := by
    rintro ⟨t, ht, htz⟩
    have := hlt t ht; rw [htz, sub_self, norm_zero] at this
    exact not_lt_of_ge (norm_nonneg _) this
  have hz₀ : z ∉ γ₀ '' Icc 0 1 := by
    rintro ⟨t, ht, htz⟩
    have := hlt t ht; rw [htz, norm_sub_rev] at this
    exact lt_irrefl _ this
  rw [planarWindingNumber_eq_degree hcont₀ hclosed₀ hz₀,
    planarWindingNumber_eq_degree hcont₁ hclosed₁ hz₁]
  congr 1
  refine Circle.degree_eq_of_norm_sub_lt
    (directionCircleLoop hcont₀ hclosed₀ hz₀)
    (directionCircleLoop hcont₁ hclosed₁ hz₁)
    (z := fun t : I ↦ planeEquivComplex (γ₀ t) - planeEquivComplex z)
    (w := fun t : I ↦ planeEquivComplex (γ₁ t) - planeEquivComplex z)
    (fun t ↦ planeEquivComplex_unitDirection γ₀ z t)
    (fun t ↦ planeEquivComplex_unitDirection γ₁ z t)
    (fun t ↦ ?_)
  have hsub : (planeEquivComplex (γ₀ t) - planeEquivComplex z) -
      (planeEquivComplex (γ₁ t) - planeEquivComplex z) =
      planeEquivComplex (γ₀ t - γ₁ t) := by rw [map_sub]; ring
  rw [hsub, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  exact hlt t t.2

/-! ### 4. Local constancy off the curve trace, continuity, and Borel measurability -/

/-- Local constancy of `planarWindingNumber γ` near any point `z₀ ∉ γ '' Set.Icc 0 1` for a
continuous closed planar curve `γ`. -/
theorem eventually_planarWindingNumber_eq {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcont : ContinuousOn γ (Icc 0 1)) (hclosed : γ 0 = γ 1) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∉ γ '' Icc 0 1) :
    ∀ᶠ z in 𝓝 z₀, planarWindingNumber γ z = planarWindingNumber γ z₀ := by
  have hK : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hcont
  have hK_ne : (γ '' Icc 0 1).Nonempty := ⟨γ 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hK.exists_isMinOn hK_ne
    (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w - z₀‖).continuousOn
  have hr_pos : 0 < ‖w₀ - z₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hz₀ (heq ▸ hw₀_mem))
  filter_upwards [Metric.ball_mem_nhds z₀ hr_pos] with z hz
  have hz_lt : ‖z₀ - z‖ < ‖w₀ - z₀‖ := by
    rw [← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp hz
  have htrans : planarWindingNumber γ z = planarWindingNumber (fun t ↦ γ t + (z₀ - z)) z₀ := by
    rw [planarWindingNumber_add_const, sub_sub_cancel]
  rw [htrans]
  refine planarWindingNumber_eq_of_norm_sub_lt (hcont.add continuousOn_const) hcont
    (by simp [hclosed]) hclosed fun t ht ↦ ?_
  have hmin : ‖w₀ - z₀‖ ≤ ‖γ t - z₀‖ := hw₀_min ⟨t, ht, rfl⟩
  simpa only [add_sub_cancel_left] using hz_lt.trans_le hmin

/-- For a continuous closed planar curve `γ`, the restriction of `planarWindingNumber γ` to the
open complement `(γ '' Set.Icc 0 1)ᶜ` is locally constant. -/
theorem isLocallyConstant_planarWindingNumber_restrict {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcont : ContinuousOn γ (Icc 0 1)) (hclosed : γ 0 = γ 1) :
    IsLocallyConstant ((γ '' Icc 0 1)ᶜ.domRestrict (planarWindingNumber γ)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨z₀, hz₀⟩
  rw [nhds_subtype_eq_comap]
  exact Filter.Eventually.comap (eventually_planarWindingNumber_eq hcont hclosed hz₀) Subtype.val

/-- For a continuous closed planar curve `γ`, `planarWindingNumber γ` is continuous on the open
complement `(γ '' Set.Icc 0 1)ᶜ`. -/
theorem continuousOn_planarWindingNumber_compl {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcont : ContinuousOn γ (Icc 0 1)) (hclosed : γ 0 = γ 1) :
    ContinuousOn (planarWindingNumber γ) (γ '' Icc 0 1)ᶜ :=
  continuousOn_iff_continuous_domRestrict.mpr
    (isLocallyConstant_planarWindingNumber_restrict hcont hclosed).continuous

/-- For a continuous closed planar curve `γ`, `planarWindingNumber γ` is Borel measurable on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem measurable_planarWindingNumber {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcont : ContinuousOn γ (Icc 0 1)) (hclosed : γ 0 = γ 1) :
    Measurable (planarWindingNumber γ) := by
  classical
  let U : Set (EuclideanSpace ℝ (Fin 2)) := (γ '' Icc 0 1)ᶜ
  have hU_open : IsOpen U := (isCompact_Icc.image_of_continuousOn hcont).isClosed.isOpen_compl
  have hpw : U.piecewise (planarWindingNumber γ) (fun _ ↦ 0) = planarWindingNumber γ := by
    funext z; by_cases hz : z ∈ U
    · exact piecewise_eq_of_mem _ _ _ hz
    · rw [piecewise_eq_of_notMem _ _ _ hz]
      exact (planarWindingNumber_of_mem (not_not.mp hz)).symm
  rw [← hpw]
  exact (continuousOn_planarWindingNumber_compl hcont hclosed).measurable_piecewise
    continuousOn_const hU_open.measurableSet

end Papers.arxiv_1801_00303

end
