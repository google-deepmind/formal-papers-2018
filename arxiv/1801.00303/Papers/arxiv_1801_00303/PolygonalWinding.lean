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

public import Papers.arxiv_1801_00303.Winding
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.Polygonal
public import TauCeti.Analysis.Green.Polygonal.Fan

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Contour.Winding.Number.Degree
import TauCeti.Analysis.Contour.Winding.Number.Segment.Bounds
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Trace

/-!
# Polygonal Winding Weights, $L^q$ Integrability, and Two-Edge Vanishing

Regularity of complexified polygonal interpolants `planeEquivComplex ∘ P.interp γ` (polygonal,
piecewise `C¹`, and absolutely continuous on `[0, T]`), trace and segment-inclusion bridges on
`[0, 1]`, exact identification of `planarWindingNumber (P.interp γ)` with
`TauCeti.Green.windingWeight` for closed polygonal interpolants, $L^q$ integrability on
`EuclideanSpace ℝ (Fin 2)`, and two-edge vanishing when `P.r ≤ 2`, formalized from George Galvin,
*An elementary proof of an isoperimetric inequality for paths with finite $p$-variation*
(`arXiv:1801.00303v1`), proved under standard Lean axioms.

## Main declarations

- Inside `Papers.arxiv_1801_00303`:
  `StrictPartition.isPolygonalOnInterval_planeEquivComplex_interp`,
  `StrictPartition.isPiecewiseC1On_planeEquivComplex_interp`,
  `StrictPartition.absolutelyContinuousOnInterval_planeEquivComplex_interp`,
  `StrictPartition.planeEquivComplex_interp_eq_of_mem_Icc`: polygonal, piecewise `C¹`, and
  absolutely continuous regularity of `planeEquivComplex ∘ P.interp γ` and its cellwise affine
  formula.
- `Papers.arxiv_1801_00303.planeEquivComplex_mem_image_interp_uIcc_iff`,
  `Papers.arxiv_1801_00303.segment_pts_subset_image_interp`: complex trace equivalence on
  `Set.uIcc 0 1` and inclusion of consecutive polygonal vertex segments in the trace.
- `Papers.arxiv_1801_00303.planarWindingNumber_interp_eq_windingWeight`,
  `Papers.arxiv_1801_00303.memLp_planarWindingNumber_interp_ennreal`,
  `Papers.arxiv_1801_00303.memLp_planarWindingNumber_interp`,
  `Papers.arxiv_1801_00303.integrable_abs_planarWindingNumber_interp_rpow`,
  `Papers.arxiv_1801_00303.planarWindingNumber_interp_eq_zero_of_le_two`: identification with
  `TauCeti.Green.windingWeight`, $L^p$ and $L^q$-power integrability, and vanishing of the winding
  number for closed polygonal paths with `P.r ≤ 2` edges.

## Source correspondence

Corresponds to the polygonal winding-weight prerequisites of Sections 2 and 3 of
`arXiv:1801.00303v1` and the two-edge vanishing identity in Section 3 (`GalvinWindingNumber.tex`
lines 300–306, equation (11)).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_1801_00303

/-! ### 1. Regularity of complexified polygonal interpolants -/

namespace StrictPartition

section Regularity
variable {T : ℝ}

/-- Complex coordinate representation `planeEquivComplex ∘ P.interp γ` is polygonal on
`[0, T]`. -/
theorem isPolygonalOnInterval_planeEquivComplex_interp (P : StrictPartition T)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    TauCeti.IsPolygonalOnInterval (planeEquivComplex ∘ P.interp γ) 0 T := by
  rw [P.planeEquivComplex_comp_interp γ]
  exact P.toIntervalSubdivision.isPolygonalOnInterval_piecewiseLinear P.strictMono
    (planeEquivComplex ∘ γ)

/-- Complex coordinate representation `planeEquivComplex ∘ P.interp γ` is piecewise `C¹` on
`[0, T]`. -/
theorem isPiecewiseC1On_planeEquivComplex_interp (P : StrictPartition T)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    TauCeti.IsPiecewiseC1On (planeEquivComplex ∘ P.interp γ) 0 T :=
  (P.isPolygonalOnInterval_planeEquivComplex_interp γ).isPiecewiseC1On

/-- Complex coordinate representation `planeEquivComplex ∘ P.interp γ` is absolutely continuous on
`[0, T]`. -/
theorem absolutelyContinuousOnInterval_planeEquivComplex_interp (P : StrictPartition T)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    AbsolutelyContinuousOnInterval (planeEquivComplex ∘ P.interp γ) 0 T :=
  (P.isPolygonalOnInterval_planeEquivComplex_interp γ).absolutelyContinuousOnInterval

/-- Explicit cellwise affine formula for `planeEquivComplex ∘ P.interp γ` on
`[P.pts i.castSucc, P.pts i.succ]`. -/
theorem planeEquivComplex_interp_eq_of_mem_Icc (P : StrictPartition T)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (i : Fin P.r) {t : ℝ}
    (ht : t ∈ Icc (P.pts i.castSucc) (P.pts i.succ)) :
    (planeEquivComplex ∘ P.interp γ) t =
      (planeEquivComplex ∘ P.interp γ) (P.pts i.castSucc) +
        ((t - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)) •
          ((planeEquivComplex ∘ P.interp γ) (P.pts i.succ) -
            (planeEquivComplex ∘ P.interp γ) (P.pts i.castSucc)) := by
  simp only [Function.comp_apply, P.interp_pts, P.interp_eq_of_mem_Icc γ i ht, map_add, map_smul,
    map_sub]

end Regularity

end StrictPartition

/-! ### 2. Trace bridges, winding-weight identification, $L^q$ integrability, and `P.r ≤ 2` -/

/-- Membership of `planeEquivComplex z` in the complexified trace
`(planeEquivComplex ∘ P.interp γ) '' Set.uIcc 0 1` is equivalent to membership of `z` in
`P.interp γ '' Set.Icc 0 1`. -/
theorem planeEquivComplex_mem_image_interp_uIcc_iff (P : StrictPartition 1)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) :
    planeEquivComplex z ∈ (planeEquivComplex ∘ P.interp γ) '' uIcc 0 1 ↔
      z ∈ P.interp γ '' Icc 0 1 := by
  rw [uIcc_of_le zero_le_one, Function.comp_def]
  exact ⟨fun ⟨t, ht, htz⟩ ↦ ⟨t, ht, planeEquivComplex.injective htz⟩,
    fun ⟨t, ht, htz⟩ ↦ ⟨t, ht, congrArg planeEquivComplex htz⟩⟩

/-- Every closed segment between consecutive vertices `planeEquivComplex (γ (P.pts i.castSucc))`
and `planeEquivComplex (γ (P.pts i.succ))` is contained in the complexified trace
`(planeEquivComplex ∘ P.interp γ) '' Set.Icc 0 1`. -/
theorem segment_pts_subset_image_interp (P : StrictPartition 1)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (i : Fin P.r) :
    segment ℝ (planeEquivComplex (γ (P.pts i.castSucc)))
        (planeEquivComplex (γ (P.pts i.succ))) ⊆
      (planeEquivComplex ∘ P.interp γ) '' Icc 0 1 := by
  rw [segment_eq_image']
  rintro _ ⟨s, hs, rfl⟩
  let a := P.pts i.castSucc
  let b := P.pts i.succ
  have hab : a < b := P.pts_castSucc_lt_succ i
  let t := a + s * (b - a)
  have ht_cell : t ∈ Icc a b := ⟨by dsimp [t]; nlinarith [hs.1, hab],
    by dsimp [t]; nlinarith [hs.2, hab]⟩
  have ht_01 : t ∈ Icc (0 : ℝ) 1 :=
    ⟨(P.pts_mem_Icc i.castSucc).1.trans ht_cell.1, ht_cell.2.trans (P.pts_mem_Icc i.succ).2⟩
  refine ⟨t, ht_01, ?_⟩
  rw [P.planeEquivComplex_interp_eq_of_mem_Icc γ i ht_cell]
  simp only [Function.comp_apply, P.interp_pts]
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hratio : (t - a) / (b - a) = s := by
    dsimp only [t]; rw [add_sub_cancel_left, mul_div_cancel_right₀ s hba]
  rw [hratio]

/-- **Exact winding-weight bridge for closed polygonal interpolants.** For every
`P : StrictPartition 1`, closed curve `γ` (`γ 0 = γ 1`), and `z : EuclideanSpace ℝ (Fin 2)`,
`planarWindingNumber (P.interp γ) z` agrees with `TauCeti.Green.windingWeight` of
`planeEquivComplex ∘ P.interp γ` at `planeEquivComplex z`. -/
theorem planarWindingNumber_interp_eq_windingWeight (P : StrictPartition 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hclosed : γ 0 = γ 1) (z : EuclideanSpace ℝ (Fin 2)) :
    planarWindingNumber (P.interp γ) z =
      TauCeti.Green.windingWeight (planeEquivComplex ∘ P.interp γ) 0 1 (planeEquivComplex z) := by
  let Γ : ℝ → ℂ := planeEquivComplex ∘ P.interp γ
  have hP_closed : P.interp γ 0 = P.interp γ 1 := by simp [hclosed]
  by_cases hz : z ∈ P.interp γ '' Icc 0 1
  · have hzw : planeEquivComplex z ∈ Γ '' uIcc 0 1 :=
      (planeEquivComplex_mem_image_interp_uIcc_iff P γ z).mpr hz
    rw [planarWindingNumber_of_mem hz, TauCeti.Green.windingWeight_eq_zero_of_mem hzw]
  · have hzw : planeEquivComplex z ∉ Γ '' uIcc 0 1 :=
      mt (planeEquivComplex_mem_image_interp_uIcc_iff P γ z).mp hz
    rw [planarWindingNumber_eq_degree (P.continuousOn_interp γ) hP_closed hz,
      TauCeti.Green.windingWeight_eq_of_notMem hzw]
    let γPath : Path (Γ 0) (Γ 0) :=
      { toFun := fun t ↦ Γ t
        continuous_toFun :=
          (planeEquivComplex.continuous.comp (P.continuous_interp γ)).comp continuous_subtype_val
        source' := rfl
        target' := by simp [Γ, hclosed] }
    have hext : γPath.extend = Γ := by
      funext t
      rcases le_or_gt t 0 with ht0 | ht0
      · rw [Path.extend_of_le_zero γPath ht0]
        simp [Γ, P.interp_of_le_zero γ ht0]
      · rcases le_or_gt 1 t with ht1 | ht1
        · rw [Path.extend_of_one_le γPath ht1]
          simp [Γ, P.interp_of_right_le γ ht1, hclosed]
        · exact Path.extend_apply γPath ⟨ht0.le, ht1.le⟩
    have hpw : TauCeti.IsPiecewiseC1On γPath.extend 0 1 :=
      hext.symm ▸ P.isPiecewiseC1On_planeEquivComplex_interp γ
    have havoid : ∀ t : I, γPath t ≠ planeEquivComplex z := fun t ht_eq ↦
      hz ⟨t, t.2, planeEquivComplex.injective ht_eq⟩
    let loop := directionCircleLoop (P.continuousOn_interp γ) hP_closed hz
    have hdeg := TauCeti.Contour.windingNumber_eq_degree_of_eq_div_norm γPath loop hpw havoid
      fun t ↦ by rw [coe_directionCircleLoop_apply, planeEquivComplex_unitDirection]; rfl
    rw [hext] at hdeg
    rw [hdeg, Complex.intCast_re]

/-- For every `P : StrictPartition 1`, closed curve `γ` (`γ 0 = γ 1`), and exponent `p : ℝ≥0∞`,
`planarWindingNumber (P.interp γ)` belongs to `L^p` with respect to two-dimensional Lebesgue
measure. -/
theorem memLp_planarWindingNumber_interp_ennreal (P : StrictPartition 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hclosed : γ 0 = γ 1) (p : ℝ≥0∞) :
    MemLp (planarWindingNumber (P.interp γ)) p volume := by
  let Γ : ℝ → ℂ := planeEquivComplex ∘ P.interp γ
  have hAC : AbsolutelyContinuousOnInterval Γ 0 1 :=
    P.absolutelyContinuousOnInterval_planeEquivComplex_interp γ
  have hΓ_closed : Γ 0 = Γ 1 := by simp [Γ, hclosed]
  have hcs : HasCompactSupport (TauCeti.Green.windingWeight Γ 0 1) :=
    hAC.hasCompactSupport_windingWeight hΓ_closed
  have hfan := TauCeti.Green.windingWeight_eq_triangle_fan P.strictMono P.pts_zero P.pts_last
    (P.planeEquivComplex_interp_eq_of_mem_Icc γ) hΓ_closed 0
  have hbound : ∀ᵐ w : ℂ ∂volume, ‖TauCeti.Green.windingWeight Γ 0 1 w‖ ≤ (P.r : ℝ) := by
    filter_upwards [hfan] with w hw
    rw [hw, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i : Fin P.r,
        |Real.sign (TauCeti.Green.triangleDet 0 (Γ (P.pts i.castSucc)) (Γ (P.pts i.succ))) *
          (interior (convexHull ℝ {0, Γ (P.pts i.castSucc), Γ (P.pts i.succ)})).indicator
            (fun _ : ℂ ↦ (1 : ℝ)) w| ≤ 1 := fun i ↦ by
      rw [abs_mul]
      have hs : |Real.sign
          (TauCeti.Green.triangleDet 0 (Γ (P.pts i.castSucc)) (Γ (P.pts i.succ)))| ≤ 1 := by
        rcases lt_trichotomy
          (TauCeti.Green.triangleDet 0 (Γ (P.pts i.castSucc)) (Γ (P.pts i.succ))) 0 with
          hn | hz | hp
        · simp [Real.sign_of_neg hn]
        · simp [hz]
        · simp [Real.sign_of_pos hp]
      have hind : |(interior (convexHull ℝ {0, Γ (P.pts i.castSucc), Γ (P.pts i.succ)})).indicator
          (fun _ : ℂ ↦ (1 : ℝ)) w| ≤ 1 := by
        by_cases hm : w ∈ interior (convexHull ℝ {0, Γ (P.pts i.castSucc), Γ (P.pts i.succ)}) <;>
          simp [hm]
      nlinarith [abs_nonneg (Real.sign
        (TauCeti.Green.triangleDet 0 (Γ (P.pts i.castSucc)) (Γ (P.pts i.succ))))]
    refine (Finset.sum_le_card_nsmul Finset.univ _ 1 fun i _ ↦ hterm i).trans_eq ?_
    simp
  have hmem_C : MemLp (TauCeti.Green.windingWeight Γ 0 1) p volume :=
    hcs.memLp_of_bound hAC.measurable_windingWeight.aestronglyMeasurable (P.r : ℝ) hbound
  have heq : planarWindingNumber (P.interp γ) =
      TauCeti.Green.windingWeight Γ 0 1 ∘ planeEquivComplex :=
    funext fun z ↦ planarWindingNumber_interp_eq_windingWeight P hclosed z
  rw [heq]
  exact hmem_C.comp_measurePreserving measurePreserving_planeEquivComplex

/-- For any `P : StrictPartition 1`, closed curve `γ` (`γ 0 = γ 1`), and `q : ℝ`,
`planarWindingNumber (P.interp γ)` belongs to `MemLp _ (ENNReal.ofReal q) volume`. -/
theorem memLp_planarWindingNumber_interp (P : StrictPartition 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hclosed : γ 0 = γ 1) (q : ℝ) :
    MemLp (planarWindingNumber (P.interp γ)) (ENNReal.ofReal q) volume :=
  memLp_planarWindingNumber_interp_ennreal P hclosed (ENNReal.ofReal q)

/-- For any `P : StrictPartition 1`, closed curve `γ` (`γ 0 = γ 1`), and `0 < q`,
`z ↦ |planarWindingNumber (P.interp γ) z| ^ q` is Lebesgue integrable on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_abs_planarWindingNumber_interp_rpow (P : StrictPartition 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hclosed : γ 0 = γ 1) {q : ℝ} (hq : 0 < q) :
    Integrable (fun z ↦ |planarWindingNumber (P.interp γ) z| ^ q) volume := by
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs] using
    (memLp_planarWindingNumber_interp P hclosed q).integrable_norm_rpow hp0 ENNReal.ofReal_ne_top

/-- **Two-edge polygonal vanishing.** When `P : StrictPartition 1` has at most two subintervals
(`P.r ≤ 2`) and `γ 0 = γ 1`, `planarWindingNumber (P.interp γ) z = 0` for every point `z` in the
plane. -/
theorem planarWindingNumber_interp_eq_zero_of_le_two (P : StrictPartition 1) (hr : P.r ≤ 2)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hclosed : γ 0 = γ 1)
    (z : EuclideanSpace ℝ (Fin 2)) :
    planarWindingNumber (P.interp γ) z = 0 := by
  have hr_cases : P.r = 1 ∨ P.r = 2 := by have := P.hr; omega
  rcases hr_cases with hr1 | hr2
  · have hconst : EqOn (P.interp γ) (fun _ ↦ γ 0) (Icc 0 1) := fun t ht ↦ by
      let i₀ : Fin P.r := ⟨0, P.hr⟩
      have h0 : P.pts i₀.castSucc = 0 := P.pts_zero
      have h1 : P.pts i₀.succ = 1 := by
        have hl : i₀.succ = Fin.last P.r := Fin.ext (by simp [i₀, hr1])
        rw [hl, P.pts_last]
      rw [P.interp_eq_of_mem_Icc γ i₀ (by rwa [h0, h1]), h0, h1, ← hclosed, sub_self, smul_zero,
        add_zero]
    rw [planarWindingNumber_congr hconst, planarWindingNumber_const]
  · rw [planarWindingNumber_interp_eq_windingWeight P hclosed z]
    let Γ : ℝ → ℂ := planeEquivComplex ∘ P.interp γ
    by_cases hzw : planeEquivComplex z ∈ Γ '' uIcc 0 1
    · exact TauCeti.Green.windingWeight_eq_zero_of_mem hzw
    · rw [TauCeti.Green.windingWeight_eq_of_notMem hzw]
      have hsum := TauCeti.Green.windingNumber_eq_sum_polygon_segments P.strictMono P.pts_zero
        P.pts_last (P.planeEquivComplex_interp_eq_of_mem_Icc γ) hzw
      rw [hsum]
      let i₀ : Fin P.r := ⟨0, by omega⟩
      let i₁ : Fin P.r := ⟨1, by omega⟩
      have huniv : (Finset.univ : Finset (Fin P.r)) = {i₀, i₁} := by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases k with ⟨k, hk⟩
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hne : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
      rw [huniv, Finset.sum_pair hne]
      have h0_cs : (planeEquivComplex ∘ P.interp γ) (P.pts i₀.castSucc) =
          planeEquivComplex (γ 0) := by
        have h : i₀.castSucc = 0 := rfl
        rw [h, P.pts_zero]; simp
      have h0_s : i₀.succ = i₁.castSucc := Fin.ext rfl
      have h1_s : (planeEquivComplex ∘ P.interp γ) (P.pts i₁.succ) =
          planeEquivComplex (γ 0) := by
        have hl : i₁.succ = Fin.last P.r := Fin.ext (by simp [i₁, hr2])
        rw [hl, P.pts_last]; simp [hclosed]
      have hnot_seg : planeEquivComplex z ∉
          segment ℝ (planeEquivComplex (γ 0))
            ((planeEquivComplex ∘ P.interp γ) (P.pts i₀.succ)) := by
        intro hseg
        have hcs_eq : planeEquivComplex (γ (P.pts i₀.castSucc)) = planeEquivComplex (γ 0) := by
          have h : i₀.castSucc = 0 := rfl; rw [h, P.pts_zero]
        have hs_eq : planeEquivComplex (γ (P.pts i₀.succ)) =
            (planeEquivComplex ∘ P.interp γ) (P.pts i₀.succ) := by simp
        rw [← hcs_eq, ← hs_eq] at hseg
        exact hzw (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
          segment_pts_subset_image_interp P γ i₀ hseg)
      rw [← h0_s, h0_cs, h1_s, TauCeti.Contour.windingNumber_segment_swap hnot_seg,
        add_neg_cancel, Complex.zero_re]

end Papers.arxiv_1801_00303

end
