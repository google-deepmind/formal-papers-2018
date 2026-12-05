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

public import Papers.arxiv_1801_00303.PolygonalWinding
public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import TauCeti.Analysis.Green.Affine.Triangle

import Mathlib.Analysis.Convex.Measure
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Contour.Winding.Number.Segment.Bounds
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Trace

/-!
# Triangle Area and Single-Vertex Removal Bound for Polygonal Winding Numbers

Planar Lebesgue area of the standard triangle and general closed triangles in `ℂ` and
`EuclideanSpace ℝ (Fin 2)`, the determinant-product inequality, the pointwise off-edge
difference of `planarWindingNumber` under removing one interior partition node, and the
quantitative single-vertex removal $L^q$-difference area and $p$-variation bounds, formalized from
George Galvin, *An elementary proof of an isoperimetric inequality for paths with finite
$p$-variation* (`arXiv:1801.00303v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1801_00303.volume_standardTriangle`,
  `Papers.arxiv_1801_00303.volume_convexHull_triangle_eq`,
  `Papers.arxiv_1801_00303.volume_convexHull_plane_triangle`,
  `Papers.arxiv_1801_00303.abs_triangleDet_le_norm_mul_norm`: planar Lebesgue areas of the
  standard triangle and arbitrary triangles in `ℂ` and `EuclideanSpace ℝ (Fin 2)`, together with
  the determinant-product inequality `|triangleDet c p q| ≤ ‖c - p‖ * ‖q - p‖`.
- `Papers.arxiv_1801_00303.planarWindingNumber_interp_sub_eraseInterior`: off-edge
  identification of the winding-number change under single interior vertex removal with the
  winding number of `TauCeti.Green.triangleCurve`.
- `Papers.arxiv_1801_00303.integral_abs_planarWindingNumber_eraseInterior_rpow_eq`,
  `Papers.arxiv_1801_00303.integral_abs_planarWindingNumber_eraseInterior_rpow_eq_volume`,
  `Papers.arxiv_1801_00303.integral_abs_planarWindingNumber_eraseInterior_rpow_le`,
  `Papers.arxiv_1801_00303.double_integral_abs_planarWindingNumber_eraseInterior_rpow_le`: exact
  triangle-area $L^q$-difference identities and the single-vertex removal $p$-variation bound.

## Source correspondence

Corresponds to Section 2 (`Lemma 2.3`, Eqs. (5)–(8), `GalvinWindingNumber.tex` lines 199–267) of
`arXiv:1801.00303v1`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_1801_00303

/-! ### 1. Standard triangle area and planar triangle determinant bounds -/

/-- Exact planar Lebesgue area `1 / 2` of `TauCeti.Green.standardTriangle`. -/
theorem volume_standardTriangle : volume TauCeti.Green.standardTriangle = 1 / 2 := by
  let Q : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hQ_vol : volume Q = 1 := by
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      mul_one]
  let Φ : ℂ → ℂ := fun z ↦ (1 + Complex.I) - z
  have hΦ_mp : MeasurePreserving Φ volume volume := by
    have heq : Φ = (fun w : ℂ ↦ (1 + Complex.I) + w) ∘ Neg.neg := by
      funext z; simp [Φ, sub_eq_add_neg]
    rw [heq]
    exact (measurePreserving_add_left volume (1 + Complex.I)).comp
      (Measure.measurePreserving_neg _)
  let T₁ : Set ℂ := TauCeti.Green.standardTriangle
  let T₂ : Set ℂ := Φ ⁻¹' T₁
  have hT₁_meas : MeasurableSet T₁ := TauCeti.Green.isCompact_standardTriangle.measurableSet
  have hT₂_vol : volume T₂ = volume T₁ :=
    hΦ_mp.measure_preimage hT₁_meas.nullMeasurableSet
  have hunion : T₁ ∪ T₂ = Q := by
    ext z
    simp only [T₁, T₂, Q, Φ, mem_union, mem_preimage, TauCeti.Green.mem_standardTriangle,
      Complex.measurableEquivRealProd_apply, mem_prod, mem_Icc, Complex.sub_re, Complex.add_re,
      Complex.one_re, Complex.I_re, add_zero, Complex.sub_im, Complex.add_im, Complex.one_im,
      Complex.I_im, zero_add]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      rcases le_total (z.re + z.im) 1 with hle | hge
      · exact Or.inl ⟨hx0, hy0, hle⟩
      · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  have hinter_sub : T₁ ∩ T₂ ⊆ segment ℝ (1 : ℂ) Complex.I := by
    intro z ⟨hz1, hz2⟩
    simp only [T₁, T₂, Φ, mem_preimage, TauCeti.Green.mem_standardTriangle, Complex.sub_re,
      Complex.add_re, Complex.one_re, Complex.I_re, add_zero, Complex.sub_im, Complex.add_im,
      Complex.one_im, Complex.I_im, zero_add] at hz1 hz2
    have hsum : z.re + z.im = 1 := by linarith
    rw [segment_eq_image']
    refine ⟨z.im, ⟨hz1.2.1, by linarith⟩, Complex.ext ?_ ?_⟩ <;> simp; linarith
  have hinter_vol : volume (T₁ ∩ T₂) = 0 := by
    refine measure_mono_null (hinter_sub.trans ?_)
      (TauCeti.Green.volume_triangle_edges 0 1 Complex.I)
    intro z hz; exact Or.inl (Or.inr hz)
  have hadd := measure_union_add_inter (μ := volume) T₁ (hΦ_mp.measurable hT₁_meas)
  change volume (T₁ ∪ T₂) + volume (T₁ ∩ T₂) = volume T₁ + volume T₂ at hadd
  rw [hunion, hQ_vol, hinter_vol, add_zero, hT₂_vol, ← two_mul] at hadd
  exact (ENNReal.eq_div_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mpr hadd.symm

/-- Exact planar Lebesgue area `ENNReal.ofReal (|triangleDet c p q| / 2)` of the closed triangle
`convexHull ℝ {c, p, q}` in `ℂ`. -/
theorem volume_convexHull_triangle_eq (c p q : ℂ) :
    volume (convexHull ℝ ({c, p, q} : Set ℂ)) =
      ENNReal.ofReal (|TauCeti.Green.triangleDet c p q| / 2) := by
  rw [TauCeti.Green.volume_convexHull_triangle c p q, volume_standardTriangle]
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by simp
  rw [hhalf, ← ENNReal.ofReal_mul (abs_nonneg _), mul_one_div]

/-- Exact planar Lebesgue area of `convexHull ℝ {u, v, w}` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem volume_convexHull_plane_triangle (u v w : EuclideanSpace ℝ (Fin 2)) :
    volume (convexHull ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2)))) =
      ENNReal.ofReal (|TauCeti.Green.triangleDet
        (planeEquivComplex u) (planeEquivComplex v) (planeEquivComplex w)| / 2) := by
  let S : Set ℂ := {planeEquivComplex u, planeEquivComplex v, planeEquivComplex w}
  have hpre : planeEquivComplex ⁻¹' convexHull ℝ S = convexHull ℝ {u, v, w} := by
    have himg : planeEquivComplex.symm.toLinearEquiv.toLinearMap '' convexHull ℝ S =
        convexHull ℝ {u, v, w} := by
      rw [LinearMap.image_convexHull]
      simp only [S, image_insert_eq, image_singleton]
      change convexHull ℝ {planeEquivComplex.symm (planeEquivComplex u),
        planeEquivComplex.symm (planeEquivComplex v),
        planeEquivComplex.symm (planeEquivComplex w)} = convexHull ℝ {u, v, w}
      simp only [LinearIsometryEquiv.symm_apply_apply]
    rw [← himg]
    ext x
    simp only [mem_preimage, mem_image, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    exact ⟨fun hx ↦ ⟨planeEquivComplex x, hx, planeEquivComplex.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy⟩
  have hmeas : MeasurableSet (convexHull ℝ S) :=
    ((Set.toFinite S).isClosed_convexHull ℝ).measurableSet
  rw [← hpre, measurePreserving_planeEquivComplex.measure_preimage hmeas.nullMeasurableSet]
  exact volume_convexHull_triangle_eq _ _ _

/-- **Determinant-product bound.** For any three complex vertices `c, p, q : ℂ`,
`|triangleDet c p q| ≤ ‖c - p‖ * ‖q - p‖`. -/
theorem abs_triangleDet_le_norm_mul_norm (c p q : ℂ) :
    |TauCeti.Green.triangleDet c p q| ≤ ‖c - p‖ * ‖q - p‖ := by
  have him : TauCeti.Green.triangleDet c p q = ((c - p) * star (q - p)).im := by
    rw [← TauCeti.Green.triangleDet_cyclic c p q, TauCeti.Green.triangleDet_def]
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [him]
  exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, norm_star])

/-! ### 2. Single-vertex removal difference and $p$-variation area bound -/

/-- **Pointwise off-edge triangle difference.** Away from the traces of `P.interp γ` and
`(P.eraseInterior h2 j).interp γ`, removing the `(j + 1)`-th interior node changes
`planarWindingNumber` by the winding number of `TauCeti.Green.triangleCurve` through the three
consecutive vertices `leftIdx j`, `midIdx j`, and `rightIdx j`. -/
theorem planarWindingNumber_interp_sub_eraseInterior (P : StrictPartition 1) (h2 : 2 ≤ P.r)
    (j : Fin (P.r - 1)) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hclosed : γ 0 = γ 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hzP : z ∉ P.interp γ '' Icc 0 1)
    (hzQ : z ∉ (P.eraseInterior h2 j).interp γ '' Icc 0 1) :
    planarWindingNumber (P.interp γ) z -
        planarWindingNumber ((P.eraseInterior h2 j).interp γ) z =
      (TauCeti.Contour.windingNumber
        (TauCeti.Green.triangleCurve
          (planeEquivComplex (γ (P.pts (P.leftIdx j))))
          (planeEquivComplex (γ (P.pts (P.midIdx j))))
          (planeEquivComplex (γ (P.pts (P.rightIdx j)))))
        0 3 (planeEquivComplex z)).re := by
  let Q := P.eraseInterior h2 j
  have hQr : Q.r = P.r - 1 := P.eraseInterior_r h2 j
  have her : (P.eraseInterior h2 j).r = P.r - 1 := P.eraseInterior_r h2 j
  let w := planeEquivComplex z
  let V : Fin (P.r + 1) → ℂ := fun k ↦ planeEquivComplex (γ (P.pts k))
  let seg : ℂ → ℂ → ℂ := fun u v ↦
    TauCeti.Contour.windingNumber (fun t : ℝ ↦ u + t • (v - u)) 0 1 w
  have hwP : w ∉ (planeEquivComplex ∘ P.interp γ) '' uIcc 0 1 :=
    mt (planeEquivComplex_mem_image_interp_uIcc_iff P γ z).mp hzP
  have hwQ : w ∉ (planeEquivComplex ∘ Q.interp γ) '' uIcc 0 1 :=
    mt (planeEquivComplex_mem_image_interp_uIcc_iff Q γ z).mp hzQ
  rw [planarWindingNumber_interp_eq_windingWeight P hclosed z,
    planarWindingNumber_interp_eq_windingWeight Q hclosed z,
    TauCeti.Green.windingWeight_eq_of_notMem hwP,
    TauCeti.Green.windingWeight_eq_of_notMem hwQ, ← Complex.sub_re]
  refine congrArg Complex.re ?_
  rw [TauCeti.Green.windingNumber_eq_sum_polygon_segments P.strictMono P.pts_zero P.pts_last
      (P.planeEquivComplex_interp_eq_of_mem_Icc γ) hwP,
    TauCeti.Green.windingNumber_eq_sum_polygon_segments Q.strictMono Q.pts_zero Q.pts_last
      (Q.planeEquivComplex_interp_eq_of_mem_Icc γ) hwQ]
  have hP_terms : (∑ i : Fin P.r, TauCeti.Contour.windingNumber
      (fun t : ℝ ↦ (planeEquivComplex ∘ P.interp γ) (P.pts i.castSucc) +
        t • ((planeEquivComplex ∘ P.interp γ) (P.pts i.succ) -
          (planeEquivComplex ∘ P.interp γ) (P.pts i.castSucc))) 0 1 w) =
      ∑ i : Fin P.r, seg (V i.castSucc) (V i.succ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, P.interp_pts, seg, V]
  let VQ : Fin (Q.r + 1) → ℂ := fun k ↦ planeEquivComplex (γ (Q.pts k))
  have hQ_terms : (∑ i : Fin Q.r, TauCeti.Contour.windingNumber
      (fun t : ℝ ↦ (planeEquivComplex ∘ Q.interp γ) (Q.pts i.castSucc) +
        t • ((planeEquivComplex ∘ Q.interp γ) (Q.pts i.succ) -
          (planeEquivComplex ∘ Q.interp γ) (Q.pts i.castSucc))) 0 1 w) =
      ∑ i : Fin Q.r, seg (VQ i.castSucc) (VQ i.succ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, Q.interp_pts, seg, VQ]
  rw [hP_terms, hQ_terms]
  let fP : ℕ → ℂ := fun m ↦
    if hm : m < P.r then seg (V ⟨m, by omega⟩) (V ⟨m + 1, by omega⟩) else 0
  let fQ : ℕ → ℂ := fun m ↦
    if hm : m < P.r - 1 then seg (VQ ⟨m, by omega⟩) (VQ ⟨m + 1, by omega⟩) else 0
  have hsumP :
      (∑ i : Fin P.r, seg (V i.castSucc) (V i.succ)) = ∑ m ∈ Finset.range P.r, fP m := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [fP, i.isLt, ↓reduceDIte]
    rfl
  have hsumQ : (∑ i : Fin Q.r, seg (VQ i.castSucc) (VQ i.succ)) =
      ∑ m ∈ Finset.range (P.r - 1), fQ m := by
    rw [← hQr, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < P.r - 1 := hQr ▸ i.isLt
    simp only [fQ, hi, ↓reduceDIte]
    rfl
  rw [hsumP, hsumQ]
  let a := (j : ℕ)
  let b := P.r - 2 - a
  have hj_lt : a < P.r - 1 := j.isLt
  have hrP_eq : P.r = (a + 2) + b := by omega
  have hrQ_eq : P.r - 1 = (a + 1) + b := by omega
  rw [hrQ_eq, hrP_eq, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_add, Finset.sum_range_succ]
  have hpre : ∑ x ∈ Finset.range a, fP x = ∑ x ∈ Finset.range a, fQ x := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hma : m < a := Finset.mem_range.mp hm
    have hmP : m < P.r := by omega
    have hmQ : m < P.r - 1 := by omega
    simp only [fP, fQ, hmP, hmQ, ↓reduceDIte, VQ, Q]
    have h1 : (P.eraseInterior h2 j).pts ⟨m, by omega⟩ = P.pts ⟨m, by omega⟩ :=
      P.eraseInterior_pts_of_le h2 j ⟨m, by omega⟩ (by dsimp; omega)
    have h2' : (P.eraseInterior h2 j).pts ⟨m + 1, by omega⟩ = P.pts ⟨m + 1, by omega⟩ :=
      P.eraseInterior_pts_of_le h2 j ⟨m + 1, by omega⟩ (by dsimp; omega)
    simp only [h1, h2', V]
  have hsuf : ∑ x ∈ Finset.range b, fP (a + 2 + x) = ∑ x ∈ Finset.range b, fQ (a + 1 + x) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmb : m < b := Finset.mem_range.mp hm
    have hmP : a + 2 + m < P.r := by omega
    have hmQ : a + 1 + m < P.r - 1 := by omega
    simp only [fP, fQ, hmP, hmQ, ↓reduceDIte, VQ, Q]
    have h1 : (P.eraseInterior h2 j).pts ⟨a + 1 + m, by omega⟩ =
        P.pts ⟨(a + 1 + m) + 1, by omega⟩ :=
      P.eraseInterior_pts_of_gt h2 j ⟨a + 1 + m, by omega⟩ (by dsimp; omega)
    have h2' : (P.eraseInterior h2 j).pts ⟨(a + 1 + m) + 1, by omega⟩ =
        P.pts ⟨((a + 1 + m) + 1) + 1, by omega⟩ :=
      P.eraseInterior_pts_of_gt h2 j ⟨(a + 1 + m) + 1, by omega⟩ (by dsimp; omega)
    have idx1 : (⟨(a + 1 + m) + 1, by omega⟩ : Fin (P.r + 1)) = ⟨a + 2 + m, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have idx2 : (⟨((a + 1 + m) + 1) + 1, by omega⟩ : Fin (P.r + 1)) =
        ⟨a + 2 + m + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1, h2', idx1, idx2]
  have hmidP1 : fP a = seg (V (P.leftIdx j)) (V (P.midIdx j)) := by
    have haP : a < P.r := by omega
    simp only [fP, haP, ↓reduceDIte]; rfl
  have hmidP2 : fP (a + 1) = seg (V (P.midIdx j)) (V (P.rightIdx j)) := by
    have haP : a + 1 < P.r := by omega
    simp only [fP, haP, ↓reduceDIte]; rfl
  have hmidQ : fQ a = seg (V (P.leftIdx j)) (V (P.rightIdx j)) := by
    simp only [fQ, hj_lt, ↓reduceDIte, VQ, Q]
    have h1 : (P.eraseInterior h2 j).pts ⟨a, by omega⟩ = P.pts (P.leftIdx j) :=
      P.eraseInterior_pts_of_le h2 j ⟨a, by omega⟩ le_rfl
    have h2' : (P.eraseInterior h2 j).pts ⟨a + 1, by omega⟩ = P.pts (P.rightIdx j) :=
      P.eraseInterior_pts_of_gt h2 j ⟨a + 1, by omega⟩ (Nat.lt_succ_self a)
    rw [h1, h2']
  have havoid_tri : w ∉ segment ℝ (V (P.leftIdx j)) (V (P.midIdx j)) ∪
      segment ℝ (V (P.midIdx j)) (V (P.rightIdx j)) ∪
      segment ℝ (V (P.rightIdx j)) (V (P.leftIdx j)) := by
    rintro ((h1 | h2') | h3)
    · let idx0 : Fin P.r := ⟨a, by omega⟩
      exact hwP (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
        segment_pts_subset_image_interp P γ idx0 h1)
    · let idx1 : Fin P.r := ⟨a + 1, by omega⟩
      exact hwP (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
        segment_pts_subset_image_interp P γ idx1 h2')
    · rw [segment_symm] at h3
      have hl : Q.pts j.castSucc = P.pts (P.leftIdx j) :=
        P.eraseInterior_pts_of_le h2 j j.castSucc le_rfl
      have hr : Q.pts j.succ = P.pts (P.rightIdx j) :=
        P.eraseInterior_pts_of_gt h2 j j.succ (Nat.lt_succ_self a)
      have hsegQ : w ∈ segment ℝ (planeEquivComplex (γ (Q.pts j.castSucc)))
          (planeEquivComplex (γ (Q.pts j.succ))) := by rwa [hl, hr]
      exact hwQ (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
        segment_pts_subset_image_interp Q γ j hsegQ)
  have htri_sum := TauCeti.Green.windingNumber_triangleCurve_eq_sum havoid_tri
  have hswap : seg (V (P.rightIdx j)) (V (P.leftIdx j)) =
      -seg (V (P.leftIdx j)) (V (P.rightIdx j)) :=
    TauCeti.Contour.windingNumber_segment_swap fun h ↦
      havoid_tri (Or.inr (by rwa [segment_symm]))
  change _ = TauCeti.Contour.windingNumber
    (TauCeti.Green.triangleCurve (V (P.leftIdx j)) (V (P.midIdx j)) (V (P.rightIdx j))) 0 3 w
  rw [htri_sum]
  change _ = seg (V (P.leftIdx j)) (V (P.midIdx j)) +
    seg (V (P.midIdx j)) (V (P.rightIdx j)) + seg (V (P.rightIdx j)) (V (P.leftIdx j))
  rw [hpre, hsuf, hmidP1, hmidP2, hmidQ, hswap]
  ring

/-- **Exact triangle-area integral identity.** For `0 < q`, `P : StrictPartition 1` (`2 ≤ P.r`),
`j : Fin (P.r - 1)`, and `γ 0 = γ 1`, the $L^q$-power integral of the winding-number difference
between `P.interp γ` and `(P.eraseInterior h2 j).interp γ` equals the planar area
`|triangleDet c p q| / 2` of the removed corner triangle. -/
theorem integral_abs_planarWindingNumber_eraseInterior_rpow_eq (P : StrictPartition 1)
    (h2 : 2 ≤ P.r) (j : Fin (P.r - 1)) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hclosed : γ 0 = γ 1) {q : ℝ} (hq : 0 < q) :
    (∫ z : EuclideanSpace ℝ (Fin 2),
        |planarWindingNumber (P.interp γ) z -
          planarWindingNumber ((P.eraseInterior h2 j).interp γ) z| ^ q) =
      |TauCeti.Green.triangleDet
        (planeEquivComplex (γ (P.pts (P.leftIdx j))))
        (planeEquivComplex (γ (P.pts (P.midIdx j))))
        (planeEquivComplex (γ (P.pts (P.rightIdx j))))| / 2 := by
  let Q := P.eraseInterior h2 j
  let c := planeEquivComplex (γ (P.pts (P.leftIdx j)))
  let p := planeEquivComplex (γ (P.pts (P.midIdx j)))
  let r := planeEquivComplex (γ (P.pts (P.rightIdx j)))
  let D := TauCeti.Green.triangleDet c p r
  let S := interior (convexHull ℝ ({c, p, r} : Set ℂ))
  have hmp : MeasurePreserving planeEquivComplex.symm volume volume :=
    planeEquivComplex.symm.measurePreserving
  have hcomp : (∫ z : EuclideanSpace ℝ (Fin 2),
        |planarWindingNumber (P.interp γ) z - planarWindingNumber (Q.interp γ) z| ^ q) =
      ∫ w : ℂ, |planarWindingNumber (P.interp γ) (planeEquivComplex.symm w) -
        planarWindingNumber (Q.interp γ) (planeEquivComplex.symm w)| ^ q :=
    (hmp.integral_comp planeEquivComplex.symm.toHomeomorph.measurableEmbedding _).symm
  rw [hcomp]
  have hae_P : ∀ᵐ w : ℂ ∂volume, w ∉ (planeEquivComplex ∘ P.interp γ) '' uIcc 0 1 := by
    rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using
      (P.absolutelyContinuousOnInterval_planeEquivComplex_interp γ).addHaar_image_uIcc_eq_zero
        volume (by norm_num [Complex.finrank_real_complex])
  have hae_Q : ∀ᵐ w : ℂ ∂volume, w ∉ (planeEquivComplex ∘ Q.interp γ) '' uIcc 0 1 := by
    rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using
      (Q.absolutelyContinuousOnInterval_planeEquivComplex_interp γ).addHaar_image_uIcc_eq_zero
        volume (by norm_num [Complex.finrank_real_complex])
  have hae_edges : ∀ᵐ w : ℂ ∂volume, w ∉ segment ℝ c p ∪ segment ℝ p r ∪ segment ℝ r c := by
    rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using
      TauCeti.Green.volume_triangle_edges c p r
  have hae_tri := TauCeti.Green.windingWeight_triangleCurve_ae_eq c p r
  have hae_eq : (fun w : ℂ ↦ |planarWindingNumber (P.interp γ) (planeEquivComplex.symm w) -
        planarWindingNumber (Q.interp γ) (planeEquivComplex.symm w)| ^ q) =ᵐ[volume]
      fun w : ℂ ↦ |Real.sign D * S.indicator (fun _ : ℂ ↦ (1 : ℝ)) w| ^ q := by
    filter_upwards [hae_P, hae_Q, hae_edges, hae_tri] with w hwP hwQ hwE hwT
    have hzP : planeEquivComplex.symm w ∉ P.interp γ '' Icc 0 1 := fun h ↦ hwP <| by
      simpa [LinearIsometryEquiv.apply_symm_apply] using
        (planeEquivComplex_mem_image_interp_uIcc_iff P γ (planeEquivComplex.symm w)).mpr h
    have hzQ : planeEquivComplex.symm w ∉ Q.interp γ '' Icc 0 1 := fun h ↦ hwQ <| by
      simpa [LinearIsometryEquiv.apply_symm_apply] using
        (planeEquivComplex_mem_image_interp_uIcc_iff Q γ (planeEquivComplex.symm w)).mpr h
    have hdiff := planarWindingNumber_interp_sub_eraseInterior P h2 j hclosed hzP hzQ
    rw [LinearIsometryEquiv.apply_symm_apply] at hdiff
    have hw_trace : w ∉ TauCeti.Green.triangleCurve c p r '' uIcc 0 3 := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3), TauCeti.Green.image_triangleCurve]
        using hwE
    rw [hdiff, ← TauCeti.Green.windingWeight_eq_of_notMem hw_trace, hwT]
  rw [integral_congr_ae hae_eq]
  change (∫ w : ℂ, |Real.sign D * S.indicator (fun _ ↦ (1 : ℝ)) w| ^ q) = |D| / 2
  rcases eq_or_ne D 0 with hD0 | hDne
  · simp [hD0, Real.zero_rpow hq.ne']
  · have hsign_abs : |Real.sign D| = 1 := by
      rcases lt_or_gt_of_ne hDne with hneg | hpos
      · simp [Real.sign_of_neg hneg]
      · simp [Real.sign_of_pos hpos]
    have hfun : (fun w : ℂ ↦ |Real.sign D * S.indicator (fun _ : ℂ ↦ (1 : ℝ)) w| ^ q) =
        S.indicator (fun _ : ℂ ↦ (1 : ℝ)) := by
      funext w
      rw [abs_mul, hsign_abs, one_mul]
      by_cases hwS : w ∈ S <;> simp [hwS, Real.zero_rpow hq.ne']
    rw [hfun, integral_indicator_const _ isOpen_interior.measurableSet, smul_eq_mul, mul_one]
    have hclosed_hull : IsClosed (convexHull ℝ ({c, p, r} : Set ℂ)) :=
      (Set.toFinite ({c, p, r} : Set ℂ)).isClosed_convexHull ℝ
    have hfront : volume (convexHull ℝ ({c, p, r} : Set ℂ) \ S) = 0 := by
      have hf := (convex_convexHull ℝ ({c, p, r} : Set ℂ)).addHaar_frontier volume
      rwa [frontier, hclosed_hull.closure_eq] at hf
    have hvol_S : volume S = volume (convexHull ℝ ({c, p, r} : Set ℂ)) := by
      refine le_antisymm (measure_mono interior_subset) ?_
      have hunion_S : S ∪ (convexHull ℝ ({c, p, r} : Set ℂ) \ S) =
          convexHull ℝ ({c, p, r} : Set ℂ) :=
        Set.union_sdiff_cancel interior_subset
      calc volume (convexHull ℝ ({c, p, r} : Set ℂ))
          = volume (S ∪ (convexHull ℝ ({c, p, r} : Set ℂ) \ S)) :=
            congrArg volume hunion_S.symm
        _ ≤ volume S + volume (convexHull ℝ ({c, p, r} : Set ℂ) \ S) := measure_union_le _ _
        _ = volume S := by rw [hfront, add_zero]
    rw [Measure.real, hvol_S, volume_convexHull_triangle_eq,
      ENNReal.toReal_ofReal (div_nonneg (abs_nonneg D) zero_le_two)]

/-- Exact equality of the single-vertex removal $L^q$-difference integral with the Lebesgue area
of `convexHull ℝ {γ (P.pts (P.leftIdx j)), γ (P.pts (P.midIdx j)), γ (P.pts (P.rightIdx j))}`. -/
theorem integral_abs_planarWindingNumber_eraseInterior_rpow_eq_volume (P : StrictPartition 1)
    (h2 : 2 ≤ P.r) (j : Fin (P.r - 1)) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hclosed : γ 0 = γ 1) {q : ℝ} (hq : 0 < q) :
    (∫ z : EuclideanSpace ℝ (Fin 2),
        |planarWindingNumber (P.interp γ) z -
          planarWindingNumber ((P.eraseInterior h2 j).interp γ) z| ^ q) =
      (volume (convexHull ℝ
        ({γ (P.pts (P.leftIdx j)), γ (P.pts (P.midIdx j)), γ (P.pts (P.rightIdx j))} :
          Set (EuclideanSpace ℝ (Fin 2))))).toReal := by
  rw [integral_abs_planarWindingNumber_eraseInterior_rpow_eq P h2 j hclosed hq,
    volume_convexHull_plane_triangle,
    ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) zero_le_two)]

/-- **Single-vertex removal bound (`0 < p`, `0 < q`).** Erasing the `(j + 1)`-th interior node of
`P : StrictPartition 1` changes `planarWindingNumber` by at most `1 / (2 * 2 ^ (2 / p))` times the
squared local $p$-variation seminorm on `[P.pts (P.leftIdx j), P.pts (P.rightIdx j)]`. -/
theorem integral_abs_planarWindingNumber_eraseInterior_rpow_le {p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hclosed : γ 0 = γ 1)
    (hvar : HasFinitePVariationOn p γ (Icc 0 1)) (P : StrictPartition 1) (h2 : 2 ≤ P.r)
    (j : Fin (P.r - 1)) :
    (∫ z : EuclideanSpace ℝ (Fin 2),
        |planarWindingNumber (P.interp γ) z -
          planarWindingNumber ((P.eraseInterior h2 j).interp γ) z| ^ q) ≤
      1 / (2 * (2 : ℝ) ^ (2 / p)) *
        pVariationSeminorm p γ (Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j))) ^ 2 := by
  let t₀ := P.pts (P.leftIdx j)
  let t₁ := P.pts (P.midIdx j)
  let t₂ := P.pts (P.rightIdx j)
  have ht01 : t₀ < t₁ := P.pts_leftIdx_lt_midIdx j
  have ht12 : t₁ < t₂ := P.pts_midIdx_lt_rightIdx j
  have hsub : Icc t₀ t₂ ⊆ Icc 0 1 :=
    Icc_subset_Icc (P.pts_mem_Icc (P.leftIdx j)).1 (P.pts_mem_Icc (P.rightIdx j)).2
  have hvar_sub : HasFinitePVariationOn p γ (Icc t₀ t₂) := hvar.mono hsub
  let a := ‖γ t₀ - γ t₁‖
  let b := ‖γ t₂ - γ t₁‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have harea_le : (∫ z : EuclideanSpace ℝ (Fin 2),
        |planarWindingNumber (P.interp γ) z -
          planarWindingNumber ((P.eraseInterior h2 j).interp γ) z| ^ q) ≤ a * b / 2 := by
    rw [integral_abs_planarWindingNumber_eraseInterior_rpow_eq P h2 j hclosed hq]
    have hdet := abs_triangleDet_le_norm_mul_norm
      (planeEquivComplex (γ t₀)) (planeEquivComplex (γ t₁)) (planeEquivComplex (γ t₂))
    simp only [← map_sub, LinearIsometryEquiv.norm_map] at hdet
    exact div_le_div_of_nonneg_right hdet zero_le_two
  let A := a ^ (p / 2)
  let B := b ^ (p / 2)
  have hA2 : A ^ 2 = a ^ p := by
    rw [← Real.rpow_two, ← Real.rpow_mul ha, div_mul_cancel₀ p two_ne_zero]
  have hB2 : B ^ 2 = b ^ p := by
    rw [← Real.rpow_two, ← Real.rpow_mul hb, div_mul_cancel₀ p two_ne_zero]
  have hab_p2 : (a * b) ^ (p / 2) ≤ (a ^ p + b ^ p) / 2 := by
    rw [Real.mul_rpow ha hb, ← hA2, ← hB2]
    linarith [two_mul_le_add_sq A B]
  have hab_amgm : a * b / 2 ≤
      1 / (2 * (2 : ℝ) ^ (2 / p)) * (a ^ p + b ^ p) ^ (2 / p) := by
    have h2p_nonneg : 0 ≤ 2 / p := div_nonneg zero_le_two hp.le
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg ha hb) _) hab_p2 h2p_nonneg
    have hlhs : ((a * b) ^ (p / 2)) ^ (2 / p) = a * b := by
      have hexp : p / 2 * (2 / p) = 1 := by have := hp.ne'; field_simp
      rw [← Real.rpow_mul (mul_nonneg ha hb), hexp, Real.rpow_one]
    rw [hlhs, Real.div_rpow (add_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p))
      zero_le_two] at hrpow
    have hdiv := div_le_div_of_nonneg_right hrpow zero_le_two
    refine hdiv.trans_eq ?_
    ring
  have hchain_sum : a ^ p + b ^ p ≤ pVariationSeminorm p γ (Icc t₀ t₂) ^ p := by
    let u : ℕ → ℝ := fun k ↦ if k = 0 then t₀ else if k = 1 then t₁ else t₂
    have hu : MonotoneOn u (Iic 2) := by
      intro x hx y hy hxy
      rw [mem_Iic] at hx hy
      interval_cases x <;> interval_cases y <;> dsimp [u] <;> linarith
    have hus : ∀ k ≤ 2, u k ∈ Icc t₀ t₂ := fun k hk ↦ by
      interval_cases k <;> dsimp [u] <;> exact ⟨by linarith, by linarith⟩
    have hle := hvar_sub.sum_dist_rpow_le hp hu hus
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
    dsimp only [u] at hle
    simp only [↓reduceIte, Nat.one_ne_zero, Nat.reduceAdd, Nat.reduceEqDiff, dist_eq_norm] at hle
    rwa [norm_sub_rev (γ t₁) (γ t₀)] at hle
  have hrpow_var : (a ^ p + b ^ p) ^ (2 / p) ≤ pVariationSeminorm p γ (Icc t₀ t₂) ^ 2 := by
    have h1 := Real.rpow_le_rpow
      (add_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p))
      hchain_sum (div_nonneg zero_le_two hp.le)
    refine h1.trans_eq ?_
    rw [← Real.rpow_mul (pVariationSeminorm_nonneg p γ (Icc t₀ t₂)), mul_div_cancel₀ 2 hp.ne',
      Real.rpow_two]
  have hconst_nonneg : 0 ≤ 1 / (2 * (2 : ℝ) ^ (2 / p)) := by positivity
  exact harea_le.trans
    (hab_amgm.trans (mul_le_mul_of_nonneg_left hrpow_var hconst_nonneg))

/-- **Iterated double-integral single-vertex removal bound (`0 < p`, `0 < q`).** -/
theorem double_integral_abs_planarWindingNumber_eraseInterior_rpow_le {p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hclosed : γ 0 = γ 1)
    (hvar : HasFinitePVariationOn p γ (Icc 0 1)) (P : StrictPartition 1) (h2 : 2 ≤ P.r)
    (j : Fin (P.r - 1)) :
    (∫ x : ℝ, ∫ y : ℝ,
        |planarWindingNumber (P.interp γ) (planeVec x y) -
          planarWindingNumber ((P.eraseInterior h2 j).interp γ) (planeVec x y)| ^ q) ≤
      1 / (2 * (2 : ℝ) ^ (2 / p)) *
        pVariationSeminorm p γ (Icc (P.pts (P.leftIdx j)) (P.pts (P.rightIdx j))) ^ 2 := by
  have hdiff_lp : MemLp
      (fun z ↦ planarWindingNumber (P.interp γ) z -
        planarWindingNumber ((P.eraseInterior h2 j).interp γ) z)
      (ENNReal.ofReal q) volume :=
    (memLp_planarWindingNumber_interp P hclosed q).sub
      (memLp_planarWindingNumber_interp (P.eraseInterior h2 j) hclosed q)
  have hint : Integrable
      (fun z ↦ |planarWindingNumber (P.interp γ) z -
        planarWindingNumber ((P.eraseInterior h2 j).interp γ) z| ^ q) volume := by
    have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
    simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs] using
      hdiff_lp.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  rw [← integral_plane_eq_double_integral hint]
  exact integral_abs_planarWindingNumber_eraseInterior_rpow_le hp hq hclosed hvar P h2 j

end Papers.arxiv_1801_00303

end
