module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yerlan Amanbek, Mary F. Wheeler, "A priori
   error analysis for transient problems using Enhanced Velocity approach in the discrete-time
   setting", arXiv:1812.04809v1 (2018-12-12), https://arxiv.org/abs/1812.04809, DOI:
   https://doi.org/10.1016/j.cam.2019.05.009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_04809.FourBlockGridDefs

/-!
# Geometric, Interface-Strip, and Boundary Properties of the Four-Block Grid

This module establishes the `m`-uniform shape-regularity, quasi-uniformity, interface-cell
characterization, interface-strip measure bound, and boundary sub-face characterization for the
four-subdomain non-matching rectangular mesh `Papers.arxiv_1812_04809.fourBlockNonMatchingMesh`
constructed in `Papers.arxiv_1812_04809.FourBlockGridDefs`.

## Main declarations

- `Papers.arxiv_1812_04809.fourBlockNonMatchingMesh_meshSize`: global mesh size `H = 1 / (2m)`.
- `Papers.arxiv_1812_04809.fourBlockNonMatchingMesh_hasBoundedAspectRatio`,
  `Papers.arxiv_1812_04809.fourBlockNonMatchingMesh_isQuasiUniform`: uniform `(1, 2)`
  quasi-uniformity independent of `m`.
- `Papers.arxiv_1812_04809.fourBlockNonMatchingMesh_isInterfaceCell_iff`,
  `Papers.arxiv_1812_04809.fourBlockNonMatchingMesh_interfaceStripMeasure_pos`,
  `Papers.arxiv_1812_04809.fourBlockNonMatchingMesh_interfaceStripMeasure_le`: exact
  interface-cell characterization and uniform linear strip-measure bound `|Ω*| ≤ 2 H`.
- `Papers.arxiv_1812_04809.fourBlockNonMatchingMesh_exists_opposing_subface`,
  `Papers.arxiv_1812_04809.fourBlockNonMatchingMesh_boundary_subfaces`,
  `Papers.arxiv_1812_04809.fourBlockNonMatchingMesh_not_opposing_of_boundary`,
  `Papers.arxiv_1812_04809.fourBlockNonMatchingMesh_boundary_point`: every sub-face without
  an interior opposing partner has face coordinate `0` or `1`, placing all boundary sub-faces on
  `∂((0, 1)^2)`.

## Source correspondence

- Amanbek and Wheeler (`arXiv:1812.04809v1`, Section 4, Figure 2, lines 688–708):
  - Mesh size `H = 1 / (2m) = 2h`, uniform shape-regularity and quasi-uniformity, interface
    strip `Ω*` along `{x = 1/2}` and `{y = 1/2}` with `|Ω*| ≤ 2 H`, and boundary sub-face
    identification on `∂((0, 1)^2)` for any refinement level `m ≥ 1`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal BigOperators

namespace Papers.arxiv_1812_04809

open FiniteElement PaperLib.FiniteElement

/-! ### 1. Global Mesh Size, Aspect Ratio, and Quasi-Uniformity -/

/-- The global mesh size of `fourBlockNonMatchingMesh m hm` is `H = 1 / (2m)` (`= 2h`). -/
@[simp, grind =]
theorem fourBlockNonMatchingMesh_meshSize {m : ℕ} (hm : 0 < m) :
    (fourBlockNonMatchingMesh m hm).meshSize = 1 / (2 * (m : ℝ)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [EnhancedMesh.meshSize_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun T _ ↦ ?_
    let T' : FourBlockElem m := T
    change (fourBlockCell m hm T').meshSize ≤ 1 / (2 * (m : ℝ))
    rw [fourBlockCell_meshSize]
    cases T'
    · exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · exact le_rfl
    · exact le_rfl
    · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · let T₀ : (fourBlockNonMatchingMesh m hm).Elem := FourBlockElem.omega2 ⟨0, hm⟩ ⟨0, hm⟩
    have hT₀ : ((fourBlockNonMatchingMesh m hm).cell T₀).meshSize = 1 / (2 * (m : ℝ)) := by
      change (fourBlockCell m hm (.omega2 ⟨0, hm⟩ ⟨0, hm⟩)).meshSize = 1 / (2 * (m : ℝ))
      rw [fourBlockCell_meshSize]
    exact hT₀ ▸ Finset.le_sup' (fun K : (fourBlockNonMatchingMesh m hm).Elem ↦
      ((fourBlockNonMatchingMesh m hm).cell K).meshSize) (Finset.mem_univ T₀)

/-- Every cell of `fourBlockNonMatchingMesh m hm` is an exact square, so the mesh has bounded
aspect ratio `γ = 1` uniformly in `m`. -/
theorem fourBlockNonMatchingMesh_hasBoundedAspectRatio {m : ℕ} (hm : 0 < m) :
    (fourBlockNonMatchingMesh m hm).HasBoundedAspectRatio 1 := by
  rw [EnhancedMesh.hasBoundedAspectRatio_iff]
  change ∀ T : FourBlockElem m,
    HasBoundedAspectRatio (fourBlockCell m hm T).lo (fourBlockCell m hm T).hi 1
  intro T
  rw [hasBoundedAspectRatio_iff]
  refine ⟨zero_lt_one, (fourBlockCell m hm T).lt, fun i ↦ ?_⟩
  rw [← RectCell.meshSize_def, ← RectCell.side_def, fourBlockCell_meshSize, fourBlockCell_side,
    one_mul]

/-- Uniform `(1, 2)` quasi-uniformity of `fourBlockNonMatchingMesh m hm` for every `m ≥ 1`:
aspect ratio `γ = 1` and global coarse-to-fine size ratio `σ = H / h = 2`, both completely
independent of the refinement level `m`. -/
theorem fourBlockNonMatchingMesh_isQuasiUniform {m : ℕ} (hm : 0 < m) :
    (fourBlockNonMatchingMesh m hm).IsQuasiUniform 1 2 := by
  rw [EnhancedMesh.isQuasiUniform_iff]
  refine ⟨le_rfl, by norm_num, fourBlockNonMatchingMesh_hasBoundedAspectRatio hm, ?_⟩
  change ∀ T : FourBlockElem m,
    (fourBlockNonMatchingMesh m hm).meshSize ≤ 2 * (fourBlockCell m hm T).meshSize
  intro T
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [fourBlockNonMatchingMesh_meshSize, fourBlockCell_meshSize]
  cases T
  · field_simp [hm']; ring_nf; exact le_rfl
  · have hpos : 0 < 1 / (2 * (m : ℝ)) := by positivity
    linarith
  · have hpos : 0 < 1 / (2 * (m : ℝ)) := by positivity
    linarith
  · field_simp [hm']; ring_nf; exact le_rfl

/-! ### 2. Interface Cells and Uniform Interface-Strip Measure Bound -/

/-- Exact characterization of the interface cells of `fourBlockNonMatchingMesh m hm`: only coarse
cells in `Ω₂` adjacent to `{x = 1/2}` (`ix = 0`) or `{y = 1/2}` (`iy + 1 = m`), and coarse cells
in `Ω₃` adjacent to `{x = 1/2}` (`ix + 1 = m`) or `{y = 1/2}` (`iy = 0`). -/
@[grind =]
theorem fourBlockNonMatchingMesh_isInterfaceCell_iff {m : ℕ} (hm : 0 < m)
    (T : (fourBlockNonMatchingMesh m hm).Elem) :
    (fourBlockNonMatchingMesh m hm).isInterfaceCell T ↔
      match (T : FourBlockElem m) with
      | .omega1 _ _ => False
      | .omega2 ix iy => ix.1 = 0 ∨ iy.1 + 1 = m
      | .omega3 ix iy => ix.1 + 1 = m ∨ iy.1 = 0
      | .omega4 _ _ => False := by
  rw [EnhancedMesh.isInterfaceCell_iff]
  change (∃ (i : Fin 2) (s : Bool), 1 < Fintype.card (BoolSubFaceIdx (isRefinedFace m T i s))) ↔ _
  simp_rw [one_lt_card_boolSubFaceIdx_iff]
  rcases (T : FourBlockElem m) with ⟨ix, iy⟩ | ⟨ix, iy⟩ | ⟨ix, iy⟩ | ⟨ix, iy⟩
  · simp
  · constructor
    · rintro ⟨i, s, h⟩
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> cases s
      · exact Or.inl (by simpa using h)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact Or.inr (by simpa using h)
    · rintro (h | h)
      · exact ⟨0, false, by simp [h]⟩
      · exact ⟨1, true, by simp [h]⟩
  · constructor
    · rintro ⟨i, s, h⟩
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> cases s
      · exact absurd h (by simp)
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)
      · exact absurd h (by simp)
    · rintro (h | h)
      · exact ⟨0, true, by simp [h]⟩
      · exact ⟨1, false, by simp [h]⟩
  · simp

/-- The interface strip of `fourBlockNonMatchingMesh m hm` has strictly positive Lebesgue measure
for every `m ≥ 1`. -/
theorem fourBlockNonMatchingMesh_interfaceStripMeasure_pos {m : ℕ} (hm : 0 < m) :
    0 < (fourBlockNonMatchingMesh m hm).interfaceStripMeasure := by
  classical
  rw [EnhancedMesh.interfaceStripMeasure_def]
  let T₀ : (fourBlockNonMatchingMesh m hm).Elem := FourBlockElem.omega2 ⟨0, hm⟩ ⟨0, hm⟩
  have hmem : T₀ ∈ Finset.univ.filter (fourBlockNonMatchingMesh m hm).isInterfaceCell := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ T₀,
      (fourBlockNonMatchingMesh_isInterfaceCell_iff hm T₀).mpr (Or.inl rfl)⟩
  exact lt_of_lt_of_le ((fourBlockNonMatchingMesh m hm).cell T₀).measure_pos
    (Finset.single_le_sum (fun T _ ↦ ((fourBlockNonMatchingMesh m hm).cell T).measure_pos.le) hmem)

/-- Uniform linear interface-strip measure bound for `fourBlockNonMatchingMesh m hm`:
`|Ω*| ≤ 2 H` (`C_* = 2`, completely independent of `m`). -/
theorem fourBlockNonMatchingMesh_interfaceStripMeasure_le {m : ℕ} (hm : 0 < m) :
    (fourBlockNonMatchingMesh m hm).interfaceStripMeasure ≤
      2 * (fourBlockNonMatchingMesh m hm).meshSize := by
  classical
  rw [EnhancedMesh.interfaceStripMeasure_def, fourBlockNonMatchingMesh_meshSize]
  let last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  let mkElem : FourBlockElem m → (fourBlockNonMatchingMesh m hm).Elem := id
  let S₁ : Finset (fourBlockNonMatchingMesh m hm).Elem :=
    Finset.univ.image fun iy : Fin m ↦ mkElem (.omega2 ⟨0, hm⟩ iy)
  let S₂ : Finset (fourBlockNonMatchingMesh m hm).Elem :=
    Finset.univ.image fun ix : Fin m ↦ mkElem (.omega2 ix last)
  let S₃ : Finset (fourBlockNonMatchingMesh m hm).Elem :=
    Finset.univ.image fun iy : Fin m ↦ mkElem (.omega3 last iy)
  let S₄ : Finset (fourBlockNonMatchingMesh m hm).Elem :=
    Finset.univ.image fun ix : Fin m ↦ mkElem (.omega3 ix ⟨0, hm⟩)
  let S := (S₁ ∪ S₂) ∪ (S₃ ∪ S₄)
  have hsub : Finset.univ.filter (fourBlockNonMatchingMesh m hm).isInterfaceCell ⊆ S := by
    intro T hT
    rw [Finset.mem_filter] at hT
    let Tv : FourBlockElem m := T
    have hEqT : T = mkElem Tv := rfl
    have hcond := (fourBlockNonMatchingMesh_isInterfaceCell_iff hm (mkElem Tv)).mp (hEqT ▸ hT.2)
    rw [hEqT]
    rcases Tv with ⟨ix, iy⟩ | ⟨ix, iy⟩ | ⟨ix, iy⟩ | ⟨ix, iy⟩
    · exact hcond.elim
    · rcases hcond with hix | hiy
      · have hEq : ix = ⟨0, hm⟩ := Fin.ext hix
        subst hEq
        exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ iy)))
      · have hEq : iy = last := Fin.ext (by simp [last]; omega)
        subst hEq
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ix)))
    · rcases hcond with hix | hiy
      · have hEq : ix = last := Fin.ext (by simp [last]; omega)
        subst hEq
        exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ iy)))
      · have hEq : iy = ⟨0, hm⟩ := Fin.ext hiy
        subst hEq
        exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ix)))
    · exact hcond.elim
  have hmeas_eq : ∀ T ∈ Finset.univ.filter (fourBlockNonMatchingMesh m hm).isInterfaceCell,
      ((fourBlockNonMatchingMesh m hm).cell T).measure = (1 / (2 * (m : ℝ))) ^ 2 := by
    intro T hT
    rw [Finset.mem_filter] at hT
    let Tv : FourBlockElem m := T
    have hEqT : T = mkElem Tv := rfl
    have hcond := (fourBlockNonMatchingMesh_isInterfaceCell_iff hm (mkElem Tv)).mp (hEqT ▸ hT.2)
    change (fourBlockCell m hm Tv).measure = (1 / (2 * (m : ℝ))) ^ 2
    rw [fourBlockCell_measure]
    rcases Tv with _ | _ | _ | _
    · exact hcond.elim
    · rfl
    · rfl
    · exact hcond.elim
  have hcard : (Finset.univ.filter (fourBlockNonMatchingMesh m hm).isInterfaceCell).card ≤
      4 * m := by
    have hc₁ : S₁.card ≤ m := Finset.card_image_le.trans (by simp)
    have hc₂ : S₂.card ≤ m := Finset.card_image_le.trans (by simp)
    have hc₃ : S₃.card ≤ m := Finset.card_image_le.trans (by simp)
    have hc₄ : S₄.card ≤ m := Finset.card_image_le.trans (by simp)
    have hc12 := Finset.card_union_le S₁ S₂
    have hc34 := Finset.card_union_le S₃ S₄
    have hcS := Finset.card_union_le (S₁ ∪ S₂) (S₃ ∪ S₄)
    have hflt := Finset.card_le_card hsub
    change (Finset.univ.filter (fourBlockNonMatchingMesh m hm).isInterfaceCell).card ≤
      ((S₁ ∪ S₂) ∪ (S₃ ∪ S₄)).card at hflt
    omega
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hcard_real :
      ((Finset.univ.filter (fourBlockNonMatchingMesh m hm).isInterfaceCell).card : ℝ) ≤
        4 * (m : ℝ) := by
    exact_mod_cast hcard
  calc ∑ T ∈ Finset.univ.filter (fourBlockNonMatchingMesh m hm).isInterfaceCell,
          ((fourBlockNonMatchingMesh m hm).cell T).measure
      = ∑ _T ∈ Finset.univ.filter (fourBlockNonMatchingMesh m hm).isInterfaceCell,
          (1 / (2 * (m : ℝ))) ^ 2 := Finset.sum_congr rfl hmeas_eq
    _ = ((Finset.univ.filter (fourBlockNonMatchingMesh m hm).isInterfaceCell).card : ℝ) *
          (1 / (2 * (m : ℝ))) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (m : ℝ)) * (1 / (2 * (m : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_real (sq_nonneg _)
    _ = 2 * (1 / (2 * (m : ℝ))) := by field_simp [hm']; ring

/-! ### 3. Interior Opposing Sub-Faces and Boundary Sub-Face Characterization -/

/-- Every sub-face `(T, i, s, k)` of `fourBlockNonMatchingMesh m hm` whose face coordinate lies in
the open interval `(0, 1)` (i.e. is neither `0` nor `1`) has an opposing interior sub-face partner
`(T', i, !s, k')` on a distinct cell `T' ≠ T` with identical hyperplane coordinate and identical
transverse sub-box. -/
theorem fourBlockNonMatchingMesh_exists_opposing_subface {m : ℕ} (hm : 0 < m)
    (T : (fourBlockNonMatchingMesh m hm).Elem) (i : Fin 2) (s : Bool)
    (k : (fourBlockNonMatchingMesh m hm).FaceIdx T i s)
    (h0 : (if s then ((fourBlockNonMatchingMesh m hm).cell T).hi i
           else ((fourBlockNonMatchingMesh m hm).cell T).lo i) ≠ 0)
    (h1 : (if s then ((fourBlockNonMatchingMesh m hm).cell T).hi i
           else ((fourBlockNonMatchingMesh m hm).cell T).lo i) ≠ 1) :
    ∃ (T' : (fourBlockNonMatchingMesh m hm).Elem)
      (k' : (fourBlockNonMatchingMesh m hm).FaceIdx T' i (!s)),
      T' ≠ T ∧
      (if !s then ((fourBlockNonMatchingMesh m hm).cell T').hi i
       else ((fourBlockNonMatchingMesh m hm).cell T').lo i) =
        (if s then ((fourBlockNonMatchingMesh m hm).cell T).hi i
         else ((fourBlockNonMatchingMesh m hm).cell T).lo i) ∧
      ((fourBlockNonMatchingMesh m hm).facePart T' i (!s)).sub k' =
        ((fourBlockNonMatchingMesh m hm).facePart T i s).sub k := by
  obtain ⟨T', k', hcoord, hsub⟩ := fourBlockCell_exists_opposing_subface hm T i s k h0 h1
  refine ⟨T', k', ?_, hcoord, hsub⟩
  intro hEq
  have hEq' : (T' : FourBlockElem m) = T := hEq
  rw [hEq'] at hcoord
  have hlt := (fourBlockCell m hm T).lt i
  cases s <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcoord <;>
    linarith

/-- Boundary sub-face characterization for `fourBlockNonMatchingMesh m hm`: for every sub-face
`(T, i, s, k)` that does not admit an interior opposing partner `(T', i, !s, k')`, the face
coordinate `if s then hi i else lo i` equals either `0` or `1` (lying on `∂((0, 1)^2)`). -/
theorem fourBlockNonMatchingMesh_boundary_subfaces {m : ℕ} (hm : 0 < m)
    (T : (fourBlockNonMatchingMesh m hm).Elem) (i : Fin 2) (s : Bool)
    (k : (fourBlockNonMatchingMesh m hm).FaceIdx T i s)
    (hb : ¬ ∃ (T' : (fourBlockNonMatchingMesh m hm).Elem)
      (k' : (fourBlockNonMatchingMesh m hm).FaceIdx T' i (!s)),
      T' ≠ T ∧
      (if !s then ((fourBlockNonMatchingMesh m hm).cell T').hi i
       else ((fourBlockNonMatchingMesh m hm).cell T').lo i) =
        (if s then ((fourBlockNonMatchingMesh m hm).cell T).hi i
         else ((fourBlockNonMatchingMesh m hm).cell T).lo i) ∧
      ((fourBlockNonMatchingMesh m hm).facePart T' i (!s)).sub k' =
        ((fourBlockNonMatchingMesh m hm).facePart T i s).sub k) :
    (if s then ((fourBlockNonMatchingMesh m hm).cell T).hi i
     else ((fourBlockNonMatchingMesh m hm).cell T).lo i) = 0 ∨
    (if s then ((fourBlockNonMatchingMesh m hm).cell T).hi i
     else ((fourBlockNonMatchingMesh m hm).cell T).lo i) = 1 := by
  by_contra h
  push Not at h
  exact hb (fourBlockNonMatchingMesh_exists_opposing_subface hm T i s k h.1 h.2)

/-- Converse boundary exclusion: if a face `(T, i, s)` of `fourBlockNonMatchingMesh m hm` has
coordinate `0` or `1`, then no cell `T'` can oppose `(T, i, s)` along axis `i`. -/
theorem fourBlockNonMatchingMesh_not_opposing_of_boundary {m : ℕ} (hm : 0 < m)
    (T T' : (fourBlockNonMatchingMesh m hm).Elem) (i : Fin 2) (s : Bool)
    (hc : (if s then ((fourBlockNonMatchingMesh m hm).cell T).hi i
           else ((fourBlockNonMatchingMesh m hm).cell T).lo i) = 0 ∨
          (if s then ((fourBlockNonMatchingMesh m hm).cell T).hi i
           else ((fourBlockNonMatchingMesh m hm).cell T).lo i) = 1) :
    (if !s then ((fourBlockNonMatchingMesh m hm).cell T').hi i
     else ((fourBlockNonMatchingMesh m hm).cell T').lo i) ≠
      (if s then ((fourBlockNonMatchingMesh m hm).cell T).hi i
       else ((fourBlockNonMatchingMesh m hm).cell T).lo i) := by
  have hb := fourBlockCell_bounds hm T i
  have hlt := (fourBlockCell m hm T).lt i
  have hb' := fourBlockCell_bounds hm T' i
  have hlt' := (fourBlockCell m hm T').lt i
  rcases hc with h0 | h1
  · rw [h0]
    cases s <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      fourBlockNonMatchingMesh_cell] at h0 ⊢ <;> linarith
  · rw [h1]
    cases s <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      fourBlockNonMatchingMesh_cell] at h1 ⊢ <;> linarith

/-- Every point `x = insertCoord i c y` on a boundary sub-face `(T, i, s, k)` of
`fourBlockNonMatchingMesh m hm` satisfies `x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1`
(the topological boundary `∂((0, 1)^2)`). -/
theorem fourBlockNonMatchingMesh_boundary_point {m : ℕ} (hm : 0 < m)
    (T : (fourBlockNonMatchingMesh m hm).Elem) (i : Fin 2) (s : Bool)
    (k : (fourBlockNonMatchingMesh m hm).FaceIdx T i s)
    (hb : ¬ ∃ (T' : (fourBlockNonMatchingMesh m hm).Elem)
      (k' : (fourBlockNonMatchingMesh m hm).FaceIdx T' i (!s)),
      T' ≠ T ∧
      (if !s then ((fourBlockNonMatchingMesh m hm).cell T').hi i
       else ((fourBlockNonMatchingMesh m hm).cell T').lo i) =
        (if s then ((fourBlockNonMatchingMesh m hm).cell T).hi i
         else ((fourBlockNonMatchingMesh m hm).cell T).lo i) ∧
      ((fourBlockNonMatchingMesh m hm).facePart T' i (!s)).sub k' =
        ((fourBlockNonMatchingMesh m hm).facePart T i s).sub k)
    (y : EuclideanSpace ℝ (Fin 1)) :
    let c := if s then ((fourBlockNonMatchingMesh m hm).cell T).hi i
             else ((fourBlockNonMatchingMesh m hm).cell T).lo i
    let x := insertCoord i c y
    x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 := by
  dsimp only
  have hc := fourBlockNonMatchingMesh_boundary_subfaces hm T i s k hb
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rw [insertCoord_apply_self]
    exact hc.imp id Or.inl
  · rw [insertCoord_apply_self]
    rcases hc with h0 | h1
    · exact Or.inr (Or.inr (Or.inl h0))
    · exact Or.inr (Or.inr (Or.inr h1))

end Papers.arxiv_1812_04809
