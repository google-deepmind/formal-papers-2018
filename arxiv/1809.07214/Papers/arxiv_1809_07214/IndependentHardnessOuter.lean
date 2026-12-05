module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Supantha Pandit, "Covering
   and Packing of Rectilinear Subdivision", arXiv:1809.07214, https://arxiv.org/abs/1809.07214.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_07214.IndependentHardnessGeom

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Outer Rectilinear Face Classification for `Independent-Subdivision` (Section 3)

Proves that every bounded non-variable, non-clause rectilinear face `O` of `indSubdivision φ`
contains the open L-shaped strip `indOuterStrip φ c isRight` for some clause `c ∈ φ.clauses` and
side `isRight : Bool`. Consequently:
1. The assignment `O ↦ (c, isRight)` is injective on distinct outer faces;
2. `O` touches 4 clause rectangles of `c` (`{1, 4, 5, 2}` for `isRight = false`, `{2, 6, 7, 3}`
   for `isRight = true`);
3. `O` touches two consecutive cycle rectangles of variable `c.v1` (or `c.v3`), forcing any
   independent set containing `O` to lose at least one rectangle from that variable gadget.
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Cslib.Complexity Turing.MultiTapeTM

/-- Predicate identifying the `n(8m - 1)` variable rectangles in `indSubdivision φ`. -/
@[expose] def IsIndVarRect (φ : RP3SATInstance) (f : Set (ℝ × ℝ)) : Prop :=
  ∃ i < φ.numVars,
    f = intRect (indX0 φ.clauses.length i + 1) (indXR φ.clauses.length i) 1 2 ∨
    ∃ k < 8 * φ.clauses.length - 2, f = indCycleRect φ.clauses.length i k

/-- Predicate identifying the `10m` clause rectangles in `indSubdivision φ`. -/
@[expose] def IsIndClauseRect (φ : RP3SATInstance) (f : Set (ℝ × ℝ)) : Prop :=
  ∃ c ∈ φ.clauses, ∃ k : Fin 10, f = indClauseRect φ c k

lemma isIndVarRect_iff {φ : RP3SATInstance} {f : Set (ℝ × ℝ)} :
    IsIndVarRect φ f ↔ ∃ i < φ.numVars,
      f = intRect (indX0 φ.clauses.length i + 1) (indXR φ.clauses.length i) 1 2 ∨
      ∃ k < 8 * φ.clauses.length - 2, f = indCycleRect φ.clauses.length i k := Iff.rfl

lemma isIndClauseRect_iff {φ : RP3SATInstance} {f : Set (ℝ × ℝ)} :
    IsIndClauseRect φ f ↔ ∃ c ∈ φ.clauses, ∃ k : Fin 10, f = indClauseRect φ c k := Iff.rfl

/-- Horizontal open strip directly under `r_c⁴, r_c⁵` (`isRight = false`) or `r_c⁶, r_c⁷`
(`isRight = true`), together with the vertical open strip reaching `y = 3` (or `y = 0`). -/
@[expose] def indOuterHoriz (φ : RP3SATInstance) (c : RP3SATClause) (isRight : Bool) :
    Set (ℝ × ℝ) :=
  let x1R := indLegX φ c c.v1 c.p1 + 1
  let x2L := indLegX φ c c.v2 c.p2
  let x2R := x2L + 1
  let x3L := indLegX φ c c.v3 c.p3
  let hz : ℤ := (c.height : ℤ)
  if c.side then
    let y0 := 5 * hz + 2
    if isRight then intOpenRect x2R x3L (y0 - 1) y0 else intOpenRect x1R x2L (y0 - 1) y0
  else
    let y0 := -5 * hz + 1
    if isRight then intOpenRect x2R x3L y0 (y0 + 1) else intOpenRect x1R x2L y0 (y0 + 1)

/-- Vertical open corridor along the left (`isRight = false`) or right (`true`) leg of `c`. -/
@[expose] def indOuterVert (φ : RP3SATInstance) (c : RP3SATClause) (isRight : Bool) :
    Set (ℝ × ℝ) :=
  let x1R := indLegX φ c c.v1 c.p1 + 1
  let x3L := indLegX φ c c.v3 c.p3
  let hz : ℤ := (c.height : ℤ)
  if c.side then
    let y0 := 5 * hz + 2
    if isRight then intOpenRect (x3L - 1) x3L 3 y0 else intOpenRect x1R (x1R + 1) 3 y0
  else
    let y0 := -5 * hz + 1
    if isRight then intOpenRect (x3L - 1) x3L y0 0 else intOpenRect x1R (x1R + 1) y0 0

/-- Combined L-shaped open strip forming the canonical sub-region of an outer face of clause `c`. -/
@[expose] def indOuterStrip (φ : RP3SATInstance) (c : RP3SATClause) (isRight : Bool) :
    Set (ℝ × ℝ) :=
  indOuterHoriz φ c isRight ∪ indOuterVert φ c isRight

/-- Any preconnected subset of `(arrangement segs)ᶜ` meeting a bounded open face `U` is contained
in `U`. -/
lemma subset_openFace_of_isPreconnected {segs : SubdivisionInput} {U W : Set (ℝ × ℝ)}
    (hU : U ∈ boundedOpenFaces segs) (hWconn : IsPreconnected W)
    (hWdisj : Disjoint W (arrangement segs)) (hinter : (W ∩ U).Nonempty) : W ⊆ U := by
  obtain ⟨x, _, hUx, _⟩ := hU
  rw [hUx] at hinter ⊢
  obtain ⟨y, hyW, hyU⟩ := hinter
  have hcomp : connectedComponentIn (arrangement segs)ᶜ y =
      connectedComponentIn (arrangement segs)ᶜ x := (connectedComponentIn_eq hyU).symm
  rw [← hcomp]
  exact hWconn.subset_connectedComponentIn hyW hWdisj.subset_compl_right

private lemma openCell_subset_compRegion {segs : SubdivisionInput} (hval : IsValidSubdivision segs)
    {hx : 0 < xCount segs} {hy : 0 < yCount segs} {C : (gridGraph segs).ConnectedComponent}
    {cell : GridCell segs} (hsupp : some cell ∈ C.supp) :
    openCell segs cell ⊆ compRegion segs hx hy C := fun p hp => by
  have hp_na : p ∉ arrangement segs :=
    Set.disjoint_left.mp (openCell_disjoint_arrangement hval cell) hp
  have hcl : p ∈ closedCell segs cell :=
    ⟨⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩, ⟨le_of_lt hp.2.1, le_of_lt hp.2.2⟩⟩
  rw [mem_compRegion_iff]
  exact ⟨hp_na, (SimpleGraph.ConnectedComponent.eq.mpr
    (reachable_of_closedCell_mem hval hx hy hp_na hcl)).trans hsupp⟩

lemma isPreconnected_intOpenRect {x₁ x₂ y₁ y₂ : ℤ} :
    IsPreconnected (intOpenRect x₁ x₂ y₁ y₂) :=
  (convex_Ioo (x₁ : ℝ) (x₂ : ℝ)).prod (convex_Ioo (y₁ : ℝ) (y₂ : ℝ)) |>.isPreconnected

lemma indOuterStrip_isPreconnected {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) (isRight : Bool) :
    IsPreconnected (indOuterStrip φ c isRight) := by
  have hh := (hval.2.2.2.1 c hc).2.2.2
  have hxo := indClause_x_order hval hc
  unfold indOuterStrip indOuterHoriz indOuterVert
  cases hcs : c.side <;> cases isRight <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  · refine isPreconnected_intOpenRect.union' ?_ isPreconnected_intOpenRect
    refine ⟨((indLegX φ c c.v1 c.p1 + 1 : ℤ) + 1 / 2, (-5 * (c.height : ℤ) + 1 : ℤ) + 1 / 2),
      ?_, ?_⟩ <;>
      (simp only [mem_intOpenRect_iff]; push_cast;
       have h1 : (indLegX φ c c.v1 c.p1 : ℝ) + 2 < (indLegX φ c c.v2 c.p2 : ℝ) := by
         exact_mod_cast hxo.1
       have h2 : (1 : ℝ) ≤ (c.height : ℝ) := by exact_mod_cast hh
       constructor <;> constructor <;> linarith)
  · refine isPreconnected_intOpenRect.union' ?_ isPreconnected_intOpenRect
    refine ⟨((indLegX φ c c.v3 c.p3 : ℤ) - 1 / 2, (-5 * (c.height : ℤ) + 1 : ℤ) + 1 / 2),
      ?_, ?_⟩ <;>
      (simp only [mem_intOpenRect_iff]; push_cast;
       have h1 : (indLegX φ c c.v2 c.p2 : ℝ) + 2 < (indLegX φ c c.v3 c.p3 : ℝ) := by
         exact_mod_cast hxo.2
       have h2 : (1 : ℝ) ≤ (c.height : ℝ) := by exact_mod_cast hh
       constructor <;> constructor <;> linarith)
  · refine isPreconnected_intOpenRect.union' ?_ isPreconnected_intOpenRect
    refine ⟨((indLegX φ c c.v1 c.p1 + 1 : ℤ) + 1 / 2, (5 * (c.height : ℤ) + 2 : ℤ) - 1 / 2),
      ?_, ?_⟩ <;>
      (simp only [mem_intOpenRect_iff]; push_cast;
       have h1 : (indLegX φ c c.v1 c.p1 : ℝ) + 2 < (indLegX φ c c.v2 c.p2 : ℝ) := by
         exact_mod_cast hxo.1
       have h2 : (1 : ℝ) ≤ (c.height : ℝ) := by exact_mod_cast hh
       constructor <;> constructor <;> linarith)
  · refine isPreconnected_intOpenRect.union' ?_ isPreconnected_intOpenRect
    refine ⟨((indLegX φ c c.v3 c.p3 : ℤ) - 1 / 2, (5 * (c.height : ℤ) + 2 : ℤ) - 1 / 2),
      ?_, ?_⟩ <;>
      (simp only [mem_intOpenRect_iff]; push_cast;
       have h1 : (indLegX φ c c.v2 c.p2 : ℝ) + 2 < (indLegX φ c c.v3 c.p3 : ℝ) := by
         exact_mod_cast hxo.2
       have h2 : (1 : ℝ) ≤ (c.height : ℝ) := by exact_mod_cast hh
       constructor <;> constructor <;> linarith)

lemma indOuterHoriz_nonempty {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) (isRight : Bool) :
    (indOuterHoriz φ c isRight).Nonempty := by
  have hxo := indClause_x_order hval hc
  unfold indOuterHoriz
  cases hcs : c.side <;> cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine ⟨((indLegX φ c c.v1 c.p1 + 1 : ℤ) + 1 / 2, (-5 * (c.height : ℤ) + 1 : ℤ) + 1 / 2), ?_⟩
    simp only [mem_intOpenRect_iff]; push_cast
    have h1 : (indLegX φ c c.v1 c.p1 : ℝ) + 2 < (indLegX φ c c.v2 c.p2 : ℝ) := by
      exact_mod_cast hxo.1
    constructor <;> constructor <;> linarith
  · refine ⟨((indLegX φ c c.v3 c.p3 : ℤ) - 1 / 2, (-5 * (c.height : ℤ) + 1 : ℤ) + 1 / 2), ?_⟩
    simp only [mem_intOpenRect_iff]; push_cast
    have h1 : (indLegX φ c c.v2 c.p2 : ℝ) + 2 < (indLegX φ c c.v3 c.p3 : ℝ) := by
      exact_mod_cast hxo.2
    constructor <;> constructor <;> linarith
  · refine ⟨((indLegX φ c c.v1 c.p1 + 1 : ℤ) + 1 / 2, (5 * (c.height : ℤ) + 2 : ℤ) - 1 / 2), ?_⟩
    simp only [mem_intOpenRect_iff]; push_cast
    have h1 : (indLegX φ c c.v1 c.p1 : ℝ) + 2 < (indLegX φ c c.v2 c.p2 : ℝ) := by
      exact_mod_cast hxo.1
    constructor <;> constructor <;> linarith
  · refine ⟨((indLegX φ c c.v3 c.p3 : ℤ) - 1 / 2, (5 * (c.height : ℤ) + 2 : ℤ) - 1 / 2), ?_⟩
    simp only [mem_intOpenRect_iff]; push_cast
    have h1 : (indLegX φ c c.v2 c.p2 : ℝ) + 2 < (indLegX φ c c.v3 c.p3 : ℝ) := by
      exact_mod_cast hxo.2
    constructor <;> constructor <;> linarith

private lemma indOuterRect_disjoint_segs {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) {x₁ x₂ y₁ y₂ : ℤ}
    (hx_in : indLegX φ c c.v1 c.p1 + 1 ≤ x₁ ∧ x₂ ≤ indLegX φ c c.v3 c.p3)
    (hx_not2 : x₂ ≤ indLegX φ c c.v2 c.p2 ∨ indLegX φ c c.v2 c.p2 + 1 ≤ x₁)
    (hy_side : (c.side = true → 3 ≤ y₁ ∧ y₂ ≤ 5 * (c.height : ℤ) + 2) ∧
      (c.side = false → -5 * (c.height : ℤ) + 1 ≤ y₁ ∧ y₂ ≤ 0))
    (hbelow : ∀ c' ∈ φ.clauses, c'.side = c.side → c'.height < c.height →
      (c.side = true → 5 * (c'.height : ℤ) + 5 ≤ y₁ ∨
        x₂ ≤ indLegX φ c' c'.v1 c'.p1 ∨ indLegX φ c' c'.v3 c'.p3 + 1 ≤ x₁) ∧
      (c.side = false → y₂ ≤ -5 * (c'.height : ℤ) - 2 ∨
        x₂ ≤ indLegX φ c' c'.v1 c'.p1 ∨ indLegX φ c' c'.v3 c'.p3 + 1 ≤ x₁)) :
    Disjoint (intOpenRect x₁ x₂ y₁ y₂) (arrangement (indSubdivision φ)) := by
  suffices ∀ s ∈ indSubdivision φ,
      Disjoint (intOpenRect x₁ x₂ y₁ y₂) (Cslib.Orthogonal.segment s.1 s.2) by
    rw [Set.disjoint_left]; intro p hp harr
    obtain ⟨s, hs, hps⟩ := mem_arrangement_iff.mp harr
    exact Set.disjoint_left.mp (this s hs) hp hps
  intro s hs
  have hm := hval.2.1
  have hh := (hval.2.2.2.1 c hc).2.2.2
  have hxo := indClause_x_order hval hc
  simp only [indSubdivision_eq] at hs
  rcases List.mem_append.mp hs with hvar | hcls
  · obtain ⟨i', _, hs_i⟩ := List.mem_flatMap.mp hvar
    have hxr' : indX0 φ.clauses.length i' + 1 < indXR φ.clauses.length i' := by
      simp only [indXR_eq]; omega
    have hyv : y₂ ≤ 0 ∨ 3 ≤ y₁ := by cases hcs : c.side <;> simp_all
    simp only [indVarSegs_eq] at hs_i
    rcases List.mem_append.mp hs_i with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
    · obtain ⟨t, _, hs_t⟩ := List.mem_flatMap.mp h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
      rcases hs_t with rfl | rfl
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
  · obtain ⟨c', hc', hs_c'⟩ := List.mem_flatMap.mp hcls
    have hh' := (hval.2.2.2.1 c' hc').2.2.2
    have hxo' := indClause_x_order hval hc'
    simp only [indClauseSegs_eq] at hs_c'
    by_cases hcc : c' = c
    · subst c'
      cases hcs : c.side
      · have hyf := hy_side.2 hcs
        simp only [hcs, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false] at hs_c'
        rcases hs_c' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · have hyt := hy_side.1 hcs
        simp only [hcs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs_c'
        rcases hs_c' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
    · by_cases hside : c'.side = c.side
      · rcases lt_trichotomy c'.height c.height with hlt | heq | hgt
        · have hb := hbelow c' hc' hside hlt
          cases hcs : c.side
          · have hcs' : c'.side = false := hside.trans hcs
            have hbf := hb.2 hcs
            simp only [hcs', Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false] at hs_c'
            rcases hs_c' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · have hcs' : c'.side = true := hside.trans hcs
            have hbt := hb.1 hcs
            simp only [hcs', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs_c'
            rcases hs_c' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · have hsep := indClause_sameHeight_sep hval hc' hc hcc hside heq
          cases hcs' : c'.side
          · simp only [hcs', Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false] at hs_c'
            rcases hs_c' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · simp only [hcs', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs_c'
            rcases hs_c' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · have ho1 := indLeg_outside_lower_clause hval hc hc' hside.symm hgt (v := c'.v1)
            (by simp [clauseTouches_eq]) c'.p1
          have ho2 := indLeg_outside_lower_clause hval hc hc' hside.symm hgt (v := c'.v2)
            (by simp [clauseTouches_eq]) c'.p2
          have ho3 := indLeg_outside_lower_clause hval hc hc' hside.symm hgt (v := c'.v3)
            (by simp [clauseTouches_eq]) c'.p3
          cases hcs : c.side
          · have hcs' : c'.side = false := hside.trans hcs
            have hyf := hy_side.2 hcs
            simp only [hcs', Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false] at hs_c'
            rcases hs_c' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · have hcs' : c'.side = true := hside.trans hcs
            have hyt := hy_side.1 hcs
            simp only [hcs', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs_c'
            rcases hs_c' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · cases hcs : c.side
        · have hcs' : c'.side = true := by cases h' : c'.side <;> simp_all
          have hyf := hy_side.2 hcs
          simp only [hcs', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs_c'
          rcases hs_c' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · have hcs' : c'.side = false := by cases h' : c'.side <;> simp_all
          have hyt := hy_side.1 hcs
          simp only [hcs', Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
            or_false] at hs_c'
          rcases hs_c' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)

lemma indOuterStrip_disjoint_arrangement {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) (isRight : Bool) :
    Disjoint (indOuterStrip φ c isRight) (arrangement (indSubdivision φ)) := by
  have hh := (hval.2.2.2.1 c hc).2.2.2
  have hxo := indClause_x_order hval hc
  unfold indOuterStrip indOuterHoriz indOuterVert
  apply Disjoint.union_left
  · cases hcs : c.side <;> cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact indOuterRect_disjoint_segs hval hc (by omega) (Or.inl le_rfl)
        ⟨fun h => by simp [hcs] at h, fun _ => by omega⟩
        (fun c' hc' hs hlt => ⟨fun h => by simp [hcs] at h, fun _ => Or.inl (by omega)⟩)
    · exact indOuterRect_disjoint_segs hval hc (by omega) (Or.inr le_rfl)
        ⟨fun h => by simp [hcs] at h, fun _ => by omega⟩
        (fun c' hc' hs hlt => ⟨fun h => by simp [hcs] at h, fun _ => Or.inl (by omega)⟩)
    · exact indOuterRect_disjoint_segs hval hc (by omega) (Or.inl le_rfl)
        ⟨fun _ => by omega, fun h => by simp [hcs] at h⟩
        (fun c' hc' hs hlt => ⟨fun _ => Or.inl (by omega), fun h => by simp [hcs] at h⟩)
    · exact indOuterRect_disjoint_segs hval hc (by omega) (Or.inr le_rfl)
        ⟨fun _ => by omega, fun h => by simp [hcs] at h⟩
        (fun c' hc' hs hlt => ⟨fun _ => Or.inl (by omega), fun h => by simp [hcs] at h⟩)
  · cases hcs : c.side <;> cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact indOuterRect_disjoint_segs hval hc (by omega) (Or.inl (by omega))
        ⟨fun h => by simp [hcs] at h, fun _ => by omega⟩
        (fun c' hc' hs hlt => ⟨fun h => by simp [hcs] at h, fun _ => by
          rcases indLeg_outside_lower_clause hval hc' hc hs hlt (v := c.v1)
              (by simp [clauseTouches_eq]) c.p1 with h | h
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (by omega))⟩)
    · exact indOuterRect_disjoint_segs hval hc (by omega) (Or.inr (by omega))
        ⟨fun h => by simp [hcs] at h, fun _ => by omega⟩
        (fun c' hc' hs hlt => ⟨fun h => by simp [hcs] at h, fun _ => by
          rcases indLeg_outside_lower_clause hval hc' hc hs hlt (v := c.v3)
              (by simp [clauseTouches_eq]) c.p3 with h | h
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (by omega))⟩)
    · exact indOuterRect_disjoint_segs hval hc (by omega) (Or.inl (by omega))
        ⟨fun _ => by omega, fun h => by simp [hcs] at h⟩
        (fun c' hc' hs hlt => ⟨fun _ => by
          rcases indLeg_outside_lower_clause hval hc' hc hs hlt (v := c.v1)
              (by simp [clauseTouches_eq]) c.p1 with h | h
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (by omega)), fun h => by simp [hcs] at h⟩)
    · exact indOuterRect_disjoint_segs hval hc (by omega) (Or.inr (by omega))
        ⟨fun _ => by omega, fun h => by simp [hcs] at h⟩
        (fun c' hc' hs hlt => ⟨fun _ => by
          rcases indLeg_outside_lower_clause hval hc' hc hs hlt (v := c.v3)
              (by simp [clauseTouches_eq]) c.p3 with h | h
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (by omega)), fun h => by simp [hcs] at h⟩)

/-- Every face `O = closure U` containing `indOuterStrip φ c isRight` touches the 4 corresponding
clause rectangles of `c` and 2 consecutive cycle rectangles of `c.v1` (or `c.v3`). -/
lemma indOuterStrip_touches {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) (isRight : Bool) {U : Set (ℝ × ℝ)}
    (hsub : indOuterStrip φ c isRight ⊆ U) :
    (isRight = false →
      (closure U ∩ indClauseRect φ c 1).Nonempty ∧
      (closure U ∩ indClauseRect φ c 4).Nonempty ∧
      (closure U ∩ indClauseRect φ c 5).Nonempty ∧
      (closure U ∩ indClauseRect φ c 2).Nonempty ∧
      ∃ k < 8 * φ.clauses.length - 2,
        (closure U ∩ indCycleRect φ.clauses.length c.v1 k).Nonempty ∧
        (closure U ∩
          indCycleRect φ.clauses.length c.v1 ((k + 1) % (8 * φ.clauses.length - 2))).Nonempty) ∧
    (isRight = true →
      (closure U ∩ indClauseRect φ c 2).Nonempty ∧
      (closure U ∩ indClauseRect φ c 6).Nonempty ∧
      (closure U ∩ indClauseRect φ c 7).Nonempty ∧
      (closure U ∩ indClauseRect φ c 3).Nonempty ∧
      ∃ k < 8 * φ.clauses.length - 2,
        (closure U ∩ indCycleRect φ.clauses.length c.v3 k).Nonempty ∧
        (closure U ∩
          indCycleRect φ.clauses.length c.v3 ((k + 1) % (8 * φ.clauses.length - 2))).Nonempty) := by
  have hm := hval.2.1
  have hh := (hval.2.2.2.1 c hc).2.2.2
  have hxo := indClause_x_order hval hc
  have hH_sub : closure (indOuterHoriz φ c isRight) ⊆ closure U :=
    closure_mono (Set.Subset.trans Set.subset_union_left hsub)
  have hV_sub : closure (indOuterVert φ c isRight) ⊆ closure U :=
    closure_mono (Set.Subset.trans Set.subset_union_right hsub)
  constructor
  · rintro rfl
    have hpr1 := portRank_lt_length hval hc c.v1
    set j1 := indLegIdx (portRank φ c.v1 c) c.p1
    have hj1_lt : j1 < 4 * φ.clauses.length - 2 := indLegIdx_lt hpr1 c.p1
    have hx1R : indLegX φ c c.v1 c.p1 + 1 + 1 = indX0 φ.clauses.length c.v1 + 4 + 3 * (j1 : ℤ) := by
      simp only [indLegX_eq]; omega
    have hxr1 : indXR φ.clauses.length c.v1 =
        indX0 φ.clauses.length c.v1 + 1 + 3 * ((4 * φ.clauses.length - 2 : ℕ) : ℤ) := by
      simp only [indXR_eq]; omega
    cases hcs : c.side
    · unfold indOuterHoriz at hH_sub; unfold indOuterVert at hV_sub
      simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hH_sub hV_sub
      rw [closure_intOpenRect (by omega) (by omega)] at hH_sub
      rw [closure_intOpenRect (by omega) (by omega)] at hV_sub
      refine ⟨?_, ?_, ?_, ?_, 8 * φ.clauses.length - 4 - j1, by omega, ?_, ?_⟩
      · refine ⟨((indLegX φ c c.v1 c.p1 + 1 : ℤ), (-5 * (c.height : ℤ) + 1 : ℤ)),
          hH_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v2 c.p2)⟩, ⟨le_rfl, by exact_mod_cast (by omega : -5 * (c.height : ℤ) + 1
            ≤ -5 * (c.height : ℤ) + 1 + 1)⟩⟩
        · simp only [indClauseRect_eq, indClauseRectCoords_eq, hcs,
            mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v1 c.p1 ≤
            indLegX φ c c.v1 c.p1 + 1), le_rfl⟩,
            ⟨by exact_mod_cast (by omega : -5 * (c.height : ℤ) - 1 ≤ -5 * (c.height : ℤ) + 1),
             by exact_mod_cast (by omega : -5 * (c.height : ℤ) + 1 ≤ 0)⟩⟩
      · refine ⟨((indLegX φ c c.v1 c.p1 + 1 : ℤ), (-5 * (c.height : ℤ) + 1 : ℤ)),
          hH_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v2 c.p2)⟩, ⟨le_rfl, by exact_mod_cast (by omega : -5 * (c.height : ℤ) + 1
            ≤ -5 * (c.height : ℤ) + 1 + 1)⟩⟩
        · simp only [indClauseRect_eq, indClauseRectCoords_eq, hcs,
            mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v2 c.p2 - 1)⟩,
            ⟨by exact_mod_cast (by omega : -5 * (c.height : ℤ) ≤ -5 * (c.height : ℤ) + 1), le_rfl⟩⟩
      · refine ⟨((indLegX φ c c.v2 c.p2 : ℤ), (-5 * (c.height : ℤ) + 1 : ℤ)),
          hH_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v2 c.p2), le_rfl⟩,
            ⟨le_rfl, by exact_mod_cast (by omega : -5 * (c.height : ℤ) + 1 ≤
              -5 * (c.height : ℤ) + 1 + 1)⟩⟩
        · simp only [indClauseRect_eq, indClauseRectCoords_eq, hcs,
            mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v2 c.p2 - 1 ≤
            indLegX φ c c.v2 c.p2), le_rfl⟩,
            ⟨by exact_mod_cast (by omega : -5 * (c.height : ℤ) ≤ -5 * (c.height : ℤ) + 1), le_rfl⟩⟩
      · refine ⟨((indLegX φ c c.v2 c.p2 : ℤ), (-5 * (c.height : ℤ) + 1 : ℤ)),
          hH_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v2 c.p2), le_rfl⟩,
            ⟨le_rfl, by exact_mod_cast (by omega : -5 * (c.height : ℤ) + 1 ≤
              -5 * (c.height : ℤ) + 1 + 1)⟩⟩
        · simp only [indClauseRect_eq, indClauseRectCoords_eq, hcs,
            mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v2 c.p2 ≤
            indLegX φ c c.v2 c.p2 + 1)⟩,
            ⟨by exact_mod_cast (by omega : -5 * (c.height : ℤ) ≤ -5 * (c.height : ℤ) + 1),
             by exact_mod_cast (by omega : -5 * (c.height : ℤ) + 1 ≤ 0)⟩⟩
      · refine ⟨((indLegX φ c c.v1 c.p1 + 1 + 1 : ℤ), (0 : ℤ)), hV_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v1 c.p1 + 1 + 1), le_rfl⟩,
            ⟨by exact_mod_cast (by omega : -5 * (c.height : ℤ) + 1 ≤ 0), le_rfl⟩⟩
        · simp only [indCycleRect_eq]
          split_ifs with h1 h2 h3 <;>
            (simp only [mem_intRect_iff];
             exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
               ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩⟩)
      · have hmod : (8 * φ.clauses.length - 4 - j1 + 1) % (8 * φ.clauses.length - 2) =
            8 * φ.clauses.length - 3 - j1 := by
          rw [show 8 * φ.clauses.length - 4 - j1 + 1 = 8 * φ.clauses.length - 3 - j1 by omega]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        refine ⟨((indLegX φ c c.v1 c.p1 + 1 + 1 : ℤ), (0 : ℤ)), hV_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v1 c.p1 + 1 + 1), le_rfl⟩,
            ⟨by exact_mod_cast (by omega : -5 * (c.height : ℤ) + 1 ≤ 0), le_rfl⟩⟩
        · simp only [indCycleRect_eq]
          split_ifs with h1 h2 h3 <;>
            (simp only [mem_intRect_iff];
             exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
               ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩⟩)
    · unfold indOuterHoriz at hH_sub; unfold indOuterVert at hV_sub
      simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hH_sub hV_sub
      rw [closure_intOpenRect (by omega) (by omega)] at hH_sub
      rw [closure_intOpenRect (by omega) (by omega)] at hV_sub
      refine ⟨?_, ?_, ?_, ?_, j1 + 1, by omega, ?_, ?_⟩
      · refine ⟨((indLegX φ c c.v1 c.p1 + 1 : ℤ), (5 * (c.height : ℤ) + 2 : ℤ)),
          hH_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v2 c.p2)⟩, ⟨by exact_mod_cast (by omega : 5 * (c.height : ℤ) + 2 - 1 ≤
            5 * (c.height : ℤ) + 2), le_rfl⟩⟩
        · simp only [indClauseRect_eq, indClauseRectCoords_eq, hcs,
            mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v1 c.p1 ≤
            indLegX φ c c.v1 c.p1 + 1), le_rfl⟩,
            ⟨by exact_mod_cast (by omega : (3 : ℤ) ≤ 5 * (c.height : ℤ) + 2),
             by exact_mod_cast (by omega : 5 * (c.height : ℤ) + 2 ≤ 5 * (c.height : ℤ) + 4)⟩⟩
      · refine ⟨((indLegX φ c c.v1 c.p1 + 1 : ℤ), (5 * (c.height : ℤ) + 2 : ℤ)),
          hH_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v2 c.p2)⟩, ⟨by exact_mod_cast (by omega : 5 * (c.height : ℤ) + 2 - 1 ≤
            5 * (c.height : ℤ) + 2), le_rfl⟩⟩
        · simp only [indClauseRect_eq, indClauseRectCoords_eq, hcs,
            mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v2 c.p2 - 1)⟩,
            ⟨le_rfl, by exact_mod_cast (by omega : 5 * (c.height : ℤ) + 2 ≤
              5 * (c.height : ℤ) + 3)⟩⟩
      · refine ⟨((indLegX φ c c.v2 c.p2 : ℤ), (5 * (c.height : ℤ) + 2 : ℤ)),
          hH_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v2 c.p2), le_rfl⟩,
            ⟨by exact_mod_cast (by omega : 5 * (c.height : ℤ) + 2 - 1 ≤
              5 * (c.height : ℤ) + 2), le_rfl⟩⟩
        · simp only [indClauseRect_eq, indClauseRectCoords_eq, hcs,
            mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v2 c.p2 - 1 ≤
            indLegX φ c c.v2 c.p2), le_rfl⟩,
            ⟨le_rfl, by exact_mod_cast (by omega : 5 * (c.height : ℤ) + 2 ≤
              5 * (c.height : ℤ) + 3)⟩⟩
      · refine ⟨((indLegX φ c c.v2 c.p2 : ℤ), (5 * (c.height : ℤ) + 2 : ℤ)),
          hH_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v2 c.p2), le_rfl⟩,
            ⟨by exact_mod_cast (by omega : 5 * (c.height : ℤ) + 2 - 1 ≤
              5 * (c.height : ℤ) + 2), le_rfl⟩⟩
        · simp only [indClauseRect_eq, indClauseRectCoords_eq, hcs,
            mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v2 c.p2 ≤
            indLegX φ c c.v2 c.p2 + 1)⟩,
            ⟨by exact_mod_cast (by omega : (3 : ℤ) ≤ 5 * (c.height : ℤ) + 2),
             by exact_mod_cast (by omega : 5 * (c.height : ℤ) + 2 ≤ 5 * (c.height : ℤ) + 3)⟩⟩
      · refine ⟨((indLegX φ c c.v1 c.p1 + 1 + 1 : ℤ), (3 : ℤ)), hV_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v1 c.p1 + 1 + 1), le_rfl⟩,
            ⟨le_rfl, by exact_mod_cast (by omega : (3 : ℤ) ≤ 5 * (c.height : ℤ) + 2)⟩⟩
        · simp only [indCycleRect_eq]
          simp only [show j1 + 1 ≠ 0 by omega, show j1 + 1 ≤ 4 * φ.clauses.length - 2 by omega,
            ↓reduceIte, Nat.add_sub_cancel, mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
            ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩⟩
      · have hmod : (j1 + 1 + 1) % (8 * φ.clauses.length - 2) = j1 + 2 :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        refine ⟨((indLegX φ c c.v1 c.p1 + 1 + 1 : ℤ), (3 : ℤ)), hV_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v1 c.p1 + 1 + 1), le_rfl⟩,
            ⟨le_rfl, by exact_mod_cast (by omega : (3 : ℤ) ≤ 5 * (c.height : ℤ) + 2)⟩⟩
        · simp only [indCycleRect_eq]
          by_cases hlast : j1 = 4 * φ.clauses.length - 3
          · rw [show j1 + 2 = 4 * φ.clauses.length - 1 by omega]
            simp only [show 4 * φ.clauses.length - 1 ≠ 0 by omega,
              show ¬(4 * φ.clauses.length - 1 ≤ 4 * φ.clauses.length - 2) by omega, ↓reduceIte,
              mem_intRect_iff]
            exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
              ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩⟩
          · simp only [show j1 + 2 ≠ 0 by omega, show j1 + 2 ≤ 4 * φ.clauses.length - 2 by omega,
              ↓reduceIte, mem_intRect_iff]
            exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
              ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩⟩
  · rintro rfl
    have hpr3 := portRank_lt_length hval hc c.v3
    set j3 := indLegIdx (portRank φ c.v3 c) c.p3
    have hj3_lt : j3 < 4 * φ.clauses.length - 2 := indLegIdx_lt hpr3 c.p3
    have hx3L : indLegX φ c c.v3 c.p3 - 1 = indX0 φ.clauses.length c.v3 + 1 + 3 * (j3 : ℤ) := by
      simp only [indLegX_eq]; omega
    cases hcs : c.side
    · unfold indOuterHoriz at hH_sub; unfold indOuterVert at hV_sub
      simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hH_sub hV_sub
      rw [closure_intOpenRect (by omega) (by omega)] at hH_sub
      rw [closure_intOpenRect (by omega) (by omega)] at hV_sub
      refine ⟨?_, ?_, ?_, ?_, 8 * φ.clauses.length - 3 - j3, by omega, ?_, ?_⟩
      · refine ⟨((indLegX φ c c.v2 c.p2 + 1 : ℤ), (-5 * (c.height : ℤ) + 1 : ℤ)),
          hH_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v2 c.p2 + 1 ≤
            indLegX φ c c.v3 c.p3)⟩, ⟨le_rfl, by exact_mod_cast (by omega : -5 * (c.height : ℤ) + 1
            ≤ -5 * (c.height : ℤ) + 1 + 1)⟩⟩
        · simp only [indClauseRect_eq, indClauseRectCoords_eq, hcs,
            mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v2 c.p2 ≤
            indLegX φ c c.v2 c.p2 + 1), le_rfl⟩,
            ⟨by exact_mod_cast (by omega : -5 * (c.height : ℤ) ≤ -5 * (c.height : ℤ) + 1),
             by exact_mod_cast (by omega : -5 * (c.height : ℤ) + 1 ≤ 0)⟩⟩
      · refine ⟨((indLegX φ c c.v2 c.p2 + 1 : ℤ), (-5 * (c.height : ℤ) + 1 : ℤ)),
          hH_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v2 c.p2 + 1 ≤
            indLegX φ c c.v3 c.p3)⟩, ⟨le_rfl, by exact_mod_cast (by omega : -5 * (c.height : ℤ) + 1
            ≤ -5 * (c.height : ℤ) + 1 + 1)⟩⟩
        · simp only [indClauseRect_eq, indClauseRectCoords_eq, hcs,
            mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v2 c.p2 + 1 ≤
            indLegX φ c c.v2 c.p2 + 1 + 1)⟩,
            ⟨by exact_mod_cast (by omega : -5 * (c.height : ℤ) ≤ -5 * (c.height : ℤ) + 1), le_rfl⟩⟩
      · refine ⟨((indLegX φ c c.v3 c.p3 : ℤ), (-5 * (c.height : ℤ) + 1 : ℤ)),
          hH_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v2 c.p2 + 1 ≤
            indLegX φ c c.v3 c.p3), le_rfl⟩,
            ⟨le_rfl, by exact_mod_cast (by omega : -5 * (c.height : ℤ) + 1 ≤
              -5 * (c.height : ℤ) + 1 + 1)⟩⟩
        · simp only [indClauseRect_eq, indClauseRectCoords_eq, hcs,
            mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v2 c.p2 + 1 + 1 ≤
            indLegX φ c c.v3 c.p3), le_rfl⟩,
            ⟨by exact_mod_cast (by omega : -5 * (c.height : ℤ) ≤ -5 * (c.height : ℤ) + 1), le_rfl⟩⟩
      · refine ⟨((indLegX φ c c.v3 c.p3 : ℤ), (-5 * (c.height : ℤ) + 1 : ℤ)),
          hH_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v2 c.p2 + 1 ≤
            indLegX φ c c.v3 c.p3), le_rfl⟩,
            ⟨le_rfl, by exact_mod_cast (by omega : -5 * (c.height : ℤ) + 1 ≤
              -5 * (c.height : ℤ) + 1 + 1)⟩⟩
        · simp only [indClauseRect_eq, indClauseRectCoords_eq, hcs,
            mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v3 c.p3 ≤
            indLegX φ c c.v3 c.p3 + 1)⟩,
            ⟨by exact_mod_cast (by omega : -5 * (c.height : ℤ) - 1 ≤ -5 * (c.height : ℤ) + 1),
             by exact_mod_cast (by omega : -5 * (c.height : ℤ) + 1 ≤ 0)⟩⟩
      · refine ⟨((indLegX φ c c.v3 c.p3 - 1 : ℤ), (0 : ℤ)), hV_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v3 c.p3 - 1 ≤
            indLegX φ c c.v3 c.p3)⟩,
            ⟨by exact_mod_cast (by omega : -5 * (c.height : ℤ) + 1 ≤ 0), le_rfl⟩⟩
        · simp only [indCycleRect_eq]
          split_ifs with h1 h2 h3 <;>
            (simp only [mem_intRect_iff];
             exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
               ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩⟩)
      · refine ⟨((indLegX φ c c.v3 c.p3 - 1 : ℤ), (0 : ℤ)), hV_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v3 c.p3 - 1 ≤
            indLegX φ c c.v3 c.p3)⟩,
            ⟨by exact_mod_cast (by omega : -5 * (c.height : ℤ) + 1 ≤ 0), le_rfl⟩⟩
        · by_cases hj0 : j3 = 0
          · have hmod : (8 * φ.clauses.length - 3 - j3 + 1) % (8 * φ.clauses.length - 2) = 0 := by
              rw [show 8 * φ.clauses.length - 3 - j3 + 1 = 8 * φ.clauses.length - 2 by omega,
                Nat.mod_self]
            rw [hmod]; simp only [indCycleRect_eq]; simp only [↓reduceIte, mem_intRect_iff]
            exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
              ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩⟩
          · have hmod : (8 * φ.clauses.length - 3 - j3 + 1) % (8 * φ.clauses.length - 2) =
                8 * φ.clauses.length - 2 - j3 := by
              rw [show 8 * φ.clauses.length - 3 - j3 + 1 = 8 * φ.clauses.length - 2 - j3 by omega]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hmod]; simp only [indCycleRect_eq]
            split_ifs with h1 h2 h3 <;>
              (simp only [mem_intRect_iff];
               exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
                 ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩⟩)
    · unfold indOuterHoriz at hH_sub; unfold indOuterVert at hV_sub
      simp only [hcs, ↓reduceIte] at hH_sub hV_sub
      rw [closure_intOpenRect (by omega) (by omega)] at hH_sub
      rw [closure_intOpenRect (by omega) (by omega)] at hV_sub
      refine ⟨?_, ?_, ?_, ?_, j3, by omega, ?_, ?_⟩
      · refine ⟨((indLegX φ c c.v2 c.p2 + 1 : ℤ), (5 * (c.height : ℤ) + 2 : ℤ)),
          hH_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v2 c.p2 + 1 ≤
            indLegX φ c c.v3 c.p3)⟩, ⟨by exact_mod_cast (by omega : 5 * (c.height : ℤ) + 2 - 1 ≤
            5 * (c.height : ℤ) + 2), le_rfl⟩⟩
        · simp only [indClauseRect_eq, indClauseRectCoords_eq, hcs,
            mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v2 c.p2 ≤
            indLegX φ c c.v2 c.p2 + 1), le_rfl⟩,
            ⟨by exact_mod_cast (by omega : (3 : ℤ) ≤ 5 * (c.height : ℤ) + 2),
             by exact_mod_cast (by omega : 5 * (c.height : ℤ) + 2 ≤ 5 * (c.height : ℤ) + 3)⟩⟩
      · refine ⟨((indLegX φ c c.v2 c.p2 + 1 : ℤ), (5 * (c.height : ℤ) + 2 : ℤ)),
          hH_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v2 c.p2 + 1 ≤
            indLegX φ c c.v3 c.p3)⟩, ⟨by exact_mod_cast (by omega : 5 * (c.height : ℤ) + 2 - 1 ≤
            5 * (c.height : ℤ) + 2), le_rfl⟩⟩
        · simp only [indClauseRect_eq, indClauseRectCoords_eq, hcs,
            mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v2 c.p2 + 1 ≤
            indLegX φ c c.v2 c.p2 + 1 + 1)⟩,
            ⟨le_rfl, by exact_mod_cast (by omega : 5 * (c.height : ℤ) + 2 ≤
              5 * (c.height : ℤ) + 3)⟩⟩
      · refine ⟨((indLegX φ c c.v3 c.p3 : ℤ), (5 * (c.height : ℤ) + 2 : ℤ)),
          hH_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v2 c.p2 + 1 ≤
            indLegX φ c c.v3 c.p3), le_rfl⟩,
            ⟨by exact_mod_cast (by omega : 5 * (c.height : ℤ) + 2 - 1 ≤
              5 * (c.height : ℤ) + 2), le_rfl⟩⟩
        · simp only [indClauseRect_eq, indClauseRectCoords_eq, hcs,
            mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v2 c.p2 + 1 + 1 ≤
            indLegX φ c c.v3 c.p3), le_rfl⟩,
            ⟨le_rfl, by exact_mod_cast (by omega : 5 * (c.height : ℤ) + 2 ≤
              5 * (c.height : ℤ) + 3)⟩⟩
      · refine ⟨((indLegX φ c c.v3 c.p3 : ℤ), (5 * (c.height : ℤ) + 2 : ℤ)),
          hH_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega : indLegX φ c c.v2 c.p2 + 1 ≤
            indLegX φ c c.v3 c.p3), le_rfl⟩,
            ⟨by exact_mod_cast (by omega : 5 * (c.height : ℤ) + 2 - 1 ≤
              5 * (c.height : ℤ) + 2), le_rfl⟩⟩
        · simp only [indClauseRect_eq, indClauseRectCoords_eq, hcs,
            mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v3 c.p3 ≤
            indLegX φ c c.v3 c.p3 + 1)⟩,
            ⟨by exact_mod_cast (by omega : (3 : ℤ) ≤ 5 * (c.height : ℤ) + 2),
             by exact_mod_cast (by omega : 5 * (c.height : ℤ) + 2 ≤ 5 * (c.height : ℤ) + 4)⟩⟩
      · refine ⟨((indLegX φ c c.v3 c.p3 - 1 : ℤ), (3 : ℤ)), hV_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v3 c.p3 - 1 ≤
            indLegX φ c c.v3 c.p3)⟩,
            ⟨le_rfl, by exact_mod_cast (by omega : (3 : ℤ) ≤ 5 * (c.height : ℤ) + 2)⟩⟩
        · simp only [indCycleRect_eq]
          split_ifs with h1 h2 h3 <;>
            (simp only [mem_intRect_iff];
             exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
               ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩⟩)
      · have hmod : (j3 + 1) % (8 * φ.clauses.length - 2) = j3 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        refine ⟨((indLegX φ c c.v3 c.p3 - 1 : ℤ), (3 : ℤ)), hV_sub ?_, ?_⟩
        · simp only [mem_intRect_iff]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega : indLegX φ c c.v3 c.p3 - 1 ≤
            indLegX φ c c.v3 c.p3)⟩,
            ⟨le_rfl, by exact_mod_cast (by omega : (3 : ℤ) ≤ 5 * (c.height : ℤ) + 2)⟩⟩
        · simp only [indCycleRect_eq]
          simp only [show j3 + 1 ≠ 0 by omega, show j3 + 1 ≤ 4 * φ.clauses.length - 2 by omega,
            ↓reduceIte, Nat.add_sub_cancel, mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
            ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩⟩

/-- Every bounded open face `U` whose closure is neither a variable rectangle nor a clause
rectangle contains `indOuterStrip φ c isRight` for some clause `c ∈ φ.clauses` and `isRight`. -/
theorem ind_outer_contains_strip {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {U : Set (ℝ × ℝ)} (hU : U ∈ boundedOpenFaces (indSubdivision φ))
    (hnot_var : ¬ IsIndVarRect φ (closure U))
    (hnot_cls : ¬ IsIndClauseRect φ (closure U)) :
    ∃ c ∈ φ.clauses, ∃ isRight : Bool, indOuterStrip φ c isRight ⊆ U := by
  classical
  have hsval := indSubdivision_valid hval
  have h0v : 0 < φ.numVars := hval.1
  have hm := hval.2.1
  have hxpos : 0 < xCount (indSubdivision φ) := xCount_pos_of_mem_xCoords
    (ind_x_mem_xCoords h0v (Or.inl rfl))
    (ind_x_mem_xCoords h0v (Or.inr (Or.inl rfl))) (by omega)
  have hypos : 0 < yCount (indSubdivision φ) := yCount_pos_of_mem_yCoords
    (ind_y0123_mem_yCoords hval (Or.inl rfl))
    (ind_y0123_mem_yCoords hval (Or.inr (Or.inr (Or.inr rfl)))) (by omega)
  have hU_eq := hU
  rw [boundedOpenFaces_eq_image_compRegion hsval hxpos hypos] at hU_eq
  obtain ⟨C, hCne, rfl⟩ := hU_eq
  -- Helper: any cell of `C` is outside every variable box `[x0(i), xR(i)+1] × [0, 3]`
  have hcell_not_var : ∀ i < φ.numVars, ∀ cell : GridCell (indSubdivision φ), some cell ∈ C.supp →
      xInt (indSubdivision φ) (cell.1.1 + 1) ≤ indX0 φ.clauses.length i ∨
      indXR φ.clauses.length i + 1 ≤ xInt (indSubdivision φ) cell.1.1 ∨
      yInt (indSubdivision φ) (cell.2.1 + 1) ≤ 0 ∨
      3 ≤ yInt (indSubdivision φ) cell.2.1 := by
    intro i hi cell hcell
    have hxr : indX0 φ.clauses.length i + 1 < indXR φ.clauses.length i := by
      simp only [indXR_eq]; omega
    have hout1 := cell_outside_intRect_of_ne hsval hxpos hypos hCne (by omega) (by omega)
      (ind_x_mem_xCoords hi (Or.inl rfl)) (ind_x_mem_xCoords hi (Or.inr (Or.inl rfl)))
      (ind_y0123_mem_yCoords hval (Or.inl rfl))
      (ind_y0123_mem_yCoords hval (Or.inr (Or.inr (Or.inr rfl))))
      (indR1_open_mem hval hi)
      (fun h => hnot_var ⟨i, hi, Or.inr ⟨0, by omega, by simpa [indCycleRect_eq] using h⟩⟩) hcell
    have hout3 := cell_outside_intRect_of_ne hsval hxpos hypos hCne (by omega) (by omega)
      (ind_x_mem_xCoords hi (Or.inr (Or.inr (Or.inl rfl))))
      (ind_x_mem_xCoords hi (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (ind_y0123_mem_yCoords hval (Or.inl rfl))
      (ind_y0123_mem_yCoords hval (Or.inr (Or.inr (Or.inr rfl))))
      (indR3_open_mem hval hi)
      (fun h => hnot_var ⟨i, hi, Or.inr ⟨4 * φ.clauses.length - 1, by omega, by
        simp only [indCycleRect_eq]
        simp only [show 4 * φ.clauses.length - 1 ≠ 0 by omega,
          show ¬(4 * φ.clauses.length - 1 ≤ 4 * φ.clauses.length - 2) by omega, ↓reduceIte]
        exact h⟩⟩) hcell
    have hout5 := cell_outside_intRect_of_ne hsval hxpos hypos hCne hxr (by omega)
      (ind_x_mem_xCoords hi (Or.inr (Or.inl rfl)))
      (ind_x_mem_xCoords hi (Or.inr (Or.inr (Or.inl rfl))))
      (ind_y0123_mem_yCoords hval (Or.inr (Or.inl rfl)))
      (ind_y0123_mem_yCoords hval (Or.inr (Or.inr (Or.inl rfl))))
      (indR5_open_mem hval hi) (fun h => hnot_var ⟨i, hi, Or.inl h⟩) hcell
    by_contra hinside
    push Not at hinside
    have hxc := xInt_lt_xInt_succ cell
    have hyc := yInt_lt_yInt_succ cell
    have hy0_nb := mem_pairwise_not_between (yCoords_pairwise_lt (indSubdivision φ))
      (fin_y_succ_lt cell.2) (ind_y0123_mem_yCoords hval (Or.inl rfl))
    have hy1_nb := mem_pairwise_not_between (yCoords_pairwise_lt (indSubdivision φ))
      (fin_y_succ_lt cell.2) (ind_y0123_mem_yCoords hval (Or.inr (Or.inl rfl)))
    have hy2_nb := mem_pairwise_not_between (yCoords_pairwise_lt (indSubdivision φ))
      (fin_y_succ_lt cell.2) (ind_y0123_mem_yCoords hval (Or.inr (Or.inr (Or.inl rfl))))
    have hy3_nb := mem_pairwise_not_between (yCoords_pairwise_lt (indSubdivision φ))
      (fin_y_succ_lt cell.2) (ind_y0123_mem_yCoords hval (Or.inr (Or.inr (Or.inr rfl))))
    have hx1_nb := mem_pairwise_not_between (xCoords_pairwise_lt (indSubdivision φ))
      (fin_x_succ_lt cell.1) (ind_x_mem_xCoords hi (Or.inr (Or.inl rfl)))
    have hxR_nb := mem_pairwise_not_between (xCoords_pairwise_lt (indSubdivision φ))
      (fin_x_succ_lt cell.1) (ind_x_mem_xCoords hi (Or.inr (Or.inr (Or.inl rfl))))
    have hmidx : indX0 φ.clauses.length i + 1 ≤ xInt (indSubdivision φ) cell.1.1 ∧
        xInt (indSubdivision φ) (cell.1.1 + 1) ≤ indXR φ.clauses.length i := by
      simp only [xInt_eq, yInt_eq] at hxc hyc hinside hout1 hout3 hout5 ⊢
      rcases hx1_nb with _ | _ <;> rcases hxR_nb with _ | _ <;> omega
    let j : ℕ := ((xInt (indSubdivision φ) cell.1.1 - (indX0 φ.clauses.length i + 1)) / 3).toNat
    have hj : j < 4 * φ.clauses.length - 2 := by simp only [indXR_eq] at hmidx; omega
    have hxj1 : indX0 φ.clauses.length i + 1 + 3 * (j : ℤ) ≤ xInt (indSubdivision φ) cell.1.1 := by
      omega
    have hxj2_mem : indX0 φ.clauses.length i + 4 + 3 * (j : ℤ) ∈ xCoords (indSubdivision φ) := by
      by_cases hjlast : j = 4 * φ.clauses.length - 3
      · have : indX0 φ.clauses.length i + 4 + 3 * (j : ℤ) = indXR φ.clauses.length i := by
          simp only [indXR_eq]; omega
        rw [this]; exact ind_x_mem_xCoords hi (Or.inr (Or.inr (Or.inl rfl)))
      · exact ind_x_mem_xCoords hi (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩))))
    have hxj1_mem : indX0 φ.clauses.length i + 1 + 3 * (j : ℤ) ∈ xCoords (indSubdivision φ) := by
      by_cases hj0 : j = 0
      · have : indX0 φ.clauses.length i + 1 + 3 * (j : ℤ) = indX0 φ.clauses.length i + 1 := by
          omega
        rw [this]; exact ind_x_mem_xCoords hi (Or.inr (Or.inl rfl))
      · exact ind_x_mem_xCoords hi
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨j - 1, by omega, by omega⟩))))
    have hxj2_nb := mem_pairwise_not_between (xCoords_pairwise_lt (indSubdivision φ))
      (fin_x_succ_lt cell.1) hxj2_mem
    have hxj2 : xInt (indSubdivision φ) (cell.1.1 + 1) ≤
        indX0 φ.clauses.length i + 4 + 3 * (j : ℤ) := by
      simp only [xInt_eq, j] at hxc hxj1 hxj2_nb ⊢; rcases hxj2_nb with _ | _ <;> omega
    have hout_t := cell_outside_intRect_of_ne hsval hxpos hypos hCne (by omega) (by omega)
      hxj1_mem hxj2_mem (ind_y0123_mem_yCoords hval (Or.inr (Or.inr (Or.inl rfl))))
      (ind_y0123_mem_yCoords hval (Or.inr (Or.inr (Or.inr rfl))))
      (indTopRect_open_mem hval hi hj)
      (fun h => hnot_var ⟨i, hi, Or.inr ⟨j + 1, by omega, by
        simp only [indCycleRect_eq]
        simp only [show j + 1 ≠ 0 by omega, show j + 1 ≤ 4 * φ.clauses.length - 2 by omega,
          ↓reduceIte, Nat.add_sub_cancel]
        exact h⟩⟩) hcell
    have hout_b := cell_outside_intRect_of_ne hsval hxpos hypos hCne (by omega) (by omega)
      hxj1_mem hxj2_mem (ind_y0123_mem_yCoords hval (Or.inl rfl))
      (ind_y0123_mem_yCoords hval (Or.inr (Or.inl rfl)))
      (indBotRect_open_mem hval hi hj)
      (fun h => hnot_var ⟨i, hi, Or.inr ⟨8 * φ.clauses.length - 3 - j, by omega, by
        simp only [indCycleRect_eq]
        simp only [show 8 * φ.clauses.length - 3 - j ≠ 0 by omega,
          show ¬(8 * φ.clauses.length - 3 - j ≤ 4 * φ.clauses.length - 2) by omega,
          show 8 * φ.clauses.length - 3 - j ≠ 4 * φ.clauses.length - 1 by omega, ↓reduceIte,
          show 8 * φ.clauses.length - 3 - (8 * φ.clauses.length - 3 - j) = j by omega]
        exact h⟩⟩) hcell
    simp only [xInt_eq, yInt_eq, j] at hxc hyc hinside hout5 hmidx hxj1 hxj2 hout_t hout_b
    rcases hy0_nb with _ | _ <;> rcases hy1_nb with _ | _ <;>
      rcases hy2_nb with _ | _ <;> rcases hy3_nb with _ | _ <;> omega
  -- Helper: any cell of `C` is outside every clause rectangle `r_c^k`
  have hcell_not_cls : ∀ c ∈ φ.clauses, ∀ k : Fin 10, ∀ cell : GridCell (indSubdivision φ),
      some cell ∈ C.supp →
      let (x₁, x₂, y₁, y₂) := indClauseRectCoords φ c k
      xInt (indSubdivision φ) (cell.1.1 + 1) ≤ x₁ ∨ x₂ ≤ xInt (indSubdivision φ) cell.1.1 ∨
      yInt (indSubdivision φ) (cell.2.1 + 1) ≤ y₁ ∨ y₂ ≤ yInt (indSubdivision φ) cell.2.1 := by
    intro c hc k cell hcell
    have hh := (hval.2.2.2.1 c hc).2.2.2
    have hxo := indClause_x_order hval hc
    have hopen := indClauseRect_open_mem hval hc k
    have hne_ck : closure (compRegion (indSubdivision φ) hxpos hypos C) ≠ indClauseRect φ c k :=
      fun h => hnot_cls ⟨c, hc, k, h⟩
    simp only [indClauseOpenRect_eq] at hopen; simp only [indClauseRect_eq] at hne_ck
    have hcoords :
        let (x₁, x₂, y₁, y₂) := indClauseRectCoords φ c k
        x₁ < x₂ ∧ y₁ < y₂ ∧ x₁ ∈ xCoords (indSubdivision φ) ∧ x₂ ∈ xCoords (indSubdivision φ) ∧
        y₁ ∈ yCoords (indSubdivision φ) ∧ y₂ ∈ yCoords (indSubdivision φ) := by
      have hxV : ∀ x a b, vSeg x a b ∈ indClauseSegs φ c →
          x ∈ xCoords (indSubdivision φ) ∧ a ∈ yCoords (indSubdivision φ) ∧
          b ∈ yCoords (indSubdivision φ) := fun x a b hm =>
        ⟨(mem_xCoords_iff _ _).mpr ⟨vSeg x a b, mem_indSubdivision_of_clause hc hm, Or.inl rfl⟩,
         (mem_yCoords_iff _ _).mpr ⟨vSeg x a b, mem_indSubdivision_of_clause hc hm, Or.inl rfl⟩,
         (mem_yCoords_iff _ _).mpr ⟨vSeg x a b, mem_indSubdivision_of_clause hc hm, Or.inr rfl⟩⟩
      cases hcs : c.side
      · have h1 := hxV _ _ _ (show vSeg (indLegX φ c c.v1 c.p1) (-5 * (c.height : ℤ) - 1) 0 ∈
            indClauseSegs φ c by simp [indClauseSegs_eq, hcs])
        have h2 := hxV _ _ _ (show vSeg (indLegX φ c c.v1 c.p1 + 1) (-5 * (c.height : ℤ) - 2) 0 ∈
            indClauseSegs φ c by simp [indClauseSegs_eq, hcs])
        have h3 := hxV _ _ _ (show vSeg (indLegX φ c c.v2 c.p2 - 1) (-5 * (c.height : ℤ))
            (-5 * (c.height : ℤ) + 1) ∈ indClauseSegs φ c by simp [indClauseSegs_eq, hcs])
        have h4 := hxV _ _ _ (show vSeg (indLegX φ c c.v2 c.p2) (-5 * (c.height : ℤ)) 0 ∈
            indClauseSegs φ c by simp [indClauseSegs_eq, hcs])
        have h5 := hxV _ _ _ (show vSeg (indLegX φ c c.v2 c.p2 + 1) (-5 * (c.height : ℤ)) 0 ∈
            indClauseSegs φ c by simp [indClauseSegs_eq, hcs])
        have h6 := hxV _ _ _ (show vSeg (indLegX φ c c.v2 c.p2 + 1 + 1) (-5 * (c.height : ℤ))
            (-5 * (c.height : ℤ) + 1) ∈ indClauseSegs φ c by simp [indClauseSegs_eq, hcs])
        have h7 := hxV _ _ _ (show vSeg (indLegX φ c c.v3 c.p3) (-5 * (c.height : ℤ) - 2) 0 ∈
            indClauseSegs φ c by simp [indClauseSegs_eq, hcs])
        have h8 := hxV _ _ _ (show vSeg (indLegX φ c c.v3 c.p3 + 1) (-5 * (c.height : ℤ) - 1) 0 ∈
            indClauseSegs φ c by simp [indClauseSegs_eq, hcs])
        have := h1.1; have := h2.1; have := h3.1; have := h4.1; have := h5.1; have := h6.1
        have := h7.1; have := h8.1; have := h1.2.1; have := h1.2.2; have := h2.2.1
        have := h3.2.1; have := h3.2.2
        fin_cases k <;> (simp only [indClauseRectCoords_eq, hcs]; exact ⟨by omega, by omega,
          by assumption, by assumption, by assumption, by assumption⟩)
      · have h1 := hxV _ _ _ (show vSeg (indLegX φ c c.v1 c.p1) 3 (5 * (c.height : ℤ) + 4) ∈
            indClauseSegs φ c by simp [indClauseSegs_eq, hcs])
        have h2 := hxV _ _ _ (show vSeg (indLegX φ c c.v1 c.p1 + 1) 3 (5 * (c.height : ℤ) + 5) ∈
            indClauseSegs φ c by simp [indClauseSegs_eq, hcs])
        have h3 := hxV _ _ _ (show vSeg (indLegX φ c c.v2 c.p2 - 1) (5 * (c.height : ℤ) + 2)
            (5 * (c.height : ℤ) + 3) ∈ indClauseSegs φ c by simp [indClauseSegs_eq, hcs])
        have h4 := hxV _ _ _ (show vSeg (indLegX φ c c.v2 c.p2) 3 (5 * (c.height : ℤ) + 3) ∈
            indClauseSegs φ c by simp [indClauseSegs_eq, hcs])
        have h5 := hxV _ _ _ (show vSeg (indLegX φ c c.v2 c.p2 + 1) 3 (5 * (c.height : ℤ) + 3) ∈
            indClauseSegs φ c by simp [indClauseSegs_eq, hcs])
        have h6 := hxV _ _ _ (show vSeg (indLegX φ c c.v2 c.p2 + 1 + 1) (5 * (c.height : ℤ) + 2)
            (5 * (c.height : ℤ) + 3) ∈ indClauseSegs φ c by simp [indClauseSegs_eq, hcs])
        have h7 := hxV _ _ _ (show vSeg (indLegX φ c c.v3 c.p3) 3 (5 * (c.height : ℤ) + 5) ∈
            indClauseSegs φ c by simp [indClauseSegs_eq, hcs])
        have h8 := hxV _ _ _ (show vSeg (indLegX φ c c.v3 c.p3 + 1) 3 (5 * (c.height : ℤ) + 4) ∈
            indClauseSegs φ c by simp [indClauseSegs_eq, hcs])
        have := h1.1; have := h2.1; have := h3.1; have := h4.1; have := h5.1; have := h6.1
        have := h7.1; have := h8.1; have := h1.2.1; have := h1.2.2; have := h2.2.2
        have := h3.2.1; have := h3.2.2
        fin_cases k <;> (simp only [indClauseRectCoords_eq, hcs]; exact ⟨by omega, by omega,
          by assumption, by assumption, by assumption, by assumption⟩)
    rcases hcoords with ⟨hxlt, hylt, hx1m, hx2m, hy1m, hy2m⟩
    exact cell_outside_intRect_of_ne hsval hxpos hypos hCne hxlt hylt hx1m hx2m hy1m hy2m
      hopen hne_ck hcell
  -- Now take the max-row cell `cellMax` of `C` (bounded above by `hWall`)!
  obtain ⟨cellMax, hmax_supp, hmax_row, _, hmax_h, _⟩ := exists_max_row_min_col_cell hCne
  have hmax_yc := yInt_lt_yInt_succ cellMax
  have hmax_xc := xInt_lt_xInt_succ cellMax
  by_cases htop_y : 3 < yInt (indSubdivision φ) (cellMax.2.1 + 1)
  · -- Top horizontal wall strictly above `y = 3` MUST be `y0` of some top clause `c`!
    obtain ⟨sh, hsh_mem, hsh_h, hsh_y, hsh_lo, hsh_hi⟩ := exists_seg_of_hWall hmax_h
    simp only [indSubdivision_eq] at hsh_mem
    rcases List.mem_append.mp hsh_mem with hvar | hcls
    · obtain ⟨i', _, hs_i⟩ := List.mem_flatMap.mp hvar
      simp only [indVarSegs_eq] at hs_i
      rcases List.mem_append.mp hs_i with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [hSeg_eq, vSeg_eq] at hsh_h hsh_y <;> omega
      · obtain ⟨t, _, hs_t⟩ := List.mem_flatMap.mp h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
        rcases hs_t with rfl | rfl <;> (simp only [vSeg_eq] at hsh_h; omega)
    · obtain ⟨c, hc, hs_c⟩ := List.mem_flatMap.mp hcls
      have hh := (hval.2.2.2.1 c hc).2.2.2
      have hxo := indClause_x_order hval hc
      simp only [indClauseSegs_eq] at hs_c
      cases hcs : c.side
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false] at hs_c
        rcases hs_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;> simp only [hSeg_eq, vSeg_eq] at hsh_h hsh_y <;> omega
      · simp only [hcs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs_c
        -- Helper: `sh` on `y1/y2/y3` would place `cellMax` inside a clause rectangle of `c`!
        have hnot_y : ∀ (k : Fin 10),
            let (x₁, x₂, y₁, y₂) := indClauseRectCoords φ c k
            xInt (indSubdivision φ) (cellMax.1.1 + 1) ≤ x₁ ∨
            x₂ ≤ xInt (indSubdivision φ) cellMax.1.1 ∨
            yInt (indSubdivision φ) (cellMax.2.1 + 1) ≤ y₁ ∨
            y₂ ≤ yInt (indSubdivision φ) cellMax.2.1 :=
          fun k => hcell_not_cls c hc k cellMax hmax_supp
        have hy_mem_c : ∀ y, (y = 3 ∨ y = 5 * (c.height : ℤ) + 2 ∨ y = 5 * (c.height : ℤ) + 3 ∨
            y = 5 * (c.height : ℤ) + 4) → y ∈ yCoords (indSubdivision φ) := by
          intro y hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact ind_y0123_mem_yCoords hval (Or.inr (Or.inr (Or.inr rfl)))
          · exact (mem_yCoords_iff _ _).mpr ⟨hSeg (indLegX φ c c.v1 c.p1 + 1)
              (indLegX φ c c.v2 c.p2) (5 * (c.height : ℤ) + 2),
              mem_indSubdivision_of_clause hc (by simp [indClauseSegs_eq, hcs]), Or.inl rfl⟩
          · exact (mem_yCoords_iff _ _).mpr ⟨hSeg (indLegX φ c c.v1 c.p1 + 1)
              (indLegX φ c c.v3 c.p3) (5 * (c.height : ℤ) + 3),
              mem_indSubdivision_of_clause hc (by simp [indClauseSegs_eq, hcs]), Or.inl rfl⟩
          · exact (mem_yCoords_iff _ _).mpr ⟨hSeg (indLegX φ c c.v1 c.p1)
              (indLegX φ c c.v3 c.p3 + 1) (5 * (c.height : ℤ) + 4),
              mem_indSubdivision_of_clause hc (by simp [indClauseSegs_eq, hcs]), Or.inl rfl⟩
        have hx_mem_c : ∀ x, (x = indLegX φ c c.v1 c.p1 + 1 ∨ x = indLegX φ c c.v2 c.p2 - 1 ∨
            x = indLegX φ c c.v2 c.p2 ∨ x = indLegX φ c c.v2 c.p2 + 1 ∨
            x = indLegX φ c c.v2 c.p2 + 2 ∨ x = indLegX φ c c.v3 c.p3) →
            x ∈ xCoords (indSubdivision φ) := by
          intro x hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (mem_xCoords_iff _ _).mpr ⟨vSeg (indLegX φ c c.v1 c.p1 + 1) 3
              (5 * (c.height : ℤ) + 5), mem_indSubdivision_of_clause hc (by simp [indClauseSegs_eq,
                hcs]), Or.inl rfl⟩
          · exact (mem_xCoords_iff _ _).mpr ⟨vSeg (indLegX φ c c.v2 c.p2 - 1)
              (5 * (c.height : ℤ) + 2) (5 * (c.height : ℤ) + 3),
              mem_indSubdivision_of_clause hc (by simp [indClauseSegs_eq, hcs]), Or.inl rfl⟩
          · exact (mem_xCoords_iff _ _).mpr ⟨vSeg (indLegX φ c c.v2 c.p2) 3
              (5 * (c.height : ℤ) + 3), mem_indSubdivision_of_clause hc (by simp [indClauseSegs_eq,
                hcs]), Or.inl rfl⟩
          · exact (mem_xCoords_iff _ _).mpr ⟨vSeg (indLegX φ c c.v2 c.p2 + 1) 3
              (5 * (c.height : ℤ) + 3), mem_indSubdivision_of_clause hc (by simp [indClauseSegs_eq,
                hcs]), Or.inl rfl⟩
          · exact (mem_xCoords_iff _ _).mpr ⟨vSeg (indLegX φ c c.v2 c.p2 + 1 + 1)
              (5 * (c.height : ℤ) + 2) (5 * (c.height : ℤ) + 3),
              mem_indSubdivision_of_clause hc (by simp [indClauseSegs_eq, hcs]),
              Or.inl (by simp only [vSeg_eq]; omega)⟩
          · exact (mem_xCoords_iff _ _).mpr ⟨vSeg (indLegX φ c c.v3 c.p3) 3
              (5 * (c.height : ℤ) + 5), mem_indSubdivision_of_clause hc (by simp [indClauseSegs_eq,
                hcs]), Or.inl rfl⟩
        rcases hs_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl
        · simp only [vSeg_eq] at hsh_h; omega
        · simp only [vSeg_eq] at hsh_h; omega
        · simp only [vSeg_eq] at hsh_h; omega
        · simp only [vSeg_eq] at hsh_h; omega
        · simp only [vSeg_eq] at hsh_h; omega
        · simp only [vSeg_eq] at hsh_h; omega
        · simp only [vSeg_eq] at hsh_h; omega
        · simp only [vSeg_eq] at hsh_h; omega
        · simp only [vSeg_eq] at hsh_h; omega
        · -- `hSeg x1R x2L y0` → `isRight = false`!
          simp only [hSeg_eq, min_eq_left (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v2 c.p2), max_eq_right (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v2 c.p2)] at hsh_y hsh_lo hsh_hi
          refine ⟨c, hc, false, subset_openFace_of_isPreconnected hU
            (indOuterStrip_isPreconnected hval hc false)
            (indOuterStrip_disjoint_arrangement hval hc false) ?_⟩
          have hsub_cell : openCell (indSubdivision φ) cellMax ⊆
              compRegion (indSubdivision φ) hxpos hypos C :=
            openCell_subset_compRegion hsval hmax_supp
          refine ⟨(((xInt (indSubdivision φ) cellMax.1.1 +
              xInt (indSubdivision φ) (cellMax.1.1 + 1) : ℤ) : ℝ) / 2,
              ((5 * (c.height : ℤ) + 2 : ℤ) : ℝ) - 1 / 2), Or.inl ?_, hsub_cell ?_⟩
          · unfold indOuterHoriz; simp only [hcs, Bool.false_eq_true, ↓reduceIte,
            mem_intOpenRect_iff]
            have h1 : (indLegX φ c c.v1 c.p1 + 1 : ℝ) ≤
                (xInt (indSubdivision φ) cellMax.1.1 : ℝ) := by exact_mod_cast hsh_lo
            have h2 : (xInt (indSubdivision φ) (cellMax.1.1 + 1) : ℝ) ≤
                (indLegX φ c c.v2 c.p2 : ℝ) := by exact_mod_cast hsh_hi
            have h3 : (xInt (indSubdivision φ) cellMax.1.1 : ℝ) <
                (xInt (indSubdivision φ) (cellMax.1.1 + 1) : ℝ) := by exact_mod_cast hmax_xc
            push_cast; constructor <;> constructor <;> linarith
          · simp only [mem_openCell_iff, xAt_eq, yAt_eq]
            have h3 : (xInt (indSubdivision φ) cellMax.1.1 : ℝ) <
                (xInt (indSubdivision φ) (cellMax.1.1 + 1) : ℝ) := by exact_mod_cast hmax_xc
            have hy_le : yInt (indSubdivision φ) cellMax.2.1 ≤ 5 * (c.height : ℤ) + 1 := by omega
            have h4 : (yInt (indSubdivision φ) cellMax.2.1 : ℝ) ≤
                (5 * (c.height : ℤ) + 1 : ℝ) := by exact_mod_cast hy_le
            rw [← hsh_y]; push_cast at h4 ⊢; constructor <;> constructor <;> linarith
        · -- `hSeg x2R x3L y0` → `isRight = true`!
          simp only [hSeg_eq, min_eq_left (by omega : indLegX φ c c.v2 c.p2 + 1 ≤
            indLegX φ c c.v3 c.p3), max_eq_right (by omega : indLegX φ c c.v2 c.p2 + 1 ≤
            indLegX φ c c.v3 c.p3)] at hsh_y hsh_lo hsh_hi
          refine ⟨c, hc, true, subset_openFace_of_isPreconnected hU
            (indOuterStrip_isPreconnected hval hc true)
            (indOuterStrip_disjoint_arrangement hval hc true) ?_⟩
          have hsub_cell : openCell (indSubdivision φ) cellMax ⊆
              compRegion (indSubdivision φ) hxpos hypos C :=
            openCell_subset_compRegion hsval hmax_supp
          refine ⟨(((xInt (indSubdivision φ) cellMax.1.1 +
              xInt (indSubdivision φ) (cellMax.1.1 + 1) : ℤ) : ℝ) / 2,
              ((5 * (c.height : ℤ) + 2 : ℤ) : ℝ) - 1 / 2), Or.inl ?_, hsub_cell ?_⟩
          · unfold indOuterHoriz
            simp only [hcs, ↓reduceIte, mem_intOpenRect_iff]
            have h1 : (indLegX φ c c.v2 c.p2 + 1 : ℝ) ≤
                (xInt (indSubdivision φ) cellMax.1.1 : ℝ) := by exact_mod_cast hsh_lo
            have h2 : (xInt (indSubdivision φ) (cellMax.1.1 + 1) : ℝ) ≤
                (indLegX φ c c.v3 c.p3 : ℝ) := by exact_mod_cast hsh_hi
            have h3 : (xInt (indSubdivision φ) cellMax.1.1 : ℝ) <
                (xInt (indSubdivision φ) (cellMax.1.1 + 1) : ℝ) := by exact_mod_cast hmax_xc
            push_cast; constructor <;> constructor <;> linarith
          · simp only [mem_openCell_iff, xAt_eq, yAt_eq]
            have h3 : (xInt (indSubdivision φ) cellMax.1.1 : ℝ) <
                (xInt (indSubdivision φ) (cellMax.1.1 + 1) : ℝ) := by exact_mod_cast hmax_xc
            have hy_le : yInt (indSubdivision φ) cellMax.2.1 ≤ 5 * (c.height : ℤ) + 1 := by omega
            have h4 : (yInt (indSubdivision φ) cellMax.2.1 : ℝ) ≤
                (5 * (c.height : ℤ) + 1 : ℝ) := by exact_mod_cast hy_le
            rw [← hsh_y]; push_cast at h4 ⊢; constructor <;> constructor <;> linarith
        · -- `hSeg x1R x3L y1`: impossible, lies in one of `r_c^4, r_c^5, r_c^2, r_c^6, r_c^7`
          exfalso
          simp only [hSeg_eq, min_eq_left (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v3 c.p3), max_eq_right (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v3 c.p3)] at hsh_y hsh_lo hsh_hi
          have hy0_nb := mem_pairwise_not_between (yCoords_pairwise_lt (indSubdivision φ))
            (fin_y_succ_lt cellMax.2) (hy_mem_c _ (Or.inr (Or.inl rfl)))
          have hx_a := mem_pairwise_not_between (xCoords_pairwise_lt (indSubdivision φ))
            (fin_x_succ_lt cellMax.1) (hx_mem_c _ (Or.inr (Or.inl rfl)))
          have hx_b := mem_pairwise_not_between (xCoords_pairwise_lt (indSubdivision φ))
            (fin_x_succ_lt cellMax.1) (hx_mem_c _ (Or.inr (Or.inr (Or.inl rfl))))
          have hx_c := mem_pairwise_not_between (xCoords_pairwise_lt (indSubdivision φ))
            (fin_x_succ_lt cellMax.1) (hx_mem_c _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          have hx_d := mem_pairwise_not_between (xCoords_pairwise_lt (indSubdivision φ))
            (fin_x_succ_lt cellMax.1) (hx_mem_c _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          have h4 := hnot_y 4; have h5 := hnot_y 5; have h2 := hnot_y 2
          have h6 := hnot_y 6; have h7 := hnot_y 7
          simp only [indClauseRectCoords_eq, hcs] at h4 h5 h2 h6 h7
          simp only [xInt_eq, yInt_eq] at hmax_xc hmax_yc hsh_y hsh_lo hsh_hi h4 h5 h2 h6 h7
          rcases hy0_nb with _ | _ <;> rcases hx_a with _ | _ <;> rcases hx_b with _ | _ <;>
            rcases hx_c with _ | _ <;> rcases hx_d with _ | _ <;> omega
        · -- `hSeg x1L x3R y2`: impossible, lies in `r_c^1, r_c^0, r_c^3`
          exfalso
          simp only [hSeg_eq, min_eq_left (by omega : indLegX φ c c.v1 c.p1 ≤
            indLegX φ c c.v3 c.p3 + 1), max_eq_right (by omega : indLegX φ c c.v1 c.p1 ≤
            indLegX φ c c.v3 c.p3 + 1)] at hsh_y hsh_lo hsh_hi
          have hy1_nb := mem_pairwise_not_between (yCoords_pairwise_lt (indSubdivision φ))
            (fin_y_succ_lt cellMax.2) (hy_mem_c _ (Or.inr (Or.inr (Or.inl rfl))))
          have hx_a := mem_pairwise_not_between (xCoords_pairwise_lt (indSubdivision φ))
            (fin_x_succ_lt cellMax.1) (hx_mem_c _ (Or.inl rfl))
          have hx_b := mem_pairwise_not_between (xCoords_pairwise_lt (indSubdivision φ))
            (fin_x_succ_lt cellMax.1)
            (hx_mem_c _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
          have h1 := hnot_y 1; have h0 := hnot_y 0; have h3 := hnot_y 3
          simp only [indClauseRectCoords_eq, hcs] at h1 h0 h3
          simp only [xInt_eq, yInt_eq] at hmax_xc hmax_yc hsh_y hsh_lo hsh_hi h1 h0 h3
          rcases hy1_nb with _ | _ <;> rcases hx_a with _ | _ <;> rcases hx_b with _ | _ <;> omega
        · -- `hSeg x1R x3L y3`: impossible, lies in `r_c^8, r_c^9`
          exfalso
          simp only [hSeg_eq, min_eq_left (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v3 c.p3), max_eq_right (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v3 c.p3)] at hsh_y hsh_lo hsh_hi
          have hy2_nb := mem_pairwise_not_between (yCoords_pairwise_lt (indSubdivision φ))
            (fin_y_succ_lt cellMax.2) (hy_mem_c _ (Or.inr (Or.inr (Or.inr rfl))))
          have hx_b := mem_pairwise_not_between (xCoords_pairwise_lt (indSubdivision φ))
            (fin_x_succ_lt cellMax.1) (hx_mem_c _ (Or.inr (Or.inr (Or.inl rfl))))
          have h8 := hnot_y 8; have h9 := hnot_y 9
          simp only [indClauseRectCoords_eq, hcs] at h8 h9
          simp only [xInt_eq, yInt_eq] at hmax_xc hmax_yc hsh_y hsh_lo hsh_hi h8 h9
          rcases hy2_nb with _ | _ <;> rcases hx_b with _ | _ <;> omega
  · -- `yInt (cellMax.2.1 + 1) ≤ 3`: take the min-row cell `cellMin` of `C`!
    obtain ⟨cellMin, hmin_supp, _, _, hmin_h, _⟩ := exists_min_row_min_col_cell hCne
    have hmin_yc := yInt_lt_yInt_succ cellMin
    have hmin_xc := xInt_lt_xInt_succ cellMin
    obtain ⟨sh, hsh_mem, hsh_h, hsh_y, hsh_lo, hsh_hi⟩ := exists_seg_of_hWall hmin_h
    -- Show `yInt cellMin.2.1 < 0` (no horizontal seg at `y ∈ {0,1,2,3}` bounds a free outer cell)
    have hbot_y : yInt (indSubdivision φ) cellMin.2.1 < 0 := by
      -- Since `cellMax` had max row `≤ 3`, `yInt cellMin.2.1 < 3`, and `sh` cannot be a var seg
      have hmin_le3 : yInt (indSubdivision φ) (cellMin.2.1 + 1) ≤ 3 := by
        have hle_row : cellMin.2.1 ≤ cellMax.2.1 := hmax_row cellMin hmin_supp
        by_cases heq : cellMin.2.1 = cellMax.2.1
        · rw [heq]; omega
        · have hlt_idx : cellMin.2.1 + 1 < cellMax.2.1 + 1 := by omega
          have hlt_y : yInt (indSubdivision φ) (cellMin.2.1 + 1) <
              yInt (indSubdivision φ) (cellMax.2.1 + 1) := by
            have hpw := (List.pairwise_iff_getElem.mp (yCoords_pairwise_lt (indSubdivision φ)))
              (cellMin.2.1 + 1) (cellMax.2.1 + 1)
              (fin_y_succ_lt cellMin.2) (fin_y_succ_lt cellMax.2) hlt_idx
            simpa [yInt_eq, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (fin_y_succ_lt cellMin.2),
              List.getElem?_eq_getElem (fin_y_succ_lt cellMax.2)] using hpw
          omega
      by_contra hge0
      simp only [indSubdivision_eq] at hsh_mem
      rcases List.mem_append.mp hsh_mem with hvar | hcls
      · obtain ⟨i', hi', hs_i⟩ := List.mem_flatMap.mp hvar
        rw [List.mem_range] at hi'
        have hout := hcell_not_var i' hi' cellMin hmin_supp
        have hxr' : indX0 φ.clauses.length i' + 1 < indXR φ.clauses.length i' := by
          simp only [indXR_eq]; omega
        simp only [indVarSegs_eq] at hs_i
        rcases List.mem_append.mp hs_i with h1 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [hSeg_eq, vSeg_eq] at hsh_h hsh_y hsh_lo hsh_hi
          all_goals
            simp only [xInt_eq, yInt_eq] at hmin_xc hmin_yc hmin_le3 hout hsh_y hsh_lo hsh_hi
            omega
        · obtain ⟨t, _, hs_t⟩ := List.mem_flatMap.mp h2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
          rcases hs_t with rfl | rfl <;> (simp only [vSeg_eq] at hsh_h; omega)
      · obtain ⟨c, hc, hs_c⟩ := List.mem_flatMap.mp hcls
        have hh := (hval.2.2.2.1 c hc).2.2.2
        simp only [indClauseSegs_eq] at hs_c
        cases hcs : c.side
        · simp only [hcs, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
            or_false] at hs_c
          rcases hs_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl <;> simp only [hSeg_eq, vSeg_eq] at hsh_h hsh_y <;> omega
        · simp only [hcs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs_c
          rcases hs_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl <;> simp only [hSeg_eq, vSeg_eq] at hsh_h hsh_y <;> omega
    -- Now `yInt cellMin.2.1 < 0`: `sh` must be `hSeg x1R x2L y0` or `hSeg x2R x3L y0` (bot clause)
    simp only [indSubdivision_eq] at hsh_mem
    rcases List.mem_append.mp hsh_mem with hvar | hcls
    · obtain ⟨i', _, hs_i⟩ := List.mem_flatMap.mp hvar
      simp only [indVarSegs_eq] at hs_i
      rcases List.mem_append.mp hs_i with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [hSeg_eq, vSeg_eq] at hsh_h hsh_y <;> omega
      · obtain ⟨t, _, hs_t⟩ := List.mem_flatMap.mp h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
        rcases hs_t with rfl | rfl <;> (simp only [vSeg_eq] at hsh_h; omega)
    · obtain ⟨c, hc, hs_c⟩ := List.mem_flatMap.mp hcls
      have hh := (hval.2.2.2.1 c hc).2.2.2
      have hxo := indClause_x_order hval hc
      simp only [indClauseSegs_eq] at hs_c
      cases hcs : c.side
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false] at hs_c
        have hnot_y : ∀ (k : Fin 10),
            let (x₁, x₂, y₁, y₂) := indClauseRectCoords φ c k
            xInt (indSubdivision φ) (cellMin.1.1 + 1) ≤ x₁ ∨
            x₂ ≤ xInt (indSubdivision φ) cellMin.1.1 ∨
            yInt (indSubdivision φ) (cellMin.2.1 + 1) ≤ y₁ ∨
            y₂ ≤ yInt (indSubdivision φ) cellMin.2.1 :=
          fun k => hcell_not_cls c hc k cellMin hmin_supp
        have hy_mem_c : ∀ y, (y = 0 ∨ y = -5 * (c.height : ℤ) + 1 ∨ y = -5 * (c.height : ℤ) ∨
            y = -5 * (c.height : ℤ) - 1) → y ∈ yCoords (indSubdivision φ) := by
          intro y hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact ind_y0123_mem_yCoords hval (Or.inl rfl)
          · exact (mem_yCoords_iff _ _).mpr ⟨hSeg (indLegX φ c c.v1 c.p1 + 1)
              (indLegX φ c c.v2 c.p2) (-5 * (c.height : ℤ) + 1),
              mem_indSubdivision_of_clause hc (by simp [indClauseSegs_eq, hcs]), Or.inl rfl⟩
          · exact (mem_yCoords_iff _ _).mpr ⟨hSeg (indLegX φ c c.v1 c.p1 + 1)
              (indLegX φ c c.v3 c.p3) (-5 * (c.height : ℤ)),
              mem_indSubdivision_of_clause hc (by simp [indClauseSegs_eq, hcs]), Or.inl rfl⟩
          · exact (mem_yCoords_iff _ _).mpr ⟨hSeg (indLegX φ c c.v1 c.p1)
              (indLegX φ c c.v3 c.p3 + 1) (-5 * (c.height : ℤ) - 1),
              mem_indSubdivision_of_clause hc (by simp [indClauseSegs_eq, hcs]), Or.inl rfl⟩
        have hx_mem_c : ∀ x, (x = indLegX φ c c.v1 c.p1 + 1 ∨ x = indLegX φ c c.v2 c.p2 - 1 ∨
            x = indLegX φ c c.v2 c.p2 ∨ x = indLegX φ c c.v2 c.p2 + 1 ∨
            x = indLegX φ c c.v2 c.p2 + 2 ∨ x = indLegX φ c c.v3 c.p3) →
            x ∈ xCoords (indSubdivision φ) := by
          intro x hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (mem_xCoords_iff _ _).mpr ⟨vSeg (indLegX φ c c.v1 c.p1 + 1)
              (-5 * (c.height : ℤ) -
                2) 0, mem_indSubdivision_of_clause hc (by simp [indClauseSegs_eq,
                hcs]), Or.inl rfl⟩
          · exact (mem_xCoords_iff _ _).mpr ⟨vSeg (indLegX φ c c.v2 c.p2 - 1)
              (-5 * (c.height : ℤ)) (-5 * (c.height : ℤ) + 1),
              mem_indSubdivision_of_clause hc (by simp [indClauseSegs_eq, hcs]), Or.inl rfl⟩
          · exact (mem_xCoords_iff _ _).mpr ⟨vSeg (indLegX φ c c.v2 c.p2)
              (-5 * (c.height : ℤ)) 0, mem_indSubdivision_of_clause hc (by simp [indClauseSegs_eq,
                hcs]), Or.inl rfl⟩
          · exact (mem_xCoords_iff _ _).mpr ⟨vSeg (indLegX φ c c.v2 c.p2 + 1)
              (-5 * (c.height : ℤ)) 0, mem_indSubdivision_of_clause hc (by simp [indClauseSegs_eq,
                hcs]), Or.inl rfl⟩
          · exact (mem_xCoords_iff _ _).mpr ⟨vSeg (indLegX φ c c.v2 c.p2 + 1 + 1)
              (-5 * (c.height : ℤ)) (-5 * (c.height : ℤ) + 1),
              mem_indSubdivision_of_clause hc (by simp [indClauseSegs_eq, hcs]),
              Or.inl (by simp only [vSeg_eq]; omega)⟩
          · exact (mem_xCoords_iff _ _).mpr ⟨vSeg (indLegX φ c c.v3 c.p3)
              (-5 * (c.height : ℤ) -
                2) 0, mem_indSubdivision_of_clause hc (by simp [indClauseSegs_eq,
                hcs]), Or.inl rfl⟩
        rcases hs_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl
        · simp only [vSeg_eq] at hsh_h; omega
        · simp only [vSeg_eq] at hsh_h; omega
        · simp only [vSeg_eq] at hsh_h; omega
        · simp only [vSeg_eq] at hsh_h; omega
        · simp only [vSeg_eq] at hsh_h; omega
        · simp only [vSeg_eq] at hsh_h; omega
        · simp only [vSeg_eq] at hsh_h; omega
        · simp only [vSeg_eq] at hsh_h; omega
        · simp only [vSeg_eq] at hsh_h; omega
        · -- `hSeg x1R x2L y0` → `isRight = false`!
          simp only [hSeg_eq, min_eq_left (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v2 c.p2), max_eq_right (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v2 c.p2)] at hsh_y hsh_lo hsh_hi
          refine ⟨c, hc, false, subset_openFace_of_isPreconnected hU
            (indOuterStrip_isPreconnected hval hc false)
            (indOuterStrip_disjoint_arrangement hval hc false) ?_⟩
          have hsub_cell : openCell (indSubdivision φ) cellMin ⊆
              compRegion (indSubdivision φ) hxpos hypos C :=
            openCell_subset_compRegion hsval hmin_supp
          refine ⟨(((xInt (indSubdivision φ) cellMin.1.1 +
              xInt (indSubdivision φ) (cellMin.1.1 + 1) : ℤ) : ℝ) / 2,
              ((-5 * (c.height : ℤ) + 1 : ℤ) : ℝ) + 1 / 2), Or.inl ?_, hsub_cell ?_⟩
          · unfold indOuterHoriz; simp only [hcs, Bool.false_eq_true, ↓reduceIte,
            mem_intOpenRect_iff]
            have h1 : (indLegX φ c c.v1 c.p1 + 1 : ℝ) ≤
                (xInt (indSubdivision φ) cellMin.1.1 : ℝ) := by exact_mod_cast hsh_lo
            have h2 : (xInt (indSubdivision φ) (cellMin.1.1 + 1) : ℝ) ≤
                (indLegX φ c c.v2 c.p2 : ℝ) := by exact_mod_cast hsh_hi
            have h3 : (xInt (indSubdivision φ) cellMin.1.1 : ℝ) <
                (xInt (indSubdivision φ) (cellMin.1.1 + 1) : ℝ) := by exact_mod_cast hmin_xc
            push_cast; constructor <;> constructor <;> linarith
          · simp only [mem_openCell_iff, xAt_eq, yAt_eq]
            have h3 : (xInt (indSubdivision φ) cellMin.1.1 : ℝ) <
                (xInt (indSubdivision φ) (cellMin.1.1 + 1) : ℝ) := by exact_mod_cast hmin_xc
            have hy_ge : -5 * (c.height : ℤ) + 2 ≤ yInt (indSubdivision φ) (cellMin.2.1 + 1) := by
              omega
            have h4 : (-5 * (c.height : ℤ) + 2 : ℝ) ≤
                (yInt (indSubdivision φ) (cellMin.2.1 + 1) : ℝ) := by exact_mod_cast hy_ge
            rw [← hsh_y]; push_cast at h4 ⊢; constructor <;> constructor <;> linarith
        · -- `hSeg x2R x3L y0` → `isRight = true`!
          simp only [hSeg_eq, min_eq_left (by omega : indLegX φ c c.v2 c.p2 + 1 ≤
            indLegX φ c c.v3 c.p3), max_eq_right (by omega : indLegX φ c c.v2 c.p2 + 1 ≤
            indLegX φ c c.v3 c.p3)] at hsh_y hsh_lo hsh_hi
          refine ⟨c, hc, true, subset_openFace_of_isPreconnected hU
            (indOuterStrip_isPreconnected hval hc true)
            (indOuterStrip_disjoint_arrangement hval hc true) ?_⟩
          have hsub_cell : openCell (indSubdivision φ) cellMin ⊆
              compRegion (indSubdivision φ) hxpos hypos C :=
            openCell_subset_compRegion hsval hmin_supp
          refine ⟨(((xInt (indSubdivision φ) cellMin.1.1 +
              xInt (indSubdivision φ) (cellMin.1.1 + 1) : ℤ) : ℝ) / 2,
              ((-5 * (c.height : ℤ) + 1 : ℤ) : ℝ) + 1 / 2), Or.inl ?_, hsub_cell ?_⟩
          · unfold indOuterHoriz; simp only [hcs, Bool.false_eq_true, ↓reduceIte,
            mem_intOpenRect_iff]
            have h1 : (indLegX φ c c.v2 c.p2 + 1 : ℝ) ≤
                (xInt (indSubdivision φ) cellMin.1.1 : ℝ) := by exact_mod_cast hsh_lo
            have h2 : (xInt (indSubdivision φ) (cellMin.1.1 + 1) : ℝ) ≤
                (indLegX φ c c.v3 c.p3 : ℝ) := by exact_mod_cast hsh_hi
            have h3 : (xInt (indSubdivision φ) cellMin.1.1 : ℝ) <
                (xInt (indSubdivision φ) (cellMin.1.1 + 1) : ℝ) := by exact_mod_cast hmin_xc
            push_cast; constructor <;> constructor <;> linarith
          · simp only [mem_openCell_iff, xAt_eq, yAt_eq]
            have h3 : (xInt (indSubdivision φ) cellMin.1.1 : ℝ) <
                (xInt (indSubdivision φ) (cellMin.1.1 + 1) : ℝ) := by exact_mod_cast hmin_xc
            have hy_ge : -5 * (c.height : ℤ) + 2 ≤ yInt (indSubdivision φ) (cellMin.2.1 + 1) := by
              omega
            have h4 : (-5 * (c.height : ℤ) + 2 : ℝ) ≤
                (yInt (indSubdivision φ) (cellMin.2.1 + 1) : ℝ) := by exact_mod_cast hy_ge
            rw [← hsh_y]; push_cast at h4 ⊢; constructor <;> constructor <;> linarith
        · -- `hSeg x1R x3L y1`
          exfalso
          simp only [hSeg_eq, min_eq_left (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v3 c.p3), max_eq_right (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v3 c.p3)] at hsh_y hsh_lo hsh_hi
          have hy0_nb := mem_pairwise_not_between (yCoords_pairwise_lt (indSubdivision φ))
            (fin_y_succ_lt cellMin.2) (hy_mem_c _ (Or.inr (Or.inl rfl)))
          have hx_a := mem_pairwise_not_between (xCoords_pairwise_lt (indSubdivision φ))
            (fin_x_succ_lt cellMin.1) (hx_mem_c _ (Or.inr (Or.inl rfl)))
          have hx_b := mem_pairwise_not_between (xCoords_pairwise_lt (indSubdivision φ))
            (fin_x_succ_lt cellMin.1) (hx_mem_c _ (Or.inr (Or.inr (Or.inl rfl))))
          have hx_c := mem_pairwise_not_between (xCoords_pairwise_lt (indSubdivision φ))
            (fin_x_succ_lt cellMin.1) (hx_mem_c _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          have hx_d := mem_pairwise_not_between (xCoords_pairwise_lt (indSubdivision φ))
            (fin_x_succ_lt cellMin.1) (hx_mem_c _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          have h4 := hnot_y 4; have h5 := hnot_y 5; have h2 := hnot_y 2
          have h6 := hnot_y 6; have h7 := hnot_y 7
          simp only [indClauseRectCoords_eq, hcs] at h4 h5 h2 h6 h7
          simp only [xInt_eq, yInt_eq] at hmin_xc hmin_yc hsh_y hsh_lo hsh_hi h4 h5 h2 h6 h7
          rcases hy0_nb with _ | _ <;> rcases hx_a with _ | _ <;> rcases hx_b with _ | _ <;>
            rcases hx_c with _ | _ <;> rcases hx_d with _ | _ <;> omega
        · -- `hSeg x1L x3R y2`
          exfalso
          simp only [hSeg_eq, min_eq_left (by omega : indLegX φ c c.v1 c.p1 ≤
            indLegX φ c c.v3 c.p3 + 1), max_eq_right (by omega : indLegX φ c c.v1 c.p1 ≤
            indLegX φ c c.v3 c.p3 + 1)] at hsh_y hsh_lo hsh_hi
          have hy1_nb := mem_pairwise_not_between (yCoords_pairwise_lt (indSubdivision φ))
            (fin_y_succ_lt cellMin.2) (hy_mem_c _ (Or.inr (Or.inr (Or.inl rfl))))
          have hx_a := mem_pairwise_not_between (xCoords_pairwise_lt (indSubdivision φ))
            (fin_x_succ_lt cellMin.1) (hx_mem_c _ (Or.inl rfl))
          have hx_b := mem_pairwise_not_between (xCoords_pairwise_lt (indSubdivision φ))
            (fin_x_succ_lt cellMin.1)
            (hx_mem_c _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
          have h1 := hnot_y 1; have h0 := hnot_y 0; have h3 := hnot_y 3
          simp only [indClauseRectCoords_eq, hcs] at h1 h0 h3
          simp only [xInt_eq, yInt_eq] at hmin_xc hmin_yc hsh_y hsh_lo hsh_hi h1 h0 h3
          rcases hy1_nb with _ | _ <;> rcases hx_a with _ | _ <;> rcases hx_b with _ | _ <;> omega
        · -- `hSeg x1R x3L y3`
          exfalso
          simp only [hSeg_eq, min_eq_left (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v3 c.p3), max_eq_right (by omega : indLegX φ c c.v1 c.p1 + 1 ≤
            indLegX φ c c.v3 c.p3)] at hsh_y hsh_lo hsh_hi
          have hy2_nb := mem_pairwise_not_between (yCoords_pairwise_lt (indSubdivision φ))
            (fin_y_succ_lt cellMin.2) (hy_mem_c _ (Or.inr (Or.inr (Or.inr rfl))))
          have hx_b := mem_pairwise_not_between (xCoords_pairwise_lt (indSubdivision φ))
            (fin_x_succ_lt cellMin.1) (hx_mem_c _ (Or.inr (Or.inr (Or.inl rfl))))
          have h8 := hnot_y 8; have h9 := hnot_y 9
          simp only [indClauseRectCoords_eq, hcs] at h8 h9
          simp only [xInt_eq, yInt_eq] at hmin_xc hmin_yc hsh_y hsh_lo hsh_hi h8 h9
          rcases hy2_nb with _ | _ <;> rcases hx_b with _ | _ <;> omega
      · simp only [hcs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs_c
        rcases hs_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;> simp only [hSeg_eq, vSeg_eq] at hsh_h hsh_y <;> omega

end Papers.arxiv_1809_07214
