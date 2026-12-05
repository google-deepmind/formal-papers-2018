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

public import Papers.arxiv_1809_07214.DominatingHardnessAdj

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Outer-Face Domination for `Dominating-Subdivision` (Section 4)

Proves `domSubdivision_outer_dominated`: every bounded non-variable, non-clause face `f` of
`domSubdivision allFaces φ` (rectangular when `allFaces = false`, bounded when `allFaces = true`)
touches at least one cycle face `r^i_{3k₁}` (`∈ D^i_1`) and at least one cycle face `r^i_{3k₂+1}`
(`∈ D^i_2`) of the same variable gadget `i`, so every canonical variable-gadget assignment
automatically dominates all outer faces.

## Main results

* `domSubdivision_outer_dominated`
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal

/-! ### 1. Grid and Segment Classification Helpers for Outer Faces -/

private lemma domSubdiv_openCell_subset_compRegion {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) {hx : 0 < xCount segs} {hy : 0 < yCount segs}
    {C : (gridGraph segs).ConnectedComponent} {cell : GridCell segs} (hsupp : some cell ∈ C.supp) :
    openCell segs cell ⊆ compRegion segs hx hy C := fun p hp => by
  have hp_na : p ∉ arrangement segs :=
    Set.disjoint_left.mp (openCell_disjoint_arrangement hval cell) hp
  have hcl : p ∈ closedCell segs cell :=
    ⟨⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩, ⟨le_of_lt hp.2.1, le_of_lt hp.2.2⟩⟩
  rw [mem_compRegion_iff]
  exact ⟨hp_na, (SimpleGraph.ConnectedComponent.eq.mpr
    (reachable_of_closedCell_mem hval hx hy hp_na hcl)).trans hsupp⟩

private lemma domSubdiv_subset_openFace_of_isPreconnected {segs : SubdivisionInput}
    {U W : Set (ℝ × ℝ)} (hU : U ∈ boundedOpenFaces segs) (hWconn : IsPreconnected W)
    (hWdisj : Disjoint W (arrangement segs)) (hinter : (W ∩ U).Nonempty) : W ⊆ U := by
  obtain ⟨x, _, hUx, _⟩ := hU
  rw [hUx] at hinter ⊢
  obtain ⟨y, hyW, hyU⟩ := hinter
  have hcomp : connectedComponentIn (arrangement segs)ᶜ y =
      connectedComponentIn (arrangement segs)ᶜ x := (connectedComponentIn_eq hyU).symm
  rw [← hcomp]
  exact hWconn.subset_connectedComponentIn hyW hWdisj.subset_compl_right

private lemma domSubdiv_varSeg_mem {allFaces : Bool} {φ : RP3SATInstance} {i : ℕ}
    (hi : i < φ.numVars) {s : SegmentInput} (hs : s ∈ domVarSegs allFaces φ i) :
    s ∈ domSubdivision allFaces φ :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hs⟩)

private lemma domSubdiv_clauseSeg_mem {allFaces : Bool} {φ : RP3SATInstance} {c : RP3SATClause}
    (hc : c ∈ φ.clauses) {s : SegmentInput} (hs : s ∈ domClauseSegs φ c) :
    s ∈ domSubdivision allFaces φ :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hs⟩)

private lemma domSubdiv_mem_xCoords_varCol {allFaces : Bool} {φ : RP3SATInstance}
    {i j : ℕ} (hi : i < φ.numVars) (hj : j ≤ 3 * φ.clauses.length + 1) :
    domXL φ.clauses.length i + 6 * (j : ℤ) ∈ xCoords (domSubdivision allFaces φ) := by
  by_cases hj' : j ≤ 3 * φ.clauses.length
  · have hs : hSeg (domXL φ.clauses.length i + 6 * (j : ℤ))
        (domXL φ.clauses.length i + 6 * (j : ℤ) + 6) (domTopY φ i j) ∈
        domSubdivision allFaces φ := by
      apply domSubdiv_varSeg_mem hi
      simp only [domVarSegs_eq, domVarSegsFrom_eq]
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), List.mem_cons_self⟩
    exact (mem_xCoords_iff _ _).mpr ⟨_, hs, Or.inl rfl⟩
  · have hjeq : j = 3 * φ.clauses.length + 1 := by omega
    subst hjeq
    have hs : vSeg (domXR φ.clauses.length i) 6 12 ∈ domSubdivision allFaces φ :=
      domSubdiv_varSeg_mem hi (by simp [domVarSegs_eq, domVarSegsFrom_eq])
    have hxreq : domXL φ.clauses.length i + 6 * ((3 * φ.clauses.length + 1 : ℕ) : ℤ) =
        domXR φ.clauses.length i := by simp only [domXR_eq]; push_cast; ring
    rw [hxreq]
    exact (mem_xCoords_iff _ _).mpr ⟨_, hs, Or.inl rfl⟩

private lemma domSubdiv_0_18_mem_yCoords {allFaces : Bool} {φ : RP3SATInstance}
    (hval : IsValidRP3SAT φ) :
    (0 : ℤ) ∈ yCoords (domSubdivision allFaces φ) ∧
    (18 : ℤ) ∈ yCoords (domSubdivision allFaces φ) := by
  have hs : vSeg (domX0 φ.clauses.length 0) 0 18 ∈ domSubdivision allFaces φ :=
    domSubdiv_varSeg_mem hval.1 (by simp [domVarSegs_eq, domVarSegsFrom_eq])
  exact ⟨(mem_yCoords_iff _ _).mpr ⟨_, hs, Or.inl rfl⟩,
    (mem_yCoords_iff _ _).mpr ⟨_, hs, Or.inr rfl⟩⟩

private lemma domSubdiv_mem_yCoords_topY {allFaces : Bool} {φ : RP3SATInstance}
    {i j : ℕ} (hi : i < φ.numVars) (hj : j ≤ 3 * φ.clauses.length) :
    domTopY φ i j ∈ yCoords (domSubdivision allFaces φ) := by
  have hs : hSeg (domXL φ.clauses.length i + 6 * (j : ℤ))
      (domXL φ.clauses.length i + 6 * (j : ℤ) + 6) (domTopY φ i j) ∈
      domSubdivision allFaces φ := by
    apply domSubdiv_varSeg_mem hi
    simp only [domVarSegs_eq, domVarSegsFrom_eq]
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), List.mem_cons_self⟩
  exact (mem_yCoords_iff _ _).mpr ⟨_, hs, Or.inl rfl⟩

private lemma domSubdiv_mem_yCoords_botY {allFaces : Bool} {φ : RP3SATInstance}
    {i j : ℕ} (hi : i < φ.numVars) (hj : j ≤ 3 * φ.clauses.length) :
    domBotY φ i j ∈ yCoords (domSubdivision allFaces φ) := by
  have hs : hSeg (domXL φ.clauses.length i + 6 * (j : ℤ))
      (domXL φ.clauses.length i + 6 * (j : ℤ) + 6) (domBotY φ i j) ∈
      domSubdivision allFaces φ := by
    apply domSubdiv_varSeg_mem hi
    simp only [domVarSegs_eq, domVarSegsFrom_eq]
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), List.mem_cons_self⟩
  exact (mem_yCoords_iff _ _).mpr ⟨_, hs, Or.inl rfl⟩

private lemma disjoint_arrangement_of_forall {U : Set (ℝ × ℝ)} {segs : SubdivisionInput}
    (h : ∀ s ∈ segs, Disjoint U (Cslib.Orthogonal.segment s.1 s.2)) :
    Disjoint U (arrangement segs) := by
  rw [Set.disjoint_left]; intro p hp harr
  obtain ⟨s, hs, hps⟩ := mem_arrangement_iff.mp harr
  exact Set.disjoint_left.mp (h s hs) hp hps

private lemma domBufferBox_top_disjoint {allFaces : Bool} {φ : RP3SATInstance}
    (hval : IsValidRP3SAT φ) {i p : ℕ} (hi : i < φ.numVars) (hp : p < φ.clauses.length) :
    Disjoint (intOpenRect (domXL φ.clauses.length i + 6 * (3 * (p : ℤ) + 2))
        (domXL φ.clauses.length i + 6 * (3 * (p : ℤ) + 3)) 18 24)
      (arrangement (domSubdivision allFaces φ)) := by
  apply disjoint_arrangement_of_forall
  intro s hs
  set m := φ.clauses.length
  have hml : φ.clauses.length = m := rfl
  have hm := hval.2.1
  have hxr : ∀ i', domXR m i' = domXL m i' + 6 * (3 * (m : ℤ) + 1) := fun _ => rfl
  have hxl : ∀ i', domXL m i' = domX0 m i' + 6 := fun _ => rfl
  simp only [domSubdivision_eq] at hs
  rcases List.mem_append.mp hs with hvar | hcls
  · obtain ⟨i', hi', hs_i⟩ := List.mem_flatMap.mp hvar
    rw [List.mem_range] at hi'
    have hxr' : domXR m i' = domXL m i' + 6 * (3 * (m : ℤ) + 1) := rfl
    have hxl' : domXL m i' = domX0 m i' + 6 := rfl
    simp only [domVarSegs_eq, domVarSegsFrom_eq] at hs_i
    rw [hml] at hs_i
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range] at hs_i
    rcases hs_i with (((((hfr | ⟨j, hj, hj_m⟩) | ⟨j, hj, hj_m⟩) | ⟨q, hq, hqm⟩) | hend) |
      ⟨q, hq, hpkt⟩)
    · rcases hfr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · have htop_ge := domTopY_ge_18 φ i' j
      have hsep_x : i' ≠ i ∨ j ≠ 3 * p + 2 →
          domXL m i' + 6 * (j : ℤ) + 6 ≤ domXL m i + 6 * (3 * (p : ℤ) + 2) ∨
          domXL m i + 6 * (3 * (p : ℤ) + 3) ≤ domXL m i' + 6 * (j : ℤ) := by
        intro hne
        by_cases hii : i' = i
        · subst hii; have : j ≠ 3 * p + 2 := hne.resolve_left (fun h => h rfl); omega
        · rcases lt_or_gt_of_ne hii with hlt | hgt
          · have hltX := domX0_lt_of_lt (m := m) hlt
            have := hxr i'; have := hxl i'; have := hxl i; omega
          · have hltX := domX0_lt_of_lt (m := m) hgt
            have := hxr i; have := hxl i'; have := hxl i; omega
      by_cases heq : i' = i ∧ j = 3 * p + 2
      · obtain ⟨rfl, rfl⟩ := heq
        have h18 : domTopY φ i' (3 * p + 2) = 18 := domTopY_eq_18_of_mod_two hval (by omega)
        rw [h18] at hj_m
        simp only [lt_irrefl, ↓reduceIte, List.not_mem_nil, or_false] at hj_m
        subst hj_m; exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · have hne : i' ≠ i ∨ j ≠ 3 * p + 2 := by tauto
        have hxs := hsep_x hne
        rcases hj_m with rfl | hj_v
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · split_ifs at hj_v with hh
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj_v
            rcases hj_v with rfl | rfl <;> exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · simp at hj_v
    · have hbot_le := domBotY_le_0 φ i' j
      rcases hj_m with rfl | hj_v
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · split_ifs at hj_v with hd
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj_v
          rcases hj_v with rfl | rfl <;> exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · simp at hj_v
    · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hqm
      · rcases hqm with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
          exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · rcases hqm with ((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl) <;>
          exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hend
      · rcases hend with (rfl | rfl) | (rfl | rfl) <;>
          exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · rcases hend with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
          exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hpkt
      · rcases hpkt with h | h <;>
          simp only [mem_rectSegs_iff] at h
        · rcases h with rfl | rfl | rfl | rfl
          · exact disjoint_intOpenRect_hSeg (by split_ifs <;> omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by split_ifs <;> omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · rcases h with rfl | rfl | rfl | rfl
          · exact disjoint_intOpenRect_hSeg (by split_ifs <;> omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by split_ifs <;> omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · rcases hpkt with h | h <;>
          simp only [mem_rectSegs_iff] at h
        · rcases h with rfl | rfl | rfl | rfl
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · rcases h with rfl | rfl | rfl | rfl
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
  · obtain ⟨c, hc, hs_c⟩ := List.mem_flatMap.mp hcls
    have hch := (hval.2.2.2.1 c hc).2.2.2
    have hxo : domXL m c.v1 + 6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ) <
        domXL m c.v3 + 6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6 := by
      have hcv := hval.2.2.2.1 c hc
      have h1 := domFaceIdx_le (portRank_lt_length hval hc c.v1) c.side c.p1
      have hlt := domX0_lt_of_lt (m := m) (lt_trans hcv.1 hcv.2.1)
      have := hxr c.v1; have := hxl c.v1; have := hxl c.v3; omega
    simp only [domClauseSegs_eq] at hs_c
    rw [hml] at hs_c
    cases hcs : c.side <;>
      simp only [hcs, Bool.false_eq_true, ↓reduceIte, mem_rectSegs_iff] at hs_c <;>
      rcases hs_c with rfl | rfl | rfl | rfl
    · exact disjoint_intOpenRect_hSeg (by rw [← hcs]; omega) (by omega)
    · exact disjoint_intOpenRect_hSeg (by rw [← hcs]; omega) (by omega)
    · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · exact disjoint_intOpenRect_hSeg (by rw [← hcs]; omega) (by omega)
    · exact disjoint_intOpenRect_hSeg (by rw [← hcs]; omega) (by omega)
    · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · exact disjoint_intOpenRect_vSeg (by omega) (by omega)

private lemma domBufferBox_bot_disjoint {allFaces : Bool} {φ : RP3SATInstance}
    (hval : IsValidRP3SAT φ) {i p : ℕ} (hi : i < φ.numVars) (hp : p < φ.clauses.length) :
    Disjoint (intOpenRect (domXL φ.clauses.length i + 6 * (3 * (p : ℤ) + 1))
        (domXL φ.clauses.length i + 6 * (3 * (p : ℤ) + 2)) (-6) 0)
      (arrangement (domSubdivision allFaces φ)) := by
  apply disjoint_arrangement_of_forall
  intro s hs
  set m := φ.clauses.length
  have hml : φ.clauses.length = m := rfl
  have hm := hval.2.1
  have hxr : ∀ i', domXR m i' = domXL m i' + 6 * (3 * (m : ℤ) + 1) := fun _ => rfl
  have hxl : ∀ i', domXL m i' = domX0 m i' + 6 := fun _ => rfl
  simp only [domSubdivision_eq] at hs
  rcases List.mem_append.mp hs with hvar | hcls
  · obtain ⟨i', hi', hs_i⟩ := List.mem_flatMap.mp hvar
    rw [List.mem_range] at hi'
    have hxr' : domXR m i' = domXL m i' + 6 * (3 * (m : ℤ) + 1) := rfl
    have hxl' : domXL m i' = domX0 m i' + 6 := rfl
    simp only [domVarSegs_eq, domVarSegsFrom_eq] at hs_i
    rw [hml] at hs_i
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range] at hs_i
    rcases hs_i with (((((hfr | ⟨j, hj, hj_m⟩) | ⟨j, hj, hj_m⟩) | ⟨q, hq, hqm⟩) | hend) |
      ⟨q, hq, hpkt⟩)
    · rcases hfr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · have htop_ge := domTopY_ge_18 φ i' j
      rcases hj_m with rfl | hj_v
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · split_ifs at hj_v with hh
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj_v
          rcases hj_v with rfl | rfl <;> exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · simp at hj_v
    · have hbot_le := domBotY_le_0 φ i' j
      have hsep_x : i' ≠ i ∨ j ≠ 3 * p + 1 →
          domXL m i' + 6 * (j : ℤ) + 6 ≤ domXL m i + 6 * (3 * (p : ℤ) + 1) ∨
          domXL m i + 6 * (3 * (p : ℤ) + 2) ≤ domXL m i' + 6 * (j : ℤ) := by
        intro hne
        by_cases hii : i' = i
        · subst hii; have : j ≠ 3 * p + 1 := hne.resolve_left (fun h => h rfl); omega
        · rcases lt_or_gt_of_ne hii with hlt | hgt
          · have hltX := domX0_lt_of_lt (m := m) hlt
            have := hxr i'; have := hxl i'; have := hxl i; omega
          · have hltX := domX0_lt_of_lt (m := m) hgt
            have := hxr i; have := hxl i'; have := hxl i; omega
      by_cases heq : i' = i ∧ j = 3 * p + 1
      · obtain ⟨rfl, rfl⟩ := heq
        have h0 : domBotY φ i' (3 * p + 1) = 0 := domBotY_eq_0_of_mod_one hval (by omega)
        rw [h0] at hj_m
        simp only [lt_irrefl, ↓reduceIte, List.not_mem_nil, or_false] at hj_m
        subst hj_m; exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · have hne : i' ≠ i ∨ j ≠ 3 * p + 1 := by tauto
        have hxs := hsep_x hne
        rcases hj_m with rfl | hj_v
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · split_ifs at hj_v with hd
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj_v
            rcases hj_v with rfl | rfl <;> exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · simp at hj_v
    · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hqm
      · rcases hqm with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
          exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · rcases hqm with ((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl) <;>
          exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hend
      · rcases hend with (rfl | rfl) | (rfl | rfl) <;>
          exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · rcases hend with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
          exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hpkt
      · rcases hpkt with h | h <;>
          simp only [mem_rectSegs_iff] at h
        · rcases h with rfl | rfl | rfl | rfl
          · exact disjoint_intOpenRect_hSeg (by split_ifs <;> omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by split_ifs <;> omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · rcases h with rfl | rfl | rfl | rfl
          · exact disjoint_intOpenRect_hSeg (by split_ifs <;> omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by split_ifs <;> omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · rcases hpkt with h | h <;>
          simp only [mem_rectSegs_iff] at h
        · rcases h with rfl | rfl | rfl | rfl
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · rcases h with rfl | rfl | rfl | rfl
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
  · obtain ⟨c, hc, hs_c⟩ := List.mem_flatMap.mp hcls
    have hch := (hval.2.2.2.1 c hc).2.2.2
    have hxo : domXL m c.v1 + 6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ) <
        domXL m c.v3 + 6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6 := by
      have hcv := hval.2.2.2.1 c hc
      have h1 := domFaceIdx_le (portRank_lt_length hval hc c.v1) c.side c.p1
      have hlt := domX0_lt_of_lt (m := m) (lt_trans hcv.1 hcv.2.1)
      have := hxr c.v1; have := hxl c.v1; have := hxl c.v3; omega
    simp only [domClauseSegs_eq] at hs_c
    rw [hml] at hs_c
    cases hcs : c.side <;>
      simp only [hcs, Bool.false_eq_true, ↓reduceIte, mem_rectSegs_iff] at hs_c <;>
      rcases hs_c with rfl | rfl | rfl | rfl
    · exact disjoint_intOpenRect_hSeg (by rw [← hcs]; omega) (by omega)
    · exact disjoint_intOpenRect_hSeg (by rw [← hcs]; omega) (by omega)
    · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · exact disjoint_intOpenRect_hSeg (by rw [← hcs]; omega) (by omega)
    · exact disjoint_intOpenRect_hSeg (by rw [← hcs]; omega) (by omega)
    · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · exact disjoint_intOpenRect_vSeg (by omega) (by omega)

private lemma domLeg_x_within_clause {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) {i j : ℕ}
    (hv : clauseTouches c i = true)
    (hj : domFaceIdx c.side (portRank φ i c) (domClausePol c i) = j) :
    domXL φ.clauses.length c.v1 + 6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ) ≤
      domXL φ.clauses.length i + 6 * (j : ℤ) ∧
    domXL φ.clauses.length i + 6 * (j : ℤ) + 6 ≤
      domXL φ.clauses.length c.v3 + 6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6 := by
  have hcv := hval.2.2.2.1 c hc
  have hv12 := hcv.1; have hv23 := hcv.2.1
  set m := φ.clauses.length
  have hv_or : i = c.v1 ∨ i = c.v2 ∨ i = c.v3 := by
    simp only [clauseTouches_eq] at hv; simp only [Bool.or_eq_true, decide_eq_true_eq] at hv; tauto
  rcases hv_or with rfl | rfl | rfl
  · have hjeq : j = domFaceIdx c.side (portRank φ c.v1 c) c.p1 := by
      simpa [domClausePol_eq] using hj.symm
    have h1 := domFaceIdx_le (portRank_lt_length hval hc c.v1) c.side c.p1
    have hlt := domX0_lt_of_lt (m := m) (lt_trans hv12 hv23)
    simp only [domXR_eq] at hlt; simp only [domXL_eq] at hlt ⊢; omega
  · have hjeq : j = domFaceIdx c.side (portRank φ c.v2 c) c.p2 := by
      simpa [domClausePol_eq, show c.v1 ≠ c.v2 by omega] using hj.symm
    have h1 := domFaceIdx_le (portRank_lt_length hval hc c.v1) c.side c.p1
    have h2 := domFaceIdx_le (portRank_lt_length hval hc c.v2) c.side c.p2
    have hlt1 := domX0_lt_of_lt (m := m) hv12
    have hlt2 := domX0_lt_of_lt (m := m) hv23
    simp only [domXR_eq] at hlt1 hlt2; simp only [domXL_eq] at hlt1 hlt2 ⊢; omega
  · have hjeq : j = domFaceIdx c.side (portRank φ c.v3 c) c.p3 := by
      simpa [domClausePol_eq, show c.v1 ≠ c.v3 by omega, show c.v2 ≠ c.v3 by omega] using hj.symm
    have h1 := domFaceIdx_le (portRank_lt_length hval hc c.v1) c.side c.p1
    have hlt := domX0_lt_of_lt (m := m) (lt_trans hv12 hv23)
    simp only [domXR_eq] at hlt; simp only [domXL_eq] at hlt ⊢; omega

private lemma domVarSegs_mem_outside_0_18 {allFaces : Bool} {φ : RP3SATInstance} {i : ℕ}
    {s : SegmentInput} (hs : s ∈ domVarSegs allFaces φ i)
    (hout : 18 < max s.1.2 s.2.2 ∨ min s.1.2 s.2.2 < 0) :
    (∃ j < 3 * φ.clauses.length + 1,
      let xa := domXL φ.clauses.length i + 6 * (j : ℤ)
      let h := domTopY φ i j
      18 < h ∧ (s = hSeg xa (xa + 6) h ∨ s = vSeg xa 18 h ∨ s = vSeg (xa + 6) 18 h)) ∨
    (∃ j < 3 * φ.clauses.length + 1,
      let xa := domXL φ.clauses.length i + 6 * (j : ℤ)
      let d := domBotY φ i j
      d < 0 ∧ (s = hSeg xa (xa + 6) d ∨ s = vSeg xa d 0 ∨ s = vSeg (xa + 6) d 0)) := by
  simp only [domVarSegs_eq, domVarSegsFrom_eq, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hs
  rcases hs with (((((hfr | ⟨j, hj, hj_m⟩) | ⟨j, hj, hj_m⟩) | ⟨q, _, hqm⟩) | hend) |
    ⟨q, _, hpkt⟩)
  · rcases hfr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hSeg_eq, vSeg_eq] at hout <;> omega
  · have := domTopY_ge_18 φ i j
    rcases hj_m with rfl | hj_v
    · simp only [hSeg_eq] at hout
      exact Or.inl ⟨j, hj, by omega, Or.inl rfl⟩
    · split_ifs at hj_v with hgt
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj_v
        rcases hj_v with rfl | rfl
        · exact Or.inl ⟨j, hj, hgt, Or.inr (Or.inl rfl)⟩
        · exact Or.inl ⟨j, hj, hgt, Or.inr (Or.inr rfl)⟩
      · simp at hj_v
  · have := domBotY_le_0 φ i j
    rcases hj_m with rfl | hj_v
    · simp only [hSeg_eq] at hout
      exact Or.inr ⟨j, hj, by omega, Or.inl rfl⟩
    · split_ifs at hj_v with hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj_v
        rcases hj_v with rfl | rfl
        · exact Or.inr ⟨j, hj, hd, Or.inr (Or.inl rfl)⟩
        · exact Or.inr ⟨j, hj, hd, Or.inr (Or.inr rfl)⟩
      · simp at hj_v
  · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hqm
    · rcases hqm with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
        simp only [vSeg_eq] at hout <;> omega
    · rcases hqm with ((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl) <;>
        simp only [vSeg_eq] at hout <;> omega
  · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hend
    · rcases hend with (rfl | rfl) | (rfl | rfl) <;> simp only [vSeg_eq] at hout <;> omega
    · rcases hend with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
        simp only [vSeg_eq] at hout <;> omega
  · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hpkt <;>
      (rcases hpkt with h | h <;> simp only [mem_rectSegs_iff] at h <;>
        rcases h with rfl | rfl | rfl | rfl <;> simp only [hSeg_eq, vSeg_eq] at hout <;> omega)

/-- Every horizontal segment in `domSubdivision` with `y > 18` belongs to a top clause `c` at
`y ∈ {18 + 6*h, 21 + 6*h}` with x-span inside `[x1(c), x3(c)]`. -/
private lemma domSeg_hSeg_above18 {allFaces : Bool} {φ : RP3SATInstance}
    (hval : IsValidRP3SAT φ) {s : SegmentInput} (hs : s ∈ domSubdivision allFaces φ)
    (hh : s.1.2 = s.2.2) (hy : 18 < s.1.2) :
    ∃ c ∈ φ.clauses, c.side = true ∧
      (s.1.2 = 18 + 6 * (c.height : ℤ) ∨ s.1.2 = 21 + 6 * (c.height : ℤ)) ∧
      domXL φ.clauses.length c.v1 + 6 * (domFaceIdx true (portRank φ c.v1 c) c.p1 : ℤ) ≤
        min s.1.1 s.2.1 ∧
      max s.1.1 s.2.1 ≤
        domXL φ.clauses.length c.v3 + 6 * (domFaceIdx true (portRank φ c.v3 c) c.p3 : ℤ) + 6 := by
  set m := φ.clauses.length
  rw [domSubdivision_eq] at hs
  rcases List.mem_append.mp hs with hvar | hcls
  · obtain ⟨i, _, hs_i⟩ := List.mem_flatMap.mp hvar
    rcases domVarSegs_mem_outside_0_18 hs_i (Or.inl (by omega)) with
      ⟨j, _, hgt, rfl | rfl | rfl⟩ | ⟨j, _, hd, rfl | rfl | rfl⟩
    · have hpos : 0 < domLegHeight φ true i j := by simp only [domTopY_eq] at hgt; omega
      obtain ⟨c, hc, hcs, hv, hidx, hleg⟩ := exists_clause_of_domLegHeight_pos hval hpos
      have hx := domLeg_x_within_clause hval hc hv (hcs.symm ▸ hidx)
      rw [hcs] at hx
      refine ⟨c, hc, hcs, Or.inl (by simp only [hSeg_eq, domTopY_eq]; omega), ?_, ?_⟩
      · simp only [hSeg_eq]; rw [min_eq_left (by omega)]; exact hx.1
      · simp only [hSeg_eq]; rw [max_eq_right (by omega)]; exact hx.2
    · simp only [vSeg_eq] at hh; omega
    · simp only [vSeg_eq] at hh; omega
    · simp only [hSeg_eq] at hy; omega
    · simp only [vSeg_eq] at hh; omega
    · simp only [vSeg_eq] at hh; omega
  · obtain ⟨c, hc, hs_c⟩ := List.mem_flatMap.mp hcls
    have hcv := hval.2.2.2.1 c hc
    have hch := hcv.2.2.2
    have hxo : domXL m c.v1 + 6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ) ≤
        domXL m c.v3 + 6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6 := by
      have h1 := domFaceIdx_le (portRank_lt_length hval hc c.v1) c.side c.p1
      have hlt := domX0_lt_of_lt (m := m) (lt_trans hcv.1 hcv.2.1)
      simp only [domXR_eq] at hlt; simp only [domXL_eq] at hlt ⊢; omega
    have hml : φ.clauses.length = m := rfl
    rw [domClauseSegs_eq] at hs_c
    rw [hml] at hs_c
    cases hcs : c.side <;> simp only [hcs, Bool.false_eq_true, ↓reduceIte, mem_rectSegs_iff] at hs_c
    · rcases hs_c with rfl | rfl | rfl | rfl <;> simp only [hSeg_eq, vSeg_eq] at hh hy <;> omega
    · rw [hcs] at hxo
      rcases hs_c with rfl | rfl | rfl | rfl
      · refine ⟨c, hc, hcs, Or.inl rfl, ?_, ?_⟩
        · simp only [hSeg_eq]; rw [min_eq_left hxo]
        · simp only [hSeg_eq]; rw [max_eq_right hxo]
      · refine ⟨c, hc, hcs, Or.inr rfl, ?_, ?_⟩
        · simp only [hSeg_eq]; rw [min_eq_left hxo]
        · simp only [hSeg_eq]; rw [max_eq_right hxo]
      · simp only [vSeg_eq] at hh; omega
      · simp only [vSeg_eq] at hh; omega

/-- Every horizontal segment in `domSubdivision` with `y < 0` belongs to a bottom clause `c` at
`y ∈ {-6*h - 3, -6*h}` with x-span inside `[x1(c), x3(c)]`. -/
private lemma domSeg_hSeg_below0 {allFaces : Bool} {φ : RP3SATInstance}
    (hval : IsValidRP3SAT φ) {s : SegmentInput} (hs : s ∈ domSubdivision allFaces φ)
    (hh : s.1.2 = s.2.2) (hy : s.1.2 < 0) :
    ∃ c ∈ φ.clauses, c.side = false ∧
      (s.1.2 = -(6 * (c.height : ℤ)) - 3 ∨ s.1.2 = -(6 * (c.height : ℤ))) ∧
      domXL φ.clauses.length c.v1 + 6 * (domFaceIdx false (portRank φ c.v1 c) c.p1 : ℤ) ≤
        min s.1.1 s.2.1 ∧
      max s.1.1 s.2.1 ≤
        domXL φ.clauses.length c.v3 + 6 * (domFaceIdx false (portRank φ c.v3 c) c.p3 : ℤ) + 6 := by
  set m := φ.clauses.length
  rw [domSubdivision_eq] at hs
  rcases List.mem_append.mp hs with hvar | hcls
  · obtain ⟨i, _, hs_i⟩ := List.mem_flatMap.mp hvar
    rcases domVarSegs_mem_outside_0_18 hs_i (Or.inr (by omega)) with
      ⟨j, _, hgt, rfl | rfl | rfl⟩ | ⟨j, _, hd, rfl | rfl | rfl⟩
    · simp only [hSeg_eq] at hy; omega
    · simp only [vSeg_eq] at hh; omega
    · simp only [vSeg_eq] at hh; omega
    · have hpos : 0 < domLegHeight φ false i j := by simp only [domBotY_eq] at hd; omega
      obtain ⟨c, hc, hcs, hv, hidx, hleg⟩ := exists_clause_of_domLegHeight_pos hval hpos
      have hx := domLeg_x_within_clause hval hc hv (hcs.symm ▸ hidx)
      rw [hcs] at hx
      refine ⟨c, hc, hcs, Or.inr (by simp only [hSeg_eq, domBotY_eq]; omega), ?_, ?_⟩
      · simp only [hSeg_eq]; rw [min_eq_left (by omega)]; exact hx.1
      · simp only [hSeg_eq]; rw [max_eq_right (by omega)]; exact hx.2
    · simp only [vSeg_eq] at hh; omega
    · simp only [vSeg_eq] at hh; omega
  · obtain ⟨c, hc, hs_c⟩ := List.mem_flatMap.mp hcls
    have hcv := hval.2.2.2.1 c hc
    have hch := hcv.2.2.2
    have hxo : domXL m c.v1 + 6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ) ≤
        domXL m c.v3 + 6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6 := by
      have h1 := domFaceIdx_le (portRank_lt_length hval hc c.v1) c.side c.p1
      have hlt := domX0_lt_of_lt (m := m) (lt_trans hcv.1 hcv.2.1)
      simp only [domXR_eq] at hlt; simp only [domXL_eq] at hlt ⊢; omega
    have hml : φ.clauses.length = m := rfl
    rw [domClauseSegs_eq] at hs_c
    rw [hml] at hs_c
    cases hcs : c.side <;> simp only [hcs, Bool.false_eq_true, ↓reduceIte, mem_rectSegs_iff] at hs_c
    · rw [hcs] at hxo
      rcases hs_c with rfl | rfl | rfl | rfl
      · refine ⟨c, hc, hcs, Or.inl rfl, ?_, ?_⟩
        · simp only [hSeg_eq]; rw [min_eq_left hxo]
        · simp only [hSeg_eq]; rw [max_eq_right hxo]
      · refine ⟨c, hc, hcs, Or.inr rfl, ?_, ?_⟩
        · simp only [hSeg_eq]; rw [min_eq_left hxo]
        · simp only [hSeg_eq]; rw [max_eq_right hxo]
      · simp only [vSeg_eq] at hh; omega
      · simp only [vSeg_eq] at hh; omega
    · rcases hs_c with rfl | rfl | rfl | rfl <;> simp only [hSeg_eq, vSeg_eq] at hh hy <;> omega

/-- Every vertical segment in `domSubdivision` extending strictly above `y = 18` is either a top
clause side wall or a vertical wall of an extended top leg. -/
private lemma domSeg_vSeg_above18 {allFaces : Bool} {φ : RP3SATInstance}
    (hval : IsValidRP3SAT φ) {s : SegmentInput} (hs : s ∈ domSubdivision allFaces φ)
    (hv : s.1.1 = s.2.1) (hy : 18 < max s.1.2 s.2.2) :
    (∃ c ∈ φ.clauses, c.side = true ∧
      (s.1.1 = domXL φ.clauses.length c.v1 + 6 * (domFaceIdx true (portRank φ c.v1 c) c.p1 : ℤ) ∨
       s.1.1 = domXL φ.clauses.length c.v3 + 6 * (domFaceIdx true (portRank φ c.v3 c) c.p3 : ℤ) + 6)
      ∧ min s.1.2 s.2.2 = 18 + 6 * (c.height : ℤ)
      ∧ max s.1.2 s.2.2 = 21 + 6 * (c.height : ℤ)) ∨
    (∃ i < φ.numVars, ∃ j ≤ 3 * φ.clauses.length, 0 < domLegHeight φ true i j ∧
      (s.1.1 = domXL φ.clauses.length i + 6 * (j : ℤ) ∨
       s.1.1 = domXL φ.clauses.length i + 6 * (j : ℤ) + 6) ∧
      min s.1.2 s.2.2 = 18 ∧ max s.1.2 s.2.2 = domTopY φ i j) := by
  set m := φ.clauses.length
  rw [domSubdivision_eq] at hs
  rcases List.mem_append.mp hs with hvar | hcls
  · obtain ⟨i, hi, hs_i⟩ := List.mem_flatMap.mp hvar
    rw [List.mem_range] at hi
    rcases domVarSegs_mem_outside_0_18 hs_i (Or.inl hy) with
      ⟨j, hj, hgt, rfl | rfl | rfl⟩ | ⟨j, _, hd, rfl | rfl | rfl⟩
    · simp only [hSeg_eq] at hv; omega
    · have hpos : 0 < domLegHeight φ true i j := by simp only [domTopY_eq] at hgt; omega
      right; refine ⟨i, hi, j, by omega, hpos, Or.inl rfl, ?_, ?_⟩
      · simp only [vSeg_eq]; exact min_eq_left hgt.le
      · simp only [vSeg_eq]; exact max_eq_right hgt.le
    · have hpos : 0 < domLegHeight φ true i j := by simp only [domTopY_eq] at hgt; omega
      right; refine ⟨i, hi, j, by omega, hpos, Or.inr rfl, ?_, ?_⟩
      · simp only [vSeg_eq]; exact min_eq_left hgt.le
      · simp only [vSeg_eq]; exact max_eq_right hgt.le
    · simp only [hSeg_eq] at hv; omega
    · simp only [vSeg_eq] at hy; omega
    · simp only [vSeg_eq] at hy; omega
  · obtain ⟨c, hc, hs_c⟩ := List.mem_flatMap.mp hcls
    have hch := (hval.2.2.2.1 c hc).2.2.2
    have hml : φ.clauses.length = m := rfl
    rw [domClauseSegs_eq] at hs_c
    rw [hml] at hs_c
    cases hcs : c.side <;> simp only [hcs, Bool.false_eq_true, ↓reduceIte, mem_rectSegs_iff] at hs_c
    · rcases hs_c with rfl | rfl | rfl | rfl <;> simp only [hSeg_eq, vSeg_eq] at hv hy <;> omega
    · rcases hs_c with rfl | rfl | rfl | rfl
      · simp only [hSeg_eq] at hv
        have hcv := hval.2.2.2.1 c hc
        have h1 := domFaceIdx_le (portRank_lt_length hval hc c.v1) true c.p1
        have hlt := domX0_lt_of_lt (m := m) (lt_trans hcv.1 hcv.2.1)
        simp only [domXR_eq] at hlt; simp only [domXL_eq] at hlt hv; omega
      · simp only [hSeg_eq] at hv
        have hcv := hval.2.2.2.1 c hc
        have h1 := domFaceIdx_le (portRank_lt_length hval hc c.v1) true c.p1
        have hlt := domX0_lt_of_lt (m := m) (lt_trans hcv.1 hcv.2.1)
        simp only [domXR_eq] at hlt; simp only [domXL_eq] at hlt hv; omega
      · left; refine ⟨c, hc, hcs, Or.inl rfl, ?_, ?_⟩
        · simp only [vSeg_eq]; exact min_eq_left (by omega)
        · simp only [vSeg_eq]; exact max_eq_right (by omega)
      · left; refine ⟨c, hc, hcs, Or.inr rfl, ?_, ?_⟩
        · simp only [vSeg_eq]; exact min_eq_left (by omega)
        · simp only [vSeg_eq]; exact max_eq_right (by omega)

/-- Every vertical segment in `domSubdivision` extending strictly below `y = 0` is either a bottom
clause side wall or a vertical wall of an extended bottom leg. -/
private lemma domSeg_vSeg_below0 {allFaces : Bool} {φ : RP3SATInstance}
    (hval : IsValidRP3SAT φ) {s : SegmentInput} (hs : s ∈ domSubdivision allFaces φ)
    (hv : s.1.1 = s.2.1) (hy : min s.1.2 s.2.2 < 0) :
    (∃ c ∈ φ.clauses, c.side = false ∧
      (s.1.1 = domXL φ.clauses.length c.v1 +
          6 * (domFaceIdx false (portRank φ c.v1 c) c.p1 : ℤ) ∨
       s.1.1 = domXL φ.clauses.length c.v3 +
          6 * (domFaceIdx false (portRank φ c.v3 c) c.p3 : ℤ) + 6)
      ∧ min s.1.2 s.2.2 = -(6 * (c.height : ℤ)) - 3
      ∧ max s.1.2 s.2.2 = -(6 * (c.height : ℤ))) ∨
    (∃ i < φ.numVars, ∃ j ≤ 3 * φ.clauses.length, 0 < domLegHeight φ false i j ∧
      (s.1.1 = domXL φ.clauses.length i + 6 * (j : ℤ) ∨
       s.1.1 = domXL φ.clauses.length i + 6 * (j : ℤ) + 6) ∧
      min s.1.2 s.2.2 = domBotY φ i j ∧ max s.1.2 s.2.2 = 0) := by
  set m := φ.clauses.length
  rw [domSubdivision_eq] at hs
  rcases List.mem_append.mp hs with hvar | hcls
  · obtain ⟨i, hi, hs_i⟩ := List.mem_flatMap.mp hvar
    rw [List.mem_range] at hi
    rcases domVarSegs_mem_outside_0_18 hs_i (Or.inr hy) with
      ⟨j, _, hgt, rfl | rfl | rfl⟩ | ⟨j, hj, hd, rfl | rfl | rfl⟩
    · simp only [hSeg_eq] at hv; omega
    · simp only [vSeg_eq] at hy; omega
    · simp only [vSeg_eq] at hy; omega
    · simp only [hSeg_eq] at hv; omega
    · have hpos : 0 < domLegHeight φ false i j := by simp only [domBotY_eq] at hd; omega
      right; refine ⟨i, hi, j, by omega, hpos, Or.inl rfl, ?_, ?_⟩
      · simp only [vSeg_eq]; exact min_eq_left hd.le
      · simp only [vSeg_eq]; exact max_eq_right hd.le
    · have hpos : 0 < domLegHeight φ false i j := by simp only [domBotY_eq] at hd; omega
      right; refine ⟨i, hi, j, by omega, hpos, Or.inr rfl, ?_, ?_⟩
      · simp only [vSeg_eq]; exact min_eq_left hd.le
      · simp only [vSeg_eq]; exact max_eq_right hd.le
  · obtain ⟨c, hc, hs_c⟩ := List.mem_flatMap.mp hcls
    have hch := (hval.2.2.2.1 c hc).2.2.2
    have hml : φ.clauses.length = m := rfl
    rw [domClauseSegs_eq] at hs_c
    rw [hml] at hs_c
    cases hcs : c.side <;> simp only [hcs, Bool.false_eq_true, ↓reduceIte, mem_rectSegs_iff] at hs_c
    · rcases hs_c with rfl | rfl | rfl | rfl
      · simp only [hSeg_eq] at hv
        have hcv := hval.2.2.2.1 c hc
        have h1 := domFaceIdx_le (portRank_lt_length hval hc c.v1) false c.p1
        have hlt := domX0_lt_of_lt (m := m) (lt_trans hcv.1 hcv.2.1)
        simp only [domXR_eq] at hlt; simp only [domXL_eq] at hlt hv; omega
      · simp only [hSeg_eq] at hv
        have hcv := hval.2.2.2.1 c hc
        have h1 := domFaceIdx_le (portRank_lt_length hval hc c.v1) false c.p1
        have hlt := domX0_lt_of_lt (m := m) (lt_trans hcv.1 hcv.2.1)
        simp only [domXR_eq] at hlt; simp only [domXL_eq] at hlt hv; omega
      · left; refine ⟨c, hc, hcs, Or.inl rfl, ?_, ?_⟩
        · simp only [vSeg_eq]; exact min_eq_left (by omega)
        · simp only [vSeg_eq]; exact max_eq_right (by omega)
      · left; refine ⟨c, hc, hcs, Or.inr rfl, ?_, ?_⟩
        · simp only [vSeg_eq]; exact min_eq_left (by omega)
        · simp only [vSeg_eq]; exact max_eq_right (by omega)
    · rcases hs_c with rfl | rfl | rfl | rfl <;> simp only [hSeg_eq, vSeg_eq] at hv hy <;> omega

/-! ### 2. Main Outer-Face Domination Theorem -/

/-- Every bounded non-variable, non-clause face `f` of `domSubdivision allFaces φ` touches both a
`D^i_1` face (`r^i_{3k₁}`) and a `D^i_2` face (`r^i_{3k₂+1}`) of some variable gadget `i`. -/
theorem domSubdivision_outer_dominated {allFaces : Bool} {φ : RP3SATInstance}
    (hval : IsValidRP3SAT φ) {f : Set (ℝ × ℝ)}
    (hf : f ∈ if allFaces then boundedFaces (domSubdivision allFaces φ)
      else rectFaces (domSubdivision allFaces φ))
    (hnot_cyc : ∀ i < φ.numVars, ∀ u < 6 * φ.clauses.length + 6,
      f ≠ domCycleFace allFaces φ i u)
    (hnot_pkt : ∀ i < φ.numVars, ∀ k < 2 * φ.clauses.length + 2,
      f ≠ domPocketRect allFaces φ.clauses.length i k)
    (hnot_R5 : allFaces = true → ∀ i < φ.numVars, f ≠ domR5Rect φ.clauses.length i)
    (hnot_cls : ∀ c ∈ φ.clauses, f ≠ domClauseRect φ c) :
    ∃ i < φ.numVars, ∃ k₁ < 2 * φ.clauses.length + 2, ∃ k₂ < 2 * φ.clauses.length + 2,
      (f ∩ domCycleFace allFaces φ i (3 * k₁)).Nonempty ∧
      (f ∩ domCycleFace allFaces φ i (3 * k₂ + 1)).Nonempty := by
  classical
  set segs := domSubdivision allFaces φ
  set m := φ.clauses.length
  have hm := hval.2.1
  have hml : φ.clauses.length = m := rfl
  have hsval : IsValidSubdivision segs := domSubdivision_valid allFaces hval
  have hxpos : 0 < xCount segs :=
    xCount_pos_of_mem_xCoords
      (domSubdiv_mem_xCoords_varCol hval.1 (j := 0) (by omega))
      (domSubdiv_mem_xCoords_varCol hval.1 (j := 1) (by omega)) (by omega)
  have hy018 := domSubdiv_0_18_mem_yCoords (allFaces := allFaces) hval
  have hypos : 0 < yCount segs :=
    yCount_pos_of_mem_yCoords hy018.1 hy018.2 (by omega)
  have hf_bf : f ∈ boundedFaces segs := by
    cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte] at hf
    · exact hf.1
    · exact hf
  obtain ⟨U, hU, rfl⟩ := hf_bf
  have hU_cr : U ∈ compRegion segs hxpos hypos ''
      {C | C ≠ (gridGraph segs).connectedComponentMk none} := by
    rwa [← boundedOpenFaces_eq_image_compRegion hsval hxpos hypos]
  obtain ⟨C, hCne, rfl⟩ := hU_cr
  -- Key exclusion 1: no point of `compRegion` lies in any variable box `(x0, xR+6) × (0, 18)`.
  have hnot_varBox : ∀ i < φ.numVars, ∀ p ∈ compRegion segs hxpos hypos C,
      p ∉ intOpenRect (domX0 m i) (domXR m i + 6) 0 18 := by
    intro i hi p hp hpin
    have hpna : p ∉ arrangement segs := (mem_compRegion_iff.mp hp).1
    have hemb := domVarEmbedded_subdivision (allFaces := allFaces) hval hi
    rcases domVarBox_point_mem_openFace hemb hpin hpna with
      ⟨u, hu, hpu⟩ | ⟨k, hk, hpk⟩ | ⟨hAF, hpR⟩ | ⟨hAF, hpN⟩
    · obtain ⟨hop, hcl, _⟩ := domCycleFace_mem_of_embedded hemb hu
      exact hnot_cyc i hi u hu (by rw [boundedOpenFaces_eq_of_mem hU hop hp hpu, hcl]; rfl)
    · exact hnot_pkt i hi k hk
        (by rw [boundedOpenFaces_eq_of_mem hU (domPocket_mem_of_embedded hemb hk).1 hp hpk,
          closure_domPocketOpen])
    · subst hAF
      exact hnot_R5 rfl i hi
        (by rw [boundedOpenFaces_eq_of_mem hU (domR5_mem_of_embedded_true hemb).1 hp hpR,
          closure_intOpenRect (by simp only [domXR_eq]; omega) (by omega)]; rfl)
    · subst hAF
      have hrect : IsRectFace (closure (compRegion segs hxpos hypos C)) := by simpa using hf.2
      have hR5 := domR5Notched_mem_of_embedded_false hemb
      exact hR5.2 (boundedOpenFaces_eq_of_mem hU hR5.1 hp hpN ▸ hrect)
  -- Key exclusion 2: no point of `compRegion` lies in any extended top or bottom leg open rect.
  have hnot_topLeg : ∀ i < φ.numVars, ∀ j ≤ 3 * m, ∀ p ∈ compRegion segs hxpos hypos C,
      p ∉ intOpenRect (domXL m i + 6 * (j : ℤ)) (domXL m i + 6 * (j : ℤ) + 6) 18
        (domTopY φ i j) := by
    intro i hi j hj p hp hpin
    have hemb := domVarEmbedded_subdivision (allFaces := allFaces) hval hi
    obtain ⟨hop, hcl, _⟩ := domCycleFace_mem_of_embedded hemb (u := j) (by omega)
    have hp_open : p ∈ domCycleOpenFrom allFaces m i (domTopY φ i) (domBotY φ i) j := by
      simp only [domCycleOpenFrom_eq, domCycleSpec_eq]; simp only [hj, ↓reduceIte]
      split_ifs
      · exact Or.inr ⟨hpin.1, ⟨lt_trans (by norm_num) hpin.2.1, hpin.2.2⟩⟩
      · exact Or.inr ⟨hpin.1, ⟨lt_trans (by norm_num) hpin.2.1, hpin.2.2⟩⟩
      · exact ⟨hpin.1, ⟨lt_trans (by norm_num) hpin.2.1, hpin.2.2⟩⟩
      · exact ⟨hpin.1, ⟨lt_trans (by norm_num) hpin.2.1, hpin.2.2⟩⟩
    exact hnot_cyc i hi j (by omega)
      (by rw [boundedOpenFaces_eq_of_mem hU hop hp hp_open, hcl]; rfl)
  have hnot_botLeg : ∀ i < φ.numVars, ∀ j ≤ 3 * m, ∀ p ∈ compRegion segs hxpos hypos C,
      p ∉ intOpenRect (domXL m i + 6 * (j : ℤ)) (domXL m i + 6 * (j : ℤ) + 6)
        (domBotY φ i j) 0 := by
    intro i hi j hj p hp hpin
    have hemb := domVarEmbedded_subdivision (allFaces := allFaces) hval hi
    obtain ⟨hop, hcl, _⟩ := domCycleFace_mem_of_embedded hemb (u := 6 * m + 3 - j) (by omega)
    have hju : 6 * m + 3 - (6 * m + 3 - j) = j := by omega
    have hp_open : p ∈ domCycleOpenFrom allFaces m i (domTopY φ i) (domBotY φ i)
        (6 * m + 3 - j) := by
      simp only [domCycleOpenFrom_eq, domCycleSpec_eq]
      simp only [show ¬(6 * m + 3 - j ≤ 3 * m) by omega, show 6 * m + 3 - j ≠ 3 * m + 1 by omega,
        show 6 * m + 3 - j ≠ 3 * m + 2 by omega, show 6 * m + 3 - j ≤ 6 * m + 3 by omega,
        hju, ↓reduceIte]
      split_ifs
      · exact Or.inl (Or.inr ⟨hpin.1, ⟨hpin.2.1, lt_trans hpin.2.2 (by norm_num)⟩⟩)
      · exact Or.inl (Or.inr ⟨hpin.1, ⟨hpin.2.1, lt_trans hpin.2.2 (by norm_num)⟩⟩)
      · exact ⟨hpin.1, ⟨hpin.2.1, lt_trans hpin.2.2 (by norm_num)⟩⟩
      · exact ⟨hpin.1, ⟨hpin.2.1, lt_trans hpin.2.2 (by norm_num)⟩⟩
    exact hnot_cyc i hi (6 * m + 3 - j) (by omega)
      (by rw [boundedOpenFaces_eq_of_mem hU hop hp hp_open, hcl]; rfl)
  -- Key exclusion 3: no point of `compRegion` lies in any open clause rectangle.
  have hnot_clsOpen : ∀ c ∈ φ.clauses, ∀ p ∈ compRegion segs hxpos hypos C,
      p ∉ domClauseOpen φ c := by
    intro c hc p hp hpin
    obtain ⟨hop, _⟩ := domClauseRect_mem (allFaces := allFaces) hval hc
    have hcl : closure (domClauseOpen φ c) = domClauseRect φ c := by
      have hcv := hval.2.2.2.1 c hc
      have h1 := domFaceIdx_le (portRank_lt_length hval hc c.v1) c.side c.p1
      have hlt := domX0_lt_of_lt (m := m) (lt_trans hcv.1 hcv.2.1)
      have hxlt : domXL m c.v1 + 6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ) <
          domXL m c.v3 + 6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6 := by
        simp only [domXR_eq] at hlt; simp only [domXL_eq] at hlt ⊢; omega
      simp only [domClauseOpen_eq, domClauseRect_eq]
      cases hcs : c.side <;> simp only [hml, Bool.false_eq_true, ↓reduceIte]
      · rw [hcs] at hxlt; exact closure_intOpenRect hxlt (by omega)
      · rw [hcs] at hxlt; exact closure_intOpenRect hxlt (by omega)
    exact hnot_cls c hc (by rw [boundedOpenFaces_eq_of_mem hU hop hp hpin, hcl])
  -- Helper: a grid cell `c ∈ C` whose integer bounds lie inside `[a, b] × [c', d]` has its center
  -- in `intOpenRect a b c' d`.
  have hcenter_in : ∀ (cell : GridCell segs) {a b y₁ y₂ : ℤ},
      some cell ∈ C.supp → a ≤ xInt segs cell.1.1 → xInt segs (cell.1.1 + 1) ≤ b →
      y₁ ≤ yInt segs cell.2.1 → yInt segs (cell.2.1 + 1) ≤ y₂ →
      cellCenter segs cell ∈ compRegion segs hxpos hypos C ∧
      cellCenter segs cell ∈ intOpenRect a b y₁ y₂ := by
    intro cell a b y₁ y₂ hsupp hx1 hx2 hy1 hy2
    refine ⟨domSubdiv_openCell_subset_compRegion hsval hsupp (cellCenter_mem_openCell cell), ?_⟩
    have hxc : xAt segs cell.1.1 < xAt segs (cell.1.1 + 1) := by
      exact_mod_cast xInt_lt_xInt_succ cell
    have hyc : yAt segs cell.2.1 < yAt segs (cell.2.1 + 1) := by
      exact_mod_cast yInt_lt_yInt_succ cell
    have h1 : (a : ℝ) ≤ xAt segs cell.1.1 := by exact_mod_cast hx1
    have h2 : xAt segs (cell.1.1 + 1) ≤ (b : ℝ) := by exact_mod_cast hx2
    have h3 : (y₁ : ℝ) ≤ yAt segs cell.2.1 := by exact_mod_cast hy1
    have h4 : yAt segs (cell.2.1 + 1) ≤ (y₂ : ℝ) := by exact_mod_cast hy2
    exact ⟨⟨by simp only [cellCenter_fst]; linarith, by simp only [cellCenter_fst]; linarith⟩,
      ⟨by simp only [cellCenter_snd]; linarith, by simp only [cellCenter_snd]; linarith⟩⟩
  -- Split cells of `C` into top exterior `S_top` (`18 ≤ y₀`) and bottom exterior `S_bot` (`y₁ ≤ 0`)
  let S_top : Finset (GridCell segs) :=
    Finset.univ.filter fun c => some c ∈ C.supp ∧ 18 ≤ yInt segs c.2.1
  let S_bot : Finset (GridCell segs) :=
    Finset.univ.filter fun c => some c ∈ C.supp ∧ yInt segs (c.2.1 + 1) ≤ 0
  have hS_ne : S_top.Nonempty ∨ S_bot.Nonempty := by
    obtain ⟨cMax, hmax_supp, _, _, hmax_h, _⟩ := exists_max_row_min_col_cell hCne
    by_cases htop : 18 ≤ yInt segs cMax.2.1
    · exact Or.inl ⟨cMax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax_supp, htop⟩⟩
    · by_cases hbot : yInt segs (cMax.2.1 + 1) ≤ 0
      · exact Or.inr ⟨cMax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax_supp, hbot⟩⟩
      · exfalso
        have h0_nb := mem_pairwise_not_between (yCoords_pairwise_lt segs) (fin_y_succ_lt cMax.2)
          hy018.1
        have h18_nb := mem_pairwise_not_between (yCoords_pairwise_lt segs) (fin_y_succ_lt cMax.2)
          hy018.2
        have hyc := yInt_lt_yInt_succ cMax
        have hy_ge0 : 0 ≤ yInt segs cMax.2.1 := by
          simp only [yInt_eq] at *; rcases h0_nb with _ | _ <;> omega
        have hy_le18 : yInt segs (cMax.2.1 + 1) ≤ 18 := by
          simp only [yInt_eq] at *; rcases h18_nb with _ | _ <;> omega
        obtain ⟨sh, hsh_mem, hsh_h, hsh_y, hsh_lo, hsh_hi⟩ := exists_seg_of_hWall hmax_h
        -- `sh` has `y = yInt (cMax.2.1 + 1) ∈ (0, 18]`, so it must be in some variable `i'`!
        have hvar_in : ∃ i' < φ.numVars,
            domX0 m i' ≤ min sh.1.1 sh.2.1 ∧ max sh.1.1 sh.2.1 ≤ domXR m i' + 6 := by
          dsimp only [segs] at hsh_mem; rw [domSubdivision_eq] at hsh_mem
          rcases List.mem_append.mp hsh_mem with hvar | hcls
          · obtain ⟨i', hi', hs_i⟩ := List.mem_flatMap.mp hvar
            rw [List.mem_range] at hi'
            have hxr' : domXR m i' = domXL m i' + 6 * (3 * (m : ℤ) + 1) := rfl
            have hxl' : domXL m i' = domX0 m i' + 6 := rfl
            refine ⟨i', hi', ?_⟩
            simp only [domVarSegs_eq, domVarSegsFrom_eq] at hs_i
            rw [hml] at hs_i
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_flatMap, List.mem_range] at hs_i
            rcases hs_i with (((((hfr | ⟨j, hj, hj_m⟩) | ⟨j, hj, hj_m⟩) | ⟨q, hq, hqm⟩) | hend) |
              ⟨q, hq, hpkt⟩)
            · rcases hfr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl <;>
                simp only [hSeg_eq, vSeg_eq] at hsh_h ⊢ <;> omega
            · rcases hj_m with rfl | hj_v
              · simp only [hSeg_eq]; omega
              · split_ifs at hj_v with hgt
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj_v
                  rcases hj_v with rfl | rfl <;> (simp only [vSeg_eq] at hsh_h; omega)
                · simp at hj_v
            · rcases hj_m with rfl | hj_v
              · have := domBotY_le_0 φ i' j; simp only [hSeg_eq] at hsh_y; omega
              · split_ifs at hj_v with hd
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj_v
                  rcases hj_v with rfl | rfl <;> (simp only [vSeg_eq] at hsh_h; omega)
                · simp at hj_v
            · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
                List.not_mem_nil, or_false] at hqm
              · rcases hqm with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
                  (simp only [vSeg_eq] at hsh_h; omega)
              · rcases hqm with ((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl) <;>
                  (simp only [vSeg_eq] at hsh_h; omega)
            · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
                List.not_mem_nil, or_false] at hend
              · rcases hend with (rfl | rfl) | (rfl | rfl) <;> (simp only [vSeg_eq] at hsh_h; omega)
              · rcases hend with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
                  (simp only [vSeg_eq] at hsh_h; omega)
            · cases allFaces <;>
                simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hpkt <;>
                (rcases hpkt with h | h <;>
                  simp only [mem_rectSegs_iff] at h <;>
                  rcases h with rfl | rfl | rfl | rfl <;> simp only [hSeg_eq,
                    vSeg_eq] at hsh_h ⊢ <;>
                  omega)
          · obtain ⟨c, hc, hs_c⟩ := List.mem_flatMap.mp hcls
            have hch := (hval.2.2.2.1 c hc).2.2.2
            simp only [domClauseSegs_eq] at hs_c
            rw [hml] at hs_c
            cases hcs : c.side <;>
              simp only [hcs, Bool.false_eq_true, ↓reduceIte, mem_rectSegs_iff] at hs_c <;>
              (rcases hs_c with rfl | rfl | rfl | rfl <;> simp only [hSeg_eq,
                vSeg_eq] at hsh_h hsh_y <;>
                omega)
        obtain ⟨i', hi', hxlo, hxhi⟩ := hvar_in
        have ⟨hcp, hcin⟩ := hcenter_in cMax hmax_supp (le_trans hxlo hsh_lo) (le_trans hsh_hi hxhi)
          hy_ge0 hy_le18
        exact hnot_varBox i' hi' _ hcp hcin
  -- Case split on `S_top.Nonempty` vs `S_bot.Nonempty`
  rcases hS_ne with hTop_ne | hBot_ne
  · -- Top exterior: take `cell ∈ S_top` minimizing `cell.2.1` then minimizing `cell.1.1`.
    obtain ⟨c0, hc0S, hminRow⟩ := S_top.exists_min_image (fun c => c.2.1) hTop_ne
    let R : Finset (GridCell segs) := S_top.filter fun c => c.2 = c0.2
    have hRne : R.Nonempty := ⟨c0, Finset.mem_filter.mpr ⟨hc0S, rfl⟩⟩
    obtain ⟨cell, hcellR, hminCol⟩ := R.exists_min_image (fun c => c.1.1) hRne
    have hcellS : cell ∈ S_top := (Finset.mem_filter.mp hcellR).1
    have hcell_row : cell.2 = c0.2 := (Finset.mem_filter.mp hcellR).2
    have hcell_supp : some cell ∈ C.supp := (Finset.mem_filter.mp hcellS).2.1
    have hcell_y18 : 18 ≤ yInt segs cell.2.1 := (Finset.mem_filter.mp hcellS).2.2
    have hxc := xInt_lt_xInt_succ cell
    have hyc := yInt_lt_yInt_succ cell
    -- Left wall of `cell` must be present
    have hv_wall : vWall segs cell.1.1 cell.2.1 = true := by
      by_contra hne
      have hfalse : vWall segs cell.1.1 cell.2.1 = false := by
        cases h : vWall segs cell.1.1 cell.2.1
        · rfl
        · exact absurd h hne
      by_cases hi0 : cell.1.1 = 0
      · have hadj : (gridGraph segs).Adj (some cell) none := by
          rw [gridGraph_adj_iff]
          exact ⟨by simp, Or.inl (Or.inl ⟨hi0, hi0 ▸ hfalse⟩)⟩
        exact hCne (((C.mem_supp_iff (some cell)).mp hcell_supp).symm.trans
          (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable))
      · let c' : GridCell segs := (⟨cell.1.1 - 1, by omega⟩, cell.2)
        have hstep : gridStep segs (some c') (some cell) := by
          left; refine ⟨by dsimp [c']; omega, rfl, ?_⟩
          simpa [c', show cell.1.1 - 1 + 1 = cell.1.1 by omega] using hfalse
        have hadj : (gridGraph segs).Adj (some cell) (some c') := by
          rw [gridGraph_adj_iff]
          refine ⟨fun heq => ?_, Or.inr hstep⟩
          have := congrArg (fun o => o.map (fun x => x.1.1)) heq
          simp only [Option.map_some, Option.some.injEq, c'] at this; omega
        have hc'_supp : some c' ∈ C.supp := by
          rw [C.mem_supp_iff]
          exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans
            ((C.mem_supp_iff (some cell)).mp hcell_supp)
        have hc'_R : c' ∈ R := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'_supp, hcell_y18⟩, hcell_row⟩
        have hle := hminCol c' hc'_R; dsimp [c'] at hle; omega
    -- Show `yInt segs cell.2.1 = 18`
    have hy_eq18 : yInt segs cell.2.1 = 18 := by
      by_contra hne18
      have hy_gt18 : 18 < yInt segs cell.2.1 := by omega
      -- Then bottom wall `hWall cell.1.1 cell.2.1` must be present
      have hh_wall : hWall segs cell.1.1 cell.2.1 = true := by
        by_contra hne
        have hfalse : hWall segs cell.1.1 cell.2.1 = false := by
          cases h : hWall segs cell.1.1 cell.2.1
          · rfl
          · exact absurd h hne
        by_cases hj0 : cell.2.1 = 0
        · have hadj : (gridGraph segs).Adj (some cell) none := by
            rw [gridGraph_adj_iff]
            exact ⟨by simp, Or.inl (Or.inr (Or.inr (Or.inl ⟨hj0, hj0 ▸ hfalse⟩)))⟩
          exact hCne (((C.mem_supp_iff (some cell)).mp hcell_supp).symm.trans
            (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable))
        · let c' : GridCell segs := (cell.1, ⟨cell.2.1 - 1, by omega⟩)
          have hstep : gridStep segs (some c') (some cell) := by
            right; refine ⟨by dsimp [c']; omega, rfl, ?_⟩
            simpa [c', show cell.2.1 - 1 + 1 = cell.2.1 by omega] using hfalse
          have hadj : (gridGraph segs).Adj (some cell) (some c') := by
            rw [gridGraph_adj_iff]
            refine ⟨fun heq => ?_, Or.inr hstep⟩
            have := congrArg (fun o => o.map (fun x => x.2.1)) heq
            simp only [Option.map_some, Option.some.injEq, c'] at this; omega
          have hc'_supp : some c' ∈ C.supp := by
            rw [C.mem_supp_iff]
            exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans
              ((C.mem_supp_iff (some cell)).mp hcell_supp)
          have hy'_ge18 : 18 ≤ yInt segs c'.2.1 := by
            have hnb := mem_pairwise_not_between (yCoords_pairwise_lt segs) (fin_y_succ_lt c'.2)
              hy018.2
            have heq_y : c'.2.1 + 1 = cell.2.1 := by dsimp [c']; omega
            simp only [yInt_eq] at hy_gt18 ⊢; rw [heq_y] at hnb
            rcases hnb with _ | _ <;> omega
          have hc'_S : c' ∈ S_top :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'_supp, hy'_ge18⟩
          have hle := hminRow c' hc'_S
          have hrc : cell.2.1 = c0.2.1 := congrArg Fin.val hcell_row
          dsimp [c'] at hle; omega
      obtain ⟨sh, hsh_mem, hsh_h, hsh_y, hsh_lo, hsh_hi⟩ := exists_seg_of_hWall hh_wall
      obtain ⟨c₁, hc₁, hcs₁, hy₁_eq, hx₁_lo, hx₁_hi⟩ :=
        domSeg_hSeg_above18 hval hsh_mem hsh_h (by omega)
      have hx₁_le : domXL m c₁.v1 + 6 * (domFaceIdx true (portRank φ c₁.v1 c₁) c₁.p1 : ℤ) ≤
          xInt segs cell.1.1 := le_trans hx₁_lo hsh_lo
      have hx₁_ge : xInt segs (cell.1.1 + 1) ≤
          domXL m c₁.v3 + 6 * (domFaceIdx true (portRank φ c₁.v3 c₁) c₁.p3 : ℤ) + 6 :=
        le_trans hsh_hi hx₁_hi
      obtain ⟨sv, hsv_mem, hsv_v, hsv_x, hsv_lo, hsv_hi⟩ := exists_seg_of_vWall hv_wall
      rcases domSeg_vSeg_above18 hval hsv_mem hsv_v (by omega) with
        ⟨c₂, hc₂, hcs₂, hx₂_eq, hy₂_lo, hy₂_hi⟩ | ⟨i₂, hi₂, j₂, hj₂, hpos₂, hx₂_eq, hy₂_lo, hy₂_hi⟩
      · -- Vertical wall of a top clause `c₂`
        rw [hml] at hx₂_eq
        have hheq : c₂.height = c₁.height := by omega
        have hy_bot : yInt segs cell.2.1 = 18 + 6 * (c₁.height : ℤ) := by omega
        have heq_c : c₂ = c₁ := by
          by_contra hne_c
          rcases rp3_clause_sameHeight_disjoint hval hc₂ hc₁ hne_c (hcs₂.trans hcs₁.symm) hheq with
            hlt | hgt
          · have hltX := domX0_lt_of_lt (m := m) hlt
            have hcv₂ := hval.2.2.2.1 c₂ hc₂
            have hlt1 := domX0_lt_of_lt (m := m) (lt_trans (lt_trans hcv₂.1 hcv₂.2.1) hlt)
            have h1 := domFaceIdx_le (portRank_lt_length hval hc₂ c₂.v1) true c₂.p1
            have h3 := domFaceIdx_le (portRank_lt_length hval hc₂ c₂.v3) true c₂.p3
            simp only [domXR_eq] at hltX hlt1; simp only [domXL_eq] at hltX hlt1 hx₁_le hx₂_eq
            rcases hx₂_eq with h | h <;> omega
          · have hltX := domX0_lt_of_lt (m := m) hgt
            have hcv₂ := hval.2.2.2.1 c₂ hc₂
            have hlt3 := domX0_lt_of_lt (m := m) (lt_trans hgt (lt_trans hcv₂.1 hcv₂.2.1))
            have h3 := domFaceIdx_le (portRank_lt_length hval hc₁ c₁.v3) true c₁.p3
            simp only [domXR_eq] at hltX hlt3; simp only [domXL_eq] at hltX hlt3 hx₁_ge hx₂_eq
            rcases hx₂_eq with h | h <;> omega
        subst heq_c
        have ⟨hcp, hcin⟩ := hcenter_in cell hcell_supp hx₁_le hx₁_ge
          (y₁ := 18 + 6 * (c₂.height : ℤ)) (y₂ := 21 + 6 * (c₂.height : ℤ)) (by omega) (by omega)
        apply hnot_clsOpen c₂ hc₂ _ hcp
        simp only [domClauseOpen_eq]; simp only [hml, hcs₂, ↓reduceIte]; exact hcin
      · -- Vertical wall of an extended top leg `(i₂, j₂)` of some clause `c₂`
        rw [hml] at hx₂_eq
        obtain ⟨c₂, hc₂, hcs₂, hv₂, hj₂_eq, hleg₂⟩ := exists_clause_of_domLegHeight_pos hval hpos₂
        have hh_lt : c₁.height < c₂.height := by simp only [domTopY_eq] at hy₂_hi; omega
        rcases rp3_clause_nonCrossing_port hval hc₁ hc₂ (hcs₁.trans hcs₂.symm) hh_lt hv₂ with
          hvlt | ⟨rfl, hplt⟩ | ⟨rfl, hpgt⟩ | hvgt
        · have hltX := domX0_lt_of_lt (m := m) hvlt
          simp only [domXR_eq] at hltX; simp only [domXL_eq] at hltX hx₁_le hx₂_eq
          rcases hx₂_eq with h | h <;> omega
        · have hlt_idx : j₂ + 1 < domFaceIdx true (portRank φ c₁.v1 c₁) c₁.p1 := by
            rw [← hj₂_eq]; simp only [domFaceIdx_eq]
            cases domClausePol c₂ c₁.v1 <;> cases c₁.p1 <;> simp <;> omega
          rcases hx₂_eq with h | h <;> omega
        · have hgt_idx : domFaceIdx true (portRank φ c₁.v3 c₁) c₁.p3 + 1 < j₂ := by
            rw [← hj₂_eq]; simp only [domFaceIdx_eq]
            cases domClausePol c₂ c₁.v3 <;> cases c₁.p3 <;> simp <;> omega
          rcases hx₂_eq with h | h <;> omega
        · have hltX := domX0_lt_of_lt (m := m) hvgt
          have h3 := domFaceIdx_le (portRank_lt_length hval hc₁ c₁.v3) true c₁.p3
          simp only [domXR_eq] at hltX; simp only [domXL_eq] at hltX hx₁_ge hx₂_eq
          rcases hx₂_eq with h | h <;> omega
    -- Now `yInt segs cell.2.1 = 18`: `sv` must be the right wall of an extended top leg `(i, j)`.
    obtain ⟨sv, hsv_mem, hsv_v, hsv_x, hsv_lo, hsv_hi⟩ := exists_seg_of_vWall hv_wall
    rcases domSeg_vSeg_above18 hval hsv_mem hsv_v (by omega) with
      ⟨c₂, hc₂, _, _, hy₂_lo, _⟩ | ⟨i, hi, j, hj, hpos, hx_eq, _, hy_hi⟩
    · have := (hval.2.2.2.1 c₂ hc₂).2.2.2; omega
    · -- Rule out the left wall `x = domXL m i + 6*j` (would put `cell` inside top leg `(i, j)`)
      rw [hml] at hx_eq
      have hx_right : xInt segs cell.1.1 = domXL m i + 6 * (j : ℤ) + 6 := by
        rcases hx_eq with hL | hR
        · exfalso
          have hxR_nb := mem_pairwise_not_between (xCoords_pairwise_lt segs) (fin_x_succ_lt cell.1)
            (domSubdiv_mem_xCoords_varCol (allFaces := allFaces) hi (j := j + 1) (by omega))
          rw [hml] at hxR_nb
          have hyT_nb := mem_pairwise_not_between (yCoords_pairwise_lt segs) (fin_y_succ_lt cell.2)
            (domSubdiv_mem_yCoords_topY (allFaces := allFaces) hi hj)
          have hx_le : xInt segs (cell.1.1 + 1) ≤ domXL m i + 6 * (j : ℤ) + 6 := by
            simp only [xInt_eq] at *; rcases hxR_nb with _ | _ <;> omega
          have hy_le : yInt segs (cell.2.1 + 1) ≤ domTopY φ i j := by
            simp only [yInt_eq] at *; rcases hyT_nb with _ | _ <;> omega
          have ⟨hcp, hcin⟩ := hcenter_in cell hcell_supp
            (a := domXL m i + 6 * (j : ℤ)) (y₁ := 18) (by omega) hx_le (by omega) hy_le
          exact hnot_topLeg i hi j hj _ hcp hcin
        · omega
      -- `0 < domLegHeight φ true i j` gives `p < m` and `pol` with `j = domFaceIdx true p pol`.
      obtain ⟨c₂, hc₂, _, _, hj_eq, _⟩ := exists_clause_of_domLegHeight_pos hval hpos
      set p := portRank φ i c₂
      have hp : p < m := portRank_lt_length hval hc₂ i
      have hcorner : ((xInt segs cell.1.1 : ℝ), (18 : ℝ)) ∈
          closure (compRegion segs hxpos hypos C) := by
        apply closedCell_subset_closure_compRegion hsval hxpos hypos hCne hcell_supp
        refine ⟨⟨le_rfl, by simp only [xAt_eq]; exact_mod_cast hxc.le⟩, ?_⟩
        simp only [yAt_eq, hy_eq18, Int.cast_ofNat]
        refine ⟨le_rfl, ?_⟩
        exact_mod_cast (by omega : (18 : ℤ) ≤ yInt segs (cell.2.1 + 1))
      -- Helper: any top face `u ≤ 3*m` contains `(domXL m i + 6*u, 18)` and `(domXL m i + 6*u + 6,
      -- 18)`
      have htop_pt : ∀ u ≤ 3 * m, ∀ x : ℤ,
          domXL m i + 6 * (u : ℤ) ≤ x → x ≤ domXL m i + 6 * (u : ℤ) + 6 →
          ((x : ℝ), (18 : ℝ)) ∈ domCycleFace allFaces φ i u := by
        intro u hu x hx1 hx2
        simp only [domCycleFace_eq]; apply mem_domCycleFaceFrom_of_rect
        · simp only [domCycleSpec_eq]; simp only [hml, hu, ↓reduceIte]
          have htu := domTopY_ge_18 φ i u
          exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
            ⟨by norm_num, by exact_mod_cast htu⟩⟩
        · exact ⟨fun _ => Or.inr (by norm_num), fun _ => Or.inr (by norm_num)⟩
      cases hpol : domClausePol c₂ i
      · -- `j = 3*p`: corner `(domXL m i + 6*(3*p + 1), 18)` touches `3*p` (`D₁`) and `3*p+1` (`D₂`)
        have hj_val : j = 3 * p := by simpa [domFaceIdx_eq, hpol] using hj_eq.symm
        refine ⟨i, hi, p, by omega, p, by omega, ?_, ?_⟩
        · refine ⟨((xInt segs cell.1.1 : ℝ), (18 : ℝ)), hcorner,
            htop_pt (3 * p) (by omega) _ (by omega) (by omega)⟩
        · refine ⟨((xInt segs cell.1.1 : ℝ), (18 : ℝ)), hcorner,
            htop_pt (3 * p + 1) (by omega) _ (by omega) (by omega)⟩
      · -- `j = 3*p + 1`: corner touches `3*p+1` (`D₂`), buffer box `W` reaches `3*(p+1)` (`D₁`)
        have hj_val : j = 3 * p + 1 := by simpa [domFaceIdx_eq, hpol] using hj_eq.symm
        let W : Set (ℝ × ℝ) :=
          intOpenRect (domXL m i + 6 * (3 * (p : ℤ) + 2))
            (domXL m i + 6 * (3 * (p : ℤ) + 3)) 18 24
        have hxR_nb := mem_pairwise_not_between (xCoords_pairwise_lt segs) (fin_x_succ_lt cell.1)
          (domSubdiv_mem_xCoords_varCol (allFaces := allFaces) hi (j := 3 * p + 3) (by omega))
        rw [hml] at hxR_nb
        have hx_le : xInt segs (cell.1.1 + 1) ≤ domXL m i + 6 * (3 * (p : ℤ) + 3) := by
          simp only [xInt_eq] at *; rcases hxR_nb with _ | _ <;> omega
        have hW_sub : W ⊆ compRegion segs hxpos hypos C := by
          apply domSubdiv_subset_openFace_of_isPreconnected hU
            ((convex_Ioo _ _).prod (convex_Ioo _ _) |>.isPreconnected)
            (domBufferBox_top_disjoint hval hi hp)
          refine ⟨(((xInt segs cell.1.1 + xInt segs (cell.1.1 + 1) : ℤ) : ℝ) / 2, 18 + 1 / 2),
            ?_, domSubdiv_openCell_subset_compRegion hsval hcell_supp ?_⟩
          · have h1 : ((domXL m i + 6 * (3 * (p : ℤ) + 2) : ℤ) : ℝ) = (xInt segs cell.1.1 : ℝ) := by
              exact_mod_cast (by omega : domXL m i + 6 * (3 * (p : ℤ) + 2) = xInt segs cell.1.1)
            have h2 : (xInt segs (cell.1.1 + 1) : ℝ) ≤
                ((domXL m i + 6 * (3 * (p : ℤ) + 3) : ℤ) : ℝ) := by exact_mod_cast hx_le
            have h3 : (xInt segs cell.1.1 : ℝ) < (xInt segs (cell.1.1 + 1) : ℝ) := by
              exact_mod_cast hxc
            exact ⟨⟨by dsimp; push_cast at h1 ⊢; linarith,
              by dsimp; push_cast at h2 ⊢; linarith⟩,
              ⟨by dsimp; norm_num, by dsimp; norm_num⟩⟩
          · have h3 : (xInt segs cell.1.1 : ℝ) < (xInt segs (cell.1.1 + 1) : ℝ) := by
              exact_mod_cast hxc
            have h4 : (19 : ℝ) ≤ yAt segs (cell.2.1 + 1) := by
              simp only [yAt_eq]; exact_mod_cast (by omega : (19 : ℤ) ≤ yInt segs (cell.2.1 + 1))
            exact ⟨⟨by simp only [xAt_eq]; push_cast; linarith,
              by simp only [xAt_eq]; push_cast; linarith⟩,
              ⟨by simp only [yAt_eq]; rw [hy_eq18]; norm_num, by linarith⟩⟩
        have hW_cl : intRect (domXL m i + 6 * (3 * (p : ℤ) + 2))
            (domXL m i + 6 * (3 * (p : ℤ) + 3)) 18 24 ⊆
            closure (compRegion segs hxpos hypos C) := by
          rw [← closure_intOpenRect (by omega) (by omega)]
          exact closure_mono hW_sub
        refine ⟨i, hi, p + 1, by omega, p, by omega, ?_, ?_⟩
        · refine ⟨(((domXL m i + 6 * (3 * (p : ℤ) + 3) : ℤ) : ℝ), (18 : ℝ)), ?_,
            htop_pt (3 * (p + 1)) (by omega) _ (by omega) (by omega)⟩
          apply hW_cl
          exact ⟨⟨by dsimp only; exact_mod_cast (by omega :
              domXL m i + 6 * (3 * (p : ℤ) + 2) ≤ domXL m i + 6 * (3 * (p : ℤ) + 3)), le_rfl⟩,
            ⟨by norm_num, by norm_num⟩⟩
        · refine ⟨((xInt segs cell.1.1 : ℝ), (18 : ℝ)), hcorner,
            htop_pt (3 * p + 1) (by omega) _ (by omega) (by omega)⟩
  · -- Bottom exterior: take `cell ∈ S_bot` maximizing `cell.2.1` then maximizing `cell.1.1`.
    obtain ⟨c0, hc0S, hmaxRow⟩ := S_bot.exists_max_image (fun c => c.2.1) hBot_ne
    let R : Finset (GridCell segs) := S_bot.filter fun c => c.2 = c0.2
    have hRne : R.Nonempty := ⟨c0, Finset.mem_filter.mpr ⟨hc0S, rfl⟩⟩
    obtain ⟨cell, hcellR, hmaxCol⟩ := R.exists_max_image (fun c => c.1.1) hRne
    have hcellS : cell ∈ S_bot := (Finset.mem_filter.mp hcellR).1
    have hcell_row : cell.2 = c0.2 := (Finset.mem_filter.mp hcellR).2
    have hcell_supp : some cell ∈ C.supp := (Finset.mem_filter.mp hcellS).2.1
    have hcell_y0 : yInt segs (cell.2.1 + 1) ≤ 0 := (Finset.mem_filter.mp hcellS).2.2
    have hxc := xInt_lt_xInt_succ cell
    have hyc := yInt_lt_yInt_succ cell
    -- Right wall `vWall (cell.1.1 + 1) cell.2.1` must be present
    have hv_wall : vWall segs (cell.1.1 + 1) cell.2.1 = true := by
      by_contra hne
      have hfalse : vWall segs (cell.1.1 + 1) cell.2.1 = false := by
        cases h : vWall segs (cell.1.1 + 1) cell.2.1
        · rfl
        · exact absurd h hne
      by_cases hiLast : cell.1.1 + 1 = xCount segs
      · have hadj : (gridGraph segs).Adj (some cell) none := by
          rw [gridGraph_adj_iff]
          refine ⟨by simp, Or.inl (Or.inr (Or.inl ⟨hiLast, ?_⟩))⟩
          exact (congrArg (fun k => vWall segs k cell.2.1) hiLast).symm.trans hfalse
        exact hCne (((C.mem_supp_iff (some cell)).mp hcell_supp).symm.trans
          (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable))
      · let c' : GridCell segs := (⟨cell.1.1 + 1, by omega⟩, cell.2)
        have hstep : gridStep segs (some cell) (some c') := by
          left; refine ⟨by dsimp [c'], rfl, hfalse⟩
        have hadj : (gridGraph segs).Adj (some cell) (some c') := by
          rw [gridGraph_adj_iff]
          refine ⟨fun heq => ?_, Or.inl hstep⟩
          have := congrArg (fun o => o.map (fun x => x.1.1)) heq
          simp only [Option.map_some, Option.some.injEq, c'] at this; omega
        have hc'_supp : some c' ∈ C.supp := by
          rw [C.mem_supp_iff]
          exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans
            ((C.mem_supp_iff (some cell)).mp hcell_supp)
        have hc'_R : c' ∈ R := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'_supp, hcell_y0⟩, hcell_row⟩
        have hle := hmaxCol c' hc'_R; dsimp [c'] at hle; omega
    -- Show `yInt segs (cell.2.1 + 1) = 0`
    have hy_eq0 : yInt segs (cell.2.1 + 1) = 0 := by
      by_contra hne0
      have hy_lt0 : yInt segs (cell.2.1 + 1) < 0 := by omega
      -- Then top wall `hWall cell.1.1 (cell.2.1 + 1)` must be present
      have hh_wall : hWall segs cell.1.1 (cell.2.1 + 1) = true := by
        by_contra hne
        have hfalse : hWall segs cell.1.1 (cell.2.1 + 1) = false := by
          cases h : hWall segs cell.1.1 (cell.2.1 + 1)
          · rfl
          · exact absurd h hne
        by_cases hjLast : cell.2.1 + 1 = yCount segs
        · have hadj : (gridGraph segs).Adj (some cell) none := by
            rw [gridGraph_adj_iff]
            refine ⟨by simp, Or.inl (Or.inr (Or.inr (Or.inr ⟨hjLast, ?_⟩)))⟩
            exact (congrArg (fun k => hWall segs cell.1.1 k) hjLast).symm.trans hfalse
          exact hCne (((C.mem_supp_iff (some cell)).mp hcell_supp).symm.trans
            (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable))
        · let c' : GridCell segs := (cell.1, ⟨cell.2.1 + 1, by omega⟩)
          have hstep : gridStep segs (some cell) (some c') := by
            right; refine ⟨by dsimp [c'], rfl, hfalse⟩
          have hadj : (gridGraph segs).Adj (some cell) (some c') := by
            rw [gridGraph_adj_iff]
            refine ⟨fun heq => ?_, Or.inl hstep⟩
            have := congrArg (fun o => o.map (fun x => x.2.1)) heq
            simp only [Option.map_some, Option.some.injEq, c'] at this; omega
          have hc'_supp : some c' ∈ C.supp := by
            rw [C.mem_supp_iff]
            exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans
              ((C.mem_supp_iff (some cell)).mp hcell_supp)
          have hy'_le0 : yInt segs (c'.2.1 + 1) ≤ 0 := by
            have hnb := mem_pairwise_not_between (yCoords_pairwise_lt segs) (fin_y_succ_lt c'.2)
              hy018.1
            simp only [yInt_eq, c'] at hnb hy_lt0 ⊢; rcases hnb with _ | _ <;> omega
          have hc'_S : c' ∈ S_bot :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'_supp, hy'_le0⟩
          have hle := hmaxRow c' hc'_S
          have hrc : cell.2.1 = c0.2.1 := congrArg Fin.val hcell_row
          dsimp [c'] at hle; omega
      obtain ⟨sh, hsh_mem, hsh_h, hsh_y, hsh_lo, hsh_hi⟩ := exists_seg_of_hWall hh_wall
      obtain ⟨c₁, hc₁, hcs₁, hy₁_eq, hx₁_lo, hx₁_hi⟩ :=
        domSeg_hSeg_below0 hval hsh_mem hsh_h (by omega)
      have hx₁_le : domXL m c₁.v1 + 6 * (domFaceIdx false (portRank φ c₁.v1 c₁) c₁.p1 : ℤ) ≤
          xInt segs cell.1.1 := le_trans hx₁_lo hsh_lo
      have hx₁_ge : xInt segs (cell.1.1 + 1) ≤
          domXL m c₁.v3 + 6 * (domFaceIdx false (portRank φ c₁.v3 c₁) c₁.p3 : ℤ) + 6 :=
        le_trans hsh_hi hx₁_hi
      obtain ⟨sv, hsv_mem, hsv_v, hsv_x, hsv_lo, hsv_hi⟩ := exists_seg_of_vWall hv_wall
      rcases domSeg_vSeg_below0 hval hsv_mem hsv_v (by omega) with
        ⟨c₂, hc₂, hcs₂, hx₂_eq, hy₂_lo, hy₂_hi⟩ | ⟨i₂, hi₂, j₂, hj₂, hpos₂, hx₂_eq, hy₂_lo, hy₂_hi⟩
      · -- Vertical wall of a bottom clause `c₂`
        rw [hml] at hx₂_eq
        have hheq : c₂.height = c₁.height := by omega
        have hy_top : yInt segs (cell.2.1 + 1) = -(6 * (c₁.height : ℤ)) := by omega
        have heq_c : c₂ = c₁ := by
          by_contra hne_c
          rcases rp3_clause_sameHeight_disjoint hval hc₂ hc₁ hne_c (hcs₂.trans hcs₁.symm) hheq with
            hlt | hgt
          · have hltX := domX0_lt_of_lt (m := m) hlt
            have hcv₂ := hval.2.2.2.1 c₂ hc₂
            have hlt1 := domX0_lt_of_lt (m := m) (lt_trans (lt_trans hcv₂.1 hcv₂.2.1) hlt)
            have h1 := domFaceIdx_le (portRank_lt_length hval hc₂ c₂.v1) false c₂.p1
            have h3 := domFaceIdx_le (portRank_lt_length hval hc₂ c₂.v3) false c₂.p3
            simp only [domXR_eq] at hltX hlt1; simp only [domXL_eq] at hltX hlt1 hx₁_le hx₂_eq
            rcases hx₂_eq with h | h <;> omega
          · have hltX := domX0_lt_of_lt (m := m) hgt
            have hcv₂ := hval.2.2.2.1 c₂ hc₂
            have hlt3 := domX0_lt_of_lt (m := m) (lt_trans hgt (lt_trans hcv₂.1 hcv₂.2.1))
            have h3 := domFaceIdx_le (portRank_lt_length hval hc₁ c₁.v3) false c₁.p3
            simp only [domXR_eq] at hltX hlt3; simp only [domXL_eq] at hltX hlt3 hx₁_ge hx₂_eq
            rcases hx₂_eq with h | h <;> omega
        subst heq_c
        have ⟨hcp, hcin⟩ := hcenter_in cell hcell_supp hx₁_le hx₁_ge
          (y₁ := -(6 * (c₂.height : ℤ)) - 3) (y₂ := -(6 * (c₂.height : ℤ))) (by omega) (by omega)
        apply hnot_clsOpen c₂ hc₂ _ hcp
        simp only [domClauseOpen_eq]; simp only [hml, hcs₂, Bool.false_eq_true,
          ↓reduceIte]; exact hcin
      · -- Vertical wall of an extended bottom leg `(i₂, j₂)` of some clause `c₂`
        rw [hml] at hx₂_eq
        obtain ⟨c₂, hc₂, hcs₂, hv₂, hj₂_eq, hleg₂⟩ := exists_clause_of_domLegHeight_pos hval hpos₂
        have hh_lt : c₁.height < c₂.height := by simp only [domBotY_eq] at hy₂_lo; omega
        rcases rp3_clause_nonCrossing_port hval hc₁ hc₂ (hcs₁.trans hcs₂.symm) hh_lt hv₂ with
          hvlt | ⟨rfl, hplt⟩ | ⟨rfl, hpgt⟩ | hvgt
        · have hltX := domX0_lt_of_lt (m := m) hvlt
          simp only [domXR_eq] at hltX; simp only [domXL_eq] at hltX hx₁_le hx₂_eq
          rcases hx₂_eq with h | h <;> omega
        · have hlt_idx : j₂ + 1 < domFaceIdx false (portRank φ c₁.v1 c₁) c₁.p1 := by
            rw [← hj₂_eq]; simp only [domFaceIdx_eq]
            cases domClausePol c₂ c₁.v1 <;> cases c₁.p1 <;> simp <;> omega
          rcases hx₂_eq with h | h <;> omega
        · have hgt_idx : domFaceIdx false (portRank φ c₁.v3 c₁) c₁.p3 + 1 < j₂ := by
            rw [← hj₂_eq]; simp only [domFaceIdx_eq]
            cases domClausePol c₂ c₁.v3 <;> cases c₁.p3 <;> simp <;> omega
          rcases hx₂_eq with h | h <;> omega
        · have hltX := domX0_lt_of_lt (m := m) hvgt
          have h3 := domFaceIdx_le (portRank_lt_length hval hc₁ c₁.v3) false c₁.p3
          simp only [domXR_eq] at hltX; simp only [domXL_eq] at hltX hx₁_ge hx₂_eq
          rcases hx₂_eq with h | h <;> omega
    -- Now `yInt segs (cell.2.1 + 1) = 0`: `sv` must be the left wall of an extended bottom leg.
    obtain ⟨sv, hsv_mem, hsv_v, hsv_x, hsv_lo, hsv_hi⟩ := exists_seg_of_vWall hv_wall
    rcases domSeg_vSeg_below0 hval hsv_mem hsv_v (by omega) with
      ⟨c₂, hc₂, _, _, _, hy₂_hi⟩ | ⟨i, hi, j, hj, hpos, hx_eq, hy_lo, _⟩
    · have := (hval.2.2.2.1 c₂ hc₂).2.2.2; omega
    · -- Rule out the right wall `x = domXL m i + 6*j + 6` (would put `cell` inside bottom leg)
      rw [hml] at hx_eq
      have hx_left : xInt segs (cell.1.1 + 1) = domXL m i + 6 * (j : ℤ) := by
        rcases hx_eq with hL | hR
        · omega
        · exfalso
          have hxL_nb := mem_pairwise_not_between (xCoords_pairwise_lt segs) (fin_x_succ_lt cell.1)
            (domSubdiv_mem_xCoords_varCol (allFaces := allFaces) hi (j := j) (by omega))
          rw [hml] at hxL_nb
          have hyB_nb := mem_pairwise_not_between (yCoords_pairwise_lt segs) (fin_y_succ_lt cell.2)
            (domSubdiv_mem_yCoords_botY (allFaces := allFaces) hi hj)
          have hx_ge : domXL m i + 6 * (j : ℤ) ≤ xInt segs cell.1.1 := by
            simp only [xInt_eq] at *; rcases hxL_nb with _ | _ <;> omega
          have hy_ge : domBotY φ i j ≤ yInt segs cell.2.1 := by
            simp only [yInt_eq] at *; rcases hyB_nb with _ | _ <;> omega
          have ⟨hcp, hcin⟩ := hcenter_in cell hcell_supp
            (b := domXL m i + 6 * (j : ℤ) + 6) (y₂ := 0) hx_ge (by omega) hy_ge (by omega)
          exact hnot_botLeg i hi j hj _ hcp hcin
      obtain ⟨c₂, hc₂, _, _, hj_eq, _⟩ := exists_clause_of_domLegHeight_pos hval hpos
      set p := portRank φ i c₂
      have hp : p < m := portRank_lt_length hval hc₂ i
      have hcorner : ((xInt segs (cell.1.1 + 1) : ℝ), (0 : ℝ)) ∈
          closure (compRegion segs hxpos hypos C) := by
        apply closedCell_subset_closure_compRegion hsval hxpos hypos hCne hcell_supp
        refine ⟨⟨by simp only [xAt_eq]; exact_mod_cast hxc.le, le_rfl⟩, ?_⟩
        simp only [yAt_eq, hy_eq0, Int.cast_zero]
        refine ⟨?_, le_rfl⟩
        exact_mod_cast (by omega : yInt segs cell.2.1 ≤ 0)
      -- Helper: any bottom face `j' ≤ 3*m` (`u = 6*m + 3 - j'`) contains `(x, 0)` on its bottom
      -- edge
      have hbot_pt : ∀ j' ≤ 3 * m, ∀ x : ℤ,
          domXL m i + 6 * (j' : ℤ) ≤ x → x ≤ domXL m i + 6 * (j' : ℤ) + 6 →
          ((x : ℝ), (0 : ℝ)) ∈ domCycleFace allFaces φ i (6 * m + 3 - j') := by
        intro j' hj' x hx1 hx2
        have hju : 6 * m + 3 - (6 * m + 3 - j') = j' := by omega
        simp only [domCycleFace_eq]; apply mem_domCycleFaceFrom_of_rect
        · simp only [domCycleSpec_eq]
          simp only [hml, show ¬(6 * m + 3 - j' ≤ 3 * m) by omega,
            show 6 * m + 3 - j' ≠ 3 * m + 1 by omega, show 6 * m + 3 - j' ≠ 3 * m + 2 by omega,
            show 6 * m + 3 - j' ≤ 6 * m + 3 by omega, hju, ↓reduceIte]
          have hbd := domBotY_le_0 φ i j'
          exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
            ⟨by exact_mod_cast hbd, by norm_num⟩⟩
        · exact ⟨fun _ => Or.inl (by norm_num), fun _ => Or.inl (by norm_num)⟩
      cases hpol : domClausePol c₂ i
      · -- `j = 3*p + 3`: corner `(domXL m i + 6*(3*p + 3), 0)` touches `3*(2m-p)` & `3*(2m-p)+1`
        have hj_val : j = 3 * p + 3 := by simpa [domFaceIdx_eq, hpol] using hj_eq.symm
        refine ⟨i, hi, 2 * m - p, by omega, 2 * m - p, by omega, ?_, ?_⟩
        · have heq1 : 3 * (2 * m - p) = 6 * m + 3 - (3 * p + 3) := by omega
          rw [heq1]
          exact ⟨((xInt segs (cell.1.1 + 1) : ℝ), (0 : ℝ)), hcorner,
            hbot_pt (3 * p + 3) (by omega) _ (by omega) (by omega)⟩
        · have heq2 : 3 * (2 * m - p) + 1 = 6 * m + 3 - (3 * p + 2) := by omega
          rw [heq2]
          exact ⟨((xInt segs (cell.1.1 + 1) : ℝ), (0 : ℝ)), hcorner,
            hbot_pt (3 * p + 2) (by omega) _ (by omega) (by omega)⟩
      · -- `j = 3*p + 2`: corner touches `3*(2m-p)+1`, and buffer box `W` reaches `3*(2m+1-p)`
        have hj_val : j = 3 * p + 2 := by simpa [domFaceIdx_eq, hpol] using hj_eq.symm
        let W : Set (ℝ × ℝ) :=
          intOpenRect (domXL m i + 6 * (3 * (p : ℤ) + 1))
            (domXL m i + 6 * (3 * (p : ℤ) + 2)) (-6) 0
        have hxL_nb := mem_pairwise_not_between (xCoords_pairwise_lt segs) (fin_x_succ_lt cell.1)
          (domSubdiv_mem_xCoords_varCol (allFaces := allFaces) hi (j := 3 * p + 1) (by omega))
        rw [hml] at hxL_nb
        have hx_ge : domXL m i + 6 * (3 * (p : ℤ) + 1) ≤ xInt segs cell.1.1 := by
          simp only [xInt_eq] at *; rcases hxL_nb with _ | _ <;> omega
        have hW_sub : W ⊆ compRegion segs hxpos hypos C := by
          apply domSubdiv_subset_openFace_of_isPreconnected hU
            ((convex_Ioo _ _).prod (convex_Ioo _ _) |>.isPreconnected)
            (domBufferBox_bot_disjoint hval hi hp)
          refine ⟨(((xInt segs cell.1.1 + xInt segs (cell.1.1 + 1) : ℤ) : ℝ) / 2, -(1 / 2)),
            ?_, domSubdiv_openCell_subset_compRegion hsval hcell_supp ?_⟩
          · have h1 : ((domXL m i + 6 * (3 * (p : ℤ) + 1) : ℤ) : ℝ) ≤ (xInt segs cell.1.1 : ℝ) := by
              exact_mod_cast hx_ge
            have h2 : (xInt segs (cell.1.1 + 1) : ℝ) =
                ((domXL m i + 6 * (3 * (p : ℤ) + 2) : ℤ) : ℝ) := by
              exact_mod_cast (by omega : xInt segs (cell.1.1 + 1) =
                domXL m i + 6 * (3 * (p : ℤ) + 2))
            have h3 : (xInt segs cell.1.1 : ℝ) < (xInt segs (cell.1.1 + 1) : ℝ) := by
              exact_mod_cast hxc
            exact ⟨⟨by dsimp; push_cast at h1 ⊢; linarith,
              by dsimp; push_cast at h2 ⊢; linarith⟩,
              ⟨by dsimp; norm_num, by dsimp; norm_num⟩⟩
          · have h3 : (xInt segs cell.1.1 : ℝ) < (xInt segs (cell.1.1 + 1) : ℝ) := by
              exact_mod_cast hxc
            have h4 : yAt segs cell.2.1 ≤ (-1 : ℝ) := by
              simp only [yAt_eq]; exact_mod_cast (by omega : yInt segs cell.2.1 ≤ -1)
            exact ⟨⟨by simp only [xAt_eq]; push_cast; linarith,
              by simp only [xAt_eq]; push_cast; linarith⟩,
              ⟨by linarith, by simp only [yAt_eq]; rw [hy_eq0]; norm_num⟩⟩
        have hW_cl : intRect (domXL m i + 6 * (3 * (p : ℤ) + 1))
            (domXL m i + 6 * (3 * (p : ℤ) + 2)) (-6) 0 ⊆
            closure (compRegion segs hxpos hypos C) := by
          rw [← closure_intOpenRect (by omega) (by omega)]
          exact closure_mono hW_sub
        refine ⟨i, hi, 2 * m + 1 - p, by omega, 2 * m - p, by omega, ?_, ?_⟩
        · have heq1 : 3 * (2 * m + 1 - p) = 6 * m + 3 - (3 * p) := by omega
          rw [heq1]
          refine ⟨(((domXL m i + 6 * (3 * (p : ℤ) + 1) : ℤ) : ℝ), (0 : ℝ)), ?_,
            hbot_pt (3 * p) (by omega) _ (by omega) (by omega)⟩
          apply hW_cl
          exact ⟨⟨le_rfl, by dsimp only; exact_mod_cast (by omega :
              domXL m i + 6 * (3 * (p : ℤ) + 1) ≤ domXL m i + 6 * (3 * (p : ℤ) + 2))⟩,
            ⟨by norm_num, by norm_num⟩⟩
        · have heq2 : 3 * (2 * m - p) + 1 = 6 * m + 3 - (3 * p + 2) := by omega
          rw [heq2]
          exact ⟨((xInt segs (cell.1.1 + 1) : ℝ), (0 : ℝ)), hcorner,
            hbot_pt (3 * p + 2) (by omega) _ (by omega) (by omega)⟩

end Papers.arxiv_1809_07214
