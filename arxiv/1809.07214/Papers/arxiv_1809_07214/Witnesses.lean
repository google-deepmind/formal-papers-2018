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

public import Papers.arxiv_1809_07214.DominatingHardness
public import Papers.arxiv_1809_07214.IndependentHardness
public import Papers.arxiv_1809_07214.StabbingApprox
public import Papers.arxiv_1809_07214.StabbingHardness

import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

Provides unconditional, concrete, non-degenerate intended-domain witnesses confirming non-vacuity
of the main predicates, structures, optimization problems, and decision languages formalized for
arXiv:1809.07214:

* A two-square rectilinear subdivision `twoSquareSegs` with two distinct bounded rectangular faces,
  satisfying `IsValidSubdivision`, `SatisfiesLocalityCondition`, and `stabbingOptProblem.Feasible`.
* A concrete non-crossing, satisfiable 4-variable, 2-clause `RP3SAT` instance
  (`sampleTwoClauseRP3SAT`, with one top clause and one bottom clause).
* Concrete YES and NO instances for all six decision languages (`StabbingSubdivisionRect`,
  `StabbingSubdivision`, `IndependentSubdivisionRect`, `IndependentSubdivision`,
  `DominatingSubdivisionRect`, `DominatingSubdivision`), proving each language is nontrivial.
* Concrete `m = 1` instantiations of Lemma 4 and Modified Lemma 4 (`domStandaloneVarSegs`).
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal

/-! ### 1. Two-Square Rectilinear Subdivision Witness -/

/-- A valid rectilinear subdivision consisting of two adjacent unit squares `[0, 1] × [0, 1]` and
`[1, 2] × [0, 1]` sharing the vertical segment at `x = 1`. -/
@[expose] def twoSquareSegs : SubdivisionInput :=
  [hSeg 0 2 0, hSeg 0 2 1, vSeg 0 0 1, vSeg 1 0 1, vSeg 2 0 1]

theorem twoSquareSegs_valid : IsValidSubdivision twoSquareSegs := by
  intro s hs
  simp only [twoSquareSegs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact axisAligned_hSeg (by omega)
  · exact axisAligned_hSeg (by omega)
  · exact axisAligned_vSeg (by omega)
  · exact axisAligned_vSeg (by omega)
  · exact axisAligned_vSeg (by omega)

theorem twoSquareSegs_left_mem : intRect 0 1 0 1 ∈ rectFaces twoSquareSegs := by
  apply intRect_mem_rectFaces (by omega) (by omega)
  · intro s hs
    simp only [twoSquareSegs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
    · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
    · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
  · intro y h1 h2
    exact mem_arrangement_of_vSeg (by simp [twoSquareSegs]) (by omega) h1 h2
  · intro y h1 h2
    exact mem_arrangement_of_vSeg (by simp [twoSquareSegs]) (by omega) h1 h2
  · intro x h1 h2
    exact mem_arrangement_of_hSeg (a := 0) (b := 2) (by simp [twoSquareSegs]) (by omega) h1
      (le_trans h2 (by norm_num))
  · intro x h1 h2
    exact mem_arrangement_of_hSeg (a := 0) (b := 2) (by simp [twoSquareSegs]) (by omega) h1
      (le_trans h2 (by norm_num))

theorem twoSquareSegs_right_mem : intRect 1 2 0 1 ∈ rectFaces twoSquareSegs := by
  apply intRect_mem_rectFaces (by omega) (by omega)
  · intro s hs
    simp only [twoSquareSegs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
    · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
    · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
  · intro y h1 h2
    exact mem_arrangement_of_vSeg (by simp [twoSquareSegs]) (by omega) h1 h2
  · intro y h1 h2
    exact mem_arrangement_of_vSeg (by simp [twoSquareSegs]) (by omega) h1 h2
  · intro x h1 h2
    exact mem_arrangement_of_hSeg (a := 0) (b := 2) (by simp [twoSquareSegs]) (by omega)
      (le_trans (by norm_num) h1) h2
  · intro x h1 h2
    exact mem_arrangement_of_hSeg (a := 0) (b := 2) (by simp [twoSquareSegs]) (by omega)
      (le_trans (by norm_num) h1) h2

theorem twoSquareSegs_two_faces_ne : intRect 0 1 0 1 ≠ intRect 1 2 0 1 := by
  intro h
  rw [intRect_eq_iff (by omega) (by omega) (by omega) (by omega)] at h
  omega

/-- Non-degenerate witness of `SatisfiesLocalityCondition` and `stabbingOptProblem.Feasible` on
`twoSquareSegs` (which has at least two distinct bounded rectangular faces). -/
theorem witness_locality_and_stabbingOpt :
    SatisfiesLocalityCondition (↑(subdivisionVertices twoSquareSegs) : Set Point)
      (faceVertexRange '' boundedFaces twoSquareSegs) ∧
    stabbingOptProblem.Feasible twoSquareSegs (greedyStabbing twoSquareSegs) :=
  ⟨subdivision_satisfiesLocalityCondition twoSquareSegs_valid Set.Subset.rfl,
    greedyStabbing_feasible twoSquareSegs⟩

/-! ### 2. Concrete Non-Degenerate `RP3SAT` Witnesses -/

/-- A concrete valid, satisfiable 4-variable, 2-clause `RP3SAT` instance (one top clause and one
bottom clause). -/
@[expose] def sampleTwoClauseRP3SAT : RP3SATInstance :=
  ⟨4, [⟨0, 1, 2, true, false, true, true, 1⟩, ⟨0, 2, 3, false, true, true, false, 1⟩]⟩

theorem sampleTwoClauseRP3SAT_valid : IsValidRP3SAT sampleTwoClauseRP3SAT := by
  refine ⟨by decide, by simp [sampleTwoClauseRP3SAT], ?_, ?_, ?_⟩
  · simp [sampleTwoClauseRP3SAT]
  · intro c hc
    simp only [sampleTwoClauseRP3SAT, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩
  · simp [sampleTwoClauseRP3SAT, clausesNonCrossing_iff]

theorem sampleTwoClauseRP3SAT_sat : IsSatisfiableRP3SAT sampleTwoClauseRP3SAT :=
  ⟨fun _ => true, fun c hc => by
    simp only [sampleTwoClauseRP3SAT, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide⟩

theorem sampleTwoClauseRP3SAT_mem_RP3SAT : sampleTwoClauseRP3SAT ∈ RP3SAT :=
  ⟨sampleTwoClauseRP3SAT_valid, sampleTwoClauseRP3SAT_sat⟩

/-! ### 3. Nontrivial YES and NO Witnesses for All Six Decision Problems -/

theorem witness_stabbing_yes_and_no :
    stabReduction sampleTwoClauseRP3SAT ∈ StabbingSubdivisionRect ∧
    stabReduction sampleTwoClauseRP3SAT ∈ StabbingSubdivision ∧
    (⟨unitSquareSegs, 0⟩ : SubdivisionTargetInstance) ∉ StabbingSubdivisionRect ∧
    (⟨unitSquareSegs, 0⟩ : SubdivisionTargetInstance) ∉ StabbingSubdivision := by
  have hv := sampleTwoClauseRP3SAT_valid
  have hvb : isValidRP3SATBool sampleTwoClauseRP3SAT = true :=
    (isValidRP3SATBool_eq_true_iff _).mpr hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mem_stabbingSubdivisionRect_iff, stabReduction_eq, hvb, ↓reduceIte]
    exact ⟨stabSubdivision_valid hv, (lemma_stab_np_hard hv).mp sampleTwoClauseRP3SAT_sat⟩
  · simp only [mem_stabbingSubdivision_iff, stabReduction_eq, hvb, ↓reduceIte]
    exact ⟨stabSubdivision_valid hv, (lemma_stab_all_faces hv).mp sampleTwoClauseRP3SAT_sat⟩
  · rintro ⟨_, S, hcard, hstab⟩
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    obtain ⟨p, hp, _⟩ := hstab _ unitSquare_mem_rectFaces
    simp [hS0] at hp
  · rintro ⟨_, S, hcard, hstab⟩
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    obtain ⟨p, hp, _⟩ := hstab _ unitSquare_mem_rectFaces.1
    simp [hS0] at hp

theorem witness_independent_yes_and_no :
    indReduction sampleTwoClauseRP3SAT ∈ IndependentSubdivisionRect ∧
    indReduction sampleTwoClauseRP3SAT ∈ IndependentSubdivision ∧
    (⟨unitSquareSegs, 2⟩ : SubdivisionTargetInstance) ∉ IndependentSubdivisionRect ∧
    (⟨unitSquareSegs, 2⟩ : SubdivisionTargetInstance) ∉ IndependentSubdivision := by
  have hv := sampleTwoClauseRP3SAT_valid
  have hvb : isValidRP3SATBool sampleTwoClauseRP3SAT = true :=
    (isValidRP3SATBool_eq_true_iff _).mpr hv
  have hcard1 : ∀ F' : Finset (Set (ℝ × ℝ)),
      (↑F' : Set (Set (ℝ × ℝ))) ⊆ boundedFaces unitSquareSegs → F'.card ≤ 1 := fun F' hsub => by
    have hsub1 : F' ⊆ {intRect 0 1 0 1} := fun f hf => by
      have hbf := hsub hf
      rw [unitSquare_boundedFaces_subset_singleton, Set.mem_singleton_iff] at hbf
      exact Finset.mem_singleton.mpr hbf
    exact (Finset.card_le_card hsub1).trans (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mem_independentSubdivisionRect_iff, indReduction_eq, hvb, ↓reduceIte]
    exact ⟨indSubdivision_valid hv, (lemma_ind_np_hard hv).mp sampleTwoClauseRP3SAT_sat⟩
  · simp only [mem_independentSubdivision_iff, indReduction_eq, hvb, ↓reduceIte]
    exact ⟨indSubdivision_valid hv, (lemma_ind_all_faces hv).mp sampleTwoClauseRP3SAT_sat⟩
  · rintro ⟨_, F', hsub, _, hcard⟩
    dsimp only at hcard
    have := hcard1 F' (fun f hf => (hsub hf).1); omega
  · rintro ⟨_, F', hsub, _, hcard⟩
    dsimp only at hcard
    have := hcard1 F' hsub; omega

theorem witness_dominating_yes_and_no :
    domReduction false sampleTwoClauseRP3SAT ∈ DominatingSubdivisionRect ∧
    domReduction true sampleTwoClauseRP3SAT ∈ DominatingSubdivision ∧
    (⟨unitSquareSegs, 0⟩ : SubdivisionTargetInstance) ∉ DominatingSubdivisionRect ∧
    (⟨unitSquareSegs, 0⟩ : SubdivisionTargetInstance) ∉ DominatingSubdivision := by
  have hv := sampleTwoClauseRP3SAT_valid
  have hvb : isValidRP3SATBool sampleTwoClauseRP3SAT = true :=
    (isValidRP3SATBool_eq_true_iff _).mpr hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mem_dominatingSubdivisionRect_iff, domReduction_eq, hvb, ↓reduceIte]
    exact ⟨domSubdivision_valid false hv, (lemma_dom_np_hard hv).mp sampleTwoClauseRP3SAT_sat⟩
  · simp only [mem_dominatingSubdivision_iff, domReduction_eq, hvb, ↓reduceIte]
    exact ⟨domSubdivision_valid true hv, (lemma_dom_all_faces hv).mp sampleTwoClauseRP3SAT_sat⟩
  · rintro ⟨_, D, _, hdom, hcard⟩
    have hD0 : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    obtain ⟨g, hg, _⟩ := hdom _ unitSquare_mem_rectFaces
    simp [hD0] at hg
  · rintro ⟨_, D, _, hdom, hcard⟩
    have hD0 : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    obtain ⟨g, hg, _⟩ := hdom _ unitSquare_mem_rectFaces.1
    simp [hD0] at hg

/-- Concrete `m = 1` witness for Lemma 4 and Modified Lemma 4: both standalone variable gadgets
admit two distinct 4-face optimal dominating sets. -/
theorem witness_dom_var_gadgets :
    (domStandaloneD1 false 1).card = 4 ∧ (domStandaloneD2 false 1).card = 4 ∧
    domStandaloneD1 false 1 ≠ domStandaloneD2 false 1 ∧
    (domStandaloneD1 true 1).card = 4 ∧ (domStandaloneD2 true 1).card = 4 ∧
    domStandaloneD1 true 1 ≠ domStandaloneD2 true 1 := by
  have h1 := lemma_dom_var_gadget (m := 1) le_rfl
  have h2 := lemma_dom_mod_var_gadget (m := 1) le_rfl
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h2.1, h2.2.1, h2.2.2.1⟩

end Papers.arxiv_1809_07214
