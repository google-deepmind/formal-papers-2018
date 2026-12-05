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

public import Papers.arxiv_1809_07214.StabbingHardnessPoints

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Completeness for All Bounded Rectilinear Faces in `Stabbing-Subdivision`

Proves `stab_complete_all_faces`: every satisfying assignment of a valid `RP3SAT` instance induces
a stabbing set of cardinality at most `n(4m + 2)` covering every bounded rectilinear face (variable,
clause, and outer faces) of `stabSubdivision φ`.
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Cslib.Complexity Turing.MultiTapeTM

private def IsStabVarRect (φ : RP3SATInstance) (f : Set (ℝ × ℝ)) : Prop :=
  ∃ i < φ.numVars,
    f = intRect (stabX0 φ.clauses.length i) (stabX0 φ.clauses.length i + 1) 0 3 ∨
    f = intRect (stabX0 φ.clauses.length i + 4 * φ.clauses.length + 2)
      (stabX0 φ.clauses.length i + 4 * φ.clauses.length + 3) 0 3 ∨
    f = intRect (stabX0 φ.clauses.length i + 1)
      (stabX0 φ.clauses.length i + 4 * φ.clauses.length + 2) 1 2 ∨
    (∃ j < 4 * φ.clauses.length + 1,
      f = intRect (stabX0 φ.clauses.length i + 1 + (j : ℤ))
        (stabX0 φ.clauses.length i + 2 + (j : ℤ)) 2 (stabTopHeight φ i j)) ∨
    (∃ j < 4 * φ.clauses.length + 1,
      f = intRect (stabX0 φ.clauses.length i + 1 + (j : ℤ))
        (stabX0 φ.clauses.length i + 2 + (j : ℤ)) (stabBotDepth φ i j) 1)

private lemma stab_outer_not_var {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {hxpos : 0 < xCount (stabSubdivision φ)} {hypos : 0 < yCount (stabSubdivision φ)}
    {C : (gridGraph (stabSubdivision φ)).ConnectedComponent}
    (hCne : C ≠ (gridGraph (stabSubdivision φ)).connectedComponentMk none)
    (hvar_f : ¬ IsStabVarRect φ (closure (compRegion (stabSubdivision φ) hxpos hypos C))) :
    ∀ i < φ.numVars, ∀ cell : GridCell (stabSubdivision φ), some cell ∈ C.supp →
      (xInt (stabSubdivision φ) (cell.1.1 + 1) ≤ stabX0 φ.clauses.length i ∨
        stabX0 φ.clauses.length i + 4 * φ.clauses.length + 3 ≤
          xInt (stabSubdivision φ) cell.1.1 ∨
        yInt (stabSubdivision φ) (cell.2.1 + 1) ≤ 0 ∨
        3 ≤ yInt (stabSubdivision φ) cell.2.1) ∧
      (∀ j < 4 * φ.clauses.length + 1,
        xInt (stabSubdivision φ) (cell.1.1 + 1) ≤ stabX0 φ.clauses.length i + 1 + (j : ℤ) ∨
        stabX0 φ.clauses.length i + 2 + (j : ℤ) ≤ xInt (stabSubdivision φ) cell.1.1 ∨
        yInt (stabSubdivision φ) (cell.2.1 + 1) ≤ 2 ∨
        stabTopHeight φ i j ≤ yInt (stabSubdivision φ) cell.2.1) ∧
      (∀ j < 4 * φ.clauses.length + 1,
        xInt (stabSubdivision φ) (cell.1.1 + 1) ≤ stabX0 φ.clauses.length i + 1 + (j : ℤ) ∨
        stabX0 φ.clauses.length i + 2 + (j : ℤ) ≤ xInt (stabSubdivision φ) cell.1.1 ∨
        yInt (stabSubdivision φ) (cell.2.1 + 1) ≤ stabBotDepth φ i j ∨
        1 ≤ yInt (stabSubdivision φ) cell.2.1) := by
  have hsval := stabSubdivision_valid hval
  intro i hi cell hcell
  have hne_R1 : closure (compRegion (stabSubdivision φ) hxpos hypos C) ≠
      intRect (stabX0 φ.clauses.length i) (stabX0 φ.clauses.length i + 1) 0 3 :=
    fun h => hvar_f ⟨i, hi, Or.inl h⟩
  have hne_R3 : closure (compRegion (stabSubdivision φ) hxpos hypos C) ≠
      intRect (stabX0 φ.clauses.length i + 4 * φ.clauses.length + 2)
        (stabX0 φ.clauses.length i + 4 * φ.clauses.length + 3) 0 3 :=
    fun h => hvar_f ⟨i, hi, Or.inr (Or.inl h)⟩
  have hne_R5 : closure (compRegion (stabSubdivision φ) hxpos hypos C) ≠
      intRect (stabX0 φ.clauses.length i + 1)
        (stabX0 φ.clauses.length i + 4 * φ.clauses.length + 2) 1 2 :=
    fun h => hvar_f ⟨i, hi, Or.inr (Or.inr (Or.inl h))⟩
  have hout_top : ∀ j < 4 * φ.clauses.length + 1,
      xInt (stabSubdivision φ) (cell.1.1 + 1) ≤ stabX0 φ.clauses.length i + 1 + (j : ℤ) ∨
      stabX0 φ.clauses.length i + 2 + (j : ℤ) ≤ xInt (stabSubdivision φ) cell.1.1 ∨
      yInt (stabSubdivision φ) (cell.2.1 + 1) ≤ 2 ∨
      stabTopHeight φ i j ≤ yInt (stabSubdivision φ) cell.2.1 := by
    intro j hj
    have hHge := stabTopHeight_ge_three hval i j
    have hHy : stabTopHeight φ i j ∈ yCoords (stabSubdivision φ) := by
      rw [mem_yCoords_iff]
      refine ⟨hSeg (stabX0 φ.clauses.length i + 1 + (j : ℤ))
        (stabX0 φ.clauses.length i + 2 + (j : ℤ)) (stabTopHeight φ i j), ?_, Or.inl rfl⟩
      apply mem_stabSubdivision_of_var hi
      simp only [stabVarSegs_eq]; apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by simp⟩
    exact cell_outside_intRect_of_ne hsval hxpos hypos hCne (by omega) (by omega)
      (stab_x_mem_xCoords hval hi (by omega)) (stab_x_mem_xCoords hval hi (by omega))
      (stab_y0123_mem_yCoords hval (Or.inr (Or.inr (Or.inl rfl)))) hHy
      (stabTopRect_open_mem hval hi hj)
      (fun h => hvar_f ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, h⟩)))⟩) hcell
  have hout_bot : ∀ j < 4 * φ.clauses.length + 1,
      xInt (stabSubdivision φ) (cell.1.1 + 1) ≤ stabX0 φ.clauses.length i + 1 + (j : ℤ) ∨
      stabX0 φ.clauses.length i + 2 + (j : ℤ) ≤ xInt (stabSubdivision φ) cell.1.1 ∨
      yInt (stabSubdivision φ) (cell.2.1 + 1) ≤ stabBotDepth φ i j ∨
      1 ≤ yInt (stabSubdivision φ) cell.2.1 := by
    intro j hj
    have hDle := stabBotDepth_le_zero hval i j
    have hDy : stabBotDepth φ i j ∈ yCoords (stabSubdivision φ) := by
      rw [mem_yCoords_iff]
      refine ⟨hSeg (stabX0 φ.clauses.length i + 1 + (j : ℤ))
        (stabX0 φ.clauses.length i + 2 + (j : ℤ)) (stabBotDepth φ i j), ?_, Or.inl rfl⟩
      apply mem_stabSubdivision_of_var hi
      simp only [stabVarSegs_eq]; apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by simp⟩
    exact cell_outside_intRect_of_ne hsval hxpos hypos hCne (by omega) (by omega)
      (stab_x_mem_xCoords hval hi (by omega)) (stab_x_mem_xCoords hval hi (by omega))
      hDy (stab_y0123_mem_yCoords hval (Or.inr (Or.inl rfl)))
      (stabBotRect_open_mem hval hi hj)
      (fun h => hvar_f ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, h⟩)))⟩) hcell
  refine ⟨?_, hout_top, hout_bot⟩
  have hout1 := cell_outside_intRect_of_ne hsval hxpos hypos hCne (by omega) (by omega)
    (stab_x_mem_xCoords hval hi (by omega)) (stab_x_mem_xCoords hval hi (by omega))
    (stab_y0123_mem_yCoords hval (Or.inl rfl))
    (stab_y0123_mem_yCoords hval (Or.inr (Or.inr (Or.inr rfl))))
    (stabR1_open_mem hval hi) hne_R1 hcell
  have hout3 := cell_outside_intRect_of_ne hsval hxpos hypos hCne (by omega) (by omega)
    (stab_x_mem_xCoords hval hi (by omega)) (stab_x_mem_xCoords hval hi (by omega))
    (stab_y0123_mem_yCoords hval (Or.inl rfl))
    (stab_y0123_mem_yCoords hval (Or.inr (Or.inr (Or.inr rfl))))
    (stabR3_open_mem hval hi) hne_R3 hcell
  have hout5 := cell_outside_intRect_of_ne hsval hxpos hypos hCne (by omega) (by omega)
    (stab_x_mem_xCoords hval hi (by omega)) (stab_x_mem_xCoords hval hi (by omega))
    (stab_y0123_mem_yCoords hval (Or.inr (Or.inl rfl)))
    (stab_y0123_mem_yCoords hval (Or.inr (Or.inr (Or.inl rfl))))
    (stabR5_open_mem hval hi) hne_R5 hcell
  by_contra hinside
  push Not at hinside
  have hxc := xInt_lt_xInt_succ cell
  have hyc := yInt_lt_yInt_succ cell
  have hy1_nb := mem_pairwise_not_between (yCoords_pairwise_lt (stabSubdivision φ))
    (fin_y_succ_lt cell.2) (stab_y0123_mem_yCoords hval (Or.inr (Or.inl rfl)))
  have hy2_nb := mem_pairwise_not_between (yCoords_pairwise_lt (stabSubdivision φ))
    (fin_y_succ_lt cell.2) (stab_y0123_mem_yCoords hval (Or.inr (Or.inr (Or.inl rfl))))
  have hy0_nb := mem_pairwise_not_between (yCoords_pairwise_lt (stabSubdivision φ))
    (fin_y_succ_lt cell.2) (stab_y0123_mem_yCoords hval (Or.inl rfl))
  have hy3_nb := mem_pairwise_not_between (yCoords_pairwise_lt (stabSubdivision φ))
    (fin_y_succ_lt cell.2) (stab_y0123_mem_yCoords hval (Or.inr (Or.inr (Or.inr rfl))))
  have hx1_nb := mem_pairwise_not_between (xCoords_pairwise_lt (stabSubdivision φ))
    (fin_x_succ_lt cell.1)
    (stab_x_mem_xCoords hval hi (x := stabX0 φ.clauses.length i + 1) (by omega))
  have hx42_nb := mem_pairwise_not_between (xCoords_pairwise_lt (stabSubdivision φ))
    (fin_x_succ_lt cell.1)
    (stab_x_mem_xCoords hval hi
      (x := stabX0 φ.clauses.length i + 4 * φ.clauses.length + 2) (by omega))
  have hmidx : stabX0 φ.clauses.length i + 1 ≤ xInt (stabSubdivision φ) cell.1.1 ∧
      xInt (stabSubdivision φ) (cell.1.1 + 1) ≤
        stabX0 φ.clauses.length i + 4 * φ.clauses.length + 2 := by
    simp only [xInt_eq, yInt_eq] at hxc hyc hinside hout1 hout3 hout5 ⊢
    rcases hx1_nb with _ | _ <;> rcases hx42_nb with _ | _ <;> omega
  let j : ℕ := (xInt (stabSubdivision φ) cell.1.1 - stabX0 φ.clauses.length i - 1).toNat
  have hj : j < 4 * φ.clauses.length + 1 := by omega
  have hxj1 : stabX0 φ.clauses.length i + 1 + (j : ℤ) ≤ xInt (stabSubdivision φ) cell.1.1 := by
    omega
  have hxj2_nb := mem_pairwise_not_between (xCoords_pairwise_lt (stabSubdivision φ))
    (fin_x_succ_lt cell.1)
    (stab_x_mem_xCoords hval hi (x := stabX0 φ.clauses.length i + 2 + (j : ℤ)) (by omega))
  have hxj2 : xInt (stabSubdivision φ) (cell.1.1 + 1) ≤
      stabX0 φ.clauses.length i + 2 + (j : ℤ) := by
    simp only [xInt_eq, j] at hxc hxj1 hxj2_nb ⊢; rcases hxj2_nb with _ | _ <;> omega
  have ht := hout_top j hj
  have hb := hout_bot j hj
  have hHt := stabTopHeight_ge_three hval i j
  have hDb := stabBotDepth_le_zero hval i j
  simp only [xInt_eq, yInt_eq, j] at hxc hyc hinside hout5 hmidx hxj1 hxj2 ht hb hHt hDb
  rcases hy0_nb with _ | _ <;> rcases hy1_nb with _ | _ <;>
    rcases hy2_nb with _ | _ <;> rcases hy3_nb with _ | _ <;> omega

private lemma stab_outer_not_cls {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {hxpos : 0 < xCount (stabSubdivision φ)} {hypos : 0 < yCount (stabSubdivision φ)}
    {C : (gridGraph (stabSubdivision φ)).ConnectedComponent}
    (hCne : C ≠ (gridGraph (stabSubdivision φ)).connectedComponentMk none)
    (hcls_f : ¬ ∃ c ∈ φ.clauses,
      closure (compRegion (stabSubdivision φ) hxpos hypos C) = stabClauseRect φ c) :
    ∀ c ∈ φ.clauses, ∀ cell : GridCell (stabSubdivision φ), some cell ∈ C.supp →
      (c.side = true →
        xInt (stabSubdivision φ) (cell.1.1 + 1) ≤ stabClauseXL φ c ∨
        stabClauseXR φ c ≤ xInt (stabSubdivision φ) cell.1.1 ∨
        yInt (stabSubdivision φ) (cell.2.1 + 1) ≤ 3 + 2 * (c.height : ℤ) ∨
        4 + 2 * (c.height : ℤ) ≤ yInt (stabSubdivision φ) cell.2.1) ∧
      (c.side = false →
        xInt (stabSubdivision φ) (cell.1.1 + 1) ≤ stabClauseXL φ c ∨
        stabClauseXR φ c ≤ xInt (stabSubdivision φ) cell.1.1 ∨
        yInt (stabSubdivision φ) (cell.2.1 + 1) ≤ -2 * (c.height : ℤ) - 1 ∨
        -2 * (c.height : ℤ) ≤ yInt (stabSubdivision φ) cell.2.1) := by
  have hsval := stabSubdivision_valid hval
  intro c hc cell hcell
  have hxlt := stabClauseXL_lt_XR hval hc
  have hne_c : closure (compRegion (stabSubdivision φ) hxpos hypos C) ≠ stabClauseRect φ c :=
    fun h => hcls_f ⟨c, hc, h⟩
  have hopen := stabClauseRect_open_mem hval hc
  constructor
  · intro hcs
    have hxL : stabClauseXL φ c ∈ xCoords (stabSubdivision φ) := (mem_xCoords_iff _ _).mpr
      ⟨hSeg (stabClauseXL φ c) (stabClauseXR φ c) (3 + 2 * (c.height : ℤ)),
        mem_stabSubdivision_of_clause hc (by simp [stabClauseSegs_eq, hcs, mem_rectSegs_iff]),
          Or.inl rfl⟩
    have hxR : stabClauseXR φ c ∈ xCoords (stabSubdivision φ) := (mem_xCoords_iff _ _).mpr
      ⟨hSeg (stabClauseXL φ c) (stabClauseXR φ c) (3 + 2 * (c.height : ℤ)),
        mem_stabSubdivision_of_clause hc (by simp [stabClauseSegs_eq, hcs, mem_rectSegs_iff]),
          Or.inr rfl⟩
    have hyB : 3 + 2 * (c.height : ℤ) ∈ yCoords (stabSubdivision φ) := (mem_yCoords_iff _ _).mpr
      ⟨hSeg (stabClauseXL φ c) (stabClauseXR φ c) (3 + 2 * (c.height : ℤ)),
        mem_stabSubdivision_of_clause hc (by simp [stabClauseSegs_eq, hcs, mem_rectSegs_iff]),
          Or.inl rfl⟩
    have hyT : 4 + 2 * (c.height : ℤ) ∈ yCoords (stabSubdivision φ) := (mem_yCoords_iff _ _).mpr
      ⟨hSeg (stabClauseXL φ c) (stabClauseXR φ c) (4 + 2 * (c.height : ℤ)),
        mem_stabSubdivision_of_clause hc (by simp [stabClauseSegs_eq, hcs, mem_rectSegs_iff]),
          Or.inl rfl⟩
    simp only [stabClauseOpenRect_eq] at hopen; simp only [stabClauseRect_eq] at hne_c
    simp only [hcs, ↓reduceIte] at hopen hne_c
    exact cell_outside_intRect_of_ne hsval hxpos hypos hCne hxlt (by omega)
      hxL hxR hyB hyT hopen hne_c hcell
  · intro hcs
    have hxL : stabClauseXL φ c ∈ xCoords (stabSubdivision φ) := (mem_xCoords_iff _ _).mpr
      ⟨hSeg (stabClauseXL φ c) (stabClauseXR φ c) (-2 * (c.height : ℤ) - 1),
        mem_stabSubdivision_of_clause hc (by simp [stabClauseSegs_eq, hcs, mem_rectSegs_iff]),
          Or.inl rfl⟩
    have hxR : stabClauseXR φ c ∈ xCoords (stabSubdivision φ) := (mem_xCoords_iff _ _).mpr
      ⟨hSeg (stabClauseXL φ c) (stabClauseXR φ c) (-2 * (c.height : ℤ) - 1),
        mem_stabSubdivision_of_clause hc (by simp [stabClauseSegs_eq, hcs, mem_rectSegs_iff]),
          Or.inr rfl⟩
    have hyB : -2 * (c.height : ℤ) - 1 ∈ yCoords (stabSubdivision φ) := (mem_yCoords_iff _ _).mpr
      ⟨hSeg (stabClauseXL φ c) (stabClauseXR φ c) (-2 * (c.height : ℤ) - 1),
        mem_stabSubdivision_of_clause hc (by simp [stabClauseSegs_eq, hcs, mem_rectSegs_iff]),
          Or.inl rfl⟩
    have hyT : -2 * (c.height : ℤ) ∈ yCoords (stabSubdivision φ) := (mem_yCoords_iff _ _).mpr
      ⟨hSeg (stabClauseXL φ c) (stabClauseXR φ c) (-2 * (c.height : ℤ)),
        mem_stabSubdivision_of_clause hc (by simp [stabClauseSegs_eq, hcs, mem_rectSegs_iff]),
          Or.inl rfl⟩
    simp only [stabClauseOpenRect_eq] at hopen; simp only [stabClauseRect_eq] at hne_c
    simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hopen hne_c
    exact cell_outside_intRect_of_ne hsval hxpos hypos hCne hxlt (by omega)
      hxL hxR hyB hyT hopen hne_c hcell

private lemma stab_outer_top_stabbed {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) (σ : ℕ → Bool)
    {hxpos : 0 < xCount (stabSubdivision φ)} {hypos : 0 < yCount (stabSubdivision φ)}
    {C : (gridGraph (stabSubdivision φ)).ConnectedComponent}
    (hCne : C ≠ (gridGraph (stabSubdivision φ)).connectedComponentMk none)
    (hvar_f : ¬ IsStabVarRect φ (closure (compRegion (stabSubdivision φ) hxpos hypos C)))
    (hcls_f : ¬ ∃ c ∈ φ.clauses,
      closure (compRegion (stabSubdivision φ) hxpos hypos C) = stabClauseRect φ c)
    (hStop : ∃ cell : GridCell (stabSubdivision φ),
      some cell ∈ C.supp ∧ 3 ≤ yInt (stabSubdivision φ) cell.2.1) :
    ∃ p ∈ (Finset.range φ.numVars).biUnion (stabVarPoints φ hval σ),
      p ∈ closure (compRegion (stabSubdivision φ) hxpos hypos C) := by
  classical
  have hsval := stabSubdivision_valid hval
  have hnot_var := stab_outer_not_var hval hCne hvar_f
  have hnot_cls := stab_outer_not_cls hval hCne hcls_f
  let segs := stabSubdivision φ
  let Stop : Finset (GridCell segs) :=
    Finset.univ.filter fun cell => some cell ∈ C.supp ∧ 3 ≤ yInt segs cell.2.1
  have hStop' : Stop.Nonempty := by
    obtain ⟨cell0, h1, h2⟩ := hStop
    exact ⟨cell0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  obtain ⟨c0, hc0S, hminRow⟩ := Stop.exists_min_image (fun c => c.2.1) hStop'
  let Rtop := Stop.filter fun c => c.2 = c0.2
  obtain ⟨cell, hcellR, hminCol⟩ := Rtop.exists_min_image (fun c => c.1.1)
    ⟨c0, Finset.mem_filter.mpr ⟨hc0S, rfl⟩⟩
  have hcellS : cell ∈ Stop := (Finset.mem_filter.mp hcellR).1
  have hcell_row : cell.2 = c0.2 := (Finset.mem_filter.mp hcellR).2
  have hcell_supp : some cell ∈ C.supp := (Finset.mem_filter.mp hcellS).2.1
  have hcell_yge : 3 ≤ yInt segs cell.2.1 := (Finset.mem_filter.mp hcellS).2.2
  have hv : vWall segs cell.1.1 cell.2.1 = true := by
    by_contra hne
    have hfalse : vWall segs cell.1.1 cell.2.1 = false := by
      cases h : vWall segs cell.1.1 cell.2.1 <;> simp_all
    by_cases hi0 : cell.1.1 = 0
    · have hadj : (gridGraph segs).Adj (some cell) none := by
        rw [gridGraph_adj_iff]
        exact ⟨by simp, Or.inl (Or.inl ⟨hi0, hi0 ▸ hfalse⟩)⟩
      exact hCne (((C.mem_supp_iff (some cell)).mp hcell_supp).symm.trans
        (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable))
    · let cell' : GridCell segs := (⟨cell.1.1 - 1, by omega⟩, cell.2)
      have hstep : gridStep segs (some cell') (some cell) := by
        left; refine ⟨by dsimp [cell']; omega, rfl, ?_⟩
        simpa [cell', show cell.1.1 - 1 + 1 = cell.1.1 by omega] using hfalse
      have hadj : (gridGraph segs).Adj (some cell) (some cell') := by
        rw [gridGraph_adj_iff]
        refine ⟨fun heq => ?_, Or.inr hstep⟩
        have := congrArg (fun o => o.map (fun x => x.1.1)) heq
        simp only [Option.map_some, Option.some.injEq, cell'] at this; omega
      have hsupp' : some cell' ∈ C.supp := by
        rw [C.mem_supp_iff]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans
          ((C.mem_supp_iff (some cell)).mp hcell_supp)
      have hmemR' : cell' ∈ Rtop := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp', hcell_yge⟩, hcell_row⟩
      have hle := hminCol cell' hmemR'
      dsimp [cell'] at hle; omega
  have hy_eq3 : yInt segs cell.2.1 = 3 := by
    by_contra hne3
    have hy_gt3 : 3 < yInt segs cell.2.1 := by omega
    have hh : hWall segs cell.1.1 cell.2.1 = true := by
      by_contra hnh
      have hfalse : hWall segs cell.1.1 cell.2.1 = false := by
        cases h : hWall segs cell.1.1 cell.2.1 <;> simp_all
      by_cases hj0 : cell.2.1 = 0
      · have hadj : (gridGraph segs).Adj (some cell) none := by
          rw [gridGraph_adj_iff]
          exact ⟨by simp, Or.inl (Or.inr (Or.inr (Or.inl ⟨hj0, hj0 ▸ hfalse⟩)))⟩
        exact hCne (((C.mem_supp_iff (some cell)).mp hcell_supp).symm.trans
          (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable))
      · let cell' : GridCell segs := (cell.1, ⟨cell.2.1 - 1, by omega⟩)
        have hstep : gridStep segs (some cell') (some cell) := by
          right; refine ⟨by dsimp [cell']; omega, rfl, ?_⟩
          simpa [cell', show cell.2.1 - 1 + 1 = cell.2.1 by omega] using hfalse
        have hadj : (gridGraph segs).Adj (some cell) (some cell') := by
          rw [gridGraph_adj_iff]
          refine ⟨fun heq => ?_, Or.inr hstep⟩
          have := congrArg (fun o => o.map (fun x => x.2.1)) heq
          simp only [Option.map_some, Option.some.injEq, cell'] at this; omega
        have hsupp' : some cell' ∈ C.supp := by
          rw [C.mem_supp_iff]
          exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans
            ((C.mem_supp_iff (some cell)).mp hcell_supp)
        have hy3' : 3 ≤ yInt segs cell'.2.1 := by
          have hnb := mem_pairwise_not_between (yCoords_pairwise_lt segs)
            (show cell'.2.1 + 1 < (yCoords segs).length by
              have := fin_y_succ_lt cell.2; dsimp [cell']; omega)
            (stab_y0123_mem_yCoords hval (Or.inr (Or.inr (Or.inr rfl))))
          have hsucc : cell'.2.1 + 1 = cell.2.1 := by dsimp [cell']; omega
          rw [hsucc] at hnb
          simp only [yInt_eq] at hy_gt3 ⊢; rcases hnb with h | h <;> omega
        have hmemS' : cell' ∈ Stop := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hsupp', hy3'⟩
        have hle := hminRow cell' hmemS'
        rw [← hcell_row] at hle; dsimp [cell'] at hle; omega
    obtain ⟨sh, hsh_mem, hsh_h, hsh_y, hsh_lo, hsh_hi⟩ := exists_seg_of_hWall hh
    obtain ⟨sv, hsv_mem, hsv_v, hsv_x, hsv_lo, hsv_hi⟩ := exists_seg_of_vWall hv
    have hyc := yInt_lt_yInt_succ cell
    have hxc := xInt_lt_xInt_succ cell
    have hcls_top : ∃ c₁ ∈ φ.clauses, c₁.side = true ∧
        stabClauseXL φ c₁ ≤ xInt segs cell.1.1 ∧
        xInt segs (cell.1.1 + 1) ≤ stabClauseXR φ c₁ ∧
        (yInt segs cell.2.1 = 3 + 2 * (c₁.height : ℤ) ∨
          yInt segs cell.2.1 = 4 + 2 * (c₁.height : ℤ)) := by
      dsimp only [segs] at hsh_mem; rw [stabSubdivision_eq] at hsh_mem
      rcases List.mem_append.mp hsh_mem with hvar | hcls
      · obtain ⟨i', hi', hs_i⟩ := List.mem_flatMap.mp hvar
        rw [List.mem_range] at hi'
        simp only [stabVarSegs_eq] at hs_i
        rcases List.mem_append.mp hs_i with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [hSeg_eq, vSeg_eq] at hsh_h hsh_y <;> omega
          · obtain ⟨j', hj', hs_j⟩ := List.mem_flatMap.mp h2
            rw [List.mem_range] at hj'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_j
            rcases hs_j with rfl | rfl
            · simp only [hSeg_eq] at hsh_y hsh_lo hsh_hi
              rcases stabTopHeight_cases hval i' j' with h3 | ⟨c₁, hc₁, hm₁, hH₁⟩
              · omega
              · obtain ⟨hs₁, ht₁, hj₁, hpos₁, hneg₁⟩ := stabTopMatch_port_eq hm₁
                have hpr₁ := portRank_lt_length hval hc₁ i'
                have hv₁ := hval.2.2.2.1 c₁ hc₁
                have htouch' : i' = c₁.v1 ∨ i' = c₁.v2 ∨ i' = c₁.v3 := by
                  simp only [clauseTouches_eq, Bool.or_eq_true, decide_eq_true_eq] at ht₁
                  rcases ht₁ with (h1 | h2) | h3
                  · exact Or.inl h1.symm
                  · exact Or.inr (Or.inl h2.symm)
                  · exact Or.inr (Or.inr h3.symm)
                have hxL_le : stabClauseXL φ c₁ ≤ stabX0 φ.clauses.length i' + 1 + (j' : ℤ) := by
                  rcases htouch' with rfl | rfl | rfl
                  · simp only [stabClauseXL_eq, stabLegLeft_eq]
                    cases hp1 : c₁.p1
                    · have := hneg₁ (by rw [clausePol_v1]; exact hp1)
                      simp [hs₁]; omega
                    · have := hpos₁ (by rw [clausePol_v1]; exact hp1)
                      simp [hs₁]; omega
                  · have := stabX0_lt_of_lt (m := φ.clauses.length) hv₁.1
                    have := portRank_lt_length hval hc₁ c₁.v1
                    simp only [stabClauseXL_eq, stabLegLeft_eq]; split_ifs <;> omega
                  · have := stabX0_lt_of_lt (m := φ.clauses.length) (lt_trans hv₁.1 hv₁.2.1)
                    have := portRank_lt_length hval hc₁ c₁.v1
                    simp only [stabClauseXL_eq, stabLegLeft_eq]; split_ifs <;> omega
                have hxR_ge : stabX0 φ.clauses.length i' + 2 + (j' : ℤ) ≤ stabClauseXR φ c₁ := by
                  rcases htouch' with rfl | rfl | rfl
                  · have := stabX0_lt_of_lt (m := φ.clauses.length) (lt_trans hv₁.1 hv₁.2.1)
                    simp only [stabClauseXR_eq, stabLegRight_eq,
                      stabLegLeft_eq]; split_ifs <;> omega
                  · have := stabX0_lt_of_lt (m := φ.clauses.length) hv₁.2.1
                    simp only [stabClauseXR_eq, stabLegRight_eq,
                      stabLegLeft_eq]; split_ifs <;> omega
                  · simp only [stabClauseXR_eq, stabLegRight_eq, stabLegLeft_eq]
                    cases hp3 : c₁.p3
                    · have := hneg₁ (by rw [clausePol_v3 hv₁.1 hv₁.2.1]; exact hp3)
                      simp [hs₁]; omega
                    · have := hpos₁ (by rw [clausePol_v3 hv₁.1 hv₁.2.1]; exact hp3)
                      simp [hs₁]; omega
                refine ⟨c₁, hc₁, hs₁, ?_, ?_, Or.inl (by omega)⟩
                · have : min (stabX0 φ.clauses.length i' + 1 + (j' : ℤ))
                      (stabX0 φ.clauses.length i' + 2 + (j' : ℤ)) =
                      stabX0 φ.clauses.length i' + 1 + (j' : ℤ) := min_eq_left (by omega)
                  omega
                · have : max (stabX0 φ.clauses.length i' + 1 + (j' : ℤ))
                      (stabX0 φ.clauses.length i' + 2 + (j' : ℤ)) =
                      stabX0 φ.clauses.length i' + 2 + (j' : ℤ) := max_eq_right (by omega)
                  omega
            · have := stabBotDepth_le_zero hval i' j'
              simp only [hSeg_eq] at hsh_y; omega
        · obtain ⟨t, _, hs_t⟩ := List.mem_flatMap.mp h3
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
          rcases hs_t with rfl | rfl
          · have := stabTopHeight_ge_three hval i' t; simp only [vSeg_eq] at hsh_h; omega
          · have := stabBotDepth_le_zero hval i' t; simp only [vSeg_eq] at hsh_h; omega
      · obtain ⟨c₁, hc₁, hs_c⟩ := List.mem_flatMap.mp hcls
        have hxlt₁ := stabClauseXL_lt_XR hval hc₁
        have hh₁ := (hval.2.2.2.1 c₁ hc₁).2.2.2
        simp only [stabClauseSegs_eq] at hs_c
        cases hcs₁ : c₁.side
        · simp only [hcs₁, Bool.false_eq_true, ↓reduceIte, mem_rectSegs_iff] at hs_c
          rcases hs_c with rfl | rfl | rfl | rfl <;>
            simp only [hSeg_eq, vSeg_eq] at hsh_h hsh_y <;> omega
        · simp only [hcs₁, ↓reduceIte, mem_rectSegs_iff] at hs_c
          rcases hs_c with rfl | rfl | rfl | rfl
          · simp only [hSeg_eq, min_eq_left hxlt₁.le,
              max_eq_right hxlt₁.le] at hsh_y hsh_lo hsh_hi
            exact ⟨c₁, hc₁, hcs₁, hsh_lo, hsh_hi, Or.inl hsh_y.symm⟩
          · simp only [hSeg_eq, min_eq_left hxlt₁.le,
              max_eq_right hxlt₁.le] at hsh_y hsh_lo hsh_hi
            exact ⟨c₁, hc₁, hcs₁, hsh_lo, hsh_hi, Or.inr hsh_y.symm⟩
          · simp only [vSeg_eq] at hsh_h; omega
          · simp only [vSeg_eq] at hsh_h; omega
    obtain ⟨c₁, hc₁, hcs₁, hcxL, hcxR, hcy⟩ := hcls_top
    rcases hcy with hcyB | hcyT
    · have hyT_mem : 4 + 2 * (c₁.height : ℤ) ∈ yCoords segs := (mem_yCoords_iff segs _).mpr
        ⟨hSeg (stabClauseXL φ c₁) (stabClauseXR φ c₁) (4 + 2 * (c₁.height : ℤ)),
          mem_stabSubdivision_of_clause hc₁ (by simp [stabClauseSegs_eq, hcs₁, mem_rectSegs_iff]),
          Or.inl rfl⟩
      have hnb := mem_pairwise_not_between (yCoords_pairwise_lt segs)
        (fin_y_succ_lt cell.2) hyT_mem
      have hout := (hnot_cls c₁ hc₁ cell hcell_supp).1 hcs₁
      simp only [xInt_eq, yInt_eq, segs] at hxc hyc hcxL hcxR hcyB hout hnb
      rcases hnb with _ | _ <;> omega
    · dsimp only [segs] at hsv_mem; rw [stabSubdivision_eq] at hsv_mem
      rcases List.mem_append.mp hsv_mem with hvar | hcls
      · obtain ⟨i', hi', hs_i⟩ := List.mem_flatMap.mp hvar
        rw [List.mem_range] at hi'
        simp only [stabVarSegs_eq] at hs_i
        rcases List.mem_append.mp hs_i with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            have := (hval.2.2.2.1 c₁ hc₁).2.2.2
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [hSeg_eq, vSeg_eq] at hsv_v hsv_hi <;> omega
          · obtain ⟨j', _, hs_j⟩ := List.mem_flatMap.mp h2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_j
            rcases hs_j with rfl | rfl <;> (simp only [hSeg_eq] at hsv_v; omega)
        · obtain ⟨t, ht, hs_t⟩ := List.mem_flatMap.mp h3
          rw [List.mem_range] at ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
          rcases hs_t with rfl | rfl
          · simp only [vSeg_eq] at hsv_x hsv_hi
            have hge_top : 4 + 2 * (c₁.height : ℤ) <
                max (stabTopHeight φ i' t) (stabTopHeight φ i' (t + 1)) := by
              have h1 := stabTopHeight_ge_three hval i' t
              have hmax : max (2 : ℤ)
                  (max (stabTopHeight φ i' t) (stabTopHeight φ i' (t + 1))) =
                  max (stabTopHeight φ i' t) (stabTopHeight φ i' (t + 1)) :=
                max_eq_right (by omega)
              omega
            have hj_ex : ∃ j', (j' = t ∨ j' = t + 1) ∧
                4 + 2 * (c₁.height : ℤ) < stabTopHeight φ i' j' := by
              rcases max_choice (stabTopHeight φ i' t) (stabTopHeight φ i' (t + 1)) with h | h
              · exact ⟨t, Or.inl rfl, by omega⟩
              · exact ⟨t + 1, Or.inr rfl, by omega⟩
            obtain ⟨j', hjt, hHgt⟩ := hj_ex
            rcases stabTopHeight_cases hval i' j' with h3 | ⟨c₂, hc₂, hm₂, hH₂⟩
            · have := (hval.2.2.2.1 c₁ hc₁).2.2.2; omega
            · obtain ⟨hs₂, ht₂, hj₂, _, _⟩ := stabTopMatch_port_eq hm₂
              have hhh : c₁.height < c₂.height := by omega
              have hstrict : stabX0 φ.clauses.length i' + 2 + (t : ℤ) < stabClauseXL φ c₁ ∨
                  stabClauseXR φ c₁ < stabX0 φ.clauses.length i' + 2 + (t : ℤ) := by
                have hpr1 := portRank_lt_length hval hc₁ c₁.v1
                have hpr3 := portRank_lt_length hval hc₁ c₁.v3
                have hpr2 := portRank_lt_length hval hc₂ i'
                rcases rp3_clause_nonCrossing_port hval hc₁ hc₂ (hcs₁.trans hs₂.symm)
                    hhh ht₂ with h | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | h
                · left; have := stabX0_lt_of_lt (m := φ.clauses.length) h
                  simp only [stabClauseXL_eq, stabLegLeft_eq]; split_ifs <;> omega
                · left; simp only [stabClauseXL_eq, stabLegLeft_eq]; split_ifs <;> omega
                · right; simp only [stabClauseXR_eq, stabLegRight_eq,
                  stabLegLeft_eq]; split_ifs <;> omega
                · right; have := stabX0_lt_of_lt (m := φ.clauses.length) h
                  simp only [stabClauseXR_eq, stabLegRight_eq, stabLegLeft_eq]; split_ifs <;> omega
              omega
          · have := stabBotDepth_le_zero hval i' t
            have := (hval.2.2.2.1 c₁ hc₁).2.2.2
            simp only [vSeg_eq] at hsv_hi; omega
      · obtain ⟨c₂, hc₂, hs_c⟩ := List.mem_flatMap.mp hcls
        have hxlt₂ := stabClauseXL_lt_XR hval hc₂
        have hh₂ := (hval.2.2.2.1 c₂ hc₂).2.2.2
        have hh₁ := (hval.2.2.2.1 c₁ hc₁).2.2.2
        simp only [stabClauseSegs_eq] at hs_c
        cases hcs₂ : c₂.side
        · simp only [hcs₂, Bool.false_eq_true, ↓reduceIte, mem_rectSegs_iff] at hs_c
          rcases hs_c with rfl | rfl | rfl | rfl <;>
            simp only [hSeg_eq, vSeg_eq] at hsv_v hsv_hi <;> omega
        · simp only [hcs₂, ↓reduceIte, mem_rectSegs_iff] at hs_c
          rcases hs_c with rfl | rfl | rfl | rfl
          · simp only [hSeg_eq] at hsv_v; omega
          · simp only [hSeg_eq] at hsv_v; omega
          · simp only [vSeg_eq, min_eq_left (show 3 + 2 * (c₂.height : ℤ) ≤
                4 + 2 * (c₂.height : ℤ) by omega),
              max_eq_right (show 3 + 2 * (c₂.height : ℤ) ≤
                4 + 2 * (c₂.height : ℤ) by omega)] at hsv_x hsv_lo hsv_hi
            omega
          · simp only [vSeg_eq, min_eq_left (show 3 + 2 * (c₂.height : ℤ) ≤
                4 + 2 * (c₂.height : ℤ) by omega),
              max_eq_right (show 3 + 2 * (c₂.height : ℤ) ≤
                4 + 2 * (c₂.height : ℤ) by omega)] at hsv_x hsv_lo hsv_hi
            omega
  obtain ⟨sv, hsv_mem, hsv_v, hsv_x, hsv_lo, hsv_hi⟩ := exists_seg_of_vWall hv
  have hyc := yInt_lt_yInt_succ cell
  have hxc := xInt_lt_xInt_succ cell
  dsimp only [segs] at hsv_mem; rw [stabSubdivision_eq] at hsv_mem
  rcases List.mem_append.mp hsv_mem with hvar | hcls
  · obtain ⟨i, hi, hs_i⟩ := List.mem_flatMap.mp hvar
    rw [List.mem_range] at hi
    simp only [stabVarSegs_eq] at hs_i
    rcases List.mem_append.mp hs_i with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [hSeg_eq, vSeg_eq] at hsv_v hsv_hi <;> omega
      · obtain ⟨j', _, hs_j⟩ := List.mem_flatMap.mp h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_j
        rcases hs_j with rfl | rfl <;> (simp only [hSeg_eq] at hsv_v; omega)
    · obtain ⟨t, ht, hs_t⟩ := List.mem_flatMap.mp h3
      rw [List.mem_range] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
      rcases hs_t with rfl | rfl
      · simp only [vSeg_eq] at hsv_x hsv_hi
        have hgt3 : 3 < max (stabTopHeight φ i t) (stabTopHeight φ i (t + 1)) := by
          have h1 := stabTopHeight_ge_three hval i t
          have hmax : max (2 : ℤ)
              (max (stabTopHeight φ i t) (stabTopHeight φ i (t + 1))) =
              max (stabTopHeight φ i t) (stabTopHeight φ i (t + 1)) :=
            max_eq_right (by omega)
          omega
        have hnext3 : stabTopHeight φ i (t + 1) = 3 := by
          by_contra hne3
          have hHge := stabTopHeight_ge_three hval i (t + 1)
          have hHgt3 : 3 < stabTopHeight φ i (t + 1) := by omega
          have hHy : stabTopHeight φ i (t + 1) ∈ yCoords segs := by
            rw [mem_yCoords_iff]
            refine ⟨hSeg (stabX0 φ.clauses.length i + 1 + ((t + 1 : ℕ) : ℤ))
              (stabX0 φ.clauses.length i + 2 + ((t + 1 : ℕ) : ℤ))
              (stabTopHeight φ i (t + 1)), ?_, Or.inl rfl⟩
            apply mem_stabSubdivision_of_var hi
            simp only [stabVarSegs_eq]; apply List.mem_append_left; apply List.mem_append_right
            exact List.mem_flatMap.mpr ⟨t + 1, List.mem_range.mpr (by omega), by simp⟩
          have hynb := mem_pairwise_not_between (yCoords_pairwise_lt segs)
            (fin_y_succ_lt cell.2) hHy
          have hxnb := mem_pairwise_not_between (xCoords_pairwise_lt segs)
            (fin_x_succ_lt cell.1)
            (stab_x_mem_xCoords hval hi (x := stabX0 φ.clauses.length i + 3 + (t : ℤ)) (by omega))
          have hout := (hnot_var i hi cell hcell_supp).2.1 (t + 1) (by omega)
          simp only [xInt_eq, yInt_eq, segs] at hxc hyc hsv_x hy_eq3 hout
          rcases hynb with _ | _ <;> rcases hxnb with _ | _ <;> omega
        have ht_gt3 : 3 < stabTopHeight φ i t := by omega
        rcases stabTopHeight_cases hval i t with h3 | ⟨c, hc, hm_c, _⟩
        · omega
        · obtain ⟨hs_c, ht_c, hj_c, hpos_c, hneg_c⟩ := stabTopMatch_port_eq hm_c
          set p := portRank φ i c
          have hp_lt := portRank_lt_length hval hc i
          have hx_succ_eq : xInt segs (cell.1.1 + 1) =
              stabX0 φ.clauses.length i + 3 + (t : ℤ) := by
            have hnb := mem_pairwise_not_between (xCoords_pairwise_lt segs)
              (fin_x_succ_lt cell.1)
              (stab_x_mem_xCoords hval hi (x := stabX0 φ.clauses.length i + 3 + (t : ℤ))
                (by omega))
            simp only [xInt_eq, segs] at hxc hsv_x hnb ⊢
            rcases hnb with _ | _ <;> omega
          have hcell_sub : closedCell segs cell ⊆ closure (compRegion segs hxpos hypos C) :=
            closedCell_subset_closure_compRegion hsval hxpos hypos hCne hcell_supp
          have hpt_in_cell : ∀ x : ℤ,
              stabX0 φ.clauses.length i + 2 + (t : ℤ) ≤ x →
              x ≤ stabX0 φ.clauses.length i + 3 + (t : ℤ) →
              ((x : ℝ), (3 : ℝ)) ∈ closedCell segs cell := by
            intro x hx1 hx2
            simp only [mem_closedCell_iff, xAt_eq, yAt_eq]
            exact ⟨⟨by rw [← hsv_x]; exact_mod_cast hx1,
              by rw [hx_succ_eq]; exact_mod_cast hx2⟩,
              ⟨by rw [hy_eq3]; norm_num, by exact_mod_cast (show (3 : ℤ) ≤
                yInt segs (cell.2.1 + 1) by omega)⟩⟩
          have hnot_last_true : ∀ u : ℕ, u = 2 * p + 2 →
              ¬(u = 2 * φ.clauses.length ∧
                (∀ c' ∈ φ.clauses, c'.side = true → clauseTouches c' i = true →
                  portRank φ i c' + 1 < φ.clauses.length)) := by
            intro u hu ⟨he, hall⟩
            have := hall c hc hs_c ht_c; omega
          cases hpol : clausePol c i
          · have ht_eq : t = 4 * p + 3 := by
              rcases hneg_c hpol with ht2 | ht3
              · exfalso
                have hm3 : stabTopMatch φ i (t + 1) c = true := by
                  simp only [stabTopMatch_eq]
                  simp only [hs_c, ht_c, hpol, Bool.and_self, Bool.true_and,
                    Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
                  right; omega
                have hH3 := stabTopHeight_eq_of_match hval hc hm3
                have := (hval.2.2.2.1 c hc).2.2.2; omega
              · exact ht3
            cases hσi : σ i
            · refine ⟨(((stabX0 φ.clauses.length i + 3 + (t : ℤ) : ℤ) : ℝ), 3), ?_,
                hcell_sub (hpt_in_cell _ (by omega) le_rfl)⟩
              apply Finset.mem_biUnion.mpr
              refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
              have hmem := mem_stabVarPoints_top_false hval hσi (u := 2 * p + 2) (by omega)
              dsimp only at hmem
              split_ifs at hmem with h1 h2
              · exact (hnot_last_true _ rfl ⟨h1.1, of_decide_eq_true h1.2⟩).elim
              · omega
              · have heq_x : stabX0 φ.clauses.length i + 2 * ((2 * p + 2 : ℕ) : ℤ) + 2 =
                    stabX0 φ.clauses.length i + 3 + (t : ℤ) := by omega
                rwa [heq_x] at hmem
            · refine ⟨(((stabX0 φ.clauses.length i + 2 + (t : ℤ) : ℤ) : ℝ), 3), ?_,
                hcell_sub (hpt_in_cell _ le_rfl (by omega))⟩
              apply Finset.mem_biUnion.mpr
              refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
              have hmem := mem_stabVarPoints_top_true hval hσi (u := 2 * p + 2) (by omega)
              dsimp only at hmem
              split_ifs at hmem with h1 h2
              · exact (hnot_last_true _ rfl ⟨h1.1, of_decide_eq_true h1.2⟩).elim
              · omega
              · have heq_x : stabX0 φ.clauses.length i + 2 * ((2 * p + 2 : ℕ) : ℤ) + 1 =
                    stabX0 φ.clauses.length i + 2 + (t : ℤ) := by omega
                rwa [heq_x] at hmem
          · have ht_eq : t = 4 * p + 2 := by
              rcases hpos_c hpol with ht1 | ht2
              · exfalso
                have hm2 : stabTopMatch φ i (t + 1) c = true := by
                  simp only [stabTopMatch_eq]
                  simp only [hs_c, ht_c, hpol, Bool.and_self, Bool.true_and,
                    ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
                  right; omega
                have hH2 := stabTopHeight_eq_of_match hval hc hm2
                have := (hval.2.2.2.1 c hc).2.2.2; omega
              · exact ht2
            cases hσi : σ i
            · refine ⟨(((stabX0 φ.clauses.length i + 2 + (t : ℤ) : ℤ) : ℝ), 3), ?_,
                hcell_sub (hpt_in_cell _ le_rfl (by omega))⟩
              apply Finset.mem_biUnion.mpr
              refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
              have hmem := mem_stabVarPoints_top_false hval hσi (u := 2 * p + 1) (by omega)
              dsimp only at hmem
              split_ifs at hmem with h1 h2
              · omega
              · have heq_x : stabX0 φ.clauses.length i + 2 * ((2 * p + 1 : ℕ) : ℤ) + 2 =
                    stabX0 φ.clauses.length i + 2 + (t : ℤ) := by omega
                have heq_idx : 2 * (2 * p + 1) + 1 = t + 1 := by omega
                rw [heq_x, heq_idx, hnext3] at hmem
                exact_mod_cast hmem
              · omega
            · refine ⟨(((stabX0 φ.clauses.length i + 3 + (t : ℤ) : ℤ) : ℝ), 3), ?_,
                hcell_sub (hpt_in_cell _ (by omega) le_rfl)⟩
              apply Finset.mem_biUnion.mpr
              refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
              have hmem := mem_stabVarPoints_top_true hval hσi (u := 2 * p + 2) (by omega)
              dsimp only at hmem
              split_ifs at hmem with h1 h2
              · exact (hnot_last_true _ rfl ⟨h1.1, of_decide_eq_true h1.2⟩).elim
              · omega
              · have heq_x : stabX0 φ.clauses.length i + 2 * ((2 * p + 2 : ℕ) : ℤ) + 1 =
                    stabX0 φ.clauses.length i + 3 + (t : ℤ) := by omega
                rwa [heq_x] at hmem
      · have := stabBotDepth_le_zero hval i t
        simp only [vSeg_eq] at hsv_hi; omega
  · obtain ⟨c', hc', hs_c⟩ := List.mem_flatMap.mp hcls
    have hxlt' := stabClauseXL_lt_XR hval hc'
    have hh' := (hval.2.2.2.1 c' hc').2.2.2
    simp only [stabClauseSegs_eq] at hs_c
    split_ifs at hs_c <;>
      (simp only [mem_rectSegs_iff] at hs_c;
       rcases hs_c with rfl | rfl | rfl | rfl <;>
         simp only [hSeg_eq, vSeg_eq] at hsv_v hsv_lo hsv_hi <;> omega)

private lemma stab_outer_bot_stabbed {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) (σ : ℕ → Bool)
    {hxpos : 0 < xCount (stabSubdivision φ)} {hypos : 0 < yCount (stabSubdivision φ)}
    {C : (gridGraph (stabSubdivision φ)).ConnectedComponent}
    (hCne : C ≠ (gridGraph (stabSubdivision φ)).connectedComponentMk none)
    (hvar_f : ¬ IsStabVarRect φ (closure (compRegion (stabSubdivision φ) hxpos hypos C)))
    (hcls_f : ¬ ∃ c ∈ φ.clauses,
      closure (compRegion (stabSubdivision φ) hxpos hypos C) = stabClauseRect φ c)
    (hStop : ¬ ∃ cell : GridCell (stabSubdivision φ),
      some cell ∈ C.supp ∧ 3 ≤ yInt (stabSubdivision φ) cell.2.1) :
    ∃ p ∈ (Finset.range φ.numVars).biUnion (stabVarPoints φ hval σ),
      p ∈ closure (compRegion (stabSubdivision φ) hxpos hypos C) := by
  classical
  have hsval := stabSubdivision_valid hval
  have hnot_var := stab_outer_not_var hval hCne hvar_f
  have hnot_cls := stab_outer_not_cls hval hCne hcls_f
  obtain ⟨cell, hcell_supp, _, _, hh, hv⟩ := exists_max_row_min_col_cell hCne
  have hy_lt3 : yInt (stabSubdivision φ) cell.2.1 < 3 := by
    by_contra hge
    exact hStop ⟨cell, hcell_supp, by omega⟩
  have hy_succ_le3 : yInt (stabSubdivision φ) (cell.2.1 + 1) ≤ 3 := by
    have hnb := mem_pairwise_not_between (yCoords_pairwise_lt (stabSubdivision φ))
      (fin_y_succ_lt cell.2)
      (stab_y0123_mem_yCoords hval (Or.inr (Or.inr (Or.inr rfl))))
    simp only [yInt_eq] at hy_lt3 ⊢; rcases hnb with _ | _ <;> omega
  have hyc := yInt_lt_yInt_succ cell
  have hxc := xInt_lt_xInt_succ cell
  obtain ⟨sh, hsh_mem, hsh_h, hsh_y, hsh_lo, hsh_hi⟩ := exists_seg_of_hWall hh
  obtain ⟨sv, hsv_mem, hsv_v, hsv_x, hsv_lo, hsv_hi⟩ := exists_seg_of_vWall hv
  have hy_eq0 : yInt (stabSubdivision φ) (cell.2.1 + 1) = 0 := by
    by_contra hne0
    simp only [stabSubdivision_eq] at hsh_mem
    rcases List.mem_append.mp hsh_mem with hvar | hcls
    · obtain ⟨i', hi', hs_i⟩ := List.mem_flatMap.mp hvar
      rw [List.mem_range] at hi'
      simp only [stabVarSegs_eq] at hs_i
      rcases List.mem_append.mp hs_i with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          have hout := (hnot_var i' hi' cell hcell_supp).1
          have hy0_nb := mem_pairwise_not_between (yCoords_pairwise_lt (stabSubdivision φ))
            (fin_y_succ_lt cell.2) (stab_y0123_mem_yCoords hval (Or.inl rfl))
          rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp only [vSeg_eq] at hsh_h; omega
          · simp only [vSeg_eq] at hsh_h; omega
          · simp only [vSeg_eq] at hsh_h; omega
          · simp only [vSeg_eq] at hsh_h; omega
          · simp only [hSeg_eq] at hsh_y hsh_lo hsh_hi
            simp only [yInt_eq] at hsh_y hyc hout; rcases hy0_nb with _ | _ <;> omega
          · simp only [hSeg_eq] at hsh_y hsh_lo hsh_hi
            simp only [yInt_eq] at hsh_y hyc hout; rcases hy0_nb with _ | _ <;> omega
          · simp only [hSeg_eq] at hsh_y hsh_lo hsh_hi
            simp only [yInt_eq] at hsh_y hyc hout; rcases hy0_nb with _ | _ <;> omega
          · simp only [hSeg_eq] at hsh_y hsh_lo hsh_hi
            simp only [yInt_eq] at hsh_y hyc hout; rcases hy0_nb with _ | _ <;> omega
          · simp only [hSeg_eq] at hsh_y; omega
          · simp only [hSeg_eq] at hsh_y; omega
        · obtain ⟨j', hj', hs_j⟩ := List.mem_flatMap.mp h2
          rw [List.mem_range] at hj'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_j
          rcases hs_j with rfl | rfl
          · have hHge := stabTopHeight_ge_three hval i' j'
            simp only [hSeg_eq] at hsh_y hsh_lo hsh_hi
            have hout := (hnot_var i' hi' cell hcell_supp).1
            have hy0_nb := mem_pairwise_not_between (yCoords_pairwise_lt (stabSubdivision φ))
              (fin_y_succ_lt cell.2) (stab_y0123_mem_yCoords hval (Or.inl rfl))
            simp only [yInt_eq] at hsh_y hyc hy_succ_le3 hout
            rcases hy0_nb with _ | _ <;> omega
          · simp only [hSeg_eq] at hsh_y hsh_lo hsh_hi
            rcases stabBotDepth_cases hval i' j' with h0 | ⟨c₁, hc₁, hm₁, hD₁⟩
            · omega
            · obtain ⟨hs₁, ht₁, hj₁, hpos₁, hneg₁⟩ := stabBotMatch_port_eq hm₁
              have hpr₁ := portRank_lt_length hval hc₁ i'
              have hv₁ := hval.2.2.2.1 c₁ hc₁
              have htouch' : i' = c₁.v1 ∨ i' = c₁.v2 ∨ i' = c₁.v3 := by
                simp only [clauseTouches_eq, Bool.or_eq_true, decide_eq_true_eq] at ht₁
                rcases ht₁ with (h1 | h2) | h3
                · exact Or.inl h1.symm
                · exact Or.inr (Or.inl h2.symm)
                · exact Or.inr (Or.inr h3.symm)
              have hxL_le : stabClauseXL φ c₁ ≤ stabX0 φ.clauses.length i' + 1 + (j' : ℤ) := by
                rcases htouch' with rfl | rfl | rfl
                · simp only [stabClauseXL_eq, stabLegLeft_eq]
                  cases hp1 : c₁.p1
                  · have := hneg₁ (by rw [clausePol_v1]; exact hp1)
                    simp [hs₁]; omega
                  · have := hpos₁ (by rw [clausePol_v1]; exact hp1)
                    simp [hs₁]; omega
                · have := stabX0_lt_of_lt (m := φ.clauses.length) hv₁.1
                  have := portRank_lt_length hval hc₁ c₁.v1
                  simp only [stabClauseXL_eq, stabLegLeft_eq]; split_ifs <;> omega
                · have := stabX0_lt_of_lt (m := φ.clauses.length) (lt_trans hv₁.1 hv₁.2.1)
                  have := portRank_lt_length hval hc₁ c₁.v1
                  simp only [stabClauseXL_eq, stabLegLeft_eq]; split_ifs <;> omega
              have hxR_ge : stabX0 φ.clauses.length i' + 2 + (j' : ℤ) ≤ stabClauseXR φ c₁ := by
                rcases htouch' with rfl | rfl | rfl
                · have := stabX0_lt_of_lt (m := φ.clauses.length) (lt_trans hv₁.1 hv₁.2.1)
                  simp only [stabClauseXR_eq, stabLegRight_eq, stabLegLeft_eq]; split_ifs <;> omega
                · have := stabX0_lt_of_lt (m := φ.clauses.length) hv₁.2.1
                  simp only [stabClauseXR_eq, stabLegRight_eq, stabLegLeft_eq]; split_ifs <;> omega
                · simp only [stabClauseXR_eq, stabLegRight_eq, stabLegLeft_eq]
                  cases hp3 : c₁.p3
                  · have := hneg₁ (by rw [clausePol_v3 hv₁.1 hv₁.2.1]; exact hp3)
                    simp [hs₁]; omega
                  · have := hpos₁ (by rw [clausePol_v3 hv₁.1 hv₁.2.1]; exact hp3)
                    simp [hs₁]; omega
              have hyB_mem : -2 * (c₁.height : ℤ) - 1 ∈ yCoords (stabSubdivision φ) :=
                (mem_yCoords_iff (stabSubdivision φ) _).mpr
                  ⟨hSeg (stabClauseXL φ c₁) (stabClauseXR φ c₁) (-2 * (c₁.height : ℤ) - 1),
                    mem_stabSubdivision_of_clause hc₁ (by simp [stabClauseSegs_eq, hs₁,
                      mem_rectSegs_iff]),
                    Or.inl rfl⟩
              have hnb := mem_pairwise_not_between (yCoords_pairwise_lt (stabSubdivision φ))
                (fin_y_succ_lt cell.2) hyB_mem
              have hout := (hnot_cls c₁ hc₁ cell hcell_supp).2 hs₁
              simp only [xInt_eq, yInt_eq] at hxc hyc hsh_y hsh_lo hsh_hi hout hnb
              have hmin_e : min (stabX0 φ.clauses.length i' + 1 + (j' : ℤ))
                  (stabX0 φ.clauses.length i' + 2 + (j' : ℤ)) =
                  stabX0 φ.clauses.length i' + 1 + (j' : ℤ) := min_eq_left (by omega)
              have hmax_e : max (stabX0 φ.clauses.length i' + 1 + (j' : ℤ))
                  (stabX0 φ.clauses.length i' + 2 + (j' : ℤ)) =
                  stabX0 φ.clauses.length i' + 2 + (j' : ℤ) := max_eq_right (by omega)
              rcases hnb with _ | _ <;> omega
      · obtain ⟨t, _, hs_t⟩ := List.mem_flatMap.mp h3
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
        rcases hs_t with rfl | rfl
        · have := stabTopHeight_ge_three hval i' t; simp only [vSeg_eq] at hsh_h; omega
        · have := stabBotDepth_le_zero hval i' t; simp only [vSeg_eq] at hsh_h; omega
    · obtain ⟨c₁, hc₁, hs_c⟩ := List.mem_flatMap.mp hcls
      have hxlt₁ := stabClauseXL_lt_XR hval hc₁
      have hh₁ := (hval.2.2.2.1 c₁ hc₁).2.2.2
      simp only [stabClauseSegs_eq] at hs_c
      cases hcs₁ : c₁.side
      · simp only [hcs₁, Bool.false_eq_true, ↓reduceIte, mem_rectSegs_iff] at hs_c
        rcases hs_c with rfl | rfl | rfl | rfl
        · simp only [hSeg_eq, min_eq_left hxlt₁.le,
            max_eq_right hxlt₁.le] at hsh_y hsh_lo hsh_hi
          simp only [stabSubdivision_eq] at hsv_mem
          rcases List.mem_append.mp hsv_mem with hvar | hcls'
          · obtain ⟨i', hi', hs_i⟩ := List.mem_flatMap.mp hvar
            rw [List.mem_range] at hi'
            simp only [stabVarSegs_eq] at hs_i
            rcases List.mem_append.mp hs_i with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
                rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  simp only [hSeg_eq, vSeg_eq] at hsv_v hsv_lo <;> omega
              · obtain ⟨j', _, hs_j⟩ := List.mem_flatMap.mp h2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_j
                rcases hs_j with rfl | rfl <;> (simp only [hSeg_eq] at hsv_v; omega)
            · obtain ⟨t, ht, hs_t⟩ := List.mem_flatMap.mp h3
              rw [List.mem_range] at ht
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
              rcases hs_t with rfl | rfl
              · have := stabTopHeight_ge_three hval i' t
                simp only [vSeg_eq] at hsv_lo; omega
              · simp only [vSeg_eq] at hsv_x hsv_lo
                have hlt_bot : min (stabBotDepth φ i' t) (stabBotDepth φ i' (t + 1)) <
                    -2 * (c₁.height : ℤ) - 1 := by
                  have h1 := stabBotDepth_le_zero hval i' t
                  have hmin : min (min (stabBotDepth φ i' t) (stabBotDepth φ i' (t + 1)))
                      (1 : ℤ) = min (stabBotDepth φ i' t) (stabBotDepth φ i' (t + 1)) :=
                    min_eq_left (by omega)
                  omega
                have hj_ex : ∃ j', (j' = t ∨ j' = t + 1) ∧
                    stabBotDepth φ i' j' < -2 * (c₁.height : ℤ) - 1 := by
                  rcases min_choice (stabBotDepth φ i' t) (stabBotDepth φ i' (t + 1))
                    with h | h
                  · exact ⟨t, Or.inl rfl, by omega⟩
                  · exact ⟨t + 1, Or.inr rfl, by omega⟩
                obtain ⟨j', hjt, hDlt⟩ := hj_ex
                rcases stabBotDepth_cases hval i' j' with h0 | ⟨c₂, hc₂, hm₂, hD₂⟩
                · omega
                · obtain ⟨hs₂, ht₂, hj₂, _, _⟩ := stabBotMatch_port_eq hm₂
                  have hhh : c₁.height < c₂.height := by omega
                  have hstrict : stabX0 φ.clauses.length i' + 2 + (t : ℤ) <
                      stabClauseXL φ c₁ ∨
                      stabClauseXR φ c₁ < stabX0 φ.clauses.length i' + 2 + (t : ℤ) := by
                    have hpr1 := portRank_lt_length hval hc₁ c₁.v1
                    have hpr3 := portRank_lt_length hval hc₁ c₁.v3
                    have hpr2 := portRank_lt_length hval hc₂ i'
                    rcases rp3_clause_nonCrossing_port hval hc₁ hc₂ (hcs₁.trans hs₂.symm)
                        hhh ht₂ with h | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | h
                    · left; have := stabX0_lt_of_lt (m := φ.clauses.length) h
                      simp only [stabClauseXL_eq, stabLegLeft_eq]; split_ifs <;> omega
                    · left; simp only [stabClauseXL_eq, stabLegLeft_eq]; split_ifs <;> omega
                    · right; simp only [stabClauseXR_eq, stabLegRight_eq, stabLegLeft_eq]
                      split_ifs <;> omega
                    · right; have := stabX0_lt_of_lt (m := φ.clauses.length) h
                      simp only [stabClauseXR_eq, stabLegRight_eq,
                        stabLegLeft_eq]; split_ifs <;> omega
                  omega
          · obtain ⟨c₂, hc₂, hs_c'⟩ := List.mem_flatMap.mp hcls'
            have hxlt₂ := stabClauseXL_lt_XR hval hc₂
            have hh₂ := (hval.2.2.2.1 c₂ hc₂).2.2.2
            simp only [stabClauseSegs_eq] at hs_c'
            split_ifs at hs_c' <;>
              (simp only [mem_rectSegs_iff] at hs_c';
               rcases hs_c' with rfl | rfl | rfl | rfl <;>
                 simp only [hSeg_eq, vSeg_eq] at hsv_v hsv_lo hsv_hi <;> omega)
        · simp only [hSeg_eq, min_eq_left hxlt₁.le,
            max_eq_right hxlt₁.le] at hsh_y hsh_lo hsh_hi
          have hyB_mem : -2 * (c₁.height : ℤ) - 1 ∈ yCoords (stabSubdivision φ) :=
            (mem_yCoords_iff (stabSubdivision φ) _).mpr
              ⟨hSeg (stabClauseXL φ c₁) (stabClauseXR φ c₁) (-2 * (c₁.height : ℤ) - 1),
                mem_stabSubdivision_of_clause hc₁ (by simp [stabClauseSegs_eq, hcs₁,
                  mem_rectSegs_iff]),
                Or.inl rfl⟩
          have hnb := mem_pairwise_not_between (yCoords_pairwise_lt (stabSubdivision φ))
            (fin_y_succ_lt cell.2) hyB_mem
          have hout := (hnot_cls c₁ hc₁ cell hcell_supp).2 hcs₁
          simp only [xInt_eq, yInt_eq] at hxc hyc hsh_y hsh_lo hsh_hi hout hnb
          rcases hnb with _ | _ <;> omega
        · simp only [vSeg_eq] at hsh_h; omega
        · simp only [vSeg_eq] at hsh_h; omega
      · simp only [hcs₁, ↓reduceIte, mem_rectSegs_iff] at hs_c
        rcases hs_c with rfl | rfl | rfl | rfl <;>
          simp only [hSeg_eq, vSeg_eq] at hsh_h hsh_y <;> omega
  simp only [stabSubdivision_eq] at hsv_mem
  rcases List.mem_append.mp hsv_mem with hvar | hcls
  · obtain ⟨i, hi, hs_i⟩ := List.mem_flatMap.mp hvar
    rw [List.mem_range] at hi
    simp only [stabVarSegs_eq] at hs_i
    rcases List.mem_append.mp hs_i with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [hSeg_eq, vSeg_eq] at hsv_v hsv_lo <;> omega
      · obtain ⟨j', _, hs_j⟩ := List.mem_flatMap.mp h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_j
        rcases hs_j with rfl | rfl <;> (simp only [hSeg_eq] at hsv_v; omega)
    · obtain ⟨t, ht, hs_t⟩ := List.mem_flatMap.mp h3
      rw [List.mem_range] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
      rcases hs_t with rfl | rfl
      · have := stabTopHeight_ge_three hval i t
        simp only [vSeg_eq] at hsv_lo; omega
      · simp only [vSeg_eq] at hsv_x hsv_lo
        have hlt0 : min (stabBotDepth φ i t) (stabBotDepth φ i (t + 1)) < 0 := by
          have h1 := stabBotDepth_le_zero hval i t
          have hmin : min (min (stabBotDepth φ i t) (stabBotDepth φ i (t + 1))) (1 : ℤ) =
              min (stabBotDepth φ i t) (stabBotDepth φ i (t + 1)) := min_eq_left (by omega)
          omega
        have hnext0 : stabBotDepth φ i (t + 1) = 0 := by
          by_contra hne0
          have hDle := stabBotDepth_le_zero hval i (t + 1)
          have hDlt0 : stabBotDepth φ i (t + 1) < 0 := by omega
          have hDy : stabBotDepth φ i (t + 1) ∈ yCoords (stabSubdivision φ) := by
            rw [mem_yCoords_iff]
            refine ⟨hSeg (stabX0 φ.clauses.length i + 1 + ((t + 1 : ℕ) : ℤ))
              (stabX0 φ.clauses.length i + 2 + ((t + 1 : ℕ) : ℤ))
              (stabBotDepth φ i (t + 1)), ?_, Or.inl rfl⟩
            apply mem_stabSubdivision_of_var hi
            simp only [stabVarSegs_eq]; apply List.mem_append_left; apply List.mem_append_right
            exact List.mem_flatMap.mpr ⟨t + 1, List.mem_range.mpr (by omega), by simp⟩
          have hynb := mem_pairwise_not_between (yCoords_pairwise_lt (stabSubdivision φ))
            (fin_y_succ_lt cell.2) hDy
          have hxnb := mem_pairwise_not_between (xCoords_pairwise_lt (stabSubdivision φ))
            (fin_x_succ_lt cell.1)
            (stab_x_mem_xCoords hval hi (x := stabX0 φ.clauses.length i + 3 + (t : ℤ)) (by omega))
          have hout := (hnot_var i hi cell hcell_supp).2.2 (t + 1) (by omega)
          simp only [xInt_eq, yInt_eq] at hxc hyc hsv_x hy_eq0 hout
          rcases hynb with _ | _ <;> rcases hxnb with _ | _ <;> omega
        have ht_lt0 : stabBotDepth φ i t < 0 := by omega
        rcases stabBotDepth_cases hval i t with h0 | ⟨c, hc, hm_c, _⟩
        · omega
        · obtain ⟨hs_c, ht_c, hj_c, hpos_c, hneg_c⟩ := stabBotMatch_port_eq hm_c
          set p := portRank φ i c
          have hp_lt := portRank_lt_length hval hc i
          have hx_succ_eq : xInt (stabSubdivision φ) (cell.1.1 + 1) =
              stabX0 φ.clauses.length i + 3 + (t : ℤ) := by
            have hnb := mem_pairwise_not_between (xCoords_pairwise_lt (stabSubdivision φ))
              (fin_x_succ_lt cell.1)
              (stab_x_mem_xCoords hval hi (x := stabX0 φ.clauses.length i + 3 + (t : ℤ))
                (by omega))
            simp only [xInt_eq] at hxc hsv_x hnb ⊢
            rcases hnb with _ | _ <;> omega
          have hcell_sub : closedCell (stabSubdivision φ) cell ⊆
              closure (compRegion (stabSubdivision φ) hxpos hypos C) :=
            closedCell_subset_closure_compRegion hsval hxpos hypos hCne hcell_supp
          have hpt_in_cell : ∀ x : ℤ,
              stabX0 φ.clauses.length i + 2 + (t : ℤ) ≤ x →
              x ≤ stabX0 φ.clauses.length i + 3 + (t : ℤ) →
              ((x : ℝ), (0 : ℝ)) ∈ closedCell (stabSubdivision φ) cell := by
            intro x hx1 hx2
            simp only [mem_closedCell_iff, xAt_eq, yAt_eq]
            exact ⟨⟨by rw [← hsv_x]; exact_mod_cast hx1,
              by rw [hx_succ_eq]; exact_mod_cast hx2⟩,
              ⟨by exact_mod_cast (show yInt (stabSubdivision φ) cell.2.1 ≤ 0 by omega),
               by rw [hy_eq0]; norm_num⟩⟩
          have hnot_last_false : ∀ u : ℕ, u = 2 * p + 2 →
              ¬(u = 2 * φ.clauses.length ∧
                ¬(∀ c' ∈ φ.clauses, c'.side = true → clauseTouches c' i = true →
                  portRank φ i c' + 1 < φ.clauses.length)) := by
            intro u hu ⟨he, hnot⟩
            rcases rp3_exists_unused_last_port hval i with htop_u | hbot_u
            · exact hnot htop_u
            · have := hbot_u c hc hs_c ht_c; omega
          cases hpol : clausePol c i
          · have ht_eq : t = 4 * p + 2 := by
              rcases hneg_c hpol with ht1 | ht2
              · exfalso
                have hm2 : stabBotMatch φ i (t + 1) c = true := by
                  simp only [stabBotMatch_eq]
                  simp only [hs_c, Bool.not_false, ht_c, hpol, Bool.and_self, Bool.true_and,
                    Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
                  right; omega
                have hD2 := stabBotDepth_eq_of_match hval hc hm2
                have := (hval.2.2.2.1 c hc).2.2.2; omega
              · exact ht2
            cases hσi : σ i
            · refine ⟨(((stabX0 φ.clauses.length i + 3 + (t : ℤ) : ℤ) : ℝ), 0), ?_,
                hcell_sub (hpt_in_cell _ (by omega) le_rfl)⟩
              apply Finset.mem_biUnion.mpr
              refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
              have hmem := mem_stabVarPoints_bot_false hval hσi (u := 2 * p + 2) (by omega)
              dsimp only at hmem
              split_ifs at hmem with h1 h2
              · exact (hnot_last_false _ rfl ⟨h1.1, of_decide_eq_false h1.2⟩).elim
              · omega
              · have heq_x : stabX0 φ.clauses.length i + 2 * ((2 * p + 2 : ℕ) : ℤ) + 1 =
                    stabX0 φ.clauses.length i + 3 + (t : ℤ) := by omega
                rwa [heq_x] at hmem
            · refine ⟨(((stabX0 φ.clauses.length i + 2 + (t : ℤ) : ℤ) : ℝ), 0), ?_,
                hcell_sub (hpt_in_cell _ le_rfl (by omega))⟩
              apply Finset.mem_biUnion.mpr
              refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
              have hmem := mem_stabVarPoints_bot_true hval hσi (u := 2 * p + 1) (by omega)
              dsimp only at hmem
              split_ifs at hmem with h1 h2
              · omega
              · have heq_x : stabX0 φ.clauses.length i + 2 * ((2 * p + 1 : ℕ) : ℤ) + 2 =
                    stabX0 φ.clauses.length i + 2 + (t : ℤ) := by omega
                have heq_idx : 2 * (2 * p + 1) + 1 = t + 1 := by omega
                rw [heq_x, heq_idx, hnext0] at hmem
                exact_mod_cast hmem
              · omega
          · have ht_eq : t = 4 * p + 3 := by
              rcases hpos_c hpol with ht2 | ht3
              · exfalso
                have hm3 : stabBotMatch φ i (t + 1) c = true := by
                  simp only [stabBotMatch_eq]
                  simp only [hs_c, Bool.not_false, ht_c, hpol, Bool.and_self, Bool.true_and,
                    ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
                  right; omega
                have hD3 := stabBotDepth_eq_of_match hval hc hm3
                have := (hval.2.2.2.1 c hc).2.2.2; omega
              · exact ht3
            cases hσi : σ i
            · refine ⟨(((stabX0 φ.clauses.length i + 2 + (t : ℤ) : ℤ) : ℝ), 0), ?_,
                hcell_sub (hpt_in_cell _ le_rfl (by omega))⟩
              apply Finset.mem_biUnion.mpr
              refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
              have hmem := mem_stabVarPoints_bot_false hval hσi (u := 2 * p + 2) (by omega)
              dsimp only at hmem
              split_ifs at hmem with h1 h2
              · exact (hnot_last_false _ rfl ⟨h1.1, of_decide_eq_false h1.2⟩).elim
              · omega
              · have heq_x : stabX0 φ.clauses.length i + 2 * ((2 * p + 2 : ℕ) : ℤ) + 1 =
                    stabX0 φ.clauses.length i + 2 + (t : ℤ) := by omega
                rwa [heq_x] at hmem
            · refine ⟨(((stabX0 φ.clauses.length i + 3 + (t : ℤ) : ℤ) : ℝ), 0), ?_,
                hcell_sub (hpt_in_cell _ (by omega) le_rfl)⟩
              apply Finset.mem_biUnion.mpr
              refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
              have hmem := mem_stabVarPoints_bot_true hval hσi (u := 2 * p + 2) (by omega)
              dsimp only at hmem
              split_ifs at hmem with h1 h2
              · exact (hnot_last_false _ rfl ⟨h1.1, of_decide_eq_false h1.2⟩).elim
              · omega
              · have heq_x : stabX0 φ.clauses.length i + 2 * ((2 * p + 2 : ℕ) : ℤ) + 2 =
                    stabX0 φ.clauses.length i + 3 + (t : ℤ) := by omega
                rwa [heq_x] at hmem
  · obtain ⟨c', hc', hs_c⟩ := List.mem_flatMap.mp hcls
    have hxlt' := stabClauseXL_lt_XR hval hc'
    have hh' := (hval.2.2.2.1 c' hc').2.2.2
    simp only [stabClauseSegs_eq] at hs_c
    split_ifs at hs_c <;>
      (simp only [mem_rectSegs_iff] at hs_c;
       rcases hs_c with rfl | rfl | rfl | rfl <;>
         simp only [hSeg_eq, vSeg_eq] at hsv_v hsv_lo hsv_hi <;> omega)

theorem stab_complete_all_faces {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    (hsat : IsSatisfiableRP3SAT φ) :
    ∃ S : Finset (ℝ × ℝ), S.card ≤ stabTarget φ ∧
      IsStabbingSet (boundedFaces (stabSubdivision φ)) S := by
  classical
  obtain ⟨σ, hσ⟩ := hsat
  let segs := stabSubdivision φ
  let S : Finset (ℝ × ℝ) := (Finset.range φ.numVars).biUnion (stabVarPoints φ hval σ)
  refine ⟨S, ?_, ?_⟩
  · calc S.card ≤ ∑ i ∈ Finset.range φ.numVars, (stabVarPoints φ hval σ i).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range φ.numVars, (4 * φ.clauses.length + 2) :=
          Finset.sum_le_sum fun i _ => card_stabVarPoints_le φ hval σ i
      _ = stabTarget φ := by simp [stabTarget_eq]
  · intro f hf
    have hsval := stabSubdivision_valid hval
    have h0v : 0 < φ.numVars := hval.1
    have hxpos : 0 < xCount segs := xCount_pos_of_mem_xCoords
      (stab_x_mem_xCoords hval h0v (x := stabX0 φ.clauses.length 0) (by omega))
      (stab_x_mem_xCoords hval h0v (x := stabX0 φ.clauses.length 0 + 1) (by omega)) (by omega)
    have hypos : 0 < yCount segs := yCount_pos_of_mem_yCoords
      (stab_y0123_mem_yCoords hval (Or.inl rfl))
      (stab_y0123_mem_yCoords hval (Or.inr (Or.inr (Or.inr rfl)))) (by omega)
    by_cases hvar_f : IsStabVarRect φ f
    · obtain ⟨i, hi, hf_eq⟩ := hvar_f
      have hst := stabVarPoints_stabs_var_rects hval σ (i := i)
      rcases hf_eq with rfl | rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · obtain ⟨p, hp, hpf⟩ := hst.1
        exact ⟨p, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hp⟩, hpf⟩
      · obtain ⟨p, hp, hpf⟩ := hst.2.1
        exact ⟨p, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hp⟩, hpf⟩
      · obtain ⟨p, hp, hpf⟩ := hst.2.2.1
        exact ⟨p, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hp⟩, hpf⟩
      · obtain ⟨p, hp, hpf⟩ := hst.2.2.2.1 j hj
        exact ⟨p, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hp⟩, hpf⟩
      · obtain ⟨p, hp, hpf⟩ := hst.2.2.2.2 j hj
        exact ⟨p, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hp⟩, hpf⟩
    · by_cases hcls_f : ∃ c ∈ φ.clauses, f = stabClauseRect φ c
      · obtain ⟨c, hc, rfl⟩ := hcls_f
        obtain ⟨i, hi, p, hp, hpc⟩ := stabVarPoints_stabs_clause hval hc (hσ c hc)
        exact ⟨p, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hp⟩, hpc⟩
      · rcases hf with ⟨U, hU, rfl⟩
        rw [boundedOpenFaces_eq_image_compRegion hsval hxpos hypos] at hU
        obtain ⟨C, hCne, rfl⟩ := hU
        by_cases hStop : ∃ cell : GridCell (stabSubdivision φ),
            some cell ∈ C.supp ∧ 3 ≤ yInt (stabSubdivision φ) cell.2.1
        · exact stab_outer_top_stabbed hval σ hCne hvar_f hcls_f hStop
        · exact stab_outer_bot_stabbed hval σ hCne hvar_f hcls_f hStop

end Papers.arxiv_1809_07214
