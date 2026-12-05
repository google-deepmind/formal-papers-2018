module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang Won Bae, Arpita Baral, Priya Ranjan
   Sinha Mahapatra, "Maximum-Width Empty Square and Rectangular Annulus", arXiv:1811.06217,
   https://arxiv.org/abs/1811.06217. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_1811_06217.CostModel
public import Papers.arxiv_1811_06217.Defs
public import Papers.arxiv_1811_06217.LCorridor
public import Papers.arxiv_1811_06217.SquareAnnulusConfig
public import Papers.arxiv_1811_06217.SquareAnnulusMin
public import Papers.arxiv_1811_06217.SquareEnvelope

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computing a Maximum-Width Empty Square Annulus (Observation 1 & Theorem 2)

This module formalizes Section 3.3 (`main.tex:445–565`) of Sang Won Bae, Arpita Baral, and Priya
Ranjan Sinha Mahapatra, *"Maximum-Width Empty Square and Rectangular Annulus"*
(`arXiv:1811.06217`), culminating in unconditional **Observation 1** (`obs_sq_conf`) and
**Theorem 2** (`thm_sq`).

## Main definitions

* `bestCaseOnePair`, `bestCaseOneVert`: Case (i) search over opposite outer point pairs using
  `computeF`, `buildActiveDomain`, and `minValidF` in `O(n)` time per pair (`O(n³)` total, `O(n)`
  space).
* `realizeExtSquareAnnulus`: `O(1)`-time explicit realization of a positive-width
  `ExtSquareAnnulus` into a finite `SquareAnnulus` of the exact same width given a bounding box.
* `computeMaxEmptySquareAnnulus`: full `O(n³)`-time, `O(n)`-space algorithm combining Case (i)
  (vertical + swapped horizontal), Case (ii) (`computeWidestLCorridor`), and Case (iii)
  (`computeWidestStripGivenSorted`).

## Main results

* `computeMaxEmptySquareAnnulus_correct`, `computeMaxEmptySquareAnnulus_time`,
  `computeMaxEmptySquareAnnulus_space`.
* `exists_maxWidth_squareAnnulus`: unconditional existence of a maximum-width empty square annulus
  for every finite point set `P` with `2 ≤ P.card`.
* `obs_sq_conf`: unconditional **Observation 1 (`obs:sq_conf`, `main.tex:317–337`)**.
* `thm_sq`: **Theorem 2 (`thm:sq`, `main.tex:546–563`)** with `Asymptotics.IsBigO` `O(n³)` time
  and `O(n)` space bounds.
-/

public section

namespace Papers.arxiv_1811_06217

/-! ### Case (i): Linear-Time Processing of an Opposite Pair `(p_i, p_j)` -/

/-- Filter points strictly inside the horizontal slab `(yLo, yHi)` in `O(n)` time and `O(n)` space,
preserving `x`-sorted order. -/
noncomputable def filterYStrip (pts : List (ℝ × ℝ)) (yLo yHi : ℝ) : TimeSpaceM (List (ℝ × ℝ)) :=
  match pts with
  | [] => ⟨[], 1, 1⟩
  | p :: ps =>
    if yLo < p.2 ∧ p.2 < yHi then do
      TimeSpaceM.step 1 (ps.length + 2)
      let tail ← filterYStrip ps yLo yHi
      return p :: tail
    else do
      TimeSpaceM.step 1 (ps.length + 2)
      filterYStrip ps yLo yHi

private theorem filterYStrip_spec (pts : List (ℝ × ℝ)) (yLo yHi : ℝ) :
    (∀ p, p ∈ (filterYStrip pts yLo yHi).ret ↔ p ∈ pts ∧ yLo < p.2 ∧ p.2 < yHi) ∧
    (List.Pairwise (fun a b => a.1 ≤ b.1) pts →
      List.Pairwise (fun a b => a.1 ≤ b.1) (filterYStrip pts yLo yHi).ret) ∧
    (filterYStrip pts yLo yHi).ret.length ≤ pts.length ∧
    (filterYStrip pts yLo yHi).time ≤ pts.length + 1 ∧
    (filterYStrip pts yLo yHi).space ≤ pts.length + 2 := by
  fun_induction filterYStrip pts yLo yHi with
  | case1 => exact ⟨fun _ => by simp, fun _ => List.Pairwise.nil, by simp, by simp, by simp⟩
  | case2 p ps hIn ih =>
    obtain ⟨hMem, hSort, hLen, hT, hS⟩ := ih
    dsimp only [TimeSpaceM.ret_bind, TimeSpaceM.time_bind, TimeSpaceM.space_bind,
      TimeSpaceM.ret_pure, TimeSpaceM.time_pure, TimeSpaceM.space_pure, TimeSpaceM.ret_step,
      TimeSpaceM.time_step, TimeSpaceM.space_step, List.length_cons] at hLen hT hS ⊢
    refine ⟨fun q => ?_, fun hp => ?_, by omega, by omega, by omega⟩
    · simp only [List.mem_cons, hMem q]
      constructor
      · rintro (rfl | ⟨hq, h1, h2⟩)
        · exact ⟨Or.inl rfl, hIn⟩
        · exact ⟨Or.inr hq, h1, h2⟩
      · rintro ⟨rfl | hq, h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hq, h1, h2⟩
    · have hHead := (List.pairwise_cons.mp hp).1
      have hTail := (List.pairwise_cons.mp hp).2
      exact List.pairwise_cons.mpr ⟨fun q hq => hHead q ((hMem q).mp hq).1, hSort hTail⟩
  | case3 p ps hOut ih =>
    obtain ⟨hMem, hSort, hLen, hT, hS⟩ := ih
    dsimp only [TimeSpaceM.ret_bind, TimeSpaceM.time_bind, TimeSpaceM.space_bind,
      TimeSpaceM.ret_step, TimeSpaceM.time_step, TimeSpaceM.space_step, List.length_cons]
      at hLen hT hS ⊢
    refine ⟨fun q => ?_, fun hp => hSort (List.pairwise_cons.mp hp).2,
      by omega, by omega, by omega⟩
    rw [hMem q]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨hq, h1, h2⟩; exact ⟨Or.inr hq, h1, h2⟩
    · rintro ⟨rfl | hq, h1, h2⟩
      · exact absurd ⟨h1, h2⟩ hOut
      · exact ⟨hq, h1, h2⟩

/-- Process one opposite vertical outer pair `(pi, pj)` (`pj.2 < pi.2`) in `O(n)` time and `O(n)`
space, returning the widest valid empty square annulus with `pi` on top and `pj` on bottom (if one
exists). -/
noncomputable def bestCaseOnePair (ptsX : List (ℝ × ℝ)) (pi pj : ℝ × ℝ) :
    TimeSpaceM (Option SquareAnnulus) :=
  if pj.2 < pi.2 then
    let yMid := (pi.2 + pj.2) / 2
    let r := (pi.2 - pj.2) / 2
    let cLo := max pi.1 pj.1 - r
    let cHi := min pi.1 pj.1 + r
    if cLo ≤ cHi then do
      let ptsIJ ← filterYStrip ptsX pj.2 pi.2
      let f ← TimeSpaceM.withSpace (ptsIJ.length + 2) (computeF yMid r ptsIJ)
      let dom ← TimeSpaceM.withSpace (f.length + ptsIJ.length + 4) (buildActiveDomain ptsIJ r)
      let opt ← TimeSpaceM.withSpace (f.length + dom.length + ptsIJ.length + 6)
        (minValidF f dom cLo cHi)
      TimeSpaceM.step 1 (f.length + dom.length + ptsIJ.length + 8)
      match opt with
      | none => return none
      | some (cx, rIn) =>
        if h : 0 ≤ rIn ∧ rIn ≤ r then
          return some ⟨(cx, yMid), rIn, r, h.1, h.2⟩
        else
          return none
    else
      ⟨none, 1, 1⟩
  else
    ⟨none, 1, 1⟩

private theorem bestCaseOnePair_spec {ptsX : List (ℝ × ℝ)} {pi pj : ℝ × ℝ}
    (hSort : List.Pairwise (fun a b => a.1 ≤ b.1) ptsX)
    (hpi : pi ∈ ptsX) :
    (∀ A, (bestCaseOnePair ptsX pi pj).ret = some A → A.IsValidEmpty ptsX.toFinset) ∧
    (∀ A : SquareAnnulus, A.IsValidEmpty ptsX.toFinset → 0 < A.width →
      pi ∈ A.outerSquare.topSide → pj ∈ A.outerSquare.bottomSide →
      ∃ B : SquareAnnulus, (bestCaseOnePair ptsX pi pj).ret = some B ∧ A.width ≤ B.width) ∧
    (bestCaseOnePair ptsX pi pj).time ≤ 95 * ptsX.length + 20 ∧
    (bestCaseOnePair ptsX pi pj).space ≤ 55 * ptsX.length + 20 := by
  by_cases hy : pj.2 < pi.2
  · set yMid := (pi.2 + pj.2) / 2
    set r := (pi.2 - pj.2) / 2
    have hr : 0 < r := by dsimp only [r]; linarith
    set cLo := max pi.1 pj.1 - r
    set cHi := min pi.1 pj.1 + r
    by_cases hc : cLo ≤ cHi
    · have hFilt := filterYStrip_spec ptsX pj.2 pi.2
      set ptsIJ := (filterYStrip ptsX pj.2 pi.2).ret
      have hSortIJ : List.Pairwise (fun a b => a.1 ≤ b.1) ptsIJ := hFilt.2.1 hSort
      have hYIJ : ∀ p ∈ ptsIJ, |p.2 - yMid| < r := fun p hp => by
        obtain ⟨_, h1, h2⟩ := (hFilt.1 p).mp hp
        rw [abs_lt]; dsimp only [yMid, r]; exact ⟨by linarith, by linarith⟩
      have hLenIJ : ptsIJ.length ≤ ptsX.length := hFilt.2.2.1
      obtain ⟨hFEval, _, hFLen⟩ := computeF_spec hr hSortIJ hYIJ
      set f := (computeF yMid r ptsIJ).ret
      have hFT := computeF_time hr hSortIJ hYIJ
      have hFS := computeF_space hr hSortIJ hYIJ
      obtain ⟨hDomMem, hDomPos, hDomPair, hDomLen⟩ := buildActiveDomain_spec hr hSortIJ
      set dom := (buildActiveDomain ptsIJ r).ret
      have hDT := buildActiveDomain_time ptsIJ r
      have hDS := buildActiveDomain_space ptsIJ r
      obtain ⟨hMinSound, hMinOpt⟩ := minValidF_spec hr hc hYIJ hFEval hDomMem hDomPos hDomPair
      set opt := (minValidF f dom cLo cHi).ret
      have hMT := minValidF_time f dom cLo cHi hDomPair
      have hMS := minValidF_space f dom cLo cHi hDomPair
      have hUnfold : bestCaseOnePair ptsX pi pj =
          (do
            let ptsIJ ← filterYStrip ptsX pj.2 pi.2
            let f ← TimeSpaceM.withSpace (ptsIJ.length + 2) (computeF yMid r ptsIJ)
            let dom ← TimeSpaceM.withSpace (f.length + ptsIJ.length + 4) (buildActiveDomain ptsIJ r)
            let opt ← TimeSpaceM.withSpace (f.length + dom.length + ptsIJ.length + 6)
              (minValidF f dom cLo cHi)
            TimeSpaceM.step 1 (f.length + dom.length + ptsIJ.length + 8)
            match opt with
            | none => return none
            | some (cx, rIn) =>
              if h : 0 ≤ rIn ∧ rIn ≤ r then
                return some ⟨(cx, yMid), rIn, r, h.1, h.2⟩
              else
                return none) := by
        simp only [bestCaseOnePair, hy, hc, ↓reduceIte, yMid, r, cLo, cHi]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro A hA
        rw [hUnfold] at hA
        simp only [TimeSpaceM.ret_bind,
          TimeSpaceM.ret_withSpace] at hA
        cases hopt : opt with
        | none =>
          have hopt' : (minValidF (computeF yMid r (filterYStrip ptsX pj.2 pi.2).ret).ret
              (buildActiveDomain (filterYStrip ptsX pj.2 pi.2).ret r).ret cLo cHi).ret = none :=
            hopt
          simp [hopt'] at hA
        | some pair =>
          rcases pair with ⟨cx, rIn⟩
          have hopt' : (minValidF (computeF yMid r (filterYStrip ptsX pj.2 pi.2).ret).ret
              (buildActiveDomain (filterYStrip ptsX pj.2 pi.2).ret r).ret cLo cHi).ret =
              some (cx, rIn) := hopt
          simp only [hopt'] at hA
          split_ifs at hA with hBnd
          · simp only [TimeSpaceM.ret_pure,
            Option.some.injEq] at hA
            subst A
            obtain ⟨hcx1, hcx2, hInU, hrInEq⟩ := hMinSound cx rIn hopt
            have hrInLt : rIn < r := by rw [hrInEq]; exact envF_lt_radius hr ptsIJ cx
            refine ⟨?_, ?_, ?_⟩
            · -- Emptiness: every `q ∈ ptsX` with `dist q (cx, yMid) < r` lies in `ptsIJ`
              intro q hq hOpen
              have hqList : q ∈ ptsX := List.mem_toFinset.mp hq
              have hOpen' : dist q (cx, yMid) < r := hOpen
              have hqY : |q.2 - yMid| < r := by
                rw [dist_prod_eq_max_abs, max_lt_iff] at hOpen'; exact hOpen'.2
              have hqIJ : q ∈ ptsIJ := (hFilt.1 q).mpr
                ⟨hqList, by rw [abs_lt] at hqY; dsimp only [yMid, r] at hqY; linarith,
                         by rw [abs_lt] at hqY; dsimp only [yMid, r] at hqY; linarith⟩
              change dist q (cx, yMid) ≤ rIn
              rw [hrInEq]
              exact le_listMax0_of_mem (List.mem_map.mpr ⟨q, hqIJ, by simp [fPoint_eq_ite, hOpen']⟩)
            · -- Inner nonemptiness: witness from `inActiveDomain ptsIJ r cx`
              obtain ⟨q, hqIJ, hq1, hq2⟩ := hInU
              have hqMem : q ∈ ptsX.toFinset := List.mem_toFinset.mpr ((hFilt.1 q).mp hqIJ).1
              have hqDist : dist q (cx, yMid) < r := by
                rw [dist_prod_eq_max_abs, max_lt_iff, abs_lt]
                exact ⟨⟨by linarith, by linarith⟩, hYIJ q hqIJ⟩
              refine ⟨q, hqMem, ?_⟩
              change dist q (cx, yMid) ≤ rIn
              rw [hrInEq]
              exact le_listMax0_of_mem (List.mem_map.mpr ⟨q, hqIJ, by simp [fPoint_eq_ite, hqDist]⟩)
            · -- Outer nonemptiness: `pi` has `|pi.2 - yMid| = r > rIn`
              refine ⟨pi, List.mem_toFinset.mpr hpi, ?_⟩
              change ¬(dist pi (cx, yMid) ≤ rIn)
              rw [dist_prod_eq_max_abs, max_le_iff, not_and_or]
              right
              have heq : |pi.2 - yMid| = r := by
                rw [show pi.2 - yMid = r by dsimp only [yMid, r]; ring, abs_of_pos hr]
              linarith
          · simp at hA
      · intro A hAVE hAwPos hpiTop hpjBot
        obtain ⟨hEmpty, ⟨qIn, hqInP, hqInMem⟩, _⟩ := hAVE
        simp only [SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
          Square.mem_topSide_iff, Square.mem_bottomSide_iff] at hpiTop hpjBot
        have hCy : A.center.2 = yMid := by dsimp only [yMid]; linarith [hpiTop.1, hpjBot.1]
        have hRo : A.outerRadius = r := by dsimp only [r]; linarith [hpiTop.1, hpjBot.1]
        have hCxLo : cLo ≤ A.center.1 := by
          dsimp only [cLo]
          rw [abs_le] at hpiTop hpjBot
          have := max_le (show pi.1 ≤ A.center.1 + r by linarith [hpiTop.2.2])
            (show pj.1 ≤ A.center.1 + r by linarith [hpjBot.2.2])
          linarith
        have hCxHi : A.center.1 ≤ cHi := by
          dsimp only [cHi]
          rw [abs_le] at hpiTop hpjBot
          have := le_min (show A.center.1 - r ≤ pi.1 by linarith [hpiTop.2.1])
            (show A.center.1 - r ≤ pj.1 by linarith [hpjBot.2.1])
          linarith
        have hqDistLt : dist qIn (A.center.1, yMid) < r := by
          have h1 : dist qIn A.center ≤ A.innerRadius := hqInMem
          have h2 : A.innerRadius < A.outerRadius := sub_pos.mp hAwPos
          have h3 : (A.center.1, yMid) = A.center := Prod.ext rfl hCy.symm
          rw [h3]; linarith
        have hqIJ : qIn ∈ ptsIJ := by
          rw [dist_prod_eq_max_abs, max_lt_iff, abs_lt, abs_lt] at hqDistLt
          exact (hFilt.1 qIn).mpr ⟨List.mem_toFinset.mp hqInP,
            by dsimp only [yMid, r] at hqDistLt; linarith,
            by dsimp only [yMid, r] at hqDistLt; linarith⟩
        have hInU : inActiveDomain ptsIJ r A.center.1 := by
          rw [dist_prod_eq_max_abs, max_lt_iff, abs_lt] at hqDistLt
          exact ⟨qIn, hqIJ, by linarith, by linarith⟩
        have hEnvLe : envF yMid r ptsIJ A.center.1 ≤ A.innerRadius := by
          rw [envF_eq_listMax0, listMax0_le_iff]
          refine ⟨A.innerRadius_nonneg, fun v hv => ?_⟩
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
          simp only [fPoint_eq_ite]
          split_ifs with hlt
          · have hqOpen : q ∈ A.outerSquare.openSet := by
              change dist q A.center < A.outerRadius
              have h3 : A.center = (A.center.1, yMid) := Prod.ext rfl hCy
              rw [h3, hRo]; exact hlt
            have hqIn := hEmpty q (List.mem_toFinset.mpr ((hFilt.1 q).mp hq).1) hqOpen
            have h3 : A.center = (A.center.1, yMid) := Prod.ext rfl hCy
            rw [← h3]; exact hqIn
          · exact A.innerRadius_nonneg
        obtain ⟨cx, rIn, hopt, hrInLe⟩ := hMinOpt A.center.1 hCxLo hCxHi hInU
        obtain ⟨_, _, _, hrInEq⟩ := hMinSound cx rIn hopt
        have hrInNonneg : 0 ≤ rIn := by rw [hrInEq]; exact listMax0_nonneg _
        have hrInLeR : rIn ≤ r := le_of_lt (by rw [hrInEq]; exact envF_lt_radius hr ptsIJ cx)
        refine ⟨⟨(cx, yMid), rIn, r, hrInNonneg, hrInLeR⟩, ?_, ?_⟩
        · rw [hUnfold]
          simp only [TimeSpaceM.ret_bind,
            TimeSpaceM.ret_withSpace]
          have hopt' : (minValidF (computeF yMid r (filterYStrip ptsX pj.2 pi.2).ret).ret
              (buildActiveDomain (filterYStrip ptsX pj.2 pi.2).ret r).ret cLo cHi).ret =
              some (cx, rIn) := hopt
          simp only [hopt', hrInNonneg, hrInLeR, and_self, ↓reduceDIte, TimeSpaceM.ret_pure]
        · change A.outerRadius - A.innerRadius ≤ r - rIn
          linarith
      · rw [hUnfold]
        simp only [TimeSpaceM.time_bind,
          TimeSpaceM.ret_withSpace, TimeSpaceM.time_withSpace,
          TimeSpaceM.time_step]
        have hFiltT := hFilt.2.2.2.1
        dsimp only [ptsIJ, f, dom, opt] at hLenIJ hFLen hFT hDomLen hDT hMT
        cases hopt : (minValidF (computeF yMid r (filterYStrip ptsX pj.2 pi.2).ret).ret
            (buildActiveDomain (filterYStrip ptsX pj.2 pi.2).ret r).ret cLo cHi).ret with
        | none => simp only [TimeSpaceM.time_pure]; omega
        | some pair =>
          rcases pair with ⟨cx, rIn⟩
          dsimp only
          split_ifs <;> simp only [TimeSpaceM.time_pure] <;> omega
      · rw [hUnfold]
        simp only [TimeSpaceM.space_bind, TimeSpaceM.ret_withSpace, TimeSpaceM.space_withSpace,
          TimeSpaceM.space_step]
        have hFiltS := hFilt.2.2.2.2
        dsimp only [ptsIJ, f, dom, opt] at hLenIJ hFLen hFS hDomLen hDS hMS
        cases hopt : (minValidF (computeF yMid r (filterYStrip ptsX pj.2 pi.2).ret).ret
            (buildActiveDomain (filterYStrip ptsX pj.2 pi.2).ret r).ret cLo cHi).ret with
        | none => simp only [TimeSpaceM.space_pure]; omega
        | some pair =>
          rcases pair with ⟨cx, rIn⟩
          dsimp only
          split_ifs <;> simp only [TimeSpaceM.space_pure] <;> omega
    · refine ⟨fun _ h => by simp [bestCaseOnePair, hy, hc, cLo, cHi, r] at h, ?_,
        by simp [bestCaseOnePair, hy, hc, cLo, cHi, r],
        by simp [bestCaseOnePair, hy, hc, cLo, cHi, r]⟩
      intro A _ _ hpiTop hpjBot
      exfalso
      simp only [SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
        Square.mem_topSide_iff, Square.mem_bottomSide_iff] at hpiTop hpjBot
      rw [abs_le] at hpiTop hpjBot
      have hRo : A.outerRadius = r := by dsimp only [r]; linarith [hpiTop.1, hpjBot.1]
      have h1 : cLo ≤ A.center.1 := by
        dsimp only [cLo]
        have := max_le (show pi.1 ≤ A.center.1 + r by linarith [hpiTop.2.2])
          (show pj.1 ≤ A.center.1 + r by linarith [hpjBot.2.2])
        linarith
      have h2 : A.center.1 ≤ cHi := by
        dsimp only [cHi]
        have := le_min (show A.center.1 - r ≤ pi.1 by linarith [hpiTop.2.1])
          (show A.center.1 - r ≤ pj.1 by linarith [hpjBot.2.1])
        linarith
      exact hc (le_trans h1 h2)
  · refine ⟨fun _ h => by simp [bestCaseOnePair, hy] at h, ?_,
      by simp [bestCaseOnePair, hy], by simp [bestCaseOnePair, hy]⟩
    intro A _ hAwPos hpiTop hpjBot
    exfalso
    simp only [SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
      Square.mem_topSide_iff, Square.mem_bottomSide_iff] at hpiTop hpjBot
    have hroPos : 0 < A.outerRadius := by
      have : 0 < A.outerRadius - A.innerRadius := hAwPos
      linarith [A.innerRadius_nonneg]
    exact hy (by linarith [hpiTop.1, hpjBot.1])

/-- Keep the wider candidate `Option SquareAnnulus`. -/
@[expose] noncomputable def pickBetterSq (cand best : Option SquareAnnulus) :
    Option SquareAnnulus :=
  match cand, best with
  | none, b => b
  | some A, none => some A
  | some A, some B => if B.width < A.width then some A else some B

/-- Inner loop of Case (i): test fixed top point `pi` against every candidate bottom point in
`js`. -/
noncomputable def bestCaseOneInner (ptsX : List (ℝ × ℝ)) (pi : ℝ × ℝ) (js : List (ℝ × ℝ))
    (best : Option SquareAnnulus) : TimeSpaceM (Option SquareAnnulus) :=
  match js with
  | [] => ⟨best, 1, 1⟩
  | pj :: rest => do
    let cand ← bestCaseOnePair ptsX pi pj
    TimeSpaceM.step 1 1
    bestCaseOneInner ptsX pi rest (pickBetterSq cand best)

/-- Outer loop of Case (i): test every candidate top point in `is` against every bottom point in
`ptsX`. -/
noncomputable def bestCaseOneOuter (ptsX is : List (ℝ × ℝ)) (best : Option SquareAnnulus) :
    TimeSpaceM (Option SquareAnnulus) :=
  match is with
  | [] => ⟨best, 1, 1⟩
  | pi :: rest => do
    let best1 ← bestCaseOneInner ptsX pi ptsX best
    TimeSpaceM.step 1 1
    bestCaseOneOuter ptsX rest best1

/-- Full Case (i) vertical pass over all ordered pairs `(p_i, p_j)` in `O(n³)` time and `O(n)`
space. -/
noncomputable def bestCaseOneVert (ptsX : List (ℝ × ℝ)) : TimeSpaceM (Option SquareAnnulus) :=
  bestCaseOneOuter ptsX ptsX none

private theorem pickBetterSq_spec {P : Finset (ℝ × ℝ)} {cand best : Option SquareAnnulus}
    (hC : ∀ A, cand = some A → A.IsValidEmpty P)
    (hB : ∀ A, best = some A → A.IsValidEmpty P) :
    (∀ A, pickBetterSq cand best = some A → A.IsValidEmpty P) ∧
    (∀ A, cand = some A → ∃ W, pickBetterSq cand best = some W ∧ A.width ≤ W.width) ∧
    (∀ B, best = some B → ∃ W, pickBetterSq cand best = some W ∧ B.width ≤ W.width) := by
  cases cand with
  | none => exact ⟨hB, (fun _ h => by cases h), fun B h => ⟨B, h, le_rfl⟩⟩
  | some A =>
    cases best with
    | none =>
      exact ⟨fun X h => by cases h; exact hC A rfl, fun X h => by cases h; exact ⟨A, rfl, le_rfl⟩,
        fun _ h => by cases h⟩
    | some B =>
      simp only [pickBetterSq]
      split_ifs with hlt
      · exact ⟨fun X h => by cases h; exact hC A rfl,
          fun X h => by cases h; exact ⟨A, rfl, le_rfl⟩,
          fun X h => by cases h; exact ⟨A, rfl, le_of_lt hlt⟩⟩
      · exact ⟨fun X h => by cases h; exact hB B rfl,
          fun X h => by cases h; exact ⟨B, rfl, not_lt.mp hlt⟩,
          fun X h => by cases h; exact ⟨B, rfl, le_rfl⟩⟩

private theorem bestCaseOneInner_spec {ptsX : List (ℝ × ℝ)}
    (hSort : List.Pairwise (fun a b => a.1 ≤ b.1) ptsX)
    {pi : ℝ × ℝ} (hpi : pi ∈ ptsX) (js : List (ℝ × ℝ)) (hjs : ∀ q ∈ js, q ∈ ptsX)
    (best : Option SquareAnnulus) (hBest : ∀ A, best = some A → A.IsValidEmpty ptsX.toFinset) :
    (∀ A, (bestCaseOneInner ptsX pi js best).ret = some A → A.IsValidEmpty ptsX.toFinset) ∧
    (∀ B, best = some B → ∃ W, (bestCaseOneInner ptsX pi js best).ret = some W ∧
      B.width ≤ W.width) ∧
    (∀ pj ∈ js, ∀ A : SquareAnnulus, A.IsValidEmpty ptsX.toFinset → 0 < A.width →
      pi ∈ A.outerSquare.topSide → pj ∈ A.outerSquare.bottomSide →
      ∃ W, (bestCaseOneInner ptsX pi js best).ret = some W ∧ A.width ≤ W.width) ∧
    (bestCaseOneInner ptsX pi js best).time ≤ js.length * (95 * ptsX.length + 21) + 1 ∧
    (bestCaseOneInner ptsX pi js best).space ≤ 55 * ptsX.length + 20 := by
  induction js generalizing best with
  | nil =>
    exact ⟨hBest, fun B h => ⟨B, h, le_rfl⟩, (fun _ h => by cases h),
      by simp [bestCaseOneInner], by simp [bestCaseOneInner]⟩
  | cons pj rest ih =>
    have hPair := bestCaseOnePair_spec (pj := pj) hSort hpi
    set cand := (bestCaseOnePair ptsX pi pj).ret
    obtain ⟨hPS, hPC, hPB⟩ := pickBetterSq_spec hPair.1 hBest
    obtain ⟨hS, hMon, hCov, hT, hSp⟩ := ih (fun q hq => hjs q (List.mem_cons_of_mem _ hq))
      (pickBetterSq cand best) hPS
    simp only [bestCaseOneInner, TimeSpaceM.ret_bind, TimeSpaceM.time_bind, TimeSpaceM.space_bind,
      TimeSpaceM.time_step, TimeSpaceM.space_step, List.length_cons]
    refine ⟨hS, fun B hB => ?_, fun q hq A hAVE hAw hTop hBot => ?_, ?_, ?_⟩
    · obtain ⟨W1, hW1, h1⟩ := hPB B hB
      obtain ⟨W2, hW2, h2⟩ := hMon W1 hW1
      exact ⟨W2, hW2, le_trans h1 h2⟩
    · rcases List.mem_cons.mp hq with rfl | hq'
      · obtain ⟨W0, hW0, h0⟩ := hPair.2.1 A hAVE hAw hTop hBot
        obtain ⟨W1, hW1, h1⟩ := hPC W0 hW0
        obtain ⟨W2, hW2, h2⟩ := hMon W1 hW1
        exact ⟨W2, hW2, le_trans h0 (le_trans h1 h2)⟩
      · exact hCov q hq' A hAVE hAw hTop hBot
    · have h1 := hPair.2.2.1
      dsimp only [cand] at hT
      have hEq : (rest.length + 1) * (95 * ptsX.length + 21) + 1 =
          rest.length * (95 * ptsX.length + 21) + 1 + (95 * ptsX.length + 21) := by ring
      omega
    · have h1 := hPair.2.2.2
      dsimp only [cand] at hSp
      omega

private theorem bestCaseOneOuter_spec {ptsX : List (ℝ × ℝ)}
    (hSort : List.Pairwise (fun a b => a.1 ≤ b.1) ptsX)
    (is : List (ℝ × ℝ)) (his : ∀ p ∈ is, p ∈ ptsX)
    (best : Option SquareAnnulus) (hBest : ∀ A, best = some A → A.IsValidEmpty ptsX.toFinset) :
    (∀ A, (bestCaseOneOuter ptsX is best).ret = some A → A.IsValidEmpty ptsX.toFinset) ∧
    (∀ B, best = some B → ∃ W, (bestCaseOneOuter ptsX is best).ret = some W ∧
      B.width ≤ W.width) ∧
    (∀ pi ∈ is, ∀ pj ∈ ptsX, ∀ A : SquareAnnulus, A.IsValidEmpty ptsX.toFinset → 0 < A.width →
      pi ∈ A.outerSquare.topSide → pj ∈ A.outerSquare.bottomSide →
      ∃ W, (bestCaseOneOuter ptsX is best).ret = some W ∧ A.width ≤ W.width) ∧
    (bestCaseOneOuter ptsX is best).time ≤
      is.length * (ptsX.length * (95 * ptsX.length + 21) + 2) + 1 ∧
    (bestCaseOneOuter ptsX is best).space ≤ 55 * ptsX.length + 20 := by
  induction is generalizing best with
  | nil =>
    exact ⟨hBest, fun B h => ⟨B, h, le_rfl⟩, (fun _ h => by cases h),
      by simp [bestCaseOneOuter], by simp [bestCaseOneOuter]⟩
  | cons pi rest ih =>
    have hpi : pi ∈ ptsX := his pi List.mem_cons_self
    obtain ⟨hInS, hInMon, hInCov, hInT, hInSp⟩ :=
      bestCaseOneInner_spec hSort hpi ptsX (fun _ h => h) best hBest
    obtain ⟨hS, hMon, hCov, hT, hSp⟩ := ih (fun p hp => his p (List.mem_cons_of_mem _ hp))
      (bestCaseOneInner ptsX pi ptsX best).ret hInS
    simp only [bestCaseOneOuter, TimeSpaceM.ret_bind, TimeSpaceM.time_bind, TimeSpaceM.space_bind,
      TimeSpaceM.time_step, TimeSpaceM.space_step, List.length_cons]
    refine ⟨hS, fun B hB => ?_, fun p hp q hq A hAVE hAw hTop hBot => ?_, ?_, ?_⟩
    · obtain ⟨W1, hW1, h1⟩ := hInMon B hB
      obtain ⟨W2, hW2, h2⟩ := hMon W1 hW1
      exact ⟨W2, hW2, le_trans h1 h2⟩
    · rcases List.mem_cons.mp hp with rfl | hp'
      · obtain ⟨W1, hW1, h1⟩ := hInCov q hq A hAVE hAw hTop hBot
        obtain ⟨W2, hW2, h2⟩ := hMon W1 hW1
        exact ⟨W2, hW2, le_trans h1 h2⟩
      · exact hCov p hp' q hq A hAVE hAw hTop hBot
    · have hEq : (rest.length + 1) * (ptsX.length * (95 * ptsX.length + 21) + 2) + 1 =
          rest.length * (ptsX.length * (95 * ptsX.length + 21) + 2) + 1 +
            (ptsX.length * (95 * ptsX.length + 21) + 2) := by ring
      omega
    · omega

/-- Specification, `O(n³)` time bound, and `O(n)` space bound for `bestCaseOneVert`. -/
theorem bestCaseOneVert_spec {ptsX : List (ℝ × ℝ)}
    (hSort : List.Pairwise (fun a b => a.1 ≤ b.1) ptsX) :
    (∀ A, (bestCaseOneVert ptsX).ret = some A → A.IsValidEmpty ptsX.toFinset) ∧
    (∀ A : SquareAnnulus, A.IsValidEmpty ptsX.toFinset → 0 < A.width →
      (∃ p ∈ ptsX.toFinset, p ∈ A.outerSquare.topSide) →
      (∃ q ∈ ptsX.toFinset, q ∈ A.outerSquare.bottomSide) →
      ∃ W, (bestCaseOneVert ptsX).ret = some W ∧ A.width ≤ W.width) ∧
    (bestCaseOneVert ptsX).time ≤ 95 * ptsX.length ^ 3 + 21 * ptsX.length ^ 2 +
      2 * ptsX.length + 1 ∧
    (bestCaseOneVert ptsX).space ≤ 55 * ptsX.length + 20 := by
  obtain ⟨hS, _, hCov, hT, hSp⟩ :=
    bestCaseOneOuter_spec hSort ptsX (fun _ h => h) none (fun _ h => by cases h)
  refine ⟨hS, fun A hAVE hAw ⟨p, hp, hTop⟩ ⟨q, hq, hBot⟩ =>
      hCov p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq) A hAVE hAw hTop hBot, ?_, hSp⟩
  have hEq : ptsX.length * (ptsX.length * (95 * ptsX.length + 21) + 2) + 1 =
      95 * ptsX.length ^ 3 + 21 * ptsX.length ^ 2 + 2 * ptsX.length + 1 := by ring
  simpa [bestCaseOneVert, hEq] using hT

/-! ### Coordinate Swap Symmetry for Horizontal Opposite Outer Pairs -/

/-- Swap `x` and `y` coordinates of a `SquareAnnulus`. -/
@[expose] def swapSquareAnnulus (A : SquareAnnulus) : SquareAnnulus where
  center := A.center.swap
  innerRadius := A.innerRadius
  outerRadius := A.outerRadius
  innerRadius_nonneg := A.innerRadius_nonneg
  inner_le_outer := A.inner_le_outer

private theorem dist_swap_right (p q : ℝ × ℝ) : dist p.swap q = dist p q.swap := by
  simp only [dist_prod_eq_max_abs, Prod.swap, max_comm]

private theorem swapSquareAnnulus_validEmpty {A : SquareAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty (P.image Prod.swap)) :
    (swapSquareAnnulus A).IsValidEmpty P := by
  obtain ⟨hEmpty, ⟨p, hp, hpIn⟩, ⟨q, hq, hqOut⟩⟩ := hA
  refine ⟨fun r hr hOpen => ?_, ?_, ?_⟩
  · have hrS : r.swap ∈ P.image Prod.swap := Finset.mem_image_of_mem _ hr
    have hOpenS : r.swap ∈ A.outerSquare.openSet := by
      change dist r.swap A.center < A.outerRadius
      have h1 : dist r A.center.swap < A.outerRadius := hOpen
      rwa [dist_swap_right]
    have hInS : dist r.swap A.center ≤ A.innerRadius := hEmpty r.swap hrS hOpenS
    change dist r A.center.swap ≤ A.innerRadius
    rwa [← dist_swap_right]
  · obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
    have h1 : dist p0.swap A.center ≤ A.innerRadius := hpIn
    exact ⟨p0, hp0, by change dist p0 A.center.swap ≤ A.innerRadius; rwa [← dist_swap_right]⟩
  · obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
    refine ⟨q0, hq0, fun h => hqOut ?_⟩
    have h1 : dist q0 A.center.swap ≤ A.innerRadius := h
    change dist q0.swap A.center ≤ A.innerRadius
    rwa [dist_swap_right]

private theorem swapSquareAnnulus_validEmpty_of {A : SquareAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) :
    (swapSquareAnnulus A).IsValidEmpty (P.image Prod.swap) := by
  have hImg : (P.image Prod.swap).image Prod.swap = P := by
    ext ⟨x, y⟩; simp [Finset.mem_image]
  exact swapSquareAnnulus_validEmpty (by rwa [hImg])

/-! ### Explicit `O(1)`-Time Realization of Positive-Width `ExtSquareAnnulus` -/

/-- Explicitly realize an `ExtSquareAnnulus` into a finite `SquareAnnulus` using a bounding box
`bb = (xMin, xMax, yMin, yMax)` of `P` in `O(1)` time and `O(1)` space. -/
noncomputable def realizeExtSquareAnnulus (bb : ℝ × ℝ × ℝ × ℝ) (E : ExtSquareAnnulus) :
    SquareAnnulus :=
  match E with
  | .finite A => A
  | .lCorridor L =>
    let M := max (|L.corner.1 - bb.1|)
      (max (|L.corner.1 - bb.2.1|)
        (max (|L.corner.2 - bb.2.2.1|) (|L.corner.2 - bb.2.2.2|)))
    let R := M + L.width + 1
    have hR : 0 ≤ R := by
      have h1 : 0 ≤ |L.corner.1 - bb.1| := abs_nonneg _
      have h2 : |L.corner.1 - bb.1| ≤ M := le_max_left _ _
      dsimp only [R]; linarith [L.width_nonneg]
    ⟨(L.corner.1 + L.quadrant.sx * (R + L.width), L.corner.2 + L.quadrant.sy * (R + L.width)),
      R, R + L.width, hR, by linarith [L.width_nonneg]⟩
  | .strip S =>
    let M := max (max (|S.lo - bb.1|) (|S.lo - bb.2.1|))
      (max (max (|S.lo - bb.2.2.1|) (|S.lo - bb.2.2.2|))
        (max (bb.2.1 - bb.1) (bb.2.2.2 - bb.2.2.1)))
    let R := M + S.width + 1
    have hSw : 0 ≤ S.width := sub_nonneg.mpr S.lo_le_hi
    have hR : 0 ≤ R := by
      have h1 : 0 ≤ |S.lo - bb.1| := abs_nonneg _
      have h2 : |S.lo - bb.1| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
      dsimp only [R]; linarith
    match S.orientation with
    | .vertical =>
      ⟨(S.lo - R, (bb.2.2.1 + bb.2.2.2) / 2), R, R + S.width, hR, by linarith⟩
    | .horizontal =>
      ⟨((bb.1 + bb.2.1) / 2, S.lo - R), R, R + S.width, hR, by linarith⟩

private theorem realizeExtSquareAnnulus_spec {P : Finset (ℝ × ℝ)} {bb : ℝ × ℝ × ℝ × ℝ}
    {E : ExtSquareAnnulus}
    (hBB : ∀ p ∈ P, bb.1 ≤ p.1 ∧ p.1 ≤ bb.2.1 ∧ bb.2.2.1 ≤ p.2 ∧ p.2 ≤ bb.2.2.2)
    (hE : E.IsValidEmpty P) (hPos : 0 < E.width) :
    (realizeExtSquareAnnulus bb E).IsValidEmpty P ∧
    (realizeExtSquareAnnulus bb E).width = E.width := by
  cases E with
  | finite A => exact ⟨hE, rfl⟩
  | lCorridor L =>
    set M := max (|L.corner.1 - bb.1|)
      (max (|L.corner.1 - bb.2.1|)
        (max (|L.corner.2 - bb.2.2.1|) (|L.corner.2 - bb.2.2.2|)))
    set R := M + L.width + 1
    set A := realizeExtSquareAnnulus bb (.lCorridor L)
    have hAW : A.width = L.width := by simp [A, realizeExtSquareAnnulus, SquareAnnulus.width_eq_sub]
    have hDistEq : ∀ p ∈ P,
        dist p A.center =
          max (R + L.width - L.quadrant.sx * (p.1 - L.corner.1))
              (R + L.width - L.quadrant.sy * (p.2 - L.corner.2)) := by
      intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := hBB p hp
      have hm1 : |L.corner.1 - bb.1| ≤ M := le_max_left _ _
      have hm2 : |L.corner.1 - bb.2.1| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      have hm3 : |L.corner.2 - bb.2.2.1| ≤ M :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hm4 : |L.corner.2 - bb.2.2.2| ≤ M :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hxAbs : |p.1 - L.corner.1| < R := by
        rw [abs_lt]; rw [abs_le] at hm1 hm2
        dsimp only [R]; constructor <;> linarith [L.width_nonneg]
      have hyAbs : |p.2 - L.corner.2| < R := by
        rw [abs_lt]; rw [abs_le] at hm3 hm4
        dsimp only [R]; constructor <;> linarith [L.width_nonneg]
      have hsxSq : L.quadrant.sx * L.quadrant.sx = 1 := by
        cases L.quadrant <;> norm_num [Quadrant.sx_topRight, Quadrant.sx_topLeft,
          Quadrant.sx_bottomLeft, Quadrant.sx_bottomRight]
      have hsySq : L.quadrant.sy * L.quadrant.sy = 1 := by
        cases L.quadrant <;> norm_num [Quadrant.sy_topRight, Quadrant.sy_topLeft,
          Quadrant.sy_bottomLeft, Quadrant.sy_bottomRight]
      have hsxAbs : |L.quadrant.sx| = 1 := by cases L.quadrant <;> norm_num [Quadrant.sx_topRight,
        Quadrant.sx_topLeft, Quadrant.sx_bottomLeft, Quadrant.sx_bottomRight]
      have hsyAbs : |L.quadrant.sy| = 1 := by cases L.quadrant <;> norm_num [Quadrant.sy_topRight,
        Quadrant.sy_topLeft, Quadrant.sy_bottomLeft, Quadrant.sy_bottomRight]
      have hxTerm : |p.1 - A.center.1| = R + L.width - L.quadrant.sx * (p.1 - L.corner.1) := by
        have h1' : |p.1 - A.center.1| = |L.quadrant.sx * (A.center.1 - p.1)| := by
          rw [abs_mul, hsxAbs, one_mul, abs_sub_comm]
        have h2' : L.quadrant.sx * (A.center.1 - p.1) =
            R + L.width - L.quadrant.sx * (p.1 - L.corner.1) := by
          change L.quadrant.sx * (L.corner.1 + L.quadrant.sx * (R + L.width) - p.1) = _
          calc L.quadrant.sx * (L.corner.1 + L.quadrant.sx * (R + L.width) - p.1)
              = (L.quadrant.sx * L.quadrant.sx) * (R + L.width) -
                  L.quadrant.sx * (p.1 - L.corner.1) := by ring
            _ = R + L.width - L.quadrant.sx * (p.1 - L.corner.1) := by rw [hsxSq, one_mul]
        have hpos' : 0 < R + L.width - L.quadrant.sx * (p.1 - L.corner.1) := by
          cases L.quadrant <;> simp only [Quadrant.sx_topRight, Quadrant.sx_topLeft,
            Quadrant.sx_bottomLeft, Quadrant.sx_bottomRight] <;> rw [abs_lt] at hxAbs <;>
            linarith [L.width_nonneg]
        rw [h1', h2', abs_of_pos hpos']
      have hyTerm : |p.2 - A.center.2| = R + L.width - L.quadrant.sy * (p.2 - L.corner.2) := by
        have h1' : |p.2 - A.center.2| = |L.quadrant.sy * (A.center.2 - p.2)| := by
          rw [abs_mul, hsyAbs, one_mul, abs_sub_comm]
        have h2' : L.quadrant.sy * (A.center.2 - p.2) =
            R + L.width - L.quadrant.sy * (p.2 - L.corner.2) := by
          change L.quadrant.sy * (L.corner.2 + L.quadrant.sy * (R + L.width) - p.2) = _
          calc L.quadrant.sy * (L.corner.2 + L.quadrant.sy * (R + L.width) - p.2)
              = (L.quadrant.sy * L.quadrant.sy) * (R + L.width) -
                  L.quadrant.sy * (p.2 - L.corner.2) := by ring
            _ = R + L.width - L.quadrant.sy * (p.2 - L.corner.2) := by rw [hsySq, one_mul]
        have hpos' : 0 < R + L.width - L.quadrant.sy * (p.2 - L.corner.2) := by
          cases L.quadrant <;> simp only [Quadrant.sy_topRight, Quadrant.sy_topLeft,
            Quadrant.sy_bottomLeft, Quadrant.sy_bottomRight] <;> rw [abs_lt] at hyAbs <;>
            linarith [L.width_nonneg]
        rw [h1', h2', abs_of_pos hpos']
      rw [dist_prod_eq_max_abs, hxTerm, hyTerm]
    obtain ⟨hLEmpty, ⟨pIn, hpIn, hpInMem⟩, ⟨pOut, hpOut, hpOutMem⟩⟩ := hE
    refine ⟨⟨?_, ?_, ?_⟩, hAW⟩
    · intro p hp hOpen
      have h1 : dist p A.center < R + L.width := hOpen
      rw [hDistEq p hp, max_lt_iff] at h1
      have hOpenL : p ∈ L.openOuter := ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hInL := hLEmpty p hp hOpenL
      change dist p A.center ≤ R
      rw [hDistEq p hp, max_le_iff]
      exact ⟨by linarith [hInL.1], by linarith [hInL.2]⟩
    · refine ⟨pIn, hpIn, ?_⟩
      change dist pIn A.center ≤ R
      rw [hDistEq pIn hpIn, max_le_iff]
      exact ⟨by linarith [hpInMem.1], by linarith [hpInMem.2]⟩
    · refine ⟨pOut, hpOut, fun hIn => hpOutMem ?_⟩
      have h1 : dist pOut A.center ≤ R := hIn
      rw [hDistEq pOut hpOut, max_le_iff] at h1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  | strip S =>
    set M := max (max (|S.lo - bb.1|) (|S.lo - bb.2.1|))
      (max (max (|S.lo - bb.2.2.1|) (|S.lo - bb.2.2.2|))
        (max (bb.2.1 - bb.1) (bb.2.2.2 - bb.2.2.1)))
    set R := M + S.width + 1
    obtain ⟨hSEmpty, ⟨pL, hpL, hpLLe⟩, ⟨pR, hpR, hpRGe⟩, _⟩ := hE
    have hSwPos : 0 < S.width := hPos
    cases hOri : S.orientation with
    | vertical =>
      have hR0 : 0 ≤ R := by
        have h1 : 0 ≤ |S.lo - bb.1| := abs_nonneg _
        have h2 : |S.lo - bb.1| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
        dsimp only [R]; linarith
      have hRealEq : realizeExtSquareAnnulus bb (.strip S) =
          ⟨(S.lo - R, (bb.2.2.1 + bb.2.2.2) / 2), R, R + S.width, hR0, by linarith⟩ := by
        simp [realizeExtSquareAnnulus, hOri, R, M]
      rw [hRealEq]
      have hCoord : ∀ p ∈ P,
          |p.1 - (S.lo - R)| = R + (p.1 - S.lo) ∧
          |p.2 - (bb.2.2.1 + bb.2.2.2) / 2| < R := by
        intro p hp
        obtain ⟨h1, h2, h3, h4⟩ := hBB p hp
        have hm1 : |S.lo - bb.1| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
        have hm2 : |S.lo - bb.2.1| ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
        have hdy : bb.2.2.2 - bb.2.2.1 ≤ M :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        rw [abs_le] at hm1 hm2
        refine ⟨?_, ?_⟩
        · rw [show p.1 - (S.lo - R) = R + (p.1 - S.lo) by ring,
            abs_of_pos (by dsimp only [R]; linarith)]
        · rw [abs_lt]; dsimp only [R]; constructor <;> linarith
      refine ⟨⟨?_, ?_, ?_⟩, by simp [SquareAnnulus.width_eq_sub]⟩
      · intro p hp hOpen
        have h1 : dist p (S.lo - R, (bb.2.2.1 + bb.2.2.2) / 2) < R + S.width := hOpen
        rw [dist_prod_eq_max_abs, max_lt_iff, (hCoord p hp).1] at h1
        have hpLe : p.1 ≤ S.lo := by
          by_contra hgt
          have h2 : S.lo < p.1 := not_le.mp hgt
          have h3 : p.1 < S.hi := by
            have := h1.1
            change R + (p.1 - S.lo) < R + (S.hi - S.lo) at this
            linarith
          exact hSEmpty p hp (by simpa [hOri] using And.intro h2 h3)
        change dist p (S.lo - R, (bb.2.2.1 + bb.2.2.2) / 2) ≤ R
        rw [dist_prod_eq_max_abs, max_le_iff, (hCoord p hp).1]
        exact ⟨by linarith, le_of_lt (hCoord p hp).2⟩
      · refine ⟨pL, hpL, ?_⟩
        simp only [AxisStrip.coord_vertical, hOri] at hpLLe
        change dist pL (S.lo - R, (bb.2.2.1 + bb.2.2.2) / 2) ≤ R
        rw [dist_prod_eq_max_abs, max_le_iff, (hCoord pL hpL).1]
        exact ⟨by linarith, le_of_lt (hCoord pL hpL).2⟩
      · refine ⟨pR, hpR, ?_⟩
        simp only [AxisStrip.coord_vertical, hOri] at hpRGe
        change ¬(dist pR (S.lo - R, (bb.2.2.1 + bb.2.2.2) / 2) ≤ R)
        rw [dist_prod_eq_max_abs, max_le_iff, (hCoord pR hpR).1, not_and_or]
        left
        have : S.lo < S.hi := sub_pos.mp hSwPos
        linarith
    | horizontal =>
      have hR0 : 0 ≤ R := by
        have h1 : 0 ≤ |S.lo - bb.1| := abs_nonneg _
        have h2 : |S.lo - bb.1| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
        dsimp only [R]; linarith
      have hRealEq : realizeExtSquareAnnulus bb (.strip S) =
          ⟨((bb.1 + bb.2.1) / 2, S.lo - R), R, R + S.width, hR0, by linarith⟩ := by
        simp [realizeExtSquareAnnulus, hOri, R, M]
      rw [hRealEq]
      have hCoord : ∀ p ∈ P,
          |p.2 - (S.lo - R)| = R + (p.2 - S.lo) ∧
          |p.1 - (bb.1 + bb.2.1) / 2| < R := by
        intro p hp
        obtain ⟨h1, h2, h3, h4⟩ := hBB p hp
        have hm1 : |S.lo - bb.2.2.1| ≤ M :=
          le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
        have hm2 : |S.lo - bb.2.2.2| ≤ M :=
          le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
        have hdx : bb.2.1 - bb.1 ≤ M :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        rw [abs_le] at hm1 hm2
        refine ⟨?_, ?_⟩
        · rw [show p.2 - (S.lo - R) = R + (p.2 - S.lo) by ring,
            abs_of_pos (by dsimp only [R]; linarith)]
        · rw [abs_lt]; dsimp only [R]; constructor <;> linarith
      refine ⟨⟨?_, ?_, ?_⟩, by simp [SquareAnnulus.width_eq_sub]⟩
      · intro p hp hOpen
        have h1 : dist p ((bb.1 + bb.2.1) / 2, S.lo - R) < R + S.width := hOpen
        rw [dist_prod_eq_max_abs, max_lt_iff, (hCoord p hp).1] at h1
        have hpLe : p.2 ≤ S.lo := by
          by_contra hgt
          have h2 : S.lo < p.2 := not_le.mp hgt
          have h3 : p.2 < S.hi := by
            have := h1.2
            change R + (p.2 - S.lo) < R + (S.hi - S.lo) at this
            linarith
          exact hSEmpty p hp (by simpa [hOri] using And.intro h2 h3)
        change dist p ((bb.1 + bb.2.1) / 2, S.lo - R) ≤ R
        rw [dist_prod_eq_max_abs, max_le_iff, (hCoord p hp).1]
        exact ⟨le_of_lt (hCoord p hp).2, by linarith⟩
      · refine ⟨pL, hpL, ?_⟩
        simp only [AxisStrip.coord_horizontal, hOri] at hpLLe
        change dist pL ((bb.1 + bb.2.1) / 2, S.lo - R) ≤ R
        rw [dist_prod_eq_max_abs, max_le_iff, (hCoord pL hpL).1]
        exact ⟨le_of_lt (hCoord pL hpL).2, by linarith⟩
      · refine ⟨pR, hpR, ?_⟩
        simp only [AxisStrip.coord_horizontal, hOri] at hpRGe
        change ¬(dist pR ((bb.1 + bb.2.1) / 2, S.lo - R) ≤ R)
        rw [dist_prod_eq_max_abs, max_le_iff, (hCoord pR hpR).1, not_and_or]
        right
        have : S.lo < S.hi := sub_pos.mp hSwPos
        linarith

/-! ### Full `O(n³)`-Time, `O(n)`-Space Algorithm for MaxESA (Theorem 2) -/

/-- Pick the wider of two `ExtSquareAnnulus` candidates. -/
@[expose] noncomputable def pickBetterExtSq (E1 E2 : ExtSquareAnnulus) : ExtSquareAnnulus :=
  if E1.width < E2.width then E2 else E1

/-- Local `O(n)`-time, `O(1)`-space bounding box scan. -/
private noncomputable def sqBBoxLoop (rest : List (ℝ × ℝ)) (xMin xMax yMin yMax : ℝ) :
    TimeSpaceM (ℝ × ℝ × ℝ × ℝ) :=
  match rest with
  | [] => return (xMin, xMax, yMin, yMax)
  | p :: ps => do
    TimeSpaceM.step 1 1
    sqBBoxLoop ps (min xMin p.1) (max xMax p.1) (min yMin p.2) (max yMax p.2)

/-- Compute a maximum-width empty axis-parallel square annulus for `pts` in `O(n³)` time and `O(n)`
space (`main.tex:546–563`). -/
noncomputable def computeMaxEmptySquareAnnulus (pts : List (ℝ × ℝ)) : TimeSpaceM SquareAnnulus :=
  match pts with
  | [] => ⟨⟨(0, 0), 0, 0, le_rfl, le_rfl⟩, 1, 1⟩
  | p0 :: ps => do
    let n := (p0 :: ps).length
    let ptsX ← sortByX (p0 :: ps)
    let ptsY ← TimeSpaceM.withSpace (n + 1) (sortByY (p0 :: ps))
    let bb ← TimeSpaceM.withSpace (2 * n + 2) (sqBBoxLoop ps p0.1 p0.1 p0.2 p0.2)
    let bestStrip ← TimeSpaceM.withSpace (2 * n + 6) (computeWidestStripGivenSorted ptsX ptsY)
    let bestL ← TimeSpaceM.withSpace (2 * n + 8) (computeWidestLCorridor (p0 :: ps))
    let bestVOpt ← TimeSpaceM.withSpace (2 * n + 10) (bestCaseOneVert ptsX)
    let ptsSwap := ptsY.map Prod.swap
    TimeSpaceM.step (n + 1) (3 * n + 12)
    let bestHSwapOpt ← TimeSpaceM.withSpace (3 * n + 12) (bestCaseOneVert ptsSwap)
    TimeSpaceM.step 1 (3 * n + 14)
    let e0 := pickBetterExtSq (.strip bestStrip) (.lCorridor bestL)
    let e1 := match bestVOpt with | none => e0 | some A => pickBetterExtSq e0 (.finite A)
    let e2 := match bestHSwapOpt with
      | none => e1
      | some A => pickBetterExtSq e1 (.finite (swapSquareAnnulus A))
    return realizeExtSquareAnnulus bb e2

private theorem sqBBoxLoop_spec (rest : List (ℝ × ℝ)) (a b c d : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) :
    let res := (sqBBoxLoop rest a b c d).ret
    res.1 ≤ a ∧ b ≤ res.2.1 ∧ res.2.2.1 ≤ c ∧ d ≤ res.2.2.2 ∧
    (∀ p ∈ rest, res.1 ≤ p.1 ∧ p.1 ≤ res.2.1 ∧ res.2.2.1 ≤ p.2 ∧ p.2 ≤ res.2.2.2) ∧
    (sqBBoxLoop rest a b c d).time = rest.length ∧
    (sqBBoxLoop rest a b c d).space ≤ 1 := by
  induction rest generalizing a b c d with
  | nil =>
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, (fun _ h => by cases h), rfl, by simp [sqBBoxLoop]⟩
  | cons q qs ih =>
    have h1 := ih (min a q.1) (max b q.1) (min c q.2) (max d q.2)
      (le_trans (min_le_left _ _) (le_trans hab (le_max_left _ _)))
      (le_trans (min_le_left _ _) (le_trans hcd (le_max_left _ _)))
    simp only [sqBBoxLoop, TimeSpaceM.ret_bind, TimeSpaceM.time_bind, TimeSpaceM.space_bind,
      TimeSpaceM.time_step, TimeSpaceM.space_step, List.length_cons]
    refine ⟨le_trans h1.1 (min_le_left _ _), le_trans (le_max_left _ _) h1.2.1,
      le_trans h1.2.2.1 (min_le_left _ _), le_trans (le_max_left _ _) h1.2.2.2.1, fun p hp => ?_,
      by omega, max_le le_rfl h1.2.2.2.2.2.2⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨le_trans h1.1 (min_le_right _ _), le_trans (le_max_right _ _) h1.2.1,
        le_trans h1.2.2.1 (min_le_right _ _), le_trans (le_max_right _ _) h1.2.2.2.1⟩
    · exact h1.2.2.2.2.1 p hp'

private theorem pickBetterExtSq_spec {P : Finset (ℝ × ℝ)} {E1 E2 : ExtSquareAnnulus}
    (h1 : E1.IsValidEmpty P) (h2 : E2.IsValidEmpty P) :
    (pickBetterExtSq E1 E2).IsValidEmpty P ∧
    E1.width ≤ (pickBetterExtSq E1 E2).width ∧
    E2.width ≤ (pickBetterExtSq E1 E2).width := by
  simp only [pickBetterExtSq]
  split_ifs with hlt
  · exact ⟨h2, le_of_lt hlt, le_rfl⟩
  · exact ⟨h1, le_rfl, not_lt.mp hlt⟩

/-- Exact correctness and optimality of `computeMaxEmptySquareAnnulus` for every point list with
at least two distinct points. -/
theorem computeMaxEmptySquareAnnulus_correct (pts : List (ℝ × ℝ))
    (hCard : 2 ≤ pts.toFinset.card) :
    (computeMaxEmptySquareAnnulus pts).ret.IsMaxWidth pts.toFinset := by
  cases pts with
  | nil => simp at hCard
  | cons p0 ps =>
    set P := (p0 :: ps).toFinset
    obtain ⟨hSortX, hPermX⟩ := sortByX_spec (p0 :: ps)
    obtain ⟨hSortY, hPermY⟩ := sortByY_spec (p0 :: ps)
    set ptsX := (sortByX (p0 :: ps)).ret
    set ptsY := (sortByY (p0 :: ps)).ret
    have hPtsXFin : ptsX.toFinset = P := by ext q; simp [P, hPermX.mem_iff]
    have hPtsYFin : ptsY.toFinset = P := by ext q; simp [P, hPermY.mem_iff]
    have hBBSpec := sqBBoxLoop_spec ps p0.1 p0.1 p0.2 p0.2 le_rfl le_rfl
    set bb := (sqBBoxLoop ps p0.1 p0.1 p0.2 p0.2).ret
    have hBBAll : ∀ p ∈ P, bb.1 ≤ p.1 ∧ p.1 ≤ bb.2.1 ∧ bb.2.2.1 ≤ p.2 ∧ p.2 ≤ bb.2.2.2 := by
      intro p hp
      rcases List.mem_cons.mp (List.mem_toFinset.mp hp) with rfl | hp'
      · exact ⟨hBBSpec.1, hBBSpec.2.1, hBBSpec.2.2.1, hBBSpec.2.2.2.1⟩
      · exact hBBSpec.2.2.2.2.1 p hp'
    obtain ⟨hStripVE, hStripOpt⟩ :=
      computeWidestStripGivenSorted_spec (p0 :: ps) ptsX ptsY hSortX hPermX hSortY hPermY hCard
    set bestStrip := (computeWidestStripGivenSorted ptsX ptsY).ret
    obtain ⟨hLVE, hLOpt⟩ := computeWidestLCorridor_correct (p0 :: ps) hCard
    set bestL := (computeWidestLCorridor (p0 :: ps)).ret
    have hVertSpec := bestCaseOneVert_spec hSortX
    set bestVOpt := (bestCaseOneVert ptsX).ret
    set ptsSwap := ptsY.map Prod.swap
    have hSortSwap : List.Pairwise (fun a b => a.1 ≤ b.1) ptsSwap :=
      List.pairwise_map.mpr hSortY
    have hSwapFin : ptsSwap.toFinset = P.image Prod.swap := by
      ext q; simp [ptsSwap, ← hPtsYFin]
    have hHorizSpec := bestCaseOneVert_spec hSortSwap
    set bestHSwapOpt := (bestCaseOneVert ptsSwap).ret
    set e0 := pickBetterExtSq (.strip bestStrip) (.lCorridor bestL)
    obtain ⟨he0VE, hStripLe0, hLLe0⟩ := pickBetterExtSq_spec (P := P)
      (E1 := .strip bestStrip) (E2 := .lCorridor bestL) hStripVE hLVE
    set e1 := match bestVOpt with | none => e0 | some A => pickBetterExtSq e0 (.finite A)
    have he1Spec : e1.IsValidEmpty P ∧ e0.width ≤ e1.width ∧
        (∀ A, bestVOpt = some A → A.width ≤ e1.width) := by
      cases hV : bestVOpt with
      | none => exact ⟨by simpa [e1, hV] using he0VE, by simp [e1, hV], fun _ h => by cases h⟩
      | some A =>
        have hAVE : A.IsValidEmpty P := hPtsXFin ▸ hVertSpec.1 A hV
        obtain ⟨h1, h2, h3⟩ := pickBetterExtSq_spec (P := P) (E1 := e0) (E2 := .finite A)
          he0VE hAVE
        exact ⟨by simpa [e1, hV] using h1, by simpa [e1, hV] using h2,
          fun B hB => by cases hB; simpa [e1, hV] using h3⟩
    set e2 := match bestHSwapOpt with
      | none => e1
      | some A => pickBetterExtSq e1 (.finite (swapSquareAnnulus A))
    have he2Spec : e2.IsValidEmpty P ∧ e1.width ≤ e2.width ∧
        (∀ A, bestHSwapOpt = some A → A.width ≤ e2.width) := by
      cases hH : bestHSwapOpt with
      | none => exact ⟨by simpa [e2, hH] using he1Spec.1, by simp [e2, hH], fun _ h => by cases h⟩
      | some A =>
        have hAVE : (swapSquareAnnulus A).IsValidEmpty P :=
          swapSquareAnnulus_validEmpty (hSwapFin ▸ hHorizSpec.1 A hH)
        obtain ⟨h1, h2, h3⟩ := pickBetterExtSq_spec (P := P) (E1 := e1)
          (E2 := .finite (swapSquareAnnulus A)) he1Spec.1 hAVE
        exact ⟨by simpa [e2, hH] using h1, by simpa [e2, hH] using h2,
          fun B hB => by
            cases hB
            have h3' : (swapSquareAnnulus A).width ≤
                (pickBetterExtSq e1 (.finite (swapSquareAnnulus A))).width := h3
            simpa [e2, hH, swapSquareAnnulus, SquareAnnulus.width_eq_sub] using h3'⟩
    have he2Pos : 0 < e2.width := by
      obtain ⟨S0, hS0VE, hS0Pos⟩ := exists_pos_width_strip hCard
      have h1 : S0.width ≤ bestStrip.width := hStripOpt S0 hS0VE
      have h2 : bestStrip.width ≤ e0.width := hStripLe0
      linarith [he1Spec.2.1, he2Spec.2.1]
    obtain ⟨hFinVE, hFinW⟩ := realizeExtSquareAnnulus_spec hBBAll he2Spec.1 he2Pos
    have hRetEq : (computeMaxEmptySquareAnnulus (p0 :: ps)).ret =
        realizeExtSquareAnnulus bb e2 := by
      simp only [computeMaxEmptySquareAnnulus, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure,
        TimeSpaceM.ret_withSpace, ptsX, ptsY, bb, bestStrip, bestL, bestVOpt,
        ptsSwap, bestHSwapOpt, e0, e1, e2]
    rw [hRetEq]
    refine ⟨hFinVE, fun B hBVE => ?_⟩
    obtain ⟨E, hEVE, hEC, hBW⟩ := exists_canonical_extSquareAnnulus_ge hBVE
    rw [hFinW]
    refine le_trans hBW ?_
    cases E with
    | strip S =>
      exact le_trans (hStripOpt S hEVE) (le_trans hStripLe0 (le_trans he1Spec.2.1 he2Spec.2.1))
    | lCorridor L =>
      exact le_trans (hLOpt L hEVE) (le_trans hLLe0 (le_trans he1Spec.2.1 he2Spec.2.1))
    | finite A =>
      by_cases hAwPos : 0 < A.width
      · rcases hEC.2 with ⟨hTop, hBot⟩ | ⟨hLeft, hRight⟩
        · obtain ⟨W, hW, hAW⟩ := hVertSpec.2.1 A (hPtsXFin.symm ▸ hEVE) hAwPos
            (by rwa [hPtsXFin]) (by rwa [hPtsXFin])
          exact le_trans hAW (le_trans (he1Spec.2.2 W hW) he2Spec.2.1)
        · have hAsVE : (swapSquareAnnulus A).IsValidEmpty ptsSwap.toFinset := by
            rw [hSwapFin]; exact swapSquareAnnulus_validEmpty_of hEVE
          have hTopS : ∃ p ∈ ptsSwap.toFinset, p ∈ (swapSquareAnnulus A).outerSquare.topSide := by
            obtain ⟨p, hp, hR⟩ := hRight
            refine ⟨p.swap, by rw [hSwapFin]; exact Finset.mem_image_of_mem _ hp, ?_⟩
            simpa [swapSquareAnnulus, Square.mem_topSide_iff, Square.mem_rightSide_iff, Prod.swap,
              Set.mem_ofPred_eq] using hR
          have hBotS : ∃ p ∈ ptsSwap.toFinset,
              p ∈ (swapSquareAnnulus A).outerSquare.bottomSide := by
            obtain ⟨p, hp, hL⟩ := hLeft
            refine ⟨p.swap, by rw [hSwapFin]; exact Finset.mem_image_of_mem _ hp, ?_⟩
            simpa [swapSquareAnnulus, Square.mem_bottomSide_iff, Square.mem_leftSide_iff, Prod.swap,
              Set.mem_ofPred_eq] using hL
          obtain ⟨W, hW, hAW⟩ := hHorizSpec.2.1 (swapSquareAnnulus A) hAsVE hAwPos hTopS hBotS
          exact le_trans hAW (he2Spec.2.2 W hW)
      · exact le_trans (not_lt.mp hAwPos) (le_of_lt he2Pos)

/-- Helper: `Nat.clog 2 (n + 1) ≤ n` for all `n ≥ 1`. -/
private theorem clog_two_succ_le (n : ℕ) (hn : 1 ≤ n) : Nat.clog 2 (n + 1) ≤ n := by
  rw [Nat.clog_le_iff_le_pow one_lt_two]
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have h1 := ih (by omega)
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega

/-- Concrete `O(n³)` time bound for `computeMaxEmptySquareAnnulus`. -/
theorem computeMaxEmptySquareAnnulus_time (pts : List (ℝ × ℝ)) :
    (computeMaxEmptySquareAnnulus pts).time ≤ 396 * pts.length ^ 3 + 373 * pts.length ^ 2 +
      16 * pts.length + 34 := by
  cases pts with
  | nil => simp [computeMaxEmptySquareAnnulus]
  | cons p0 ps =>
    set n := (p0 :: ps).length
    have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
    have hclog : Nat.clog 2 (n + 1) ≤ n := clog_two_succ_le n hn1
    have hclogN : Nat.clog 2 n ≤ n := le_trans (Nat.clog_mono_right 2 (Nat.le_succ n)) hclog
    obtain ⟨hSortX, hPermX⟩ := sortByX_spec (p0 :: ps)
    obtain ⟨hSortY, hPermY⟩ := sortByY_spec (p0 :: ps)
    set ptsX := (sortByX (p0 :: ps)).ret
    set ptsY := (sortByY (p0 :: ps)).ret
    have hLenX : ptsX.length = n := hPermX.length_eq
    have hLenY : ptsY.length = n := hPermY.length_eq
    set ptsSwap := ptsY.map Prod.swap
    have hSortSwap : List.Pairwise (fun a b => a.1 ≤ b.1) ptsSwap :=
      List.pairwise_map.mpr hSortY
    have hLenSwap : ptsSwap.length = n := by simp [ptsSwap, hLenY]
    have hTX : (sortByX (p0 :: ps)).time ≤ n * Nat.clog 2 n + 3 * n + 3 := sortByX_time (p0 :: ps)
    have hTY : (sortByY (p0 :: ps)).time ≤ n * Nat.clog 2 n + 3 * n + 3 := sortByY_time (p0 :: ps)
    have hTBB := (sqBBoxLoop_spec ps p0.1 p0.1 p0.2 p0.2 le_rfl le_rfl).2.2.2.2.2.1
    have hTStrip := computeWidestStripGivenSorted_time ptsX ptsY
    have hTL : (computeWidestLCorridor (p0 :: ps)).time ≤
        206 * n ^ 2 * Nat.clog 2 (n + 1) + 325 * n ^ 2 + 23 :=
      computeWidestLCorridor_time (p0 :: ps)
    have hTV := (bestCaseOneVert_spec hSortX).2.2.1
    have hTH := (bestCaseOneVert_spec hSortSwap).2.2.1
    rw [hLenX] at hTV hTStrip
    rw [hLenY] at hTStrip
    rw [hLenSwap] at hTH
    have hNLog : n * Nat.clog 2 n ≤ n ^ 2 := by
      calc n * Nat.clog 2 n ≤ n * n := Nat.mul_le_mul_left n hclogN
        _ = n ^ 2 := (sq n).symm
    have hN2Log : n ^ 2 * Nat.clog 2 (n + 1) ≤ n ^ 3 := by
      calc n ^ 2 * Nat.clog 2 (n + 1) ≤ n ^ 2 * n := Nat.mul_le_mul_left (n ^ 2) hclog
        _ = n ^ 3 := by ring
    have hExpand : (computeMaxEmptySquareAnnulus (p0 :: ps)).time =
        (sortByX (p0 :: ps)).time + (sortByY (p0 :: ps)).time +
        (sqBBoxLoop ps p0.1 p0.1 p0.2 p0.2).time +
        (computeWidestStripGivenSorted ptsX ptsY).time +
        (computeWidestLCorridor (p0 :: ps)).time +
        (bestCaseOneVert ptsX).time + (n + 1) +
        (bestCaseOneVert ptsSwap).time + 1 := by
      simp [computeMaxEmptySquareAnnulus, ptsX, ptsY, ptsSwap, n, Nat.add_assoc]
    rw [hExpand]
    have h206 : 206 * n ^ 2 * Nat.clog 2 (n + 1) ≤ 206 * n ^ 3 := by
      calc 206 * n ^ 2 * Nat.clog 2 (n + 1) = 206 * (n ^ 2 * Nat.clog 2 (n + 1)) := by ring
        _ ≤ 206 * n ^ 3 := Nat.mul_le_mul_left 206 hN2Log
    have hPsLen : ps.length + 1 = n := rfl
    omega

/-- Concrete `O(n)` peak space bound for `computeMaxEmptySquareAnnulus`. -/
theorem computeMaxEmptySquareAnnulus_space (pts : List (ℝ × ℝ)) :
    (computeMaxEmptySquareAnnulus pts).space ≤ 58 * pts.length + 67 := by
  cases pts with
  | nil => simp [computeMaxEmptySquareAnnulus]
  | cons p0 ps =>
    set n := (p0 :: ps).length
    obtain ⟨hSortX, hPermX⟩ := sortByX_spec (p0 :: ps)
    obtain ⟨hSortY, hPermY⟩ := sortByY_spec (p0 :: ps)
    set ptsX := (sortByX (p0 :: ps)).ret
    set ptsY := (sortByY (p0 :: ps)).ret
    have hLenX : ptsX.length = n := hPermX.length_eq
    have hLenY : ptsY.length = n := hPermY.length_eq
    set ptsSwap := ptsY.map Prod.swap
    have hSortSwap : List.Pairwise (fun a b => a.1 ≤ b.1) ptsSwap :=
      List.pairwise_map.mpr hSortY
    have hLenSwap : ptsSwap.length = n := by simp [ptsSwap, hLenY]
    have hSX : (sortByX (p0 :: ps)).space ≤ 3 * n + 1 := sortByX_space (p0 :: ps)
    have hSY : (sortByY (p0 :: ps)).space ≤ 3 * n + 1 := sortByY_space (p0 :: ps)
    have hSBB := (sqBBoxLoop_spec ps p0.1 p0.1 p0.2 p0.2 le_rfl le_rfl).2.2.2.2.2.2
    have hSStrip := computeWidestStripGivenSorted_space ptsX ptsY
    have hSL : (computeWidestLCorridor (p0 :: ps)).space ≤ 56 * n + 59 :=
      computeWidestLCorridor_space (p0 :: ps)
    have hSV := (bestCaseOneVert_spec hSortX).2.2.2
    have hSH := (bestCaseOneVert_spec hSortSwap).2.2.2
    rw [hLenX] at hSV
    rw [hLenSwap] at hSH
    have hExpand : (computeMaxEmptySquareAnnulus (p0 :: ps)).space =
        max (sortByX (p0 :: ps)).space
          (max (n + 1 + (sortByY (p0 :: ps)).space)
            (max (2 * n + 2 + (sqBBoxLoop ps p0.1 p0.1 p0.2 p0.2).space)
              (max (2 * n + 6 + (computeWidestStripGivenSorted ptsX ptsY).space)
                (max (2 * n + 8 + (computeWidestLCorridor (p0 :: ps)).space)
                  (max (2 * n + 10 + (bestCaseOneVert ptsX).space)
                    (max (3 * n + 12)
                      (max (3 * n + 12 + (bestCaseOneVert ptsSwap).space)
                        (max (3 * n + 14) 0)))))))) := by
      simp [computeMaxEmptySquareAnnulus, ptsX, ptsY, ptsSwap, n]
    rw [hExpand]
    omega

/-! ### Unconditional Existence, Observation 1 (`obs:sq_conf`), and Theorem 2 (`thm:sq`) -/

/-- Every finite point set `P` with at least two distinct points admits a maximum-width empty
axis-parallel square annulus. -/
theorem exists_maxWidth_squareAnnulus {P : Finset (ℝ × ℝ)} (hP : 2 ≤ P.card) :
    ∃ A : SquareAnnulus, A.IsMaxWidth P := by
  have hCard : 2 ≤ P.toList.toFinset.card := by simpa [Finset.toList_toFinset] using hP
  refine ⟨(computeMaxEmptySquareAnnulus P.toList).ret, ?_⟩
  simpa [Finset.toList_toFinset] using computeMaxEmptySquareAnnulus_correct P.toList hCard

/-- **Observation 1 (`obs:sq_conf`, `main.tex:317–337`)**: for every finite point set `P` with
`2 ≤ P.card`, there exists a maximum-width empty extended square annulus in one of the three
canonical configurations: (i) finite square annulus with points of `P` on two opposite outer sides,
(ii) tight axis-parallel L-shaped corridor, or (iii) tight axis-parallel strip. -/
theorem obs_sq_conf {P : Finset (ℝ × ℝ)} (hP : 2 ≤ P.card) :
    ∃ E : ExtSquareAnnulus, E.IsMaxWidth P ∧ E.IsCanonicalConfig P :=
  obs_sq_conf_of_exists (exists_maxWidth_squareAnnulus hP)

/-- **Theorem 2 (`thm:sq`, `main.tex:546–563`)**: given a set `P` of `n` points in the plane
(`≥ 2` distinct points), `computeMaxEmptySquareAnnulus` computes a maximum-width empty axis-parallel
square annulus in `O(n³)` time using `O(n)` space. -/
theorem thm_sq :
    (∀ pts : List (ℝ × ℝ), 2 ≤ pts.toFinset.card →
      (computeMaxEmptySquareAnnulus pts).ret.IsMaxWidth pts.toFinset) ∧
    (∃ f : ℕ → ℕ,
      (∀ pts : List (ℝ × ℝ), (computeMaxEmptySquareAnnulus pts).time ≤ f pts.length) ∧
      (fun n : ℕ => (f n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 3)) ∧
    (∃ g : ℕ → ℕ,
      (∀ pts : List (ℝ × ℝ), (computeMaxEmptySquareAnnulus pts).space ≤ g pts.length) ∧
      (fun n : ℕ => (g n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ))) := by
  refine ⟨computeMaxEmptySquareAnnulus_correct, ?_, ?_⟩
  · refine ⟨fun n => 396 * n ^ 3 + 373 * n ^ 2 + 16 * n + 34,
      computeMaxEmptySquareAnnulus_time, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨819, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    have h2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    push_cast
    linarith
  · refine ⟨fun n => 58 * n + 67, computeMaxEmptySquareAnnulus_space, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨125, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    linarith

/-- Concrete 5-point general-position witness certifying joint non-vacuity and strictly positive
optimal width for `obs_sq_conf` and `thm_sq` on an intended-domain planar point set (all five
`x`-coordinates and all five `y`-coordinates pairwise distinct). -/
theorem squareAnnulus_nonvacuity_witness :
    let pts : List (ℝ × ℝ) := [(0, 0), (5, 1), (4, 6), (1, 5), (2, 3)]
    pts.toFinset.card = 5 ∧
    (pts.map Prod.fst).Nodup ∧
    (pts.map Prod.snd).Nodup ∧
    (computeMaxEmptySquareAnnulus pts).ret.IsMaxWidth pts.toFinset ∧
    0 < (computeMaxEmptySquareAnnulus pts).ret.width := by
  intro pts
  have hNodupX : (pts.map Prod.fst).Nodup := by
    simp only [pts, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    norm_num
  have hNodupY : (pts.map Prod.snd).Nodup := by
    simp only [pts, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    norm_num
  have hCard : pts.toFinset.card = 5 := by
    rw [List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst hNodupX)]
    rfl
  have hMax := computeMaxEmptySquareAnnulus_correct pts (by omega)
  obtain ⟨Spos, hSpos, hWpos⟩ := exists_pos_width_squareAnnulus (by omega : 2 ≤ pts.toFinset.card)
  exact ⟨hCard, hNodupX, hNodupY, hMax, lt_of_lt_of_le hWpos (hMax.2 Spos hSpos)⟩

end Papers.arxiv_1811_06217
