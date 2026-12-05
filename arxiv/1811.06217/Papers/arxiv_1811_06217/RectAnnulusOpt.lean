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

public import Papers.arxiv_1811_06217.RectDecisionTrees

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-Top Optimization for Empty Rectangular Annuli (Algorithm 2 & Lemma 4)

This module formalizes Section 4.3 (Algorithm 2 `alg:ours1`, `main.tex:1007–1032`, and Lemma 4
`lem:correct_opt`, `main.tex:1035–1102`) of Sang Won Bae, Arpita Baral, and Priya Ranjan Sinha
Mahapatra, *"Maximum-Width Empty Square and Rectangular Annulus"* (`arXiv:1811.06217`).

To handle arbitrary point sets without general-position assumptions, points strictly below `y(p_i)`
are grouped into strictly decreasing `y`-levels `L_0, ..., L_{m-1}`: all points `p_j ∈ L_t` share
the exact same augmented range-gap tree `𝒳_{ij}` holding `L_0 ∪ ... ∪ L_{t-1}`, and the width
pointer `k` is guarded by `k < m` (`ws.size`) and advances monotonically across all `p_j` and
`j = ∞`.

## Main definitions

- `Papers.arxiv_1811_06217.optTopAnchoredFixedTopGiven`: `O(n log n)`-time, `O(n)`-space fixed-
  top optimization given prebuilt `D : SegDragStruct` and `y`-descending point list `ptsYDesc`.
- `Papers.arxiv_1811_06217.optTopAnchoredFixedTop`: Standalone Algorithm 2 (`alg:ours1`,
  `main.tex:1007–1032`) building `D` and `ptsYDesc` from `pts` and `pi`.

## Main results

- `Papers.arxiv_1811_06217.optTopAnchoredFixedTopGiven_spec`: Soundness, top-anchored
  optimality, `O(n log n)` time, and `O(n)` extra space given prebuilt structures.
- `Papers.arxiv_1811_06217.lem_correct_opt`: Lemma 4 (`lem:correct_opt`, `main.tex:1035–1102`).
-/

namespace Papers.arxiv_1811_06217

public section

/-! ### Linear-time filtering and distinct-`y` level grouping -/

private noncomputable def filterBelowY : List (ℝ × ℝ) → ℝ → TimeSpaceM (List (ℝ × ℝ))
  | [], _ => ⟨[], 1, 1⟩
  | p :: rest, yTop =>
    let m := filterBelowY rest yTop
    if p.2 < yTop then ⟨p :: m.ret, m.time + 1, max m.space (rest.length + 2)⟩
    else ⟨m.ret, m.time + 1, max m.space (rest.length + 1)⟩

private theorem filterBelowY_spec (pts : List (ℝ × ℝ)) (yTop : ℝ) :
    (filterBelowY pts yTop).ret = pts.filter (fun p => decide (p.2 < yTop)) ∧
    (filterBelowY pts yTop).time ≤ pts.length + 1 ∧
    (filterBelowY pts yTop).space ≤ pts.length + 1 := by
  induction pts with
  | nil => simp [filterBelowY]
  | cons p rest ih =>
    unfold filterBelowY
    by_cases h : p.2 < yTop
    · simp only [h, ↓reduceIte, List.filter_cons, decide_true]
      exact ⟨congrArg (p :: ·) ih.1, by simp only [List.length_cons]; omega,
        by simp only [List.length_cons]; omega⟩
    · simp only [h, ↓reduceIte, List.filter_cons]
      exact ⟨ih.1, by simp only [List.length_cons]; omega,
        by simp only [List.length_cons]; omega⟩

private noncomputable def groupByY : List (ℝ × ℝ) → TimeSpaceM (List (ℝ × List (ℝ × ℝ)))
  | [] => ⟨[], 1, 1⟩
  | p :: rest =>
    let m := groupByY rest
    match m.ret with
    | [] => ⟨[(p.2, [p])], m.time + 1, max m.space 2⟩
    | (y0, g0) :: tail =>
      if p.2 = y0 then
        ⟨(y0, p :: g0) :: tail, m.time + 1, max m.space (rest.length + 2)⟩
      else
        ⟨(p.2, [p]) :: (y0, g0) :: tail, m.time + 1, max m.space (rest.length + 2)⟩

private theorem groupByY_spec {pts : List (ℝ × ℝ)}
    (hSort : List.Pairwise (fun a b => b.2 ≤ a.2) pts) :
    let lv := (groupByY pts).ret
    (∀ grp ∈ lv, grp.2 ≠ [] ∧ ∀ p ∈ grp.2, p.2 = grp.1) ∧
    lv.Pairwise (fun a b => b.1 < a.1) ∧
    (∀ p, p ∈ pts ↔ ∃ grp ∈ lv, p ∈ grp.2) ∧
    (lv.map (fun grp => grp.2.length)).sum = pts.length ∧
    lv.length ≤ pts.length ∧
    (groupByY pts).time ≤ pts.length + 1 ∧
    (groupByY pts).space ≤ pts.length + 2 := by
  induction pts with
  | nil =>
    simp [groupByY]
  | cons p rest ih =>
    rw [List.pairwise_cons] at hSort
    obtain ⟨hHead, hTail⟩ := hSort
    obtain ⟨hGrp, hPw, hMem, hSum, hLen, hT, hSp⟩ := ih hTail
    unfold groupByY
    cases hEq : (groupByY rest).ret with
    | nil =>
      have hRestNil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons q qs =>
          obtain ⟨grp, hgrp, _⟩ := (hMem q).mp (List.mem_cons_self ..)
          rw [hEq] at hgrp; cases hgrp
      subst hRestNil
      dsimp only; rw [hEq]
      refine ⟨?_, by simp, ?_, by simp, by simp, by simp [groupByY], by simp [groupByY]⟩
      · intro grp hg; simp only [List.mem_singleton] at hg; subst hg
        exact ⟨List.cons_ne_nil p [], fun q hq => by rw [List.mem_singleton] at hq; rw [hq]⟩
      · intro q; simp
    | cons hd tail =>
      rcases hd with ⟨y0, g0⟩
      rw [hEq] at hGrp hPw hMem hSum hLen
      have hG0ne : g0 ≠ [] := (hGrp (y0, g0) (List.mem_cons_self ..)).1
      have hY0le : y0 ≤ p.2 := by
        cases hG0 : g0 with
        | nil => exact absurd hG0 hG0ne
        | cons q qs =>
          have hqRest : q ∈ rest := (hMem q).mpr ⟨(y0, g0), List.mem_cons_self .., by simp [hG0]⟩
          have hqy : q.2 = y0 := (hGrp (y0, g0) (List.mem_cons_self ..)).2 q (by simp [hG0])
          exact hqy ▸ hHead q hqRest
      dsimp only; rw [hEq]
      by_cases hpEq : p.2 = y0
      · simp only [hpEq, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_, ?_, by simp only [List.length_cons]; omega,
          by simp only [List.length_cons]; omega⟩
        · intro grp hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · refine ⟨List.cons_ne_nil p g0, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hpEq
            · exact (hGrp (y0, g0) (List.mem_cons_self ..)).2 q hq'
          · exact hGrp grp (List.mem_cons_of_mem _ hg')
        · rw [List.pairwise_cons] at hPw ⊢; exact hPw
        · intro q
          constructor
          · intro hq
            rcases List.mem_cons.mp hq with hqp | hq'
            · subst hqp
              exact ⟨(y0, q :: g0), List.mem_cons_self .., List.mem_cons_self ..⟩
            · obtain ⟨grp, hgrp, hqg⟩ := (hMem q).mp hq'
              rcases List.mem_cons.mp hgrp with rfl | hgrp'
              · exact ⟨(y0, p :: g0), List.mem_cons_self .., List.mem_cons_of_mem _ hqg⟩
              · exact ⟨grp, List.mem_cons_of_mem _ hgrp', hqg⟩
          · rintro ⟨grp, hgrp, hqg⟩
            rcases List.mem_cons.mp hgrp with rfl | hgrp'
            · rcases List.mem_cons.mp hqg with hqp | hqg'
              · subst hqp; exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ ((hMem q).mpr ⟨(y0, g0), List.mem_cons_self .., hqg'⟩)
            · exact List.mem_cons_of_mem _ ((hMem q).mpr ⟨grp, List.mem_cons_of_mem _ hgrp', hqg⟩)
        · simp only [List.map_cons, List.sum_cons, List.length_cons] at hSum ⊢
          omega
        · simp only [List.length_cons] at hLen ⊢; omega
      · simp only [hpEq, ↓reduceIte]
        have hY0lt : y0 < p.2 := lt_of_le_of_ne hY0le (Ne.symm hpEq)
        refine ⟨?_, ?_, ?_, ?_, ?_, by simp only [List.length_cons]; omega,
          by simp only [List.length_cons]; omega⟩
        · intro grp hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact ⟨List.cons_ne_nil p [], fun q hq => by rw [List.mem_singleton] at hq; rw [hq]⟩
          · exact hGrp grp hg'
        · rw [List.pairwise_cons]
          refine ⟨fun b hb => ?_, hPw⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hY0lt
          · exact lt_trans ((List.pairwise_cons.mp hPw).1 b hb') hY0lt
        · intro q
          constructor
          · intro hq
            rcases List.mem_cons.mp hq with hqp | hq'
            · subst hqp
              exact ⟨(q.2, [q]), List.mem_cons_self .., List.mem_cons_self ..⟩
            · obtain ⟨grp, hgrp, hqg⟩ := (hMem q).mp hq'
              exact ⟨grp, List.mem_cons_of_mem _ hgrp, hqg⟩
          · rintro ⟨grp, hgrp, hqg⟩
            rcases List.mem_cons.mp hgrp with rfl | hgrp'
            · simp only [List.mem_singleton] at hqg; subst hqg; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ ((hMem q).mpr ⟨grp, hgrp', hqg⟩)
        · simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at hSum ⊢
          omega
        · simp only [List.length_cons] at hLen ⊢; omega

/-! ### Batch insertion into `RangeGapTree` -/

private noncomputable def insertPointsX (T : RangeGapTree) :
    List (ℝ × ℝ) → TimeSpaceM RangeGapTree
  | [] => ⟨T, 1, 1⟩
  | p :: rest =>
    let m1 := T.insertX p.1
    let m2 := insertPointsX m1.ret rest
    ⟨m2.ret, m1.time + m2.time + 1, max m1.space m2.space⟩

private theorem insertPointsX_spec {T : RangeGapTree} {S : Set ℝ} (hT : T.WF S)
    (ps : List (ℝ × ℝ))
    (hIn : ∀ p ∈ ps, ∃ (i : ℕ) (hi : i < T.xs.size), T.xs[i]'hi = p.1) :
    (insertPointsX T ps).ret.WF (S ∪ {x : ℝ | ∃ p ∈ ps, p.1 = x}) ∧
    (insertPointsX T ps).ret.xs = T.xs ∧
    (insertPointsX T ps).ret.wordSpace = T.wordSpace ∧
    (insertPointsX T ps).time ≤ ps.length * (2 * Nat.clog 2 (T.xs.size + 1) + 3) + 1 ∧
    (insertPointsX T ps).space ≤ 10 := by
  induction ps generalizing T S with
  | nil =>
    refine ⟨?_, rfl, rfl, by simp [insertPointsX], by simp [insertPointsX]⟩
    have hEq : S ∪ {x : ℝ | ∃ p ∈ ([] : List (ℝ × ℝ)), p.1 = x} = S := by ext x; simp
    simpa [insertPointsX, hEq] using hT
  | cons p rest ih =>
    have hpIn : ∃ (i : ℕ) (hi : i < T.xs.size), T.xs[i]'hi = p.1 := hIn p (List.mem_cons_self ..)
    have hT1 := T.insertX_wf hT hpIn
    have hXs1 := T.insertX_xs p.1
    have hWs1 := T.insertX_wordSpace p.1
    have hTime1 := T.insertX_time hT p.1
    have hSp1 := T.insertX_space p.1
    have hInRest : ∀ q ∈ rest,
        ∃ (i : ℕ) (hi : i < (T.insertX p.1).ret.xs.size),
          (T.insertX p.1).ret.xs[i]'hi = q.1 := by
      intro q hq; rw [hXs1]; exact hIn q (List.mem_cons_of_mem _ hq)
    obtain ⟨hWf2, hXs2, hWs2, hTime2, hSp2⟩ := ih hT1 hInRest
    have hSetEq : (S ∪ {p.1}) ∪ {x : ℝ | ∃ q ∈ rest, q.1 = x} =
        S ∪ {x : ℝ | ∃ q ∈ p :: rest, q.1 = x} := by
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons]
      constructor
      · rintro ((h | rfl) | ⟨q, hq, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨q, Or.inr hq, rfl⟩
      · rintro (h | ⟨q, rfl | hq, rfl⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨q, hq, rfl⟩
    unfold insertPointsX
    refine ⟨hSetEq ▸ hWf2, hXs2.trans hXs1, hWs2.trans hWs1, ?_, ?_⟩
    · dsimp only; rw [hXs1] at hTime2
      have hMul : (p :: rest).length * (2 * Nat.clog 2 (T.xs.size + 1) + 3) + 1 =
          rest.length * (2 * Nat.clog 2 (T.xs.size + 1) + 3) + 1 +
          (2 * Nat.clog 2 (T.xs.size + 1) + 3) := by
        simp only [List.length_cons]; ring
      omega
    · dsimp only; omega

/-! ### Monotone width-pointer loop (`advanceKAux`, `scanGroup`, `scanLevels`) -/

private def BestInv (P : Finset (ℝ × ℝ)) (ws : Array ℝ) (k : ℕ)
    (best : Option ExtRectAnnulus) : Prop :=
  (∀ A, best = some A → A.IsValidEmpty P) ∧
  (0 < k → ∀ (hk1 : k - 1 < ws.size), ∃ A, best = some A ∧ ws[k - 1]'hk1 ≤ A.width)

private noncomputable def advanceKAux (D : SegDragStruct) (T : RangeGapTree)
    (pi : ℝ × ℝ) (jOpt : Option (ℝ × ℝ)) (ws : Array ℝ) :
    ℕ → ℕ → Option ExtRectAnnulus → TimeSpaceM (ℕ × Option ExtRectAnnulus)
  | 0, k, best => ⟨(k, best), 1, 1⟩
  | fuel + 1, k, best =>
    if hk : k < ws.size then
      let m := decideRectAnnulusWithTrees D T pi jOpt (ws[k]'hk)
      match m.ret with
      | some A =>
        let mNext := advanceKAux D T pi jOpt ws fuel (k + 1) (some A)
        ⟨mNext.ret, m.time + mNext.time + 1, max m.space mNext.space⟩
      | none =>
        ⟨(k, best), m.time + 1, max m.space 1⟩
    else
      ⟨(k, best), 1, 1⟩

private theorem advanceKAux_spec {D : SegDragStruct} {T : RangeGapTree} {pts : List (ℝ × ℝ)}
    {pi : ℝ × ℝ} (hpi : pi ∈ pts.toFinset) {jOpt : Option (ℝ × ℝ)}
    (hD : D.WF pts) (hT : T.WF (stripXSet pts.toFinset pi jOpt))
    (hTsize : T.xs.size ≤ pts.length)
    {ws : Array ℝ}
    (hwsPos : ∀ i (hi : i < ws.size), 0 < ws[i]'hi)
    (hwsMono : ∀ i j (hi : i < ws.size) (hj : j < ws.size), i ≤ j → ws[i]'hi ≤ ws[j]'hj)
    (fuel k : ℕ) (best : Option ExtRectAnnulus)
    (hkLe : k ≤ ws.size) (hFuel : ws.size - k ≤ fuel)
    (hInv : BestInv pts.toFinset ws k best) :
    let res := advanceKAux D T pi jOpt ws fuel k best
    let k' := res.ret.1
    let best' := res.ret.2
    k ≤ k' ∧ k' ≤ ws.size ∧
    BestInv pts.toFinset ws k' best' ∧
    (∀ idx (hidx : idx < ws.size),
      RectDecisionPred pts.toFinset pi jOpt (ws[idx]'hidx) → idx < k') ∧
    res.time ≤ (k' - k + 1) * (98 * Nat.clog 2 (pts.length + 1) + 152) + 1 ∧
    res.space ≤ 4 := by
  induction fuel generalizing k best with
  | zero =>
    have hkEq : k = ws.size := by omega
    dsimp only [advanceKAux]
    refine ⟨le_rfl, hkLe, hInv, fun idx hidx _ => by omega, ?_, by omega⟩
    have : k - k + 1 = 1 := by omega
    rw [this, one_mul]; omega
  | succ fuel ih =>
    unfold advanceKAux
    by_cases hk : k < ws.size
    · simp only [hk, ↓reduceDIte]
      have hDec := lem_decision_with_trees hpi hD hT hTsize (hwsPos k hk)
      cases hRet : (decideRectAnnulusWithTrees D T pi jOpt (ws[k]'hk)).ret with
      | none =>
        have hNotPred : ¬RectDecisionPred pts.toFinset pi jOpt (ws[k]'hk) := by
          intro hP
          have hSome := hDec.2.1.mpr hP
          rw [hRet] at hSome; simp at hSome
        dsimp only
        refine ⟨le_rfl, hkLe, hInv, fun idx hidx hPred => ?_, ?_, ?_⟩
        · by_contra hge; push Not at hge
          have hle := hwsMono k idx hk hidx hge
          exact hNotPred (obs_dera.1 hPred (ws[k]'hk) hle)
        · have h1 : k - k + 1 = 1 := by omega
          rw [h1, one_mul]; have := hDec.2.2.1; omega
        · have := hDec.2.2.2; omega
      | some A =>
        obtain ⟨hAVE, _, hAW, _⟩ := hDec.1 A hRet
        have hInv1 : BestInv pts.toFinset ws (k + 1) (some A) :=
          ⟨fun B hB => by cases hB; exact hAVE,
           fun _ hk1 => ⟨A, rfl, by
             have : k + 1 - 1 = k := by omega
             simp only [this]; exact le_of_eq hAW.symm⟩⟩
        have hRec := ih (k + 1) (some A) (by omega) (by omega) hInv1
        obtain ⟨hk1Le, hk'Le, hInv', hCov', hT', hSp'⟩ := hRec
        dsimp only
        refine ⟨by omega, hk'Le, hInv', hCov', ?_, ?_⟩
        · have hTdec := hDec.2.2.1
          set C := 98 * Nat.clog 2 (pts.length + 1) + 152
          set k' := (advanceKAux D T pi jOpt ws fuel (k + 1) (some A)).ret.1
          have hDiff : k' - k + 1 = (k' - (k + 1) + 1) + 1 := by omega
          rw [hDiff, Nat.add_mul, one_mul]
          omega
        · have := hDec.2.2.2; omega
    · simp only [hk, ↓reduceDIte]
      have hkEq : k = ws.size := by omega
      refine ⟨le_rfl, hkLe, hInv, fun idx hidx _ => by omega, ?_, by omega⟩
      have : k - k + 1 = 1 := by omega
      rw [this, one_mul]; omega

private noncomputable def scanGroup (D : SegDragStruct) (T : RangeGapTree)
    (pi : ℝ × ℝ) (ws : Array ℝ) :
    List (ℝ × ℝ) → ℕ → Option ExtRectAnnulus → TimeSpaceM (ℕ × Option ExtRectAnnulus)
  | [], k, best => ⟨(k, best), 1, 1⟩
  | pj :: rest, k, best =>
    let m1 := advanceKAux D T pi (some pj) ws (ws.size - k) k best
    let m2 := scanGroup D T pi ws rest m1.ret.1 m1.ret.2
    ⟨m2.ret, m1.time + m2.time + 1, max m1.space m2.space⟩

private theorem scanGroup_spec {D : SegDragStruct} {T : RangeGapTree} {pts : List (ℝ × ℝ)}
    {pi : ℝ × ℝ} (hpi : pi ∈ pts.toFinset) {yj : ℝ}
    (hD : D.WF pts)
    (hT : T.WF {x : ℝ | ∃ p ∈ pts.toFinset, p.1 = x ∧ yj < p.2 ∧ p.2 < pi.2})
    (hTsize : T.xs.size ≤ pts.length)
    {ws : Array ℝ}
    (hwsPos : ∀ i (hi : i < ws.size), 0 < ws[i]'hi)
    (hwsMono : ∀ i j (hi : i < ws.size) (hj : j < ws.size), i ≤ j → ws[i]'hi ≤ ws[j]'hj)
    (g : List (ℝ × ℝ)) (hgY : ∀ pj ∈ g, pj.2 = yj)
    (k : ℕ) (best : Option ExtRectAnnulus) (hkLe : k ≤ ws.size)
    (hInv : BestInv pts.toFinset ws k best) :
    let res := scanGroup D T pi ws g k best
    let k' := res.ret.1
    let best' := res.ret.2
    k ≤ k' ∧ k' ≤ ws.size ∧
    BestInv pts.toFinset ws k' best' ∧
    (∀ pj ∈ g, ∀ idx (hidx : idx < ws.size),
      RectDecisionPred pts.toFinset pi (some pj) (ws[idx]'hidx) → idx < k') ∧
    res.time ≤ (k' - k + g.length) * (98 * Nat.clog 2 (pts.length + 1) + 154) + 1 ∧
    res.space ≤ 4 := by
  induction g generalizing k best with
  | nil =>
    refine ⟨le_rfl, hkLe, hInv, (fun _ h => by cases h),
      by simp [scanGroup], by simp [scanGroup]⟩
  | cons pj rest ih =>
    have hpjY : pj.2 = yj := hgY pj (List.mem_cons_self ..)
    have hT' : T.WF (stripXSet pts.toFinset pi (some pj)) := by
      have hSet : stripXSet pts.toFinset pi (some pj) =
          {x : ℝ | ∃ p ∈ pts.toFinset, p.1 = x ∧ yj < p.2 ∧ p.2 < pi.2} := by
        ext x; simp [mem_stripXSet_iff, hpjY]
      exact hSet.symm ▸ hT
    have hAdv := advanceKAux_spec hpi hD hT' hTsize hwsPos hwsMono (ws.size - k) k best
      hkLe le_rfl hInv
    obtain ⟨hk1, hk1Le, hInv1, hCov1, hT1, hSp1⟩ := hAdv
    have hRec := ih (fun q hq => hgY q (List.mem_cons_of_mem _ hq)) _ _ hk1Le hInv1
    obtain ⟨hk2, hk2Le, hInv2, hCov2, hT2, hSp2⟩ := hRec
    unfold scanGroup
    refine ⟨le_trans hk1 hk2, hk2Le, hInv2, fun q hq idx hidx hPred => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact lt_of_lt_of_le (hCov1 idx hidx hPred) hk2
      · exact hCov2 q hq' idx hidx hPred
    · dsimp only
      set C := 98 * Nat.clog 2 (pts.length + 1) + 154
      set k1 := (advanceKAux D T pi (some pj) ws (ws.size - k) k best).ret.1
      set k2 := (scanGroup D T pi ws rest k1
        (advanceKAux D T pi (some pj) ws (ws.size - k) k best).ret.2).ret.1
      have hMul1 : (k1 - k + 1) * (98 * Nat.clog 2 (pts.length + 1) + 152) + 2 ≤
          (k1 - k + 1) * C := by
        have h1 : 1 ≤ k1 - k + 1 := by omega
        have h2 : (k1 - k + 1) * (98 * Nat.clog 2 (pts.length + 1) + 152) +
            2 * (k1 - k + 1) = (k1 - k + 1) * C := by dsimp only [C]; ring
        omega
      have hSumK : k2 - k + (pj :: rest).length = (k1 - k + 1) + (k2 - k1 + rest.length) := by
        simp only [List.length_cons]; omega
      rw [hSumK, Nat.add_mul]
      omega
    · dsimp only; omega

private noncomputable def scanLevels (D : SegDragStruct) (pi : ℝ × ℝ) (ws : Array ℝ) :
    List (ℝ × List (ℝ × ℝ)) → RangeGapTree → ℕ → Option ExtRectAnnulus →
      TimeSpaceM (ℕ × Option ExtRectAnnulus)
  | [], T, k, best =>
    advanceKAux D T pi none ws (ws.size - k) k best
  | (_, g) :: rest, T, k, best =>
    let mGrp := scanGroup D T pi ws g k best
    let mIns := insertPointsX T g
    let mNext := scanLevels D pi ws rest mIns.ret mGrp.ret.1 mGrp.ret.2
    ⟨mNext.ret, mGrp.time + mIns.time + mNext.time + 2,
      max (max mGrp.space mIns.space) mNext.space⟩

private def topYBound : List (ℝ × List (ℝ × ℝ)) → WithBot ℝ
  | [] => ⊥
  | (y0, _) :: _ => (y0 : WithBot ℝ)

private theorem scanLevels_spec {D : SegDragStruct} {pts : List (ℝ × ℝ)}
    {pi : ℝ × ℝ} (hpi : pi ∈ pts.toFinset)
    (hD : D.WF pts)
    {ws : Array ℝ}
    (hwsPos : ∀ i (hi : i < ws.size), 0 < ws[i]'hi)
    (hwsMono : ∀ i j (hi : i < ws.size) (hj : j < ws.size), i ≤ j → ws[i]'hi ≤ ws[j]'hj)
    (levels : List (ℝ × List (ℝ × ℝ)))
    (hLvGrp : ∀ grp ∈ levels, grp.2 ≠ [] ∧ ∀ p ∈ grp.2, p.2 = grp.1)
    (hLvPw : levels.Pairwise (fun a b => b.1 < a.1))
    (hLvSub : ∀ grp ∈ levels, ∀ p ∈ grp.2, p ∈ pts.toFinset ∧ p.2 < pi.2)
    (T : RangeGapTree)
    (hTxs : T.xs = D.xs)
    (hTset : T.WF {x : ℝ | ∃ p ∈ pts.toFinset, p.1 = x ∧
      topYBound levels < (p.2 : WithBot ℝ) ∧ p.2 < pi.2})
    (hLvCovers : ∀ p ∈ pts.toFinset, p.2 < pi.2 →
      (p.2 : WithBot ℝ) ≤ topYBound levels → ∃ grp ∈ levels, p ∈ grp.2)
    (k : ℕ) (best : Option ExtRectAnnulus) (hkLe : k ≤ ws.size)
    (hInv : BestInv pts.toFinset ws k best) :
    let res := scanLevels D pi ws levels T k best
    let k' := res.ret.1
    let best' := res.ret.2
    let M := (levels.map (fun grp => grp.2.length)).sum
    k ≤ k' ∧ k' ≤ ws.size ∧
    BestInv pts.toFinset ws k' best' ∧
    (∀ grp ∈ levels, ∀ pj ∈ grp.2, ∀ idx (hidx : idx < ws.size),
      RectDecisionPred pts.toFinset pi (some pj) (ws[idx]'hidx) → idx < k') ∧
    (∀ idx (hidx : idx < ws.size),
      RectDecisionPred pts.toFinset pi none (ws[idx]'hidx) → idx < k') ∧
    res.time ≤ (k' - k + M + 1) * (98 * Nat.clog 2 (pts.length + 1) + 156) +
      M * (2 * Nat.clog 2 (pts.length + 1) + 6) + 2 ∧
    res.space ≤ 10 := by
  induction levels generalizing T k best with
  | nil =>
    have hTnone : T.WF (stripXSet pts.toFinset pi none) := by
      have hSet : {x : ℝ | ∃ p ∈ pts.toFinset, p.1 = x ∧
            topYBound [] < (p.2 : WithBot ℝ) ∧ p.2 < pi.2} =
          stripXSet pts.toFinset pi none := by
        ext x; simp [mem_stripXSet_iff, topYBound, WithBot.bot_lt_coe]
      exact hSet ▸ hTset
    have hTsize : T.xs.size ≤ pts.length := by
      rw [hTxs, hD.xs_eq, Array.size_map, hD.sizeX]
    have hAdv := advanceKAux_spec hpi hD hTnone hTsize hwsPos hwsMono (ws.size - k) k best
      hkLe le_rfl hInv
    obtain ⟨hk1, hk1Le, hInv1, hCov1, hT1, hSp1⟩ := hAdv
    unfold scanLevels
    refine ⟨hk1, hk1Le, hInv1, (fun _ h => by cases h), hCov1, ?_, by omega⟩
    simp only [List.map_nil, List.sum_nil, add_zero, zero_mul]
    set k' := (advanceKAux D T pi none ws (ws.size - k) k best).ret.1
    have hMul : (k' - k + 1) * (98 * Nat.clog 2 (pts.length + 1) + 152) ≤
        (k' - k + 1) * (98 * Nat.clog 2 (pts.length + 1) + 156) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  | cons hd rest ih =>
    rcases hd with ⟨y0, g0⟩
    have hTsize : T.xs.size ≤ pts.length := by
      rw [hTxs, hD.xs_eq, Array.size_map, hD.sizeX]
    have hTcur : T.WF {x : ℝ | ∃ p ∈ pts.toFinset, p.1 = x ∧ y0 < p.2 ∧ p.2 < pi.2} := by
      have hSet : {x : ℝ | ∃ p ∈ pts.toFinset, p.1 = x ∧
            topYBound ((y0, g0) :: rest) < (p.2 : WithBot ℝ) ∧ p.2 < pi.2} =
          {x : ℝ | ∃ p ∈ pts.toFinset, p.1 = x ∧ y0 < p.2 ∧ p.2 < pi.2} := by
        ext x; simp [topYBound, WithBot.coe_lt_coe]
      exact hSet ▸ hTset
    have hg0Y : ∀ p ∈ g0, p.2 = y0 := (hLvGrp (y0, g0) (List.mem_cons_self ..)).2
    have hGrp := scanGroup_spec hpi hD hTcur hTsize hwsPos hwsMono g0 hg0Y k best hkLe hInv
    obtain ⟨hk1, hk1Le, hInv1, hCov1, hTgrp, hSpGrp⟩ := hGrp
    have hInG0 : ∀ p ∈ g0, ∃ (i : ℕ) (hi : i < T.xs.size), T.xs[i]'hi = p.1 := by
      intro p hp
      have hpPts : p ∈ pts := List.mem_toFinset.mp (hLvSub (y0, g0) (List.mem_cons_self ..) p hp).1
      have hmem : p ∈ D.ptsByX.toList := hD.permX.mem_iff.mpr hpPts
      rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hmem
      obtain ⟨i, hi, hpEq⟩ := hmem
      have hix : i < T.xs.size := by rw [hTxs, hD.xs_eq, Array.size_map]; exact hi
      exact ⟨i, hix, by simp [hTxs, hD.xs_eq, hpEq]⟩
    have hIns := insertPointsX_spec hTcur g0 hInG0
    obtain ⟨hT1wf, hT1xs, _, hT1time, hT1sp⟩ := hIns
    have hPwCons := List.pairwise_cons.mp hLvPw
    have hT1next : (insertPointsX T g0).ret.WF
        {x : ℝ | ∃ p ∈ pts.toFinset, p.1 = x ∧
          topYBound rest < (p.2 : WithBot ℝ) ∧ p.2 < pi.2} := by
      suffices hEq : {x : ℝ | ∃ p ∈ pts.toFinset, p.1 = x ∧ y0 < p.2 ∧ p.2 < pi.2} ∪
          {x : ℝ | ∃ p ∈ g0, p.1 = x} =
          {x : ℝ | ∃ p ∈ pts.toFinset, p.1 = x ∧
            topYBound rest < (p.2 : WithBot ℝ) ∧ p.2 < pi.2} by
        exact hEq ▸ hT1wf
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      cases rest with
      | nil =>
        simp only [topYBound]
        constructor
        · rintro (⟨p, hpP, rfl, _, h2⟩ | ⟨p, hpg, rfl⟩)
          · exact ⟨p, hpP, rfl, WithBot.bot_lt_coe p.2, h2⟩
          · obtain ⟨hpP, hpLt⟩ := hLvSub (y0, g0) (List.mem_cons_self ..) p hpg
            exact ⟨p, hpP, rfl, WithBot.bot_lt_coe p.2, hpLt⟩
        · rintro ⟨p, hpP, rfl, _, hpLt⟩
          rcases lt_or_ge y0 p.2 with hgt | hle
          · exact Or.inl ⟨p, hpP, rfl, hgt, hpLt⟩
          · obtain ⟨grp, hgrp, hpg⟩ :=
              hLvCovers p hpP hpLt (WithBot.coe_le_coe.mpr hle)
            rw [List.mem_singleton] at hgrp; subst hgrp
            exact Or.inr ⟨p, hpg, rfl⟩
      | cons hd1 tail1 =>
        rcases hd1 with ⟨y1, g1⟩
        simp only [topYBound]
        have hy1lt : y1 < y0 := hPwCons.1 (y1, g1) (List.mem_cons_self ..)
        constructor
        · rintro (⟨p, hpP, rfl, h1, h2⟩ | ⟨p, hpg, rfl⟩)
          · exact ⟨p, hpP, rfl, WithBot.coe_lt_coe.mpr (lt_trans hy1lt h1), h2⟩
          · obtain ⟨hpP, hpLt⟩ := hLvSub (y0, g0) (List.mem_cons_self ..) p hpg
            have hpy : p.2 = y0 := hg0Y p hpg
            exact ⟨p, hpP, rfl, WithBot.coe_lt_coe.mpr (hpy.symm ▸ hy1lt), hpLt⟩
        · rintro ⟨p, hpP, rfl, hy1p, hpLt⟩
          have hy1p' : y1 < p.2 := WithBot.coe_lt_coe.mp hy1p
          rcases lt_or_ge y0 p.2 with hgt | hle
          · exact Or.inl ⟨p, hpP, rfl, hgt, hpLt⟩
          · obtain ⟨grp, hgrp, hpg⟩ :=
              hLvCovers p hpP hpLt (WithBot.coe_le_coe.mpr hle)
            rcases List.mem_cons.mp hgrp with rfl | hgrp'
            · exact Or.inr ⟨p, hpg, rfl⟩
            · exfalso
              have hpy : p.2 = grp.1 := (hLvGrp grp (List.mem_cons_of_mem _ hgrp')).2 p hpg
              rcases List.mem_cons.mp hgrp' with rfl | hgrp''
              · linarith
              · have := (List.pairwise_cons.mp hPwCons.2).1 grp hgrp''
                linarith
    have hRestCovers : ∀ p ∈ pts.toFinset, p.2 < pi.2 →
        (p.2 : WithBot ℝ) ≤ topYBound rest → ∃ grp ∈ rest, p ∈ grp.2 := by
      intro p hpP hpLt hLe
      cases rest with
      | nil =>
        exact absurd hLe (not_le_of_gt (WithBot.bot_lt_coe p.2))
      | cons hd1 tail1 =>
        rcases hd1 with ⟨y1, g1⟩
        have hy1p : p.2 ≤ y1 := WithBot.coe_le_coe.mp hLe
        have hy1lt : y1 < y0 := hPwCons.1 (y1, g1) (List.mem_cons_self ..)
        obtain ⟨grp, hgrp, hpg⟩ :=
          hLvCovers p hpP hpLt (WithBot.coe_le_coe.mpr (le_trans hy1p (le_of_lt hy1lt)))
        rcases List.mem_cons.mp hgrp with rfl | hgrp'
        · exfalso; have := hg0Y p hpg; linarith
        · exact ⟨grp, hgrp', hpg⟩
    have hRec := ih
      (fun grp h => hLvGrp grp (List.mem_cons_of_mem _ h))
      hPwCons.2
      (fun grp h => hLvSub grp (List.mem_cons_of_mem _ h))
      (insertPointsX T g0).ret (hT1xs.trans hTxs) hT1next hRestCovers
      _ _ hk1Le hInv1
    obtain ⟨hk2, hk2Le, hInv2, hCovRest, hCovNone, hTnext, hSpNext⟩ := hRec
    unfold scanLevels
    refine ⟨le_trans hk1 hk2, hk2Le, hInv2, fun grp hgrp pj hpj idx hidx hPred => ?_, hCovNone,
      ?_, ?_⟩
    · rcases List.mem_cons.mp hgrp with rfl | hgrp'
      · exact lt_of_lt_of_le (hCov1 pj hpj idx hidx hPred) hk2
      · exact hCovRest grp hgrp' pj hpj idx hidx hPred
    · dsimp only
      set C1 := 98 * Nat.clog 2 (pts.length + 1) + 156
      set C2 := 2 * Nat.clog 2 (pts.length + 1) + 6
      set k1 := (scanGroup D T pi ws g0 k best).ret.1
      set k2 := (scanLevels D pi ws rest (insertPointsX T g0).ret k1
        (scanGroup D T pi ws g0 k best).ret.2).ret.1
      set Mrest := (rest.map (fun grp => grp.2.length)).sum
      have hG0pos : 1 ≤ g0.length :=
        List.length_pos_of_ne_nil (hLvGrp (y0, g0) (List.mem_cons_self ..)).1
      have hTxsEq : T.xs.size = pts.length := by rw [hTxs, hD.xs_eq, Array.size_map, hD.sizeX]
      rw [hTxsEq] at hT1time
      have hGrpLe : (k1 - k + g0.length) * (98 * Nat.clog 2 (pts.length + 1) + 154) + 1 ≤
          (k1 - k + g0.length) * C1 := by
        have h1 : 1 ≤ k1 - k + g0.length := by omega
        have h2 : (k1 - k + g0.length) * (98 * Nat.clog 2 (pts.length + 1) + 154) +
            2 * (k1 - k + g0.length) = (k1 - k + g0.length) * C1 := by dsimp only [C1]; ring
        omega
      have hInsLe : g0.length * (2 * Nat.clog 2 (pts.length + 1) + 3) + 3 ≤ g0.length * C2 := by
        have h2 : g0.length * (2 * Nat.clog 2 (pts.length + 1) + 3) + 3 * g0.length =
            g0.length * C2 := by dsimp only [C2]; ring
        omega
      have hMsum : (((y0, g0) :: rest).map (fun grp => grp.2.length)).sum = g0.length + Mrest := rfl
      rw [hMsum]
      have hKsum : k2 - k + (g0.length + Mrest) + 1 =
          (k1 - k + g0.length) + (k2 - k1 + Mrest + 1) := by omega
      rw [hKsum, Nat.add_mul, Nat.add_mul (g0.length) Mrest C2]
      omega
    · dsimp only; omega

/-! ### Fixed-top optimization (`alg:ours1`) and Lemma 4 (`lem:correct_opt`) -/

/-- Fixed-top optimization (`alg:ours1`, `main.tex:1007–1032`) given prebuilt `D : SegDragStruct`
and `y`-descending list `ptsYDesc`. Runs in `O(n log n)` time and `O(n)` working space. -/
noncomputable def optTopAnchoredFixedTopGiven (D : SegDragStruct) (ptsYDesc : List (ℝ × ℝ))
    (pi : ℝ × ℝ) : TimeSpaceM (Option ExtRectAnnulus) :=
  let mBelow := filterBelowY ptsYDesc pi.2
  let mLv := groupByY mBelow.ret
  let levels := mLv.ret
  let ws : Array ℝ := (levels.map (fun grp => pi.2 - grp.1)).toArray
  let mTree := RangeGapTree.buildEmpty D.xs
  let mScan := scanLevels D pi ws levels mTree.ret 0 none
  ⟨mScan.ret.2,
    mBelow.time + mLv.time + levels.length + mTree.time + mScan.time + 4,
    max (max mBelow.space mLv.space)
      (max (3 * ptsYDesc.length + mTree.space + mScan.space + 10) 10)⟩

/-- Correctness and complexity of `optTopAnchoredFixedTopGiven` (`O(n log n)` time, `O(n)` extra
space beyond `D` and `ptsYDesc`). -/
theorem optTopAnchoredFixedTopGiven_spec {D : SegDragStruct} {pts ptsYDesc : List (ℝ × ℝ)}
    (hD : D.WF pts) (hPerm : List.Perm ptsYDesc pts)
    (hSortY : List.Pairwise (fun a b => b.2 ≤ a.2) ptsYDesc)
    {pi : ℝ × ℝ} (hpi : pi ∈ pts.toFinset) :
    (∀ A, (optTopAnchoredFixedTopGiven D ptsYDesc pi).ret = some A →
      A.IsValidEmpty pts.toFinset) ∧
    (∀ pk ∈ pts.toFinset, pk.2 < pi.2 →
      (RectDecisionPred pts.toFinset pi none (pi.2 - pk.2) ∨
        ∃ pj ∈ pts.toFinset, pj.2 < pi.2 ∧
          RectDecisionPred pts.toFinset pi (some pj) (pi.2 - pk.2)) →
      ∃ W, (optTopAnchoredFixedTopGiven D ptsYDesc pi).ret = some W ∧
        pi.2 - pk.2 ≤ W.width) ∧
    (optTopAnchoredFixedTopGiven D ptsYDesc pi).time ≤
      (200 * pts.length + 98) * Nat.clog 2 (pts.length + 1) + 324 * pts.length + 166 ∧
    (optTopAnchoredFixedTopGiven D ptsYDesc pi).space ≤ 24 * pts.length + 22 := by
  have hLenEq : ptsYDesc.length = pts.length := hPerm.length_eq
  have hFinEq : ptsYDesc.toFinset = pts.toFinset := by ext q; simp [hPerm.mem_iff]
  have hBelow := filterBelowY_spec ptsYDesc pi.2
  set mBelow := filterBelowY ptsYDesc pi.2
  have hBelowSort : List.Pairwise (fun a b => b.2 ≤ a.2) mBelow.ret :=
    hBelow.1 ▸ hSortY.filter _
  have hBelowLen : mBelow.ret.length ≤ pts.length := by
    rw [hBelow.1, ← hLenEq]; exact List.length_filter_le _ _
  have hBelowMem : ∀ p, p ∈ mBelow.ret ↔ p ∈ pts.toFinset ∧ p.2 < pi.2 := by
    intro p; rw [hBelow.1, List.mem_filter, decide_eq_true_eq, ← hFinEq, List.mem_toFinset]
  have hLv := groupByY_spec hBelowSort
  obtain ⟨hLvGrp, hLvPw, hLvMem, hLvSum, hLvLen, hLvTime, hLvSp⟩ := hLv
  set levels := (groupByY mBelow.ret).ret
  set ws : Array ℝ := (levels.map (fun grp => pi.2 - grp.1)).toArray
  have hwsSize : ws.size = levels.length := by simp [ws]
  have hLvSub : ∀ grp ∈ levels, ∀ p ∈ grp.2, p ∈ pts.toFinset ∧ p.2 < pi.2 := fun grp hgrp p hp =>
    (hBelowMem p).mp ((hLvMem p).mpr ⟨grp, hgrp, hp⟩)
  have hwsPos : ∀ i (hi : i < ws.size), 0 < ws[i]'hi := by
    intro i hi
    have hi' : i < levels.length := hwsSize ▸ hi
    have hMemLv : levels[i]'hi' ∈ levels := List.getElem_mem hi'
    obtain ⟨hne, hyEq⟩ := hLvGrp _ hMemLv
    cases hG : (levels[i]'hi').2 with
    | nil => exact absurd hG hne
    | cons p ps =>
      have hpLt : p.2 < pi.2 := (hLvSub _ hMemLv p (by simp [hG])).2
      have hpy : p.2 = (levels[i]'hi').1 := hyEq p (by simp [hG])
      have hwsEq : ws[i]'hi = pi.2 - (levels[i]'hi').1 := by simp [ws]
      rw [hwsEq]; linarith
  have hwsMono : ∀ i j (hi : i < ws.size) (hj : j < ws.size), i ≤ j → ws[i]'hi ≤ ws[j]'hj := by
    intro i j hi hj hij
    have hi' : i < levels.length := hwsSize ▸ hi
    have hj' : j < levels.length := hwsSize ▸ hj
    have hEqI : ws[i]'hi = pi.2 - (levels[i]'hi').1 := by simp [ws]
    have hEqJ : ws[j]'hj = pi.2 - (levels[j]'hj').1 := by simp [ws]
    rw [hEqI, hEqJ]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hLt := List.pairwise_iff_getElem.mp hLvPw i j hi' hj' hlt
      linarith
  have hDxsSize : D.xs.size = pts.length := by rw [hD.xs_eq, Array.size_map, hD.sizeX]
  have hTreeWf : (RangeGapTree.buildEmpty D.xs).ret.WF ∅ :=
    RangeGapTree.buildEmpty_wf D.xs hD.sortedX
  have hTreeXs : (RangeGapTree.buildEmpty D.xs).ret.xs = D.xs := RangeGapTree.buildEmpty_xs D.xs
  have hTreeTime : (RangeGapTree.buildEmpty D.xs).time ≤ 2 * pts.length + 1 := by
    have h := RangeGapTree.buildEmpty_time D.xs; omega
  have hTreeSp : (RangeGapTree.buildEmpty D.xs).space ≤ 21 * pts.length + 2 := by
    have h := RangeGapTree.buildEmpty_space D.xs; omega
  have hTset : (RangeGapTree.buildEmpty D.xs).ret.WF
      {x : ℝ | ∃ p ∈ pts.toFinset, p.1 = x ∧
        topYBound levels < (p.2 : WithBot ℝ) ∧ p.2 < pi.2} := by
    suffices hEmp : {x : ℝ | ∃ p ∈ pts.toFinset, p.1 = x ∧
        topYBound levels < (p.2 : WithBot ℝ) ∧ p.2 < pi.2} = ∅ by
      exact hEmp.symm ▸ hTreeWf
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro p hpP _ hyGt hpLt
    obtain ⟨grp, hgrp, hpg⟩ := (hLvMem p).mp ((hBelowMem p).mpr ⟨hpP, hpLt⟩)
    cases hLvEq : levels with
    | nil => rw [hLvEq] at hgrp; cases hgrp
    | cons hd tail =>
      rcases hd with ⟨y0, g0⟩
      rw [hLvEq] at hyGt hgrp hLvPw hLvGrp
      have hy0p : y0 < p.2 := WithBot.coe_lt_coe.mp hyGt
      have hpy : p.2 = grp.1 := (hLvGrp grp hgrp).2 p hpg
      rcases List.mem_cons.mp hgrp with rfl | hgrp'
      · linarith
      · have := (List.pairwise_cons.mp hLvPw).1 grp hgrp'; linarith
  have hLvCovers : ∀ p ∈ pts.toFinset, p.2 < pi.2 →
      (p.2 : WithBot ℝ) ≤ topYBound levels → ∃ grp ∈ levels, p ∈ grp.2 := fun p hpP hpLt _ =>
    (hLvMem p).mp ((hBelowMem p).mpr ⟨hpP, hpLt⟩)
  have hInv0 : BestInv pts.toFinset ws 0 none :=
    ⟨(fun _ h => by cases h), fun h0 _ => by omega⟩
  have hScan := scanLevels_spec hpi hD hwsPos hwsMono levels hLvGrp hLvPw hLvSub
    (RangeGapTree.buildEmpty D.xs).ret hTreeXs hTset hLvCovers 0 none (Nat.zero_le _) hInv0
  obtain ⟨_, hk'Le, hInv', hCovSome, hCovNone, hScanTime, hScanSp⟩ := hScan
  unfold optTopAnchoredFixedTopGiven
  refine ⟨hInv'.1, ?_, ?_, ?_⟩
  · intro pk hpkP hpkLt hPredDisj
    obtain ⟨grp, hgrp, hpkg⟩ := (hLvMem pk).mp ((hBelowMem pk).mpr ⟨hpkP, hpkLt⟩)
    have hpkY : pk.2 = grp.1 := (hLvGrp grp hgrp).2 pk hpkg
    rw [List.mem_iff_getElem] at hgrp
    obtain ⟨idx, hidxLv, hidxEq⟩ := hgrp
    have hidxWs : idx < ws.size := hwsSize.symm ▸ hidxLv
    have hwsIdx : ws[idx]'hidxWs = pi.2 - pk.2 := by
      simp [ws, hidxEq, hpkY]
    set k' := (scanLevels D pi ws levels (RangeGapTree.buildEmpty D.xs).ret 0 none).ret.1
    have hIdxLt : idx < k' := by
      rcases hPredDisj with hNone | ⟨pj, hpjP, hpjLt, hSome⟩
      · exact hCovNone idx hidxWs (hwsIdx.symm ▸ hNone)
      · obtain ⟨grpJ, hgrpJ, hpjG⟩ := (hLvMem pj).mp ((hBelowMem pj).mpr ⟨hpjP, hpjLt⟩)
        exact hCovSome grpJ hgrpJ pj hpjG idx hidxWs (hwsIdx.symm ▸ hSome)
    obtain ⟨W, hWret, hWw⟩ := hInv'.2 (by omega) (by omega)
    have hLeW : ws[idx]'hidxWs ≤ ws[k' - 1]'(by omega) :=
      hwsMono idx (k' - 1) hidxWs (by omega) (by omega)
    exact ⟨W, hWret, le_trans (hwsIdx ▸ hLeW) hWw⟩
  · dsimp only
    set k' := (scanLevels D pi ws levels (RangeGapTree.buildEmpty D.xs).ret 0 none).ret.1
    set c := Nat.clog 2 (pts.length + 1)
    have hk'N : k' ≤ pts.length := by omega
    have hMN : (levels.map (fun grp => grp.2.length)).sum ≤ pts.length := by omega
    have hS1 : (k' - 0 + (levels.map (fun grp => grp.2.length)).sum + 1) * (98 * c + 156) ≤
        (2 * pts.length + 1) * (98 * c + 156) :=
      Nat.mul_le_mul_right _ (by omega)
    have hS2 : (levels.map (fun grp => grp.2.length)).sum * (2 * c + 6) ≤
        pts.length * (2 * c + 6) :=
      Nat.mul_le_mul_right _ hMN
    have hExp : (2 * pts.length + 1) * (98 * c + 156) + pts.length * (2 * c + 6) =
        (198 * pts.length + 98) * c + 318 * pts.length + 156 := by ring
    have hC1 : (198 * pts.length + 98) * c ≤ (200 * pts.length + 98) * c :=
      Nat.mul_le_mul_right c (by omega)
    have hBelowT := hBelow.2.1
    change mBelow.time + (groupByY mBelow.ret).time + levels.length +
      (RangeGapTree.buildEmpty D.xs).time +
      (scanLevels D pi ws levels (RangeGapTree.buildEmpty D.xs).ret 0 none).time + 4 ≤ _
    omega
  · dsimp only
    have hBelowSp := hBelow.2.2
    change max (max mBelow.space (groupByY mBelow.ret).space)
      (max (3 * ptsYDesc.length + (RangeGapTree.buildEmpty D.xs).space +
        (scanLevels D pi ws levels (RangeGapTree.buildEmpty D.xs).ret 0 none).space + 10) 10) ≤ _
    omega

/-- Standalone Algorithm 2 (`alg:ours1`, `main.tex:1007–1032`): given a point list `pts` and a top
point `pi ∈ pts`, builds `𝒟` (`SegDragStruct`) and sorts `pts` in descending `y`-order, then
computes a maximum-width empty top-anchored rectangular annulus with `pi` on its outer top side
in `O(n log n)` time and `O(n)` space. -/
noncomputable def optTopAnchoredFixedTop (pts : List (ℝ × ℝ)) (pi : ℝ × ℝ) :
    TimeSpaceM (Option ExtRectAnnulus) :=
  let mD := SegDragStruct.build pts
  let mY := sortByYDesc pts
  let mOpt := optTopAnchoredFixedTopGiven mD.ret mY.ret pi
  ⟨mOpt.ret, mD.time + mY.time + mOpt.time + 2,
    max mD.space (max (mD.ret.wordSpace + mY.space) (mD.ret.wordSpace + mOpt.space))⟩

/-- Lemma 4 (`lem:correct_opt`, `main.tex:1035–1102`): Algorithm 2 (`optTopAnchoredFixedTop`)
correctly computes a maximum-width empty top-anchored rectangular annulus with `pi` on the top
side of its outer rectangle, running in `O(n log n)` time and `O(n)` space. -/
theorem lem_correct_opt {pts : List (ℝ × ℝ)} {pi : ℝ × ℝ} (hpi : pi ∈ pts.toFinset) :
    (∀ A, (optTopAnchoredFixedTop pts pi).ret = some A → A.IsValidEmpty pts.toFinset) ∧
    (∀ A : ExtRectAnnulus, A.IsValidEmpty pts.toFinset → 0 < A.width →
      A.IsUniform → A.outer.SidesHitOrInf pts.toFinset →
      pi ∈ A.outer.topSide → (∃ pk ∈ pts.toFinset, pk ∈ A.inner.topSide) →
      ∃ W, (optTopAnchoredFixedTop pts pi).ret = some W ∧ A.width ≤ W.width) ∧
    (optTopAnchoredFixedTop pts pi).time ≤
      (205 * pts.length + 98) * Nat.clog 2 (pts.length + 1) + 340 * pts.length + 180 ∧
    (optTopAnchoredFixedTop pts pi).space ≤ 55 * pts.length + 50 := by
  have hDwf := SegDragStruct.build_wf pts
  have hDt := SegDragStruct.build_time pts
  have hDsp := SegDragStruct.build_space pts
  have hDws := SegDragStruct.build_wordSpace pts
  have hY := sortByYDesc_spec pts
  have hYt := sortByYDesc_time pts
  have hYsp := sortByYDesc_space pts
  have hOpt := optTopAnchoredFixedTopGiven_spec hDwf hY.2 hY.1 hpi
  unfold optTopAnchoredFixedTop
  refine ⟨hOpt.1, ?_, ?_, ?_⟩
  · intro A hAVE hAw hUnif hOut hpiTop ⟨pk, hpkP, hpkTop⟩
    have hIT : A.inner.top = ((pi.2 - A.width : ℝ) : WithTop ℝ) := by
      rw [hUnif.2.2.2, hpiTop.1]; rfl
    have hWeq : A.width = pi.2 - pk.2 := by
      have h1 : ((pi.2 - A.width : ℝ) : WithTop ℝ) = (pk.2 : WithTop ℝ) :=
        hIT.symm.trans hpkTop.1
      have h2 := WithTop.coe_inj.mp h1
      linarith
    have hpkLt : pk.2 < pi.2 := by linarith
    have hDisj : RectDecisionPred pts.toFinset pi none (pi.2 - pk.2) ∨
        ∃ pj ∈ pts.toFinset, pj.2 < pi.2 ∧
          RectDecisionPred pts.toFinset pi (some pj) (pi.2 - pk.2) := by
      rcases hOut.2.1 with hBotInf | ⟨pj, hpjP, hpjBot⟩
      · exact Or.inl ⟨A, hAVE, le_of_eq hWeq.symm, hpiTop, hBotInf⟩
      · refine Or.inr ⟨pj, hpjP, ?_, ⟨A, hAVE, le_of_eq hWeq.symm, hpiTop, hpjBot⟩⟩
        have hIB : A.inner.bottom = ((pj.2 + A.width : ℝ) : WithBot ℝ) := by
          rw [hUnif.2.2.1, hpjBot.1]; rfl
        have hbt := A.inner.bottom_le_top (pj.2 + A.width) (pi.2 - A.width) hIB hIT
        linarith
    obtain ⟨W, hWret, hWw⟩ := hOpt.2.1 pk hpkP hpkLt hDisj
    exact ⟨W, hWret, hWeq.symm ▸ hWw⟩
  · dsimp only
    have hOt := hOpt.2.2.1
    set n := pts.length
    set c := Nat.clog 2 (n + 1)
    have hcLe : Nat.clog 2 n ≤ c := Nat.clog_monotone 2 (Nat.le_succ n)
    have hnc : n * Nat.clog 2 n ≤ n * c := Nat.mul_le_mul_left n hcLe
    have h1 : (205 * n + 98) * c = 3 * n * c + n * c + n * c + (200 * n + 98) * c := by ring
    omega
  · dsimp only
    have hOsp := hOpt.2.2.2
    omega

end

end Papers.arxiv_1811_06217
