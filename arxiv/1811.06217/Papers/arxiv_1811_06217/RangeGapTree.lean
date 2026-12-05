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

public import Papers.arxiv_1811_06217.RangeGapTreeCore
public import Mathlib.Order.WithBot

import Mathlib.Tactic.Linarith

/-!
# Augmented 1D Range-Gap Tree (`RangeGapTree`)

This module completes the dynamic-activation 1D augmented range-gap tree `𝒳` (`RangeGapTree`)
atop `RangeGapTreeCore`, adding `O(log n)` leftmost/rightmost `≥ w` gap queries and the
top-level `RangeGapTree` interface used in `RectDecision` (`lem:decision_with_trees`) and
`RectAnnulus` (`alg:ours1`).

## Main definitions

* `GapNode.leftmostGapFull`, `GapNode.rightmostGapFull`: `O(height)` subtree queries locating the
  leftmost/rightmost consecutive gap of width `≥ w`.
* `RangeGapTree`: `O(n)`-space dynamic-activation tree with `buildEmpty` (`O(n)`), `insertX`
  (`O(log n)`), `rangeMaxGap` (`O(log n)`), `leftmostValidLeft` (`O(log n)`), and
  `rightmostValidRight` (`O(log n)`).
-/

public section

namespace Papers.arxiv_1811_06217

namespace GapNode

/-! ### `O(log n)` leftmost and rightmost `≥ w` gap queries -/

/-- Find the leftmost active key `u` inside a full subtree whose consecutive gap to the right has
width `≥ w` (`≤ t.height + 1` time, `O(1)` space). -/
noncomputable def leftmostGapFull : GapNode → ℝ → TimeSpaceM (Option ℝ)
  | .leaf _ _ _, _ => ⟨none, 1, 1⟩
  | .node _ _ _ _ l r, w =>
      match l.summary, r.summary with
      | some gL, some gR =>
          if w ≤ gL.maxGap then do TimeSpaceM.step 1 1; leftmostGapFull l w
          else if w ≤ gR.minVal - gL.maxVal then ⟨some gL.maxVal, 1, 1⟩
          else if w ≤ gR.maxGap then do TimeSpaceM.step 1 1; leftmostGapFull r w
          else ⟨none, 1, 1⟩
      | some gL, none =>
          if w ≤ gL.maxGap then do TimeSpaceM.step 1 1; leftmostGapFull l w
          else ⟨none, 1, 1⟩
      | none, some gR =>
          if w ≤ gR.maxGap then do TimeSpaceM.step 1 1; leftmostGapFull r w
          else ⟨none, 1, 1⟩
      | none, none => ⟨none, 1, 1⟩

/-- Find the rightmost active key `v` inside a full subtree whose consecutive gap to the left has
width `≥ w` (`≤ t.height + 1` time, `O(1)` space). -/
noncomputable def rightmostGapFull : GapNode → ℝ → TimeSpaceM (Option ℝ)
  | .leaf _ _ _, _ => ⟨none, 1, 1⟩
  | .node _ _ _ _ l r, w =>
      match l.summary, r.summary with
      | some gL, some gR =>
          if w ≤ gR.maxGap then do TimeSpaceM.step 1 1; rightmostGapFull r w
          else if w ≤ gR.minVal - gL.maxVal then ⟨some gR.minVal, 1, 1⟩
          else if w ≤ gL.maxGap then do TimeSpaceM.step 1 1; rightmostGapFull l w
          else ⟨none, 1, 1⟩
      | none, some gR =>
          if w ≤ gR.maxGap then do TimeSpaceM.step 1 1; rightmostGapFull r w
          else ⟨none, 1, 1⟩
      | some gL, none =>
          if w ≤ gL.maxGap then do TimeSpaceM.step 1 1; rightmostGapFull l w
          else ⟨none, 1, 1⟩
      | none, none => ⟨none, 1, 1⟩

/-- Time of `leftmostGapFull`: `≤ t.height + 1`. -/
theorem leftmostGapFull_time (t : GapNode) (w : ℝ) :
    (leftmostGapFull t w).time ≤ t.height + 1 := by
  induction t with
  | leaf => simp [leftmostGapFull]
  | node _ _ _ _ l r ihL ihR =>
    unfold leftmostGapFull
    cases l.summary <;> cases r.summary <;> dsimp only <;> (try split_ifs) <;>
      simp only [TimeSpaceM.time_bind,
        TimeSpaceM.time_step, GapNode.height_node] <;> omega

/-- Space of `leftmostGapFull`: `≤ 1`. -/
theorem leftmostGapFull_space (t : GapNode) (w : ℝ) : (leftmostGapFull t w).space ≤ 1 := by
  induction t with
  | leaf => simp [leftmostGapFull]
  | node _ _ _ _ l r ihL ihR =>
    unfold leftmostGapFull
    cases l.summary <;> cases r.summary <;> dsimp only <;> (try split_ifs) <;>
      (try simp only [TimeSpaceM.space_bind,
        TimeSpaceM.space_step]) <;> omega

/-- Time of `rightmostGapFull`: `≤ t.height + 1`. -/
theorem rightmostGapFull_time (t : GapNode) (w : ℝ) :
    (rightmostGapFull t w).time ≤ t.height + 1 := by
  induction t with
  | leaf => simp [rightmostGapFull]
  | node _ _ _ _ l r ihL ihR =>
    unfold rightmostGapFull
    cases l.summary <;> cases r.summary <;> dsimp only <;> (try split_ifs) <;>
      simp only [TimeSpaceM.time_bind,
        TimeSpaceM.time_step, GapNode.height_node] <;> omega

/-- Space of `rightmostGapFull`: `≤ 1`. -/
theorem rightmostGapFull_space (t : GapNode) (w : ℝ) : (rightmostGapFull t w).space ≤ 1 := by
  induction t with
  | leaf => simp [rightmostGapFull]
  | node _ _ _ _ l r ihL ihR =>
    unfold rightmostGapFull
    cases l.summary <;> cases r.summary <;> dsimp only <;> (try split_ifs) <;>
      (try simp only [TimeSpaceM.space_bind,
        TimeSpaceM.space_step]) <;> omega

/-- Exact specification and minimality of `leftmostGapFull`. -/
theorem leftmostGapFull_spec {xs : Array ℝ}
    (hsort : ∀ i j (hi : i < xs.size) (hj : j < xs.size), i ≤ j → xs[i] ≤ xs[j])
    {active : ℕ → Bool} {lo hi : ℕ} {t : GapNode}
    (hwf : t.WF xs active lo hi) {g : GapSummary} (hsum : t.summary = some g)
    {w : ℝ} (hw : 0 < w) (hgap : w ≤ g.maxGap) :
    ∃ u : ℝ, (leftmostGapFull t w).ret = some u ∧
      u ∈ activeSet xs active lo hi ∧
      u + w ≤ g.maxVal ∧
      (∀ x ∈ activeSet xs active lo hi, ¬(u < x ∧ x < u + w)) ∧
      (∀ u' : ℝ, g.minVal ≤ u' → u' < u →
        ∃ x ∈ activeSet xs active lo hi, u' < x ∧ x < u' + w) := by
  induction t generalizing lo hi g with
  | leaf idx val act =>
    cases act
    · simp at hsum
    · simp only [GapNode.summary_leaf, ↓reduceIte, Option.some.injEq]
      at hsum; subst hsum
      simp only [
        GapSummary.singleton_maxGap]
        at hgap; linarith
  | node lo' mid hi' s l r ihL ihR =>
    obtain ⟨rfl, rfl, hlt, rfl, hwfL, hwfR, hs⟩ := hwf
    simp only [GapNode.summary_node] at hsum; rw [hs] at hsum
    have hrepL := summary_represents hsort hwfL
    have hrepR := summary_represents hsort hwfR
    have hunion := activeSet_union_split xs active lo' hi'
    have hord : ∀ x ∈ activeSet xs active lo' ((lo' + hi') / 2),
        ∀ y ∈ activeSet xs active ((lo' + hi') / 2 + 1) hi', x ≤ y := by
      rintro x ⟨i, hi', _, h2, _, rfl⟩ y ⟨j, hj', h3, _, _, rfl⟩
      exact hsort i j hi' hj' (by omega)
    unfold leftmostGapFull
    cases hL : l.summary with
    | none =>
      rw [hL] at hrepL hsum
      simp only [GapSummary.represents_none_iff] at hrepL
      cases hR : r.summary with
      | none => simp [hR] at hsum
      | some gR =>
        rw [hR] at hrepR hsum
        simp only [GapSummary.combine_none_left, Option.some.injEq]
          at hsum; subst hsum
        simp only [hgap, ↓reduceIte, TimeSpaceM.ret_bind]
        obtain ⟨u, hret, huM, huMax, huEmp, huMin⟩ := ihR hwfR hR hgap
        rw [hunion, hrepL, Set.empty_union]
        exact ⟨u, hret, huM, huMax, huEmp, huMin⟩
    | some gL =>
      rw [hL] at hrepL hsum
      cases hR : r.summary with
      | none =>
        rw [hR] at hrepR hsum
        simp only [GapSummary.represents_none_iff] at hrepR
        simp only [GapSummary.combine_none_right, Option.some.injEq]
          at hsum; subst hsum
        simp only [hgap, ↓reduceIte, TimeSpaceM.ret_bind]
        obtain ⟨u, hret, huM, huMax, huEmp, huMin⟩ := ihL hwfL hL hgap
        rw [hunion, hrepR, Set.union_empty]
        exact ⟨u, hret, huM, huMax, huEmp, huMin⟩
      | some gR =>
        rw [hR] at hrepR hsum
        have hRmm : gR.minVal ≤ gR.maxVal := GapSummary.minVal_le_maxVal hrepR
        obtain ⟨⟨hLminM, _⟩, ⟨hLmaxM, hLmax⟩, _, _, hLmaxG⟩ := hrepL
        obtain ⟨⟨hRminM, hRmin⟩, ⟨_, _⟩, _, _, _⟩ := hrepR
        obtain ⟨gC, hcomb, hminC, hmaxC, hgapC⟩ := GapSummary.combine_maxGap_eq gL gR
        rw [hcomb, Option.some.injEq] at hsum; subst hsum
        have hLR : gL.maxVal ≤ gR.minVal := hord gL.maxVal hLmaxM gR.minVal hRminM
        dsimp only; rw [hunion]
        by_cases h1 : w ≤ gL.maxGap
        · simp only [h1, ↓reduceIte, TimeSpaceM.ret_bind]
          obtain ⟨u, hret, huM, huMax, huEmp, huMin⟩ := ihL hwfL hL h1
          refine ⟨u, hret, Or.inl huM, by linarith, ?_, fun u' hu'1 hu'2 => ?_⟩
          · intro x hx ⟨hxu, hxu'⟩
            rcases hx with hxL | hxR
            · exact huEmp x hxL ⟨hxu, hxu'⟩
            · have := hRmin x hxR; linarith
          · obtain ⟨x, hxL, hx1, hx2⟩ := huMin u' (hminC ▸ hu'1) hu'2
            exact ⟨x, Or.inl hxL, hx1, hx2⟩
        · simp only [h1, ↓reduceIte]
          by_cases h2 : w ≤ gR.minVal - gL.maxVal
          · simp only [h2, ↓reduceIte]
            refine ⟨gL.maxVal, rfl, Or.inl hLmaxM, by linarith, ?_, fun u' hu'1 hu'2 => ?_⟩
            · intro x hx ⟨h1x, h2x⟩
              rcases hx with hxL | hxR
              · have := hLmax x hxL; linarith
              · have := hRmin x hxR; linarith
            · by_cases hle : u' + w ≤ gL.maxVal
              · by_contra hno
                have := hLmaxG u' (u' + w) (hminC ▸ hu'1) hle
                  (fun x hx hxx => hno ⟨x, Or.inl hx, hxx⟩)
                linarith
              · exact ⟨gL.maxVal, Or.inl hLmaxM, hu'2, by linarith⟩
          · have h3 : w ≤ gR.maxGap := by
              rw [hgapC] at hgap; push Not at h1 h2
              rcases le_max_iff.mp hgap with h | h
              · linarith
              · rcases le_max_iff.mp h with h' | h' <;> linarith
            simp only [h2, h3, ↓reduceIte, TimeSpaceM.ret_bind]
            obtain ⟨u, hret, huM, huMax, huEmp, huMin⟩ := ihR hwfR hR h3
            refine ⟨u, hret, Or.inr huM, by linarith, ?_, fun u' hu'1 hu'2 => ?_⟩
            · intro x hx ⟨hxu, hxu'⟩
              rcases hx with hxL | hxR
              · have := hLmax x hxL; have := hRmin u huM; linarith
              · exact huEmp x hxR ⟨hxu, hxu'⟩
            · by_cases hgeR : gR.minVal ≤ u'
              · obtain ⟨x, hxR, hx1, hx2⟩ := huMin u' hgeR hu'2
                exact ⟨x, Or.inr hxR, hx1, hx2⟩
              · push Not at hgeR
                by_cases hgeL : gL.maxVal ≤ u'
                · push Not at h2
                  exact ⟨gR.minVal, Or.inr hRminM, hgeR, by linarith⟩
                · push Not at hgeL
                  by_cases hle : u' + w ≤ gL.maxVal
                  · by_contra hno
                    have := hLmaxG u' (u' + w) (hminC ▸ hu'1) hle
                      (fun x hx hxx => hno ⟨x, Or.inl hx, hxx⟩)
                    linarith
                  · exact ⟨gL.maxVal, Or.inl hLmaxM, hgeL, by linarith⟩

/-- Exact specification and maximality of `rightmostGapFull`. -/
theorem rightmostGapFull_spec {xs : Array ℝ}
    (hsort : ∀ i j (hi : i < xs.size) (hj : j < xs.size), i ≤ j → xs[i] ≤ xs[j])
    {active : ℕ → Bool} {lo hi : ℕ} {t : GapNode}
    (hwf : t.WF xs active lo hi) {g : GapSummary} (hsum : t.summary = some g)
    {w : ℝ} (hw : 0 < w) (hgap : w ≤ g.maxGap) :
    ∃ v : ℝ, (rightmostGapFull t w).ret = some v ∧
      v ∈ activeSet xs active lo hi ∧
      g.minVal ≤ v - w ∧
      (∀ x ∈ activeSet xs active lo hi, ¬(v - w < x ∧ x < v)) ∧
      (∀ v' : ℝ, v < v' → v' ≤ g.maxVal →
        ∃ x ∈ activeSet xs active lo hi, v' - w < x ∧ x < v') := by
  induction t generalizing lo hi g with
  | leaf idx val act =>
    cases act
    · simp at hsum
    · simp only [GapNode.summary_leaf, ↓reduceIte, Option.some.injEq]
      at hsum; subst hsum
      simp only [
        GapSummary.singleton_maxGap]
        at hgap; linarith
  | node lo' mid hi' s l r ihL ihR =>
    obtain ⟨rfl, rfl, hlt, rfl, hwfL, hwfR, hs⟩ := hwf
    simp only [GapNode.summary_node] at hsum; rw [hs] at hsum
    have hrepL := summary_represents hsort hwfL
    have hrepR := summary_represents hsort hwfR
    have hunion := activeSet_union_split xs active lo' hi'
    have hord : ∀ x ∈ activeSet xs active lo' ((lo' + hi') / 2),
        ∀ y ∈ activeSet xs active ((lo' + hi') / 2 + 1) hi', x ≤ y := by
      rintro x ⟨i, hi', _, h2, _, rfl⟩ y ⟨j, hj', h3, _, _, rfl⟩
      exact hsort i j hi' hj' (by omega)
    unfold rightmostGapFull
    cases hL : l.summary with
    | none =>
      rw [hL] at hrepL hsum
      simp only [GapSummary.represents_none_iff] at hrepL
      cases hR : r.summary with
      | none => simp [hR] at hsum
      | some gR =>
        rw [hR] at hrepR hsum
        simp only [GapSummary.combine_none_left, Option.some.injEq]
          at hsum; subst hsum
        simp only [hgap, ↓reduceIte, TimeSpaceM.ret_bind]
        obtain ⟨v, hret, hvM, hvMin, hvEmp, hvMax⟩ := ihR hwfR hR hgap
        rw [hunion, hrepL, Set.empty_union]
        exact ⟨v, hret, hvM, hvMin, hvEmp, hvMax⟩
    | some gL =>
      rw [hL] at hrepL hsum
      cases hR : r.summary with
      | none =>
        rw [hR] at hrepR hsum
        simp only [GapSummary.represents_none_iff] at hrepR
        simp only [GapSummary.combine_none_right, Option.some.injEq]
          at hsum; subst hsum
        simp only [hgap, ↓reduceIte, TimeSpaceM.ret_bind]
        obtain ⟨v, hret, hvM, hvMin, hvEmp, hvMax⟩ := ihL hwfL hL hgap
        rw [hunion, hrepR, Set.union_empty]
        exact ⟨v, hret, hvM, hvMin, hvEmp, hvMax⟩
      | some gR =>
        rw [hR] at hrepR hsum
        have hLmm : gL.minVal ≤ gL.maxVal := GapSummary.minVal_le_maxVal hrepL
        obtain ⟨⟨_, _⟩, ⟨hLmaxM, hLmax⟩, _, _, _⟩ := hrepL
        obtain ⟨⟨hRminM, hRmin⟩, ⟨_, _⟩, _, _, hRmaxG⟩ := hrepR
        obtain ⟨gC, hcomb, hminC, hmaxC, hgapC⟩ := GapSummary.combine_maxGap_eq gL gR
        rw [hcomb, Option.some.injEq] at hsum; subst hsum
        have hLR : gL.maxVal ≤ gR.minVal := hord gL.maxVal hLmaxM gR.minVal hRminM
        dsimp only; rw [hunion]
        by_cases h1 : w ≤ gR.maxGap
        · simp only [h1, ↓reduceIte, TimeSpaceM.ret_bind]
          obtain ⟨v, hret, hvM, hvMin, hvEmp, hvMax⟩ := ihR hwfR hR h1
          refine ⟨v, hret, Or.inr hvM, by linarith, ?_, fun v' hv'1 hv'2 => ?_⟩
          · intro x hx ⟨hxv, hxv'⟩
            rcases hx with hxL | hxR
            · have := hLmax x hxL; linarith
            · exact hvEmp x hxR ⟨hxv, hxv'⟩
          · obtain ⟨x, hxR, hx1, hx2⟩ := hvMax v' hv'1 (hmaxC ▸ hv'2)
            exact ⟨x, Or.inr hxR, hx1, hx2⟩
        · simp only [h1, ↓reduceIte]
          by_cases h2 : w ≤ gR.minVal - gL.maxVal
          · simp only [h2, ↓reduceIte]
            refine ⟨gR.minVal, rfl, Or.inr hRminM, by linarith, ?_, fun v' hv'1 hv'2 => ?_⟩
            · intro x hx ⟨h1x, h2x⟩
              rcases hx with hxL | hxR
              · have := hLmax x hxL; linarith
              · have := hRmin x hxR; linarith
            · by_cases hge : gR.minVal ≤ v' - w
              · by_contra hno
                have := hRmaxG (v' - w) v' hge (hmaxC ▸ hv'2)
                  (fun x hx hxx => hno ⟨x, Or.inr hx, hxx⟩)
                linarith
              · exact ⟨gR.minVal, Or.inr hRminM, by linarith, hv'1⟩
          · have h3 : w ≤ gL.maxGap := by
              rw [hgapC] at hgap; push Not at h1 h2
              rcases le_max_iff.mp hgap with h | h
              · exact h
              · rcases le_max_iff.mp h with h' | h' <;> linarith
            simp only [h2, h3, ↓reduceIte, TimeSpaceM.ret_bind]
            obtain ⟨v, hret, hvM, hvMin, hvEmp, hvMax⟩ := ihL hwfL hL h3
            refine ⟨v, hret, Or.inl hvM, by linarith, ?_, fun v' hv'1 hv'2 => ?_⟩
            · intro x hx ⟨hxv, hxv'⟩
              rcases hx with hxL | hxR
              · exact hvEmp x hxL ⟨hxv, hxv'⟩
              · have := hRmin x hxR; have := hLmax v hvM; linarith
            · by_cases hleL : v' ≤ gL.maxVal
              · obtain ⟨x, hxL, hx1, hx2⟩ := hvMax v' hv'1 hleL
                exact ⟨x, Or.inl hxL, hx1, hx2⟩
              · push Not at hleL
                by_cases hleR : v' ≤ gR.minVal
                · push Not at h2
                  exact ⟨gL.maxVal, Or.inl hLmaxM, by linarith, hleL⟩
                · push Not at hleR
                  by_cases hge : gR.minVal ≤ v' - w
                  · by_contra hno
                    have := hRmaxG (v' - w) v' hge (hmaxC ▸ hv'2)
                      (fun x hx hxx => hno ⟨x, Or.inr hx, hxx⟩)
                    linarith
                  · exact ⟨gR.minVal, Or.inr hRminM, by linarith, hleR⟩

/-! ### Left-to-right and right-to-left scans over canonical nodes -/

/-- Scan canonical nodes left-to-right to find the minimum `lv ∈ [prev, xMax]` with no active key
in `(lv, lv + w)`. -/
noncomputable def leftmostValidLeftScan : List GapNode → ℝ → ℝ → ℝ → TimeSpaceM (Option ℝ)
  | [], prev, xMax, _ => if prev ≤ xMax then ⟨some prev, 1, 1⟩ else ⟨none, 1, 1⟩
  | nd :: rest, prev, xMax, w =>
      match nd.summary with
      | none => do TimeSpaceM.step 1 1; leftmostValidLeftScan rest prev xMax w
      | some g =>
          if prev + w ≤ g.minVal then ⟨some prev, 1, 1⟩
          else if w ≤ g.maxGap then do TimeSpaceM.step 1 1; leftmostGapFull nd w
          else do TimeSpaceM.step 1 1; leftmostValidLeftScan rest g.maxVal xMax w

/-- Scan reversed canonical nodes right-to-left to find the maximum `rv ∈ [xMin, next]` with no
active key in `(rv - w, rv)`. -/
noncomputable def rightmostValidRightScan : List GapNode → ℝ → ℝ → ℝ → TimeSpaceM (Option ℝ)
  | [], next, xMin, _ => if xMin ≤ next then ⟨some next, 1, 1⟩ else ⟨none, 1, 1⟩
  | nd :: rest, next, xMin, w =>
      match nd.summary with
      | none => do TimeSpaceM.step 1 1; rightmostValidRightScan rest next xMin w
      | some g =>
          if g.maxVal ≤ next - w then ⟨some next, 1, 1⟩
          else if w ≤ g.maxGap then do TimeSpaceM.step 1 1; rightmostGapFull nd w
          else do TimeSpaceM.step 1 1; rightmostValidRightScan rest g.minVal xMin w

/-- Time bound for `leftmostValidLeftScan`: `≤ nodes.length + H + 2`. -/
theorem leftmostValidLeftScan_time (nodes : List GapNode) (H : ℕ)
    (hH : ∀ nd ∈ nodes, nd.height ≤ H) (prev xMax w : ℝ) :
    (leftmostValidLeftScan nodes prev xMax w).time ≤ nodes.length + H + 2 := by
  induction nodes generalizing prev with
  | nil => unfold leftmostValidLeftScan; split_ifs <;> simp
  | cons nd rest ih =>
    unfold leftmostValidLeftScan
    have hnd := hH nd List.mem_cons_self
    have hrest := fun m hm => hH m (List.mem_cons_of_mem _ hm)
    cases nd.summary with
    | none =>
      simp only [TimeSpaceM.time_bind,
        TimeSpaceM.time_step, List.length_cons]
      have := ih hrest prev; omega
    | some g =>
      dsimp only; split_ifs
      · simp
      · simp only [TimeSpaceM.time_bind,
        TimeSpaceM.time_step, List.length_cons]
        have := leftmostGapFull_time nd w; omega
      · simp only [TimeSpaceM.time_bind,
        TimeSpaceM.time_step, List.length_cons]
        have := ih hrest g.maxVal; omega

/-- Space bound for `leftmostValidLeftScan`: `≤ 1`. -/
theorem leftmostValidLeftScan_space (nodes : List GapNode) (prev xMax w : ℝ) :
    (leftmostValidLeftScan nodes prev xMax w).space ≤ 1 := by
  induction nodes generalizing prev with
  | nil => unfold leftmostValidLeftScan; split_ifs <;> simp
  | cons nd rest ih =>
    unfold leftmostValidLeftScan
    cases nd.summary with
    | none => simp only [TimeSpaceM.space_bind,
      TimeSpaceM.space_step]; have := ih prev; omega
    | some g =>
      dsimp only; split_ifs
      · simp
      · simp only [TimeSpaceM.space_bind,
        TimeSpaceM.space_step]
        have := leftmostGapFull_space nd w; omega
      · simp only [TimeSpaceM.space_bind,
        TimeSpaceM.space_step]; have := ih g.maxVal; omega

/-- Time bound for `rightmostValidRightScan`: `≤ nodes.length + H + 2`. -/
theorem rightmostValidRightScan_time (nodes : List GapNode) (H : ℕ)
    (hH : ∀ nd ∈ nodes, nd.height ≤ H) (next xMin w : ℝ) :
    (rightmostValidRightScan nodes next xMin w).time ≤ nodes.length + H + 2 := by
  induction nodes generalizing next with
  | nil => unfold rightmostValidRightScan; split_ifs <;> simp
  | cons nd rest ih =>
    unfold rightmostValidRightScan
    have hnd := hH nd List.mem_cons_self
    have hrest := fun m hm => hH m (List.mem_cons_of_mem _ hm)
    cases nd.summary with
    | none =>
      simp only [TimeSpaceM.time_bind,
        TimeSpaceM.time_step, List.length_cons]
      have := ih hrest next; omega
    | some g =>
      dsimp only; split_ifs
      · simp
      · simp only [TimeSpaceM.time_bind,
        TimeSpaceM.time_step, List.length_cons]
        have := rightmostGapFull_time nd w; omega
      · simp only [TimeSpaceM.time_bind,
        TimeSpaceM.time_step, List.length_cons]
        have := ih hrest g.minVal; omega

/-- Space bound for `rightmostValidRightScan`: `≤ 1`. -/
theorem rightmostValidRightScan_space (nodes : List GapNode) (next xMin w : ℝ) :
    (rightmostValidRightScan nodes next xMin w).space ≤ 1 := by
  induction nodes generalizing next with
  | nil => unfold rightmostValidRightScan; split_ifs <;> simp
  | cons nd rest ih =>
    unfold rightmostValidRightScan
    cases nd.summary with
    | none => simp only [TimeSpaceM.space_bind,
      TimeSpaceM.space_step]; have := ih next; omega
    | some g =>
      dsimp only; split_ifs
      · simp
      · simp only [TimeSpaceM.space_bind,
        TimeSpaceM.space_step]
        have := rightmostGapFull_space nd w; omega
      · simp only [TimeSpaceM.space_bind,
        TimeSpaceM.space_step]; have := ih g.minVal; omega

/-- Correctness of `leftmostValidLeftScan`. -/
theorem leftmostValidLeftScan_spec {xs : Array ℝ}
    (hsort : ∀ i j (hi : i < xs.size) (hj : j < xs.size), i ≤ j → xs[i] ≤ xs[j])
    {active : ℕ → Bool} {S : Set ℝ} {a xMax w : ℝ} (hw : 0 < w)
    {nodes : List GapNode} {prev : ℝ}
    (hwf : ∀ nd ∈ nodes, nd.WF xs active nd.loIdx nd.hiIdx)
    (hpw : List.Pairwise (fun nd1 nd2 => nd1.hiIdx < nd2.loIdx) nodes)
    (hsub : nodesActiveSet xs active nodes ⊆ S)
    (hlo : a ≤ prev)
    (hge : ∀ x ∈ nodesActiveSet xs active nodes, prev ≤ x ∧ x < xMax + w)
    (hcover : ∀ x ∈ S, prev < x → x < xMax + w → x ∈ nodesActiveSet xs active nodes)
    (hblk : ∀ lv' : ℝ, a ≤ lv' → lv' < prev → ∃ x ∈ S, lv' < x ∧ x < lv' + w) :
    (∀ lv, (leftmostValidLeftScan nodes prev xMax w).ret = some lv →
      a ≤ lv ∧ lv ≤ xMax ∧ (∀ x ∈ S, ¬(lv < x ∧ x < lv + w)) ∧
      (∀ lv' : ℝ, a ≤ lv' → lv' < lv → ∃ x ∈ S, lv' < x ∧ x < lv' + w)) ∧
    ((leftmostValidLeftScan nodes prev xMax w).ret = none ↔
      ∀ lv : ℝ, a ≤ lv → lv ≤ xMax → ∃ x ∈ S, lv < x ∧ x < lv + w) := by
  induction nodes generalizing prev with
  | nil =>
    unfold leftmostValidLeftScan
    split_ifs with hle
    · simp only [Option.some.injEq, false_iff]
      refine ⟨fun lv hlv => ?_, fun hall => ?_⟩
      · subst hlv
        refine ⟨hlo, hle, fun x hx ⟨hx1, hx2⟩ => ?_, hblk⟩
        exact hcover x hx hx1 (by linarith)
      · obtain ⟨x, hx, hx1, hx2⟩ := hall prev hlo hle
        exact hcover x hx hx1 (by linarith)
    · refine ⟨fun _ h => by simp at h, iff_of_true rfl ?_⟩
      intro lv h1 h2; exact hblk lv h1 (by linarith)
  | cons nd rest ih =>
    rw [List.pairwise_cons] at hpw
    have hndWf := hwf nd List.mem_cons_self
    have hrestWf : ∀ m ∈ rest, m.WF xs active m.loIdx m.hiIdx :=
      fun m hm => hwf m (List.mem_cons_of_mem _ hm)
    have hrep := summary_represents hsort hndWf
    have hsubNd : activeSet xs active nd.loIdx nd.hiIdx ⊆ S := fun x hx => hsub (Or.inl hx)
    have hsubRest : nodesActiveSet xs active rest ⊆ S := fun x hx => hsub (Or.inr hx)
    have hordRest : ∀ x ∈ activeSet xs active nd.loIdx nd.hiIdx,
        ∀ y ∈ nodesActiveSet xs active rest, x ≤ y := by
      rintro x ⟨i, hi, _, h2, _, rfl⟩ y hy
      obtain ⟨m, hm, j, hj, h1, _, _, rfl⟩ := mem_nodesActiveSet_iff.mp hy
      have := hpw.1 m hm; exact hsort i j hi hj (by omega)
    unfold leftmostValidLeftScan
    cases hsum : nd.summary with
    | none =>
      rw [hsum] at hrep
      simp only [GapSummary.represents_none_iff] at hrep
      simp only [TimeSpaceM.ret_bind]
      exact ih hrestWf hpw.2 hsubRest hlo (fun x hx => hge x (Or.inr hx))
        (fun x hx h1 h2 => by simpa [hrep] using hcover x hx h1 h2) hblk
    | some g =>
      rw [hsum] at hrep
      obtain ⟨⟨hminM, hmin⟩, ⟨hmaxM, hmax⟩, _, _, hmaxG⟩ := hrep
      have hgMinB := hge g.minVal (Or.inl hminM)
      have hgMaxB := hge g.maxVal (Or.inl hmaxM)
      dsimp only
      by_cases h1 : prev + w ≤ g.minVal
      · simp only [h1, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff]
        have hprevLe : prev ≤ xMax := by linarith
        have hemp : ∀ x ∈ S, ¬(prev < x ∧ x < prev + w) := fun x hx ⟨hx1, hx2⟩ => by
          rcases hcover x hx hx1 (by linarith) with hxNd | hxRest
          · have := hmin x hxNd; linarith
          · have := hordRest g.minVal hminM x hxRest; linarith
        refine ⟨fun lv hlv => by subst hlv; exact ⟨hlo, hprevLe, hemp, hblk⟩, fun hall => ?_⟩
        obtain ⟨x, hx, hx1, hx2⟩ := hall prev hlo hprevLe
        exact hemp x hx ⟨hx1, hx2⟩
      · simp only [h1, ↓reduceIte]
        by_cases h2 : w ≤ g.maxGap
        · simp only [h2, ↓reduceIte, TimeSpaceM.ret_bind]
          obtain ⟨u, hret, huM, huMax, huEmp, huMin⟩ := leftmostGapFull_spec hsort hndWf hsum hw h2
          rw [hret]
          have huGeMin : g.minVal ≤ u := hmin u huM
          have huLeXMax : u ≤ xMax := by linarith
          have hemp : ∀ x ∈ S, ¬(u < x ∧ x < u + w) := fun x hx ⟨hx1, hx2⟩ => by
            rcases hcover x hx (by linarith) (by linarith) with hxNd | hxRest
            · exact huEmp x hxNd ⟨hx1, hx2⟩
            · have := hordRest g.maxVal hmaxM x hxRest; linarith
          have hminU : ∀ lv' : ℝ, a ≤ lv' → lv' < u → ∃ x ∈ S, lv' < x ∧ x < lv' + w := by
            intro lv' hlv1 hlv2
            by_cases hp : lv' < prev
            · exact hblk lv' hlv1 hp
            · push Not at hp
              by_cases hm : lv' < g.minVal
              · exact ⟨g.minVal, hsubNd hminM, hm, by linarith⟩
              · push Not at hm
                obtain ⟨x, hxNd, hx1, hx2⟩ := huMin lv' hm hlv2
                exact ⟨x, hsubNd hxNd, hx1, hx2⟩
          simp only [Option.some.injEq, reduceCtorEq, false_iff]
          refine ⟨fun lv hlv => by subst hlv; exact ⟨by linarith, huLeXMax, hemp, hminU⟩,
            fun hall => ?_⟩
          obtain ⟨x, hx, hx1, hx2⟩ := hall u (by linarith) huLeXMax
          exact hemp x hx ⟨hx1, hx2⟩
        · simp only [h2, ↓reduceIte, TimeSpaceM.ret_bind]
          have hblk' : ∀ lv' : ℝ, a ≤ lv' → lv' < g.maxVal →
              ∃ x ∈ S, lv' < x ∧ x < lv' + w := by
            intro lv' hlv1 hlv2
            by_cases hp : lv' < prev
            · exact hblk lv' hlv1 hp
            · push Not at hp
              by_cases hm : lv' < g.minVal
              · exact ⟨g.minVal, hsubNd hminM, hm, by linarith⟩
              · push Not at hm
                by_cases hle : lv' + w ≤ g.maxVal
                · by_contra hno
                  have := hmaxG lv' (lv' + w) hm hle (fun x hx hxx => hno ⟨x, hsubNd hx, hxx⟩)
                  linarith
                · exact ⟨g.maxVal, hsubNd hmaxM, hlv2, by linarith⟩
          exact ih hrestWf hpw.2 hsubRest (by linarith)
            (fun x hx => ⟨hordRest g.maxVal hmaxM x hx, (hge x (Or.inr hx)).2⟩)
            (fun x hx h1x h2x => by
              rcases hcover x hx (by linarith) h2x with hxNd | hxRest
              · have := hmax x hxNd; linarith
              · exact hxRest)
            hblk'

/-- Correctness of `rightmostValidRightScan`. -/
theorem rightmostValidRightScan_spec {xs : Array ℝ}
    (hsort : ∀ i j (hi : i < xs.size) (hj : j < xs.size), i ≤ j → xs[i] ≤ xs[j])
    {active : ℕ → Bool} {S : Set ℝ} {xMin b w : ℝ} (hw : 0 < w)
    {nodesRev : List GapNode} {next : ℝ}
    (hwf : ∀ nd ∈ nodesRev, nd.WF xs active nd.loIdx nd.hiIdx)
    (hpw : List.Pairwise (fun nd1 nd2 => nd2.hiIdx < nd1.loIdx) nodesRev)
    (hsub : nodesActiveSet xs active nodesRev ⊆ S)
    (hhi : next ≤ b)
    (hle : ∀ x ∈ nodesActiveSet xs active nodesRev, xMin - w < x ∧ x ≤ next)
    (hcover : ∀ x ∈ S, xMin - w < x → x < next → x ∈ nodesActiveSet xs active nodesRev)
    (hblk : ∀ rv' : ℝ, next < rv' → rv' ≤ b → ∃ x ∈ S, rv' - w < x ∧ x < rv') :
    (∀ rv, (rightmostValidRightScan nodesRev next xMin w).ret = some rv →
      xMin ≤ rv ∧ rv ≤ b ∧ (∀ x ∈ S, ¬(rv - w < x ∧ x < rv)) ∧
      (∀ rv' : ℝ, rv < rv' → rv' ≤ b → ∃ x ∈ S, rv' - w < x ∧ x < rv')) ∧
    ((rightmostValidRightScan nodesRev next xMin w).ret = none ↔
      ∀ rv : ℝ, xMin ≤ rv → rv ≤ b → ∃ x ∈ S, rv - w < x ∧ x < rv) := by
  induction nodesRev generalizing next with
  | nil =>
    unfold rightmostValidRightScan
    split_ifs with hle'
    · simp only [Option.some.injEq, false_iff]
      refine ⟨fun rv hrv => ?_, fun hall => ?_⟩
      · subst hrv
        refine ⟨hle', hhi, fun x hx ⟨hx1, hx2⟩ => ?_, hblk⟩
        exact hcover x hx (by linarith) hx2
      · obtain ⟨x, hx, hx1, hx2⟩ := hall next hle' hhi
        exact hcover x hx (by linarith) hx2
    · refine ⟨fun _ h => by simp at h, iff_of_true rfl ?_⟩
      intro rv h1 h2; exact hblk rv (by linarith) h2
  | cons nd rest ih =>
    rw [List.pairwise_cons] at hpw
    have hndWf := hwf nd List.mem_cons_self
    have hrestWf : ∀ m ∈ rest, m.WF xs active m.loIdx m.hiIdx :=
      fun m hm => hwf m (List.mem_cons_of_mem _ hm)
    have hrep := summary_represents hsort hndWf
    have hsubNd : activeSet xs active nd.loIdx nd.hiIdx ⊆ S := fun x hx => hsub (Or.inl hx)
    have hsubRest : nodesActiveSet xs active rest ⊆ S := fun x hx => hsub (Or.inr hx)
    have hordRest : ∀ y ∈ nodesActiveSet xs active rest,
        ∀ x ∈ activeSet xs active nd.loIdx nd.hiIdx, y ≤ x := by
      rintro y hy x ⟨i, hi, h1, _, _, rfl⟩
      obtain ⟨m, hm, j, hj, _, h2, _, rfl⟩ := mem_nodesActiveSet_iff.mp hy
      have := hpw.1 m hm; exact hsort j i hj hi (by omega)
    unfold rightmostValidRightScan
    cases hsum : nd.summary with
    | none =>
      rw [hsum] at hrep
      simp only [GapSummary.represents_none_iff] at hrep
      simp only [TimeSpaceM.ret_bind]
      exact ih hrestWf hpw.2 hsubRest hhi (fun x hx => hle x (Or.inr hx))
        (fun x hx h1 h2 => by simpa [hrep] using hcover x hx h1 h2) hblk
    | some g =>
      rw [hsum] at hrep
      obtain ⟨⟨hminM, hmin⟩, ⟨hmaxM, hmax⟩, _, _, hmaxG⟩ := hrep
      have hgMinB := hle g.minVal (Or.inl hminM)
      have hgMaxB := hle g.maxVal (Or.inl hmaxM)
      dsimp only
      by_cases h1 : g.maxVal ≤ next - w
      · simp only [h1, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff]
        have hnextGe : xMin ≤ next := by linarith
        have hemp : ∀ x ∈ S, ¬(next - w < x ∧ x < next) := fun x hx ⟨hx1, hx2⟩ => by
          rcases hcover x hx (by linarith) hx2 with hxNd | hxRest
          · have := hmax x hxNd; linarith
          · have := hordRest x hxRest g.maxVal hmaxM; linarith
        refine ⟨fun rv hrv => by subst hrv; exact ⟨hnextGe, hhi, hemp, hblk⟩, fun hall => ?_⟩
        obtain ⟨x, hx, hx1, hx2⟩ := hall next hnextGe hhi
        exact hemp x hx ⟨hx1, hx2⟩
      · simp only [h1, ↓reduceIte]
        by_cases h2 : w ≤ g.maxGap
        · simp only [h2, ↓reduceIte, TimeSpaceM.ret_bind]
          obtain ⟨v, hret, hvM, hvMin, hvEmp, hvMax⟩ :=
            rightmostGapFull_spec hsort hndWf hsum hw h2
          rw [hret]
          have hvLeMax : v ≤ g.maxVal := hmax v hvM
          have hvGeXMin : xMin ≤ v := by linarith
          have hemp : ∀ x ∈ S, ¬(v - w < x ∧ x < v) := fun x hx ⟨hx1, hx2⟩ => by
            rcases hcover x hx (by linarith) (by linarith) with hxNd | hxRest
            · exact hvEmp x hxNd ⟨hx1, hx2⟩
            · have := hordRest x hxRest g.minVal hminM; linarith
          have hmaxV : ∀ rv' : ℝ, v < rv' → rv' ≤ b → ∃ x ∈ S, rv' - w < x ∧ x < rv' := by
            intro rv' hrv1 hrv2
            by_cases hn : next < rv'
            · exact hblk rv' hn hrv2
            · push Not at hn
              by_cases hm : g.maxVal < rv'
              · exact ⟨g.maxVal, hsubNd hmaxM, by linarith, hm⟩
              · push Not at hm
                obtain ⟨x, hxNd, hx1, hx2⟩ := hvMax rv' hrv1 hm
                exact ⟨x, hsubNd hxNd, hx1, hx2⟩
          simp only [Option.some.injEq, reduceCtorEq, false_iff]
          refine ⟨fun rv hrv => by subst hrv; exact ⟨hvGeXMin, by linarith, hemp, hmaxV⟩,
            fun hall => ?_⟩
          obtain ⟨x, hx, hx1, hx2⟩ := hall v hvGeXMin (by linarith)
          exact hemp x hx ⟨hx1, hx2⟩
        · simp only [h2, ↓reduceIte, TimeSpaceM.ret_bind]
          have hblk' : ∀ rv' : ℝ, g.minVal < rv' → rv' ≤ b →
              ∃ x ∈ S, rv' - w < x ∧ x < rv' := by
            intro rv' hrv1 hrv2
            by_cases hn : next < rv'
            · exact hblk rv' hn hrv2
            · push Not at hn
              by_cases hm : g.maxVal < rv'
              · exact ⟨g.maxVal, hsubNd hmaxM, by linarith, hm⟩
              · push Not at hm
                by_cases hge : g.minVal ≤ rv' - w
                · by_contra hno
                  have := hmaxG (rv' - w) rv' hge hm (fun x hx hxx => hno ⟨x, hsubNd hx, hxx⟩)
                  linarith
                · exact ⟨g.minVal, hsubNd hminM, by linarith, hrv1⟩
          exact ih hrestWf hpw.2 hsubRest (by linarith)
            (fun x hx => ⟨(hle x (Or.inr hx)).1, hordRest x hx g.minVal hminM⟩)
            (fun x hx h1x h2x => by
              rcases hcover x hx h1x (by linarith) with hxNd | hxRest
              · have := hmin x hxNd; linarith
              · exact hxRest)
            hblk'

end GapNode

/-! ### Top-level `RangeGapTree` structure (`𝒳`) -/

/-- Dynamic-activation 1D augmented range-gap tree `𝒳` over a sorted coordinate universe `xs`. -/
structure RangeGapTree where
  /-- Pre-sorted universe of candidate `x`-coordinates. -/
  xs : Array ℝ
  /-- Root of the static-skeleton segment tree (`none` iff `xs` is empty). -/
  root : Option GapNode

namespace RangeGapTree

/-- Concrete word space of a `RangeGapTree`. -/
def wordSpace (T : RangeGapTree) : ℕ :=
  T.xs.size + (match T.root with | none => 0 | some r => r.wordSpace) + 2

/-- Well-formedness of `RangeGapTree` representing active coordinate set `S ⊆ ℝ`. -/
structure WF (T : RangeGapTree) (S : Set ℝ) : Prop where
  /-- `xs` is nondecreasing. -/
  sorted : ∀ i j (hi : i < T.xs.size) (hj : j < T.xs.size), i ≤ j → T.xs[i] ≤ T.xs[j]
  /-- Existence of leaf activation map whose active set equals `S`. -/
  active_exists : ∃ active : ℕ → Bool,
    S = GapNode.activeSet T.xs active 0 (T.xs.size - 1) ∧
    (T.xs.size = 0 → T.root = none) ∧
    (0 < T.xs.size → ∃ r : GapNode, T.root = some r ∧
      r.WF T.xs active 0 (T.xs.size - 1) ∧
      r.height ≤ Nat.clog 2 (T.xs.size + 1))

/-- Build an empty `RangeGapTree` over a sorted array `xs` in `O(n)` time and space. -/
noncomputable def buildEmpty (xs : Array ℝ) : TimeSpaceM RangeGapTree :=
  if h : 0 < xs.size then do
    let r ← TimeSpaceM.withSpace (xs.size + 2) (GapNode.buildEmpty xs 0 (xs.size - 1) (by omega))
    return ⟨xs, some r⟩
  else
    ⟨⟨xs, none⟩, 1, 2⟩

/-- `buildEmpty` yields a well-formed tree representing `∅`. -/
theorem buildEmpty_wf (xs : Array ℝ)
    (hsort : ∀ i j (hi : i < xs.size) (hj : j < xs.size), i ≤ j → xs[i] ≤ xs[j]) :
    (buildEmpty xs).ret.WF ∅ := by
  unfold buildEmpty
  by_cases hpos : 0 < xs.size
  · simp only [hpos, ↓reduceDIte, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure,
    TimeSpaceM.ret_withSpace]
    refine ⟨hsort, ⟨fun _ => false, ?_, fun h0 => by dsimp only at h0; omega, fun _ => ?_⟩⟩
    · ext x; simp [GapNode.mem_activeSet_iff]
    · refine ⟨(GapNode.buildEmpty xs 0 (xs.size - 1) (by omega)).ret, rfl,
        GapNode.buildEmpty_wf xs 0 (xs.size - 1) (Nat.zero_le _) (by omega), ?_⟩
      dsimp only
      exact le_trans (GapNode.buildEmpty_height xs 0 (xs.size - 1) (by omega))
        (Nat.clog_monotone 2 (by omega))
  · simp only [hpos, ↓reduceDIte]
    refine ⟨hsort, ⟨fun _ => false, ?_, fun _ => rfl, fun h => by dsimp only at h; omega⟩⟩
    ext x; simp [GapNode.mem_activeSet_iff]

/-- `buildEmpty` preserves `xs`. -/
theorem buildEmpty_xs (xs : Array ℝ) : (buildEmpty xs).ret.xs = xs := by
  unfold buildEmpty; split_ifs <;>
    simp

/-- Word space of `buildEmpty`: `≤ 21 * xs.size + 2`. -/
theorem buildEmpty_wordSpace (xs : Array ℝ) :
    (buildEmpty xs).ret.wordSpace ≤ 21 * xs.size + 2 := by
  unfold buildEmpty; split_ifs with hpos
  · simp only [TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, TimeSpaceM.ret_withSpace, wordSpace]
    have := GapNode.buildEmpty_wordSpace xs 0 (xs.size - 1) (by omega); omega
  · simp only [wordSpace]; omega

/-- Build time of `buildEmpty`: `≤ 2 * xs.size + 1`. -/
theorem buildEmpty_time (xs : Array ℝ) : (buildEmpty xs).time ≤ 2 * xs.size + 1 := by
  unfold buildEmpty; split_ifs with hpos
  · simp only [TimeSpaceM.time_bind, TimeSpaceM.time_pure,
    TimeSpaceM.ret_withSpace, TimeSpaceM.time_withSpace]
    have := GapNode.buildEmpty_time xs 0 (xs.size - 1) (by omega); omega
  · simp

/-- Peak space of `buildEmpty`: `≤ 21 * xs.size + 2`. -/
theorem buildEmpty_space (xs : Array ℝ) : (buildEmpty xs).space ≤ 21 * xs.size + 2 := by
  unfold buildEmpty; split_ifs with hpos
  · simp only [TimeSpaceM.space_bind,
    TimeSpaceM.space_pure, TimeSpaceM.ret_withSpace, TimeSpaceM.space_withSpace]
    have h1 := GapNode.buildEmpty_space xs 0 (xs.size - 1) (by omega)
    have h2 := GapNode.buildEmpty_wordSpace xs 0 (xs.size - 1) (by omega)
    omega
  · simp

/-- Insert (activate) a coordinate `x` belonging to `T.xs` in `O(log n)` time. -/
noncomputable def insertX (T : RangeGapTree) (x : ℝ) : TimeSpaceM RangeGapTree :=
  match T.root with
  | none => ⟨T, 1, 1⟩
  | some r => do
      let idx ← lowerBoundTS T.xs x
      let r' ← r.activate idx
      return ⟨T.xs, some r'⟩

/-- `insertX` preserves `T.xs`. -/
theorem insertX_xs (T : RangeGapTree) (x : ℝ) : (T.insertX x).ret.xs = T.xs := by
  unfold insertX; cases T.root <;>
    simp

/-- `insertX` preserves `wordSpace`. -/
theorem insertX_wordSpace (T : RangeGapTree) (x : ℝ) :
    (T.insertX x).ret.wordSpace = T.wordSpace := by
  unfold insertX; cases hr : T.root with
  | none => rfl
  | some r =>
    simp [wordSpace, hr, GapNode.activate_wordSpace]

/-- `insertX` adds `x` to the represented active set whenever `x ∈ T.xs`. -/
theorem insertX_wf {T : RangeGapTree} {S : Set ℝ} (hT : T.WF S) {x : ℝ}
    (hx : ∃ (i : ℕ) (hi : i < T.xs.size), T.xs[i]'hi = x) :
    (T.insertX x).ret.WF (S ∪ {x}) := by
  obtain ⟨i0, hi0, hxi0⟩ := hx
  have hpos : 0 < T.xs.size := by omega
  obtain ⟨active, hSeq, _, hroot⟩ := hT.active_exists
  obtain ⟨r, hrEq, hrWf, hrH⟩ := hroot hpos
  let idx := (lowerBoundTS T.xs x).ret
  have hlb := lowerBoundTS_spec T.xs hT.sorted x
  have hidxLe : idx ≤ i0 := by
    by_contra hgt; push Not at hgt
    have := hlb.2.1 i0 hi0 hgt; linarith
  have hidxLt : idx < T.xs.size := by omega
  have hidxEq : T.xs[idx]'hidxLt = x :=
    le_antisymm (hxi0 ▸ hT.sorted idx i0 hidxLt hi0 hidxLe) (hlb.2.2 idx hidxLt le_rfl)
  unfold insertX; rw [hrEq]
  simp only [TimeSpaceM.ret_bind, TimeSpaceM.ret_pure]
  refine ⟨hT.sorted, ⟨fun i => if i = idx then true else active i, ?_,
    fun h0 => by dsimp only at h0; omega,
    fun _ => ⟨(r.activate idx).ret, rfl, GapNode.activate_wf hrWf idx,
      by dsimp only; rw [GapNode.activate_height]; exact hrH⟩⟩⟩
  ext y
  simp only [Set.mem_union, Set.mem_singleton_iff, hSeq, GapNode.mem_activeSet_iff]
  constructor
  · rintro (⟨j, hj, h1, h2, ha, rfl⟩ | rfl)
    · refine ⟨j, hj, h1, h2, ?_, rfl⟩
      split_ifs
      · rfl
      · exact ha
    · exact ⟨idx, hidxLt, Nat.zero_le _, by omega, by simp, hidxEq⟩
  · rintro ⟨j, hj, h1, h2, ha, rfl⟩
    by_cases hji : j = idx
    · subst hji; exact Or.inr hidxEq
    · simp only [hji, ↓reduceIte] at ha
      exact Or.inl ⟨j, hj, h1, h2, ha, rfl⟩

/-- Time of `insertX`: `≤ 2 * Nat.clog 2 (T.xs.size + 1) + 2`. -/
theorem insertX_time {T : RangeGapTree} {S : Set ℝ} (hT : T.WF S) (x : ℝ) :
    (T.insertX x).time ≤ 2 * Nat.clog 2 (T.xs.size + 1) + 2 := by
  obtain ⟨_, _, h0, hpos⟩ := hT.active_exists
  unfold insertX
  by_cases h : 0 < T.xs.size
  · obtain ⟨r, hrEq, _, hrH⟩ := hpos h
    rw [hrEq]
    simp only [TimeSpaceM.time_bind, TimeSpaceM.time_pure]
    have h1 := lowerBoundTS_time T.xs x
    have h2 := GapNode.activate_time r (lowerBoundTS T.xs x).ret
    omega
  · rw [h0 (by omega)]; simp

/-- Extra space of `insertX`: `≤ 10`. -/
theorem insertX_space (T : RangeGapTree) (x : ℝ) : (T.insertX x).space ≤ 10 := by
  unfold insertX; cases T.root with
  | none => simp
  | some r =>
    simp only [TimeSpaceM.space_bind,
      TimeSpaceM.space_pure, lowerBoundTS_space]
    have := GapNode.activate_space r (lowerBoundTS T.xs x).ret; omega

/-- Range max-gap query (`lem:decision_with_trees`): maximum empty gap in `S ∩ [x1, x2]` together
with boundary endpoints `x1` and `x2` (`⊤` when either endpoint is infinite). -/
noncomputable def rangeMaxGap (T : RangeGapTree) (x1 : WithBot ℝ) (x2 : WithTop ℝ) :
    TimeSpaceM (WithTop ℝ) :=
  match x1, x2 with
  | ⊥, _ => ⟨⊤, 1, 1⟩
  | _, ⊤ => ⟨⊤, 1, 1⟩
  | (a : ℝ), (b : ℝ) =>
      if b < a then ⟨(0 : ℝ), 1, 1⟩
      else match T.root with
        | none => ⟨((b - a : ℝ) : WithTop ℝ), 1, 1⟩
        | some r => do
            let idxL ← lowerBoundTS T.xs a
            let idxR ← upperBoundTS T.xs b
            if idxL < idxR then do
              let sOpt ← r.rangeSummary idxL (idxR - 1)
              match sOpt with
              | none => return ((b - a : ℝ) : WithTop ℝ)
              | some g =>
                  let m := max (g.minVal - a) (max g.maxGap (b - g.maxVal))
                  return (m : WithTop ℝ)
            else
              return ((b - a : ℝ) : WithTop ℝ)

/-- Exact correctness of `rangeMaxGap` on finite `[a, b]` with `a ≤ b`. -/
theorem rangeMaxGap_spec_finite {T : RangeGapTree} {S : Set ℝ} (hT : T.WF S)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ gMax : ℝ, (T.rangeMaxGap (a : WithBot ℝ) (b : WithTop ℝ)).ret = (gMax : WithTop ℝ) ∧
      0 ≤ gMax ∧
      (∃ u v : ℝ, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧ v - u = gMax ∧ ∀ x ∈ S, ¬(u < x ∧ x < v)) ∧
      (∀ u v : ℝ, a ≤ u → v ≤ b → (∀ x ∈ S, ¬(u < x ∧ x < v)) → v - u ≤ gMax) := by
  obtain ⟨active, hSeq, h0, hpos⟩ := hT.active_exists
  unfold rangeMaxGap
  simp only [show ¬b < a by linarith, ↓reduceIte]
  by_cases hsz : 0 < T.xs.size
  · obtain ⟨r, hrEq, hrWf, _⟩ := hpos hsz
    rw [hrEq]
    simp only [TimeSpaceM.ret_bind]
    let idxL := (lowerBoundTS T.xs a).ret
    let idxR := (upperBoundTS T.xs b).ret
    have hL := lowerBoundTS_spec T.xs hT.sorted a
    have hR := upperBoundTS_spec T.xs hT.sorted b
    have hLeq : (lowerBoundTS T.xs a).ret = idxL := rfl
    have hReq : (upperBoundTS T.xs b).ret = idxR := rfl
    rw [hLeq, hReq]
    by_cases hlt : idxL < idxR
    · simp only [hlt, ↓reduceIte, TimeSpaceM.ret_bind]
      have hrep := GapNode.rangeSummary_represents hT.sorted hrWf idxL (idxR - 1)
      have hmax0 : max 0 idxL = idxL := Nat.max_eq_right (Nat.zero_le _)
      have hmin1 : min (T.xs.size - 1) (idxR - 1) = idxR - 1 := by omega
      rw [hmax0, hmin1] at hrep
      have hsetEq : GapNode.activeSet T.xs active idxL (idxR - 1) =
          {x ∈ S | a ≤ x ∧ x ≤ b} := by
        ext x; simp only [hSeq, GapNode.mem_activeSet_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨i, hi, h1, h2, ha, rfl⟩
          exact ⟨⟨i, hi, Nat.zero_le _, by omega, ha, rfl⟩,
            hL.2.2 i hi h1, hR.2.1 i hi (by omega)⟩
        · rintro ⟨⟨i, hi, _, _, ha, rfl⟩, hax, hxb⟩
          have hi1 : idxL ≤ i := by by_contra hc; push Not at hc; linarith [hL.2.1 i hi hc]
          have hi2 : i < idxR := by by_contra hc; push Not at hc; linarith [hR.2.2 i hi hc]
          exact ⟨i, hi, hi1, by omega, ha, rfl⟩
      rw [hsetEq] at hrep
      cases hs : (r.rangeSummary idxL (idxR - 1)).ret with
      | none =>
        rw [hs] at hrep
        simp only [GapSummary.represents_none_iff] at hrep
        refine ⟨b - a, by simp, by linarith,
          ⟨a, b, le_rfl, hab, le_rfl, rfl, fun x hx ⟨h1, h2⟩ => ?_⟩,
          fun u v hu hv _ => by linarith⟩
        have : x ∈ {y ∈ S | a ≤ y ∧ y ≤ b} := ⟨hx, le_of_lt h1, le_of_lt h2⟩
        rw [hrep] at this; exact this
      | some g =>
        rw [hs] at hrep
        obtain ⟨⟨hgMinM, hgMin⟩, ⟨hgMaxM, hgMax⟩, ⟨hgGL, hgGR, hgGle, hgGeq⟩, hgEmp, hgMaxG⟩ := hrep
        set gMax := max (g.minVal - a) (max g.maxGap (b - g.maxVal))
        refine ⟨gMax, by simp [gMax],
          le_trans (sub_nonneg.mpr hgMinM.2.1) (le_max_left _ _), ?_, ?_⟩
        · by_cases hc1 : gMax = g.minVal - a
          · refine ⟨a, g.minVal, le_rfl, hgMinM.2.1, hgMinM.2.2, hc1.symm, fun x hx ⟨h1, h2⟩ => ?_⟩
            have := hgMin x ⟨hx, le_of_lt h1, le_trans (le_of_lt h2) hgMinM.2.2⟩; linarith
          · by_cases hc2 : gMax = g.maxGap
            · refine ⟨g.gapL, g.gapR, hgGL.2.1, hgGle, hgGR.2.2, by linarith,
                fun x hx ⟨h1, h2⟩ => ?_⟩
              exact hgEmp x ⟨hx, by linarith [hgGL.2.1], by linarith [hgGR.2.2]⟩ ⟨h1, h2⟩
            · have hc3 : gMax = b - g.maxVal := by
                rcases max_choice (g.minVal - a) (max g.maxGap (b - g.maxVal)) with h | h
                · exact absurd h hc1
                · rcases max_choice g.maxGap (b - g.maxVal) with h' | h'
                  · exact absurd (h.trans h') hc2
                  · exact h.trans h'
              refine ⟨g.maxVal, b, hgMaxM.2.1, hgMaxM.2.2, le_rfl, hc3.symm,
                fun x hx ⟨h1, h2⟩ => ?_⟩
              have := hgMax x ⟨hx, le_trans hgMaxM.2.1 (le_of_lt h1), le_of_lt h2⟩; linarith
        · intro u v hu hv hemp
          by_cases h1 : v ≤ g.minVal
          · exact le_trans (by linarith) (le_max_left _ _)
          · by_cases h2 : g.maxVal ≤ u
            · exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
            · push Not at h1 h2
              have hu' : g.minVal ≤ u := by
                by_contra hlt'; push Not at hlt'
                exact hemp g.minVal hgMinM.1 ⟨hlt', h1⟩
              have hv' : v ≤ g.maxVal := by
                by_contra hlt'; push Not at hlt'
                exact hemp g.maxVal hgMaxM.1 ⟨h2, hlt'⟩
              exact le_trans (hgMaxG u v hu' hv' (fun x hx => hemp x hx.1))
                (le_trans (le_max_left _ _) (le_max_right _ _))
    · simp only [hlt, ↓reduceIte]
      have hemp : ∀ x ∈ S, ¬(a < x ∧ x < b) := by
        intro x hx ⟨h1, h2⟩
        rw [hSeq] at hx
        obtain ⟨i, hi, _, _, _, rfl⟩ := hx
        have hi1 : idxL ≤ i := by by_contra hc; push Not at hc; linarith [hL.2.1 i hi hc]
        have hi2 : i < idxR := by by_contra hc; push Not at hc; linarith [hR.2.2 i hi hc]
        omega
      exact ⟨b - a, rfl, by linarith, ⟨a, b, le_rfl, hab, le_rfl, rfl, hemp⟩,
        fun u v hu hv _ => by linarith⟩
  · rw [h0 (by omega)]
    have hSemp : S = ∅ := by
      ext x; rw [hSeq]
      simp only [GapNode.mem_activeSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, hi, _⟩; omega
    subst hSemp
    exact ⟨b - a, rfl, by linarith, ⟨a, b, le_rfl, hab, le_rfl, rfl, fun _ h => False.elim h⟩,
      fun u v hu hv _ => by linarith⟩

/-- Time of `rangeMaxGap`: `≤ 6 * Nat.clog 2 (T.xs.size + 1) + 8`. -/
theorem rangeMaxGap_time {T : RangeGapTree} {S : Set ℝ} (hT : T.WF S)
    (x1 : WithBot ℝ) (x2 : WithTop ℝ) :
    (T.rangeMaxGap x1 x2).time ≤ 6 * Nat.clog 2 (T.xs.size + 1) + 8 := by
  obtain ⟨_, _, h0, hpos⟩ := hT.active_exists
  unfold rangeMaxGap
  cases x1 with
  | bot => simp
  | coe a =>
    cases x2 with
    | top => simp
    | coe b =>
      dsimp only; split_ifs with hba
      · simp
      · by_cases hsz : 0 < T.xs.size
        · obtain ⟨r, hrEq, hrWf, hrH⟩ := hpos hsz
          rw [hrEq]
          simp only [TimeSpaceM.time_bind]
          have h1 := lowerBoundTS_time T.xs a
          have h2 := upperBoundTS_time T.xs b
          split_ifs with hlt
          · simp only [TimeSpaceM.time_bind]
            have h3 := GapNode.rangeSummary_time hrWf (lowerBoundTS T.xs a).ret
              ((upperBoundTS T.xs b).ret - 1)
            cases (r.rangeSummary (lowerBoundTS T.xs a).ret
              ((upperBoundTS T.xs b).ret - 1)).ret <;> simp <;> omega
          · simp; omega
        · rw [h0 (by omega)]; simp

/-- Space of `rangeMaxGap`: `≤ 1`. -/
theorem rangeMaxGap_space {T : RangeGapTree} {S : Set ℝ} (hT : T.WF S)
    (x1 : WithBot ℝ) (x2 : WithTop ℝ) : (T.rangeMaxGap x1 x2).space ≤ 1 := by
  obtain ⟨_, _, h0, hpos⟩ := hT.active_exists
  unfold rangeMaxGap
  cases x1 with
  | bot => simp
  | coe a =>
    cases x2 with
    | top => simp
    | coe b =>
      dsimp only; split_ifs with hba
      · simp
      · by_cases hsz : 0 < T.xs.size
        · obtain ⟨r, hrEq, hrWf, _⟩ := hpos hsz
          rw [hrEq]
          simp only [TimeSpaceM.space_bind,
            lowerBoundTS_space, upperBoundTS_space]
          split_ifs with hlt
          · simp only [TimeSpaceM.space_bind]
            have h3 := GapNode.rangeSummary_space hrWf (lowerBoundTS T.xs a).ret
              ((upperBoundTS T.xs b).ret - 1)
            cases (r.rangeSummary (lowerBoundTS T.xs a).ret
              ((upperBoundTS T.xs b).ret - 1)).ret <;> simp <;> omega
          · simp
        · rw [h0 (by omega)]

/-- Leftmost valid left boundary `L ∈ [xL, xMax]` such that no active key lies in `(L, L + w)`
(returns `some ⊥` immediately when `xL = ⊥`). -/
noncomputable def leftmostValidLeft (T : RangeGapTree) (xL : WithBot ℝ) (xMax w : ℝ) :
    TimeSpaceM (Option (WithBot ℝ)) :=
  match xL with
  | ⊥ => ⟨some ⊥, 1, 1⟩
  | (a : ℝ) =>
      if xMax < a then ⟨none, 1, 1⟩
      else match T.root with
        | none => ⟨some (a : WithBot ℝ), 1, 1⟩
        | some r => do
            let idxL ← upperBoundTS T.xs a
            let idxR ← lowerBoundTS T.xs (xMax + w)
            if idxL < idxR then do
              let nodes ← r.collectRange idxL (idxR - 1)
              let res ← GapNode.leftmostValidLeftScan nodes a xMax w
              return res.map WithBot.some
            else
              return some (a : WithBot ℝ)

/-- Rightmost valid right boundary `R ∈ [xMin, xR]` such that no active key lies in `(R - w, R)`
(returns `some ⊤` immediately when `xR = ⊤`). -/
noncomputable def rightmostValidRight (T : RangeGapTree) (xMin : ℝ) (xR : WithTop ℝ) (w : ℝ) :
    TimeSpaceM (Option (WithTop ℝ)) :=
  match xR with
  | ⊤ => ⟨some ⊤, 1, 1⟩
  | (b : ℝ) =>
      if b < xMin then ⟨none, 1, 1⟩
      else match T.root with
        | none => ⟨some (b : WithTop ℝ), 1, 1⟩
        | some r => do
            let idxL ← upperBoundTS T.xs (xMin - w)
            let idxR ← lowerBoundTS T.xs b
            if idxL < idxR then do
              let nodes ← r.collectRange idxL (idxR - 1)
              let res ← GapNode.rightmostValidRightScan nodes.reverse b xMin w
              return res.map WithTop.some
            else
              return some (b : WithTop ℝ)

/-- Exact specification of `leftmostValidLeft` for finite `xL = (a : WithBot ℝ)`. -/
theorem leftmostValidLeft_spec_finite {T : RangeGapTree} {S : Set ℝ} (hT : T.WF S)
    {a xMax w : ℝ} (hw : 0 < w) (hax : a ≤ xMax) :
    (∀ lv : ℝ, (T.leftmostValidLeft (a : WithBot ℝ) xMax w).ret = some (lv : WithBot ℝ) →
      a ≤ lv ∧ lv ≤ xMax ∧ (∀ x ∈ S, ¬(lv < x ∧ x < lv + w)) ∧
      (∀ lv' : ℝ, a ≤ lv' → lv' < lv → ∃ x ∈ S, lv' < x ∧ x < lv' + w)) ∧
    ((T.leftmostValidLeft (a : WithBot ℝ) xMax w).ret ≠ some ⊥) ∧
    ((T.leftmostValidLeft (a : WithBot ℝ) xMax w).ret = none ↔
      ∀ lv : ℝ, a ≤ lv → lv ≤ xMax → ∃ x ∈ S, lv < x ∧ x < lv + w) := by
  obtain ⟨active, hSeq, h0, hpos⟩ := hT.active_exists
  unfold leftmostValidLeft
  simp only [show ¬xMax < a by linarith, ↓reduceIte]
  by_cases hsz : 0 < T.xs.size
  · obtain ⟨r, hrEq, hrWf, _⟩ := hpos hsz
    rw [hrEq]
    simp only [TimeSpaceM.ret_bind]
    let idxL := (upperBoundTS T.xs a).ret
    let idxR := (lowerBoundTS T.xs (xMax + w)).ret
    have hL := upperBoundTS_spec T.xs hT.sorted a
    have hR := lowerBoundTS_spec T.xs hT.sorted (xMax + w)
    have hLeq : (upperBoundTS T.xs a).ret = idxL := rfl
    have hReq : (lowerBoundTS T.xs (xMax + w)).ret = idxR := rfl
    rw [hLeq, hReq]
    by_cases hlt : idxL < idxR
    · simp only [hlt, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure]
      have hcr := GapNode.collectRange_spec hrWf idxL (idxR - 1)
      have hcov := hcr.1 (by omega) (by omega) (Nat.zero_le _)
      have hmax0 : max 0 idxL = idxL := Nat.max_eq_right (Nat.zero_le _)
      have hmin1 : min (T.xs.size - 1) (idxR - 1) = idxR - 1 := by omega
      rw [hmax0, hmin1] at hcov
      have hactEq := GapNode.nodesActiveSet_eq_of_covers hcov
      have hsub : GapNode.nodesActiveSet T.xs active (r.collectRange idxL (idxR - 1)).ret ⊆ S := by
        rw [hactEq, hSeq]; rintro x ⟨i, hi, _, _, ha, rfl⟩
        exact ⟨i, hi, Nat.zero_le _, by omega, ha, rfl⟩
      have hge : ∀ x ∈ GapNode.nodesActiveSet T.xs active (r.collectRange idxL (idxR - 1)).ret,
          a ≤ x ∧ x < xMax + w := by
        rw [hactEq]; rintro x ⟨i, hi, h1, h2, _, rfl⟩
        exact ⟨le_of_lt (hL.2.2 i hi h1), hR.2.1 i hi (by omega)⟩
      have hcover : ∀ x ∈ S, a < x → x < xMax + w →
          x ∈ GapNode.nodesActiveSet T.xs active (r.collectRange idxL (idxR - 1)).ret := by
        rw [hactEq, hSeq]; rintro x ⟨i, hi, _, _, ha, rfl⟩ hx1 hx2
        have hi1 : idxL ≤ i := by by_contra hc; push Not at hc; linarith [hL.2.1 i hi hc]
        have hi2 : i < idxR := by by_contra hc; push Not at hc; linarith [hR.2.2 i hi hc]
        exact ⟨i, hi, hi1, by omega, ha, rfl⟩
      have hscan := GapNode.leftmostValidLeftScan_spec hT.sorted hw hcov.1 hcov.2.2 hsub le_rfl
        hge hcover (fun lv' h1 h2 => by linarith)
      refine ⟨fun lv hlv => ?_, ?_, ?_⟩
      · cases hres : (GapNode.leftmostValidLeftScan
            (r.collectRange idxL (idxR - 1)).ret a xMax w).ret with
        | none => simp [hres] at hlv
        | some v =>
          simp only [hres, Option.map_some, Option.some.injEq, WithBot.coe_inj] at hlv
          subst hlv; exact hscan.1 v hres
      · cases hres : (GapNode.leftmostValidLeftScan
            (r.collectRange idxL (idxR - 1)).ret a xMax w).ret <;> simp
      · simp only [Option.map_eq_none_iff]; exact hscan.2
    · simp only [hlt, ↓reduceIte, TimeSpaceM.ret_pure]
      have hemp : ∀ x ∈ S, ¬(a < x ∧ x < a + w) := by
        intro x hx ⟨hx1, hx2⟩
        rw [hSeq] at hx; obtain ⟨i, hi, _, _, _, rfl⟩ := hx
        have hi1 : idxL ≤ i := by by_contra hc; push Not at hc; linarith [hL.2.1 i hi hc]
        have hi2 : i < idxR := by by_contra hc; push Not at hc; linarith [hR.2.2 i hi hc]
        omega
      refine ⟨fun lv hlv => ?_, by simp, ?_⟩
      · simp only [Option.some.injEq, WithBot.coe_inj] at hlv; subst hlv
        exact ⟨le_rfl, hax, hemp, fun _ h1 h2 => by linarith⟩
      · simp only [reduceCtorEq, false_iff]
        intro hall; obtain ⟨x, hx, hx1, hx2⟩ := hall a le_rfl hax
        exact hemp x hx ⟨hx1, hx2⟩
  · rw [h0 (by omega)]
    have hSemp : S = ∅ := by
      ext x; rw [hSeq]
      simp only [GapNode.mem_activeSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, hi, _⟩; omega
    subst hSemp
    refine ⟨fun lv hlv => ?_, by simp, ?_⟩
    · simp only [Option.some.injEq, WithBot.coe_inj] at hlv; subst hlv
      exact ⟨le_rfl, hax, fun _ h => False.elim h, fun _ h1 h2 => by linarith⟩
    · simp only [reduceCtorEq, false_iff]
      intro hall; obtain ⟨_, h, _⟩ := hall a le_rfl hax; exact h

/-- Exact specification of `rightmostValidRight` for finite `xR = (b : WithTop ℝ)`. -/
theorem rightmostValidRight_spec_finite {T : RangeGapTree} {S : Set ℝ} (hT : T.WF S)
    {xMin b w : ℝ} (hw : 0 < w) (hxb : xMin ≤ b) :
    (∀ rv : ℝ, (T.rightmostValidRight xMin (b : WithTop ℝ) w).ret = some (rv : WithTop ℝ) →
      xMin ≤ rv ∧ rv ≤ b ∧ (∀ x ∈ S, ¬(rv - w < x ∧ x < rv)) ∧
      (∀ rv' : ℝ, rv < rv' → rv' ≤ b → ∃ x ∈ S, rv' - w < x ∧ x < rv')) ∧
    ((T.rightmostValidRight xMin (b : WithTop ℝ) w).ret ≠ some ⊤) ∧
    ((T.rightmostValidRight xMin (b : WithTop ℝ) w).ret = none ↔
      ∀ rv : ℝ, xMin ≤ rv → rv ≤ b → ∃ x ∈ S, rv - w < x ∧ x < rv) := by
  obtain ⟨active, hSeq, h0, hpos⟩ := hT.active_exists
  unfold rightmostValidRight
  simp only [show ¬b < xMin by linarith, ↓reduceIte]
  by_cases hsz : 0 < T.xs.size
  · obtain ⟨r, hrEq, hrWf, _⟩ := hpos hsz
    rw [hrEq]
    simp only [TimeSpaceM.ret_bind]
    let idxL := (upperBoundTS T.xs (xMin - w)).ret
    let idxR := (lowerBoundTS T.xs b).ret
    have hL := upperBoundTS_spec T.xs hT.sorted (xMin - w)
    have hR := lowerBoundTS_spec T.xs hT.sorted b
    have hLeq : (upperBoundTS T.xs (xMin - w)).ret = idxL := rfl
    have hReq : (lowerBoundTS T.xs b).ret = idxR := rfl
    rw [hLeq, hReq]
    by_cases hlt : idxL < idxR
    · simp only [hlt, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure]
      have hcr := GapNode.collectRange_spec hrWf idxL (idxR - 1)
      have hcov := hcr.1 (by omega) (by omega) (Nat.zero_le _)
      have hmax0 : max 0 idxL = idxL := Nat.max_eq_right (Nat.zero_le _)
      have hmin1 : min (T.xs.size - 1) (idxR - 1) = idxR - 1 := by omega
      rw [hmax0, hmin1] at hcov
      have hactEq := GapNode.nodesActiveSet_eq_of_covers hcov
      have hrevEq : GapNode.nodesActiveSet T.xs active
          (r.collectRange idxL (idxR - 1)).ret.reverse =
          GapNode.nodesActiveSet T.xs active (r.collectRange idxL (idxR - 1)).ret := by
        ext x; simp only [GapNode.mem_nodesActiveSet_iff, List.mem_reverse]
      have hwfRev : ∀ nd ∈ (r.collectRange idxL (idxR - 1)).ret.reverse,
          nd.WF T.xs active nd.loIdx nd.hiIdx :=
        fun nd hnd => hcov.1 nd (List.mem_reverse.mp hnd)
      have hpwRev : List.Pairwise (fun nd1 nd2 => nd2.hiIdx < nd1.loIdx)
          (r.collectRange idxL (idxR - 1)).ret.reverse :=
        List.pairwise_reverse.mpr hcov.2.2
      have hsub : GapNode.nodesActiveSet T.xs active
          (r.collectRange idxL (idxR - 1)).ret.reverse ⊆ S := by
        rw [hrevEq, hactEq, hSeq]; rintro x ⟨i, hi, _, _, ha, rfl⟩
        exact ⟨i, hi, Nat.zero_le _, by omega, ha, rfl⟩
      have hle : ∀ x ∈ GapNode.nodesActiveSet T.xs active
          (r.collectRange idxL (idxR - 1)).ret.reverse, xMin - w < x ∧ x ≤ b := by
        rw [hrevEq, hactEq]; rintro x ⟨i, hi, h1, h2, _, rfl⟩
        exact ⟨hL.2.2 i hi h1, le_of_lt (hR.2.1 i hi (by omega))⟩
      have hcover : ∀ x ∈ S, xMin - w < x → x < b →
          x ∈ GapNode.nodesActiveSet T.xs active
            (r.collectRange idxL (idxR - 1)).ret.reverse := by
        rw [hrevEq, hactEq, hSeq]; rintro x ⟨i, hi, _, _, ha, rfl⟩ hx1 hx2
        have hi1 : idxL ≤ i := by by_contra hc; push Not at hc; linarith [hL.2.1 i hi hc]
        have hi2 : i < idxR := by by_contra hc; push Not at hc; linarith [hR.2.2 i hi hc]
        exact ⟨i, hi, hi1, by omega, ha, rfl⟩
      have hscan := GapNode.rightmostValidRightScan_spec hT.sorted hw hwfRev hpwRev hsub le_rfl
        hle hcover (fun rv' h1 h2 => by linarith)
      refine ⟨fun rv hrv => ?_, ?_, ?_⟩
      · cases hres : (GapNode.rightmostValidRightScan
            (r.collectRange idxL (idxR - 1)).ret.reverse b xMin w).ret with
        | none => simp [hres] at hrv
        | some v =>
          simp only [hres, Option.map_some, Option.some.injEq, WithTop.coe_inj] at hrv
          subst hrv; exact hscan.1 v hres
      · cases hres : (GapNode.rightmostValidRightScan
            (r.collectRange idxL (idxR - 1)).ret.reverse b xMin w).ret <;> simp
      · simp only [Option.map_eq_none_iff]; exact hscan.2
    · simp only [hlt, ↓reduceIte, TimeSpaceM.ret_pure]
      have hemp : ∀ x ∈ S, ¬(b - w < x ∧ x < b) := by
        intro x hx ⟨hx1, hx2⟩
        rw [hSeq] at hx; obtain ⟨i, hi, _, _, _, rfl⟩ := hx
        have hi1 : idxL ≤ i := by by_contra hc; push Not at hc; linarith [hL.2.1 i hi hc]
        have hi2 : i < idxR := by by_contra hc; push Not at hc; linarith [hR.2.2 i hi hc]
        omega
      refine ⟨fun rv hrv => ?_, by simp, ?_⟩
      · simp only [Option.some.injEq, WithTop.coe_inj] at hrv; subst hrv
        exact ⟨hxb, le_rfl, hemp, fun _ h1 h2 => by linarith⟩
      · simp only [reduceCtorEq, false_iff]
        intro hall; obtain ⟨x, hx, hx1, hx2⟩ := hall b hxb le_rfl
        exact hemp x hx ⟨hx1, hx2⟩
  · rw [h0 (by omega)]
    have hSemp : S = ∅ := by
      ext x; rw [hSeq]
      simp only [GapNode.mem_activeSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, hi, _⟩; omega
    subst hSemp
    refine ⟨fun rv hrv => ?_, by simp, ?_⟩
    · simp only [Option.some.injEq, WithTop.coe_inj] at hrv; subst hrv
      exact ⟨hxb, le_rfl, fun _ h => False.elim h, fun _ h1 h2 => by linarith⟩
    · simp only [reduceCtorEq, false_iff]
      intro hall; obtain ⟨_, h, _⟩ := hall b hxb le_rfl; exact h

/-- Time of `leftmostValidLeft`: `≤ 7 * Nat.clog 2 (T.xs.size + 1) + 9`. -/
theorem leftmostValidLeft_time {T : RangeGapTree} {S : Set ℝ} (hT : T.WF S)
    (xL : WithBot ℝ) (xMax w : ℝ) :
    (T.leftmostValidLeft xL xMax w).time ≤ 7 * Nat.clog 2 (T.xs.size + 1) + 9 := by
  obtain ⟨_, _, h0, hpos⟩ := hT.active_exists
  unfold leftmostValidLeft
  cases xL with
  | bot => simp
  | coe a =>
    dsimp only; split_ifs with hxa
    · simp
    · by_cases hsz : 0 < T.xs.size
      · obtain ⟨r, hrEq, hrWf, hrH⟩ := hpos hsz
        rw [hrEq]
        simp only [TimeSpaceM.time_bind]
        have h1 := upperBoundTS_time T.xs a
        have h2 := lowerBoundTS_time T.xs (xMax + w)
        split_ifs with hlt
        · have hcr := GapNode.collectRange_spec hrWf (upperBoundTS T.xs a).ret
            ((lowerBoundTS T.xs (xMax + w)).ret - 1)
          have hsc := GapNode.leftmostValidLeftScan_time
            (r.collectRange (upperBoundTS T.xs a).ret ((lowerBoundTS T.xs (xMax + w)).ret - 1)).ret
            r.height hcr.2.2.2.2.2 a xMax w
          simp only [TimeSpaceM.time_bind, TimeSpaceM.time_pure]; omega
        · simp only [TimeSpaceM.time_pure]; omega
      · rw [h0 (by omega)]; simp

/-- Extra space of `leftmostValidLeft`: `≤ 1`. -/
theorem leftmostValidLeft_space {T : RangeGapTree} {S : Set ℝ} (hT : T.WF S)
    (xL : WithBot ℝ) (xMax w : ℝ) : (T.leftmostValidLeft xL xMax w).space ≤ 1 := by
  obtain ⟨_, _, h0, hpos⟩ := hT.active_exists
  unfold leftmostValidLeft
  cases xL with
  | bot => simp
  | coe a =>
    dsimp only; split_ifs with hxa
    · simp
    · by_cases hsz : 0 < T.xs.size
      · obtain ⟨r, hrEq, hrWf, _⟩ := hpos hsz
        rw [hrEq]
        simp only [TimeSpaceM.space_bind,
          upperBoundTS_space, lowerBoundTS_space]
        split_ifs with hlt
        · have hcr := GapNode.collectRange_spec hrWf (upperBoundTS T.xs a).ret
            ((lowerBoundTS T.xs (xMax + w)).ret - 1)
          have hsc := GapNode.leftmostValidLeftScan_space
            (r.collectRange (upperBoundTS T.xs a).ret ((lowerBoundTS T.xs (xMax + w)).ret - 1)).ret
            a xMax w
          simp only [TimeSpaceM.space_bind, TimeSpaceM.space_pure]; omega
        · simp
      · rw [h0 (by omega)]

/-- Time of `rightmostValidRight`: `≤ 7 * Nat.clog 2 (T.xs.size + 1) + 9`. -/
theorem rightmostValidRight_time {T : RangeGapTree} {S : Set ℝ} (hT : T.WF S)
    (xMin : ℝ) (xR : WithTop ℝ) (w : ℝ) :
    (T.rightmostValidRight xMin xR w).time ≤ 7 * Nat.clog 2 (T.xs.size + 1) + 9 := by
  obtain ⟨_, _, h0, hpos⟩ := hT.active_exists
  unfold rightmostValidRight
  cases xR with
  | top => simp
  | coe b =>
    dsimp only; split_ifs with hbx
    · simp
    · by_cases hsz : 0 < T.xs.size
      · obtain ⟨r, hrEq, hrWf, hrH⟩ := hpos hsz
        rw [hrEq]
        simp only [TimeSpaceM.time_bind]
        have h1 := upperBoundTS_time T.xs (xMin - w)
        have h2 := lowerBoundTS_time T.xs b
        split_ifs with hlt
        · have hcr := GapNode.collectRange_spec hrWf (upperBoundTS T.xs (xMin - w)).ret
            ((lowerBoundTS T.xs b).ret - 1)
          have hsc := GapNode.rightmostValidRightScan_time
            (r.collectRange (upperBoundTS T.xs (xMin - w)).ret
              ((lowerBoundTS T.xs b).ret - 1)).ret.reverse
            r.height (fun nd hnd => hcr.2.2.2.2.2 nd (List.mem_reverse.mp hnd)) b xMin w
          simp only [List.length_reverse] at hsc
          simp only [TimeSpaceM.time_bind, TimeSpaceM.time_pure]; omega
        · simp only [TimeSpaceM.time_pure]; omega
      · rw [h0 (by omega)]; simp

/-- Extra space of `rightmostValidRight`: `≤ 1`. -/
theorem rightmostValidRight_space {T : RangeGapTree} {S : Set ℝ} (hT : T.WF S)
    (xMin : ℝ) (xR : WithTop ℝ) (w : ℝ) : (T.rightmostValidRight xMin xR w).space ≤ 1 := by
  obtain ⟨_, _, h0, hpos⟩ := hT.active_exists
  unfold rightmostValidRight
  cases xR with
  | top => simp
  | coe b =>
    dsimp only; split_ifs with hbx
    · simp
    · by_cases hsz : 0 < T.xs.size
      · obtain ⟨r, hrEq, hrWf, _⟩ := hpos hsz
        rw [hrEq]
        simp only [TimeSpaceM.space_bind,
          upperBoundTS_space, lowerBoundTS_space]
        split_ifs with hlt
        · have hcr := GapNode.collectRange_spec hrWf (upperBoundTS T.xs (xMin - w)).ret
            ((lowerBoundTS T.xs b).ret - 1)
          have hsc := GapNode.rightmostValidRightScan_space
            (r.collectRange (upperBoundTS T.xs (xMin - w)).ret
              ((lowerBoundTS T.xs b).ret - 1)).ret.reverse b xMin w
          simp only [TimeSpaceM.space_bind, TimeSpaceM.space_pure]; omega
        · simp
      · rw [h0 (by omega)]

/-- `leftmostValidLeft` returns `some ⊥` immediately when `xL = ⊥`. -/
@[simp]
theorem leftmostValidLeft_bot (T : RangeGapTree) (xMax w : ℝ) :
    (T.leftmostValidLeft ⊥ xMax w).ret = some ⊥ := by
  unfold leftmostValidLeft; rfl

/-- `rightmostValidRight` returns `some ⊤` immediately when `xR = ⊤`. -/
@[simp]
theorem rightmostValidRight_top (T : RangeGapTree) (xMin w : ℝ) :
    (T.rightmostValidRight xMin ⊤ w).ret = some ⊤ := by
  unfold rightmostValidRight; rfl

end RangeGapTree

end Papers.arxiv_1811_06217
