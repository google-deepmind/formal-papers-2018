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

public import Papers.arxiv_1811_06217.RectAnnulusOpt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum-Width Empty Rectangular Annulus Algorithm (Theorem 3 & Observations 2–4)

This module completes Section 4 (`sec:rect`, `main.tex:1105–1134`) of Sang Won Bae, Arpita Baral,
and Priya Ranjan Sinha Mahapatra, *"Maximum-Width Empty Square and Rectangular Annulus"*
(`arXiv:1811.06217`), combining `optTopAnchoredFixedTopGiven` (`RectAnnulusOpt.lean`) across all
candidate top points and all four coordinate orientations (`id`, `negY`, `swap`, `negY ∘ swap`),
followed by constructive `O(n)`-time finite realization into a `RectAnnulus`.

## Main definitions

- `Papers.arxiv_1811_06217.computeMaxEmptyRectAnnulus`: Complete `O(n² log n)`-time,
  `O(n)`-space algorithm computing a maximum-width empty axis-parallel rectangular annulus.

## Main results

- `Papers.arxiv_1811_06217.exists_maxWidth_extRectAnnulus`,
  `Papers.arxiv_1811_06217.exists_maxWidth_rectAnnulus`: Unconditional existence of maximum-width
  empty rectangular annuli for any `P` with `2 ≤ P.card`.
- `Papers.arxiv_1811_06217.obs_rect_conf1`: Unconditional Observation 2 (`obs:rect_conf1`,
  `main.tex:582–615`).
- `Papers.arxiv_1811_06217.obs_rect_conf_uniform`: Unconditional Observation 3
  (`obs:rect_conf_uniform`, `main.tex:631–649`).
- `Papers.arxiv_1811_06217.obs_rect_conf_anchored`: Unconditional Observation 4
  (`obs:rect_conf_anchored`, `main.tex:665–688`).
- `Papers.arxiv_1811_06217.thm_rect`: Theorem 3 (`thm:rect`, `main.tex:1121–1134`) in
  `O(n² log n)` time and `O(n)` space.
- `Papers.arxiv_1811_06217.rectAnnulus_nonvacuity_witness`: Concrete 5-point general-position
  witness certifying joint non-vacuity and positive optimal width.
-/

namespace Papers.arxiv_1811_06217

public section

/-! ### Picking the wider extended rectangular annulus -/

private noncomputable def pickBetterExtRect (a b : Option ExtRectAnnulus) :
    Option ExtRectAnnulus :=
  match a, b with
  | none, y => y
  | x, none => x
  | some A, some B => if B.width < A.width then some A else some B

private theorem pickBetterExtRect_spec {P : Finset (ℝ × ℝ)} {a b : Option ExtRectAnnulus}
    (ha : ∀ A, a = some A → A.IsValidEmpty P)
    (hb : ∀ B, b = some B → B.IsValidEmpty P) :
    (∀ W, pickBetterExtRect a b = some W → W.IsValidEmpty P) ∧
    (∀ A, a = some A → ∃ W, pickBetterExtRect a b = some W ∧ A.width ≤ W.width) ∧
    (∀ B, b = some B → ∃ W, pickBetterExtRect a b = some W ∧ B.width ≤ W.width) := by
  cases a with
  | none =>
    exact ⟨hb, (fun _ h => by cases h), fun B h => ⟨B, h, le_rfl⟩⟩
  | some A =>
    cases b with
    | none =>
      exact ⟨ha, fun A' h => ⟨A', h, le_rfl⟩, (fun _ h => by cases h)⟩
    | some B =>
      simp only [pickBetterExtRect]
      split_ifs with hlt
      · exact ⟨fun W h => by cases h; exact ha A rfl,
          fun A' h => by cases h; exact ⟨A, rfl, le_rfl⟩,
          fun B' h => by cases h; exact ⟨A, rfl, le_of_lt hlt⟩⟩
      · exact ⟨fun W h => by cases h; exact hb B rfl,
          fun A' h => by cases h; exact ⟨B, rfl, not_lt.mp hlt⟩,
          fun B' h => by cases h; exact ⟨B, rfl, le_rfl⟩⟩

/-! ### Top-anchored sweep over all `p_i ∈ P` -/

private noncomputable def optTopAnchoredLoop (D : SegDragStruct) (ptsYDesc : List (ℝ × ℝ)) :
    List (ℝ × ℝ) → Option ExtRectAnnulus → TimeSpaceM (Option ExtRectAnnulus)
  | [], best => ⟨best, 1, 1⟩
  | pi :: rest, best =>
    let m1 := optTopAnchoredFixedTopGiven D ptsYDesc pi
    let best1 := pickBetterExtRect m1.ret best
    let m2 := optTopAnchoredLoop D ptsYDesc rest best1
    ⟨m2.ret, m1.time + m2.time + 2, max m1.space m2.space⟩

private theorem optTopAnchoredLoop_spec {D : SegDragStruct} {pts ptsYDesc : List (ℝ × ℝ)}
    (hD : D.WF pts) (hPerm : List.Perm ptsYDesc pts)
    (hSortY : List.Pairwise (fun a b => b.2 ≤ a.2) ptsYDesc)
    (is : List (ℝ × ℝ)) (his : ∀ p ∈ is, p ∈ pts.toFinset)
    (best : Option ExtRectAnnulus) (hBest : ∀ A, best = some A → A.IsValidEmpty pts.toFinset) :
    (∀ A, (optTopAnchoredLoop D ptsYDesc is best).ret = some A → A.IsValidEmpty pts.toFinset) ∧
    (∀ B, best = some B →
      ∃ W, (optTopAnchoredLoop D ptsYDesc is best).ret = some W ∧ B.width ≤ W.width) ∧
    (∀ pi ∈ is, ∀ pk ∈ pts.toFinset, pk.2 < pi.2 →
      (RectDecisionPred pts.toFinset pi none (pi.2 - pk.2) ∨
        ∃ pj ∈ pts.toFinset, pj.2 < pi.2 ∧
          RectDecisionPred pts.toFinset pi (some pj) (pi.2 - pk.2)) →
      ∃ W, (optTopAnchoredLoop D ptsYDesc is best).ret = some W ∧ pi.2 - pk.2 ≤ W.width) ∧
    (optTopAnchoredLoop D ptsYDesc is best).time ≤
      is.length * ((200 * pts.length + 98) * Nat.clog 2 (pts.length + 1) +
        324 * pts.length + 168) + 1 ∧
    (optTopAnchoredLoop D ptsYDesc is best).space ≤ 24 * pts.length + 22 := by
  induction is generalizing best with
  | nil =>
    exact ⟨hBest, fun B h => ⟨B, h, le_rfl⟩, (fun _ h => by cases h),
      by simp [optTopAnchoredLoop], by simp [optTopAnchoredLoop]⟩
  | cons pi rest ih =>
    have hpi : pi ∈ pts.toFinset := his pi (List.mem_cons_self ..)
    have hFixed := optTopAnchoredFixedTopGiven_spec hD hPerm hSortY hpi
    obtain ⟨hPB, hPC, hPOld⟩ := pickBetterExtRect_spec hFixed.1 hBest
    have hRec := ih (fun q hq => his q (List.mem_cons_of_mem _ hq))
      (pickBetterExtRect (optTopAnchoredFixedTopGiven D ptsYDesc pi).ret best) hPB
    obtain ⟨hS, hMon, hCov, hT, hSp⟩ := hRec
    unfold optTopAnchoredLoop
    refine ⟨hS, fun B hB => ?_, fun q hq pk hpk hlt hDisj => ?_, ?_, ?_⟩
    · obtain ⟨W1, hW1, h1⟩ := hPOld B hB
      obtain ⟨W2, hW2, h2⟩ := hMon W1 hW1
      exact ⟨W2, hW2, le_trans h1 h2⟩
    · rcases List.mem_cons.mp hq with rfl | hq'
      · obtain ⟨W0, hW0, h0⟩ := hFixed.2.1 pk hpk hlt hDisj
        obtain ⟨W1, hW1, h1⟩ := hPC W0 hW0
        obtain ⟨W2, hW2, h2⟩ := hMon W1 hW1
        exact ⟨W2, hW2, le_trans h0 (le_trans h1 h2)⟩
      · exact hCov q hq' pk hpk hlt hDisj
    · dsimp only
      have h1 := hFixed.2.2.1
      set C := (200 * pts.length + 98) * Nat.clog 2 (pts.length + 1) + 324 * pts.length + 168
      have hEq : (pi :: rest).length * C + 1 = rest.length * C + 1 + C := by
        simp only [List.length_cons]; ring
      omega
    · dsimp only
      have h1 := hFixed.2.2.2
      omega

/-- Sweep Algorithm 2 (`alg:ours1`) across all candidate top points `p_i ∈ pts` using one shared
`SegDragStruct` `𝒟` and one `y`-descending sorted list, in `O(n² log n)` time and `O(n)` space. -/
noncomputable def optTopAnchoredAll (pts : List (ℝ × ℝ)) : TimeSpaceM (Option ExtRectAnnulus) :=
  let mD := SegDragStruct.build pts
  let mY := sortByYDesc pts
  let mLoop := optTopAnchoredLoop mD.ret mY.ret mY.ret none
  ⟨mLoop.ret, mD.time + mY.time + mLoop.time + 2,
    max mD.space (max (mD.ret.wordSpace + mY.space) (mD.ret.wordSpace + mLoop.space))⟩

private theorem optTopAnchoredAll_spec (pts : List (ℝ × ℝ)) :
    (∀ A, (optTopAnchoredAll pts).ret = some A → A.IsValidEmpty pts.toFinset) ∧
    (∀ A : ExtRectAnnulus, A.IsValidEmpty pts.toFinset → 0 < A.width →
      A.IsUniform → A.outer.SidesHitOrInf pts.toFinset → A.IsTopAnchored pts.toFinset →
      ∃ W, (optTopAnchoredAll pts).ret = some W ∧ A.width ≤ W.width) ∧
    (optTopAnchoredAll pts).time ≤
      (200 * pts.length ^ 2 + 102 * pts.length) * Nat.clog 2 (pts.length + 1) +
        324 * pts.length ^ 2 + 178 * pts.length + 14 ∧
    (optTopAnchoredAll pts).space ≤ 55 * pts.length + 50 := by
  have hDwf := SegDragStruct.build_wf pts
  have hDt := SegDragStruct.build_time pts
  have hDsp := SegDragStruct.build_space pts
  have hDws := SegDragStruct.build_wordSpace pts
  have hY := sortByYDesc_spec pts
  have hYt := sortByYDesc_time pts
  have hYsp := sortByYDesc_space pts
  have hYlen : (sortByYDesc pts).ret.length = pts.length := hY.2.length_eq
  have hYmem : ∀ p ∈ (sortByYDesc pts).ret, p ∈ pts.toFinset := fun p hp =>
    List.mem_toFinset.mpr (hY.2.mem_iff.mp hp)
  have hLoop := optTopAnchoredLoop_spec hDwf hY.2 hY.1 (sortByYDesc pts).ret hYmem none
    (fun _ h => by cases h)
  unfold optTopAnchoredAll
  refine ⟨hLoop.1, ?_, ?_, ?_⟩
  · intro A hAVE hAw hUnif hOut hTop
    obtain ⟨pi, hpiP, pk, hpkP, hpkLt, hWeq, hDisj⟩ :=
      topAnchored_width_reduction hAVE hAw hUnif hOut hTop
    have hpiY : pi ∈ (sortByYDesc pts).ret := hY.2.mem_iff.mpr (List.mem_toFinset.mp hpiP)
    have hDisj' : RectDecisionPred pts.toFinset pi none (pi.2 - pk.2) ∨
        ∃ pj ∈ pts.toFinset, pj.2 < pi.2 ∧
          RectDecisionPred pts.toFinset pi (some pj) (pi.2 - pk.2) := by
      rcases hDisj with hNone | ⟨pj, hpjP, hpj2w, hSome⟩
      · exact Or.inl (hWeq ▸ hNone)
      · exact Or.inr ⟨pj, hpjP, by linarith, hWeq ▸ hSome⟩
    obtain ⟨W, hWret, hWw⟩ := hLoop.2.2.1 pi hpiY pk hpkP hpkLt hDisj'
    exact ⟨W, hWret, hWeq.symm ▸ hWw⟩
  · dsimp only
    have hLt := hLoop.2.2.2.1
    rw [hYlen] at hLt
    set n := pts.length
    set c := Nat.clog 2 (n + 1)
    have hcLe : Nat.clog 2 n ≤ c := Nat.clog_monotone 2 (Nat.le_succ n)
    have hnc : n * Nat.clog 2 n ≤ n * c := Nat.mul_le_mul_left n hcLe
    have hExp : n * ((200 * n + 98) * c + 324 * n + 168) + 3 * n * c + n * c =
        (200 * n ^ 2 + 102 * n) * c + 324 * n ^ 2 + 168 * n := by ring
    omega
  · dsimp only
    have hLsp := hLoop.2.2.2.2
    omega

/-! ### Four-orientation sweep covering all anchored configurations -/

/-- Run `optTopAnchoredAll` across all four coordinate symmetries (`id`, `negY`, `swap`,
`negY ∘ swap`) to find a maximum-width empty extended rectangular annulus. -/
noncomputable def optAllOrientations (pts : List (ℝ × ℝ)) : TimeSpaceM (Option ExtRectAnnulus) :=
  let m1 := optTopAnchoredAll pts
  let pts2 := pts.map negY
  let m2 := optTopAnchoredAll pts2
  let b2 := m2.ret.map ExtRectAnnulus.negY
  let pts3 := pts.map Prod.swap
  let m3 := optTopAnchoredAll pts3
  let b3 := m3.ret.map ExtRectAnnulus.swap
  let pts4 := pts3.map negY
  let m4 := optTopAnchoredAll pts4
  let b4 := m4.ret.map (fun A => A.negY.swap)
  let best := pickBetterExtRect (pickBetterExtRect m1.ret b2) (pickBetterExtRect b3 b4)
  ⟨best,
    m1.time + m2.time + m3.time + m4.time + 3 * pts.length + 10,
    max (max m1.space (m2.space + pts.length + 2))
      (max (m3.space + pts.length + 2) (m4.space + 2 * pts.length + 4))⟩

private theorem toFinset_map_eq {f : ℝ × ℝ → ℝ × ℝ} (pts : List (ℝ × ℝ)) :
    (pts.map f).toFinset = pts.toFinset.image f := by
  ext q; simp

private theorem optAllOrientations_spec (pts : List (ℝ × ℝ)) :
    (∀ A, (optAllOrientations pts).ret = some A → A.IsValidEmpty pts.toFinset) ∧
    (∀ A : ExtRectAnnulus, A.IsValidEmpty pts.toFinset → 0 < A.width →
      ∃ W, (optAllOrientations pts).ret = some W ∧ A.width ≤ W.width) ∧
    (optAllOrientations pts).time ≤
      (800 * pts.length ^ 2 + 408 * pts.length) * Nat.clog 2 (pts.length + 1) +
        1296 * pts.length ^ 2 + 715 * pts.length + 66 ∧
    (optAllOrientations pts).space ≤ 57 * pts.length + 54 := by
  set pts2 := pts.map negY
  set pts3 := pts.map Prod.swap
  set pts4 := pts3.map negY
  have h1 := optTopAnchoredAll_spec pts
  have h2 := optTopAnchoredAll_spec pts2
  have h3 := optTopAnchoredAll_spec pts3
  have h4 := optTopAnchoredAll_spec pts4
  have hF2 : pts2.toFinset = pts.toFinset.image negY := toFinset_map_eq pts
  have hF3 : pts3.toFinset = pts.toFinset.image Prod.swap := toFinset_map_eq pts
  have hF4 : pts4.toFinset = (pts.toFinset.image Prod.swap).image negY := by
    rw [toFinset_map_eq pts3, hF3]
  have hS2 : ∀ A, (optTopAnchoredAll pts2).ret.map ExtRectAnnulus.negY = some A →
      A.IsValidEmpty pts.toFinset := by
    intro A hA
    cases h : (optTopAnchoredAll pts2).ret with
    | none => simp [h] at hA
    | some A' =>
      simp only [h, Option.map_some, Option.some.injEq] at hA
      subst hA
      have hVE : A'.IsValidEmpty (pts.toFinset.image negY) := hF2 ▸ h2.1 A' h
      exact (A'.negY.isValidEmpty_negY_iff pts.toFinset).mp (by simpa using hVE)
  have hS3 : ∀ A, (optTopAnchoredAll pts3).ret.map ExtRectAnnulus.swap = some A →
      A.IsValidEmpty pts.toFinset := by
    intro A hA
    cases h : (optTopAnchoredAll pts3).ret with
    | none => simp [h] at hA
    | some A' =>
      simp only [h, Option.map_some, Option.some.injEq] at hA
      subst hA
      have hVE : A'.IsValidEmpty (pts.toFinset.image Prod.swap) := hF3 ▸ h3.1 A' h
      exact (A'.swap.isValidEmpty_swap_iff pts.toFinset).mp (by simpa using hVE)
  have hS4 : ∀ A, (optTopAnchoredAll pts4).ret.map (fun B => B.negY.swap) = some A →
      A.IsValidEmpty pts.toFinset := by
    intro A hA
    cases h : (optTopAnchoredAll pts4).ret with
    | none => simp [h] at hA
    | some A' =>
      simp only [h, Option.map_some, Option.some.injEq] at hA
      subst hA
      have hVE : A'.IsValidEmpty ((pts.toFinset.image Prod.swap).image negY) := hF4 ▸ h4.1 A' h
      have hVE' : A'.negY.IsValidEmpty (pts.toFinset.image Prod.swap) :=
        (A'.negY.isValidEmpty_negY_iff _).mp (by simpa using hVE)
      exact (A'.negY.swap.isValidEmpty_swap_iff pts.toFinset).mp (by simpa using hVE')
  obtain ⟨hP12S, hP12A, hP12B⟩ := pickBetterExtRect_spec h1.1 hS2
  obtain ⟨hP34S, hP34A, hP34B⟩ := pickBetterExtRect_spec hS3 hS4
  obtain ⟨hPAllS, hPAll12, hPAll34⟩ := pickBetterExtRect_spec hP12S hP34S
  unfold optAllOrientations
  refine ⟨hPAllS, ?_, ?_, ?_⟩
  · intro A hAVE hAw
    obtain ⟨B, hBVE, hABw, hBUnif, hBOut, _, hBAnch⟩ := obs_rect_conf_anchored_ge hAVE hAw
    have hBwPos : 0 < B.width := lt_of_lt_of_le hAw hABw
    rcases hBAnch with hTop | hBot | hLeft | hRight
    · obtain ⟨W0, hW0, h0⟩ := h1.2.1 B hBVE hBwPos hBUnif hBOut hTop
      obtain ⟨W1, hW1, h1'⟩ := hP12A W0 hW0
      obtain ⟨W2, hW2, h2'⟩ := hPAll12 W1 hW1
      exact ⟨W2, hW2, le_trans hABw (le_trans h0 (le_trans h1' h2'))⟩
    · have hBNve : B.negY.IsValidEmpty pts2.toFinset :=
        hF2.symm ▸ (B.isValidEmpty_negY_iff pts.toFinset).mpr hBVE
      have hBNout : B.negY.outer.SidesHitOrInf pts2.toFinset :=
        hF2.symm ▸ (B.outer.sidesHitOrInf_negY_iff pts.toFinset).mpr hBOut
      have hBNtop : B.negY.IsTopAnchored pts2.toFinset :=
        hF2.symm ▸ (B.isTopAnchored_negY_iff pts.toFinset).mpr hBot
      obtain ⟨W0, hW0, h0⟩ := h2.2.1 B.negY hBNve (by simpa using hBwPos)
        (B.isUniform_negY_iff.mpr hBUnif) hBNout hBNtop
      obtain ⟨W1, hW1, h1'⟩ := hP12B W0.negY (by simp [hW0])
      obtain ⟨W2, hW2, h2'⟩ := hPAll12 W1 hW1
      have hW0w : B.width ≤ W0.negY.width := by simpa using h0
      exact ⟨W2, hW2, le_trans hABw (le_trans hW0w (le_trans h1' h2'))⟩
    · have hBSve : B.swap.IsValidEmpty (pts.toFinset.image Prod.swap) :=
        (B.isValidEmpty_swap_iff pts.toFinset).mpr hBVE
      have hBSNve : B.swap.negY.IsValidEmpty pts4.toFinset :=
        hF4.symm ▸ (B.swap.isValidEmpty_negY_iff _).mpr hBSve
      have hBSNout : B.swap.negY.outer.SidesHitOrInf pts4.toFinset :=
        hF4.symm ▸ (B.swap.outer.sidesHitOrInf_negY_iff _).mpr
          ((B.outer.sidesHitOrInf_swap_iff pts.toFinset).mpr hBOut)
      have hBSNtop : B.swap.negY.IsTopAnchored pts4.toFinset :=
        hF4.symm ▸ (B.swap.isTopAnchored_negY_iff _).mpr
          ((B.isBottomAnchored_swap_iff pts.toFinset).mpr hLeft)
      obtain ⟨W0, hW0, h0⟩ := h4.2.1 B.swap.negY hBSNve (by simpa using hBwPos)
        (B.swap.isUniform_negY_iff.mpr (B.isUniform_swap_iff.mpr hBUnif)) hBSNout hBSNtop
      obtain ⟨W1, hW1, h1'⟩ := hP34B W0.negY.swap (by simp [hW0])
      obtain ⟨W2, hW2, h2'⟩ := hPAll34 W1 hW1
      have hW0w : B.width ≤ W0.negY.swap.width := by simpa using h0
      exact ⟨W2, hW2, le_trans hABw (le_trans hW0w (le_trans h1' h2'))⟩
    · have hBSve : B.swap.IsValidEmpty pts3.toFinset :=
        hF3.symm ▸ (B.isValidEmpty_swap_iff pts.toFinset).mpr hBVE
      have hBSout : B.swap.outer.SidesHitOrInf pts3.toFinset :=
        hF3.symm ▸ (B.outer.sidesHitOrInf_swap_iff pts.toFinset).mpr hBOut
      have hBStop : B.swap.IsTopAnchored pts3.toFinset :=
        hF3.symm ▸ (B.isTopAnchored_swap_iff pts.toFinset).mpr hRight
      obtain ⟨W0, hW0, h0⟩ := h3.2.1 B.swap hBSve (by simpa using hBwPos)
        (B.isUniform_swap_iff.mpr hBUnif) hBSout hBStop
      obtain ⟨W1, hW1, h1'⟩ := hP34A W0.swap (by simp [hW0])
      obtain ⟨W2, hW2, h2'⟩ := hPAll34 W1 hW1
      have hW0w : B.width ≤ W0.swap.width := by simpa using h0
      exact ⟨W2, hW2, le_trans hABw (le_trans hW0w (le_trans h1' h2'))⟩
  · dsimp only
    have hL2 : pts2.length = pts.length := List.length_map ..
    have hL3 : pts3.length = pts.length := List.length_map ..
    have hL4 : pts4.length = pts.length := by simp [pts4, pts3]
    have ht1 := h1.2.2.1
    have ht2 := h2.2.2.1; rw [hL2] at ht2
    have ht3 := h3.2.2.1; rw [hL3] at ht3
    have ht4 := h4.2.2.1; rw [hL4] at ht4
    dsimp only [pts2, pts3, pts4] at ht2 ht3 ht4
    set n := pts.length
    set c := Nat.clog 2 (n + 1)
    have hMul : (800 * n ^ 2 + 408 * n) * c = 4 * ((200 * n ^ 2 + 102 * n) * c) := by ring
    omega
  · dsimp only
    have hL2 : pts2.length = pts.length := List.length_map ..
    have hL3 : pts3.length = pts.length := List.length_map ..
    have hL4 : pts4.length = pts.length := by simp [pts4, pts3]
    have hs1 := h1.2.2.2
    have hs2 := h2.2.2.2; rw [hL2] at hs2
    have hs3 := h3.2.2.2; rw [hL3] at hs3
    have hs4 := h4.2.2.2; rw [hL4] at hs4
    dsimp only [pts2, pts3, pts4] at hs2 hs3 hs4
    omega

/-! ### Constructive `O(n)` finite realization `realizeExtRectAnnulus` -/

private noncomputable def rectMaxCoordLoop : List (ℝ × ℝ) → ℝ → TimeSpaceM ℝ
  | [], acc => ⟨acc, 1, 1⟩
  | p :: rest, acc =>
    let m := rectMaxCoordLoop rest (max acc (max |p.1| |p.2|))
    ⟨m.ret, m.time + 1, max m.space 2⟩

private theorem rectMaxCoordLoop_spec (pts : List (ℝ × ℝ)) (acc : ℝ) :
    acc ≤ (rectMaxCoordLoop pts acc).ret ∧
    (∀ p ∈ pts, |p.1| ≤ (rectMaxCoordLoop pts acc).ret ∧
      |p.2| ≤ (rectMaxCoordLoop pts acc).ret) ∧
    (rectMaxCoordLoop pts acc).time ≤ pts.length + 1 ∧
    (rectMaxCoordLoop pts acc).space ≤ 2 := by
  induction pts generalizing acc with
  | nil => exact ⟨le_rfl, (fun _ h => by cases h), by simp [rectMaxCoordLoop],
      by simp [rectMaxCoordLoop]⟩
  | cons p rest ih =>
    have h := ih (max acc (max |p.1| |p.2|))
    unfold rectMaxCoordLoop
    refine ⟨le_trans (le_max_left _ _) h.1, fun q hq => ?_,
      by dsimp only; simp only [List.length_cons]; omega, by dsimp only; omega⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · have hpLe : max |q.1| |q.2| ≤ (rectMaxCoordLoop rest (max acc (max |q.1| |q.2|))).ret :=
        le_trans (le_max_right _ _) h.1
      exact max_le_iff.mp hpLe
    · exact h.2.1 q hq'

/-- Fallback zero-width finite rectangular annulus (never returned when `2 ≤ P.card`). -/
private def trivialRectAnnulus : RectAnnulus :=
  ⟨⟨0, 0, 0, 0, le_rfl, le_rfl⟩, ⟨0, 0, 0, 0, le_rfl, le_rfl⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- Constructive `O(n)`-time, `O(1)`-extra-space realization of a valid empty `ExtRectAnnulus`
into a finite `RectAnnulus` of the exact same width. -/
private noncomputable def realizeExtRectAnnulus (pts : List (ℝ × ℝ)) (A : ExtRectAnnulus) :
    TimeSpaceM RectAnnulus :=
  let mPmax := rectMaxCoordLoop pts 0
  let Pmax := mPmax.ret
  let optAbsTop : WithTop ℝ → ℝ := fun x => match x with | ⊤ => 0 | (a : ℝ) => |a|
  let optAbsBot : WithBot ℝ → ℝ := fun x => match x with | ⊥ => 0 | (a : ℝ) => |a|
  let Kout : ℝ := max (max (optAbsBot A.outer.left) (optAbsTop A.outer.right))
    (max (optAbsBot A.outer.bottom) (optAbsTop A.outer.top))
  let Kin : ℝ := max (max (optAbsBot A.inner.left) (optAbsTop A.inner.right))
    (max (optAbsBot A.inner.bottom) (optAbsTop A.inner.top))
  let K : ℝ := max (Pmax + A.width + 1) (max Kout Kin)
  let M : ℝ := K + A.width + 1
  let oL : ℝ := match A.outer.left with | ⊥ => -(M + A.width) | (a : ℝ) => a
  let oR : ℝ := match A.outer.right with | ⊤ => M + A.width | (a : ℝ) => a
  let oB : ℝ := match A.outer.bottom with | ⊥ => -(M + A.width) | (a : ℝ) => a
  let oT : ℝ := match A.outer.top with | ⊤ => M + A.width | (a : ℝ) => a
  let iL : ℝ := match A.inner.left with | ⊥ => -M | (a : ℝ) => a
  let iR : ℝ := match A.inner.right with | ⊤ => M | (a : ℝ) => a
  let iB : ℝ := match A.inner.bottom with | ⊥ => -M | (a : ℝ) => a
  let iT : ℝ := match A.inner.top with | ⊤ => M | (a : ℝ) => a
  if h : iL ≤ iR ∧ iB ≤ iT ∧ oL ≤ iL ∧ iR ≤ oR ∧ oB ≤ iB ∧ iT ≤ oT then
    ⟨⟨⟨oL, oR, oB, oT, by linarith, by linarith⟩,
      ⟨iL, iR, iB, iT, h.1, h.2.1⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
      mPmax.time + 2, max mPmax.space 4⟩
  else
    ⟨trivialRectAnnulus, mPmax.time + 2, max mPmax.space 4⟩

private theorem realizeExtRectAnnulus_spec {pts : List (ℝ × ℝ)} {A : ExtRectAnnulus}
    (hA : A.IsValidEmpty pts.toFinset) :
    (realizeExtRectAnnulus pts A).ret.IsValidEmpty pts.toFinset ∧
    (realizeExtRectAnnulus pts A).ret.width = A.width ∧
    (realizeExtRectAnnulus pts A).time ≤ pts.length + 3 ∧
    (realizeExtRectAnnulus pts A).space ≤ 4 := by
  have hcoe := A.coe_width hA
  have hw0 := A.width_nonneg hA
  have hPMspec := rectMaxCoordLoop_spec pts 0
  set Pmax := (rectMaxCoordLoop pts 0).ret
  have hPmax0 : 0 ≤ Pmax := hPMspec.1
  have hPM : ∀ p ∈ pts.toFinset, |p.1| ≤ Pmax ∧ |p.2| ≤ Pmax := fun p hp =>
    hPMspec.2.1 p (List.mem_toFinset.mp hp)
  let optAbsTop : WithTop ℝ → ℝ := fun x => match x with | ⊤ => 0 | (a : ℝ) => |a|
  let optAbsBot : WithBot ℝ → ℝ := fun x => match x with | ⊥ => 0 | (a : ℝ) => |a|
  set Kout : ℝ := max (max (optAbsBot A.outer.left) (optAbsTop A.outer.right))
    (max (optAbsBot A.outer.bottom) (optAbsTop A.outer.top))
  set Kin : ℝ := max (max (optAbsBot A.inner.left) (optAbsTop A.inner.right))
    (max (optAbsBot A.inner.bottom) (optAbsTop A.inner.top))
  set K : ℝ := max (Pmax + A.width + 1) (max Kout Kin)
  set M : ℝ := K + A.width + 1
  set oL : ℝ := match A.outer.left with | ⊥ => -(M + A.width) | (a : ℝ) => a
  set oR : ℝ := match A.outer.right with | ⊤ => M + A.width | (a : ℝ) => a
  set oB : ℝ := match A.outer.bottom with | ⊥ => -(M + A.width) | (a : ℝ) => a
  set oT : ℝ := match A.outer.top with | ⊤ => M + A.width | (a : ℝ) => a
  set iL : ℝ := match A.inner.left with | ⊥ => -M | (a : ℝ) => a
  set iR : ℝ := match A.inner.right with | ⊤ => M | (a : ℝ) => a
  set iB : ℝ := match A.inner.bottom with | ⊥ => -M | (a : ℝ) => a
  set iT : ℝ := match A.inner.top with | ⊤ => M | (a : ℝ) => a
  have hKpos : Pmax + A.width + 1 ≤ K := le_max_left _ _
  have hAbsLeK : ∀ a : ℝ, |a| ≤ K → -M < a ∧ a < M := fun a ha => by
    have := abs_le.mp ha; constructor <;> linarith
  have hILK : ∀ a : ℝ, A.inner.left = ↑a → |a| ≤ K := fun a ha => by
    have h1 : optAbsBot A.inner.left ≤ Kin := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : Kin ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [ha] at h1; exact le_trans h1 h2
  have hIRK : ∀ a : ℝ, A.inner.right = ↑a → |a| ≤ K := fun a ha => by
    have h1 : optAbsTop A.inner.right ≤ Kin := le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : Kin ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [ha] at h1; exact le_trans h1 h2
  have hIBK : ∀ a : ℝ, A.inner.bottom = ↑a → |a| ≤ K := fun a ha => by
    have h1 : optAbsBot A.inner.bottom ≤ Kin := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : Kin ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [ha] at h1; exact le_trans h1 h2
  have hITK : ∀ a : ℝ, A.inner.top = ↑a → |a| ≤ K := fun a ha => by
    have h1 : optAbsTop A.inner.top ≤ Kin := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : Kin ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [ha] at h1; exact le_trans h1 h2
  have hIL_le_IR : iL ≤ iR := by
    dsimp only [iL, iR]
    cases h1 : A.inner.left with
    | bot =>
      cases h2 : A.inner.right with
      | top => linarith
      | coe r => linarith [(hAbsLeK r (hIRK r h2)).1]
    | coe l =>
      cases h2 : A.inner.right with
      | top => linarith [(hAbsLeK l (hILK l h1)).2]
      | coe r => exact A.inner.left_le_right l r h1 h2
  have hIB_le_IT : iB ≤ iT := by
    dsimp only [iB, iT]
    cases h1 : A.inner.bottom with
    | bot =>
      cases h2 : A.inner.top with
      | top => linarith
      | coe t => linarith [(hAbsLeK t (hITK t h2)).1]
    | coe b =>
      cases h2 : A.inner.top with
      | top => linarith [(hAbsLeK b (hIBK b h1)).2]
      | coe t => exact A.inner.bottom_le_top b t h1 h2
  have hOL_le_IL : oL + A.width ≤ iL := by
    dsimp only [oL, iL]
    cases h1 : A.outer.left with
    | bot =>
      cases h2 : A.inner.left with
      | bot => linarith
      | coe l => linarith [(hAbsLeK l (hILK l h2)).1]
    | coe a =>
      cases h2 : A.inner.left with
      | bot =>
        have := A.left_le; rw [h1, h2] at this
        exact absurd this (not_le_of_gt (WithBot.bot_lt_coe a))
      | coe l =>
        have hle : (A.width : WithTop ℝ) ≤ A.leftWidth := by
          rw [hcoe]; exact le_trans (min_le_right _ _) (min_le_left _ _)
        simp only [ExtRectAnnulus.leftWidth_eq_lower,
          lowerSideWidth_coe_coe, h1, h2, WithTop.coe_le_coe] at hle
        linarith
  have hIR_le_OR : iR + A.width ≤ oR := by
    dsimp only [oR, iR]
    cases h1 : A.outer.right with
    | top =>
      cases h2 : A.inner.right with
      | top => linarith
      | coe r => linarith [(hAbsLeK r (hIRK r h2)).2]
    | coe a =>
      cases h2 : A.inner.right with
      | top =>
        have := A.right_le; rw [h1, h2] at this
        exact absurd this (not_le_of_gt (WithTop.coe_lt_top a))
      | coe r =>
        have hle : (A.width : WithTop ℝ) ≤ A.rightWidth := by
          rw [hcoe]; exact le_trans (min_le_right _ _) (min_le_right _ _)
        simp only [ExtRectAnnulus.rightWidth_eq_upper,
          upperSideWidth_coe_coe, h1, h2, WithTop.coe_le_coe] at hle
        linarith
  have hOB_le_IB : oB + A.width ≤ iB := by
    dsimp only [oB, iB]
    cases h1 : A.outer.bottom with
    | bot =>
      cases h2 : A.inner.bottom with
      | bot => linarith
      | coe b => linarith [(hAbsLeK b (hIBK b h2)).1]
    | coe a =>
      cases h2 : A.inner.bottom with
      | bot =>
        have := A.bottom_le; rw [h1, h2] at this
        exact absurd this (not_le_of_gt (WithBot.bot_lt_coe a))
      | coe b =>
        have hle : (A.width : WithTop ℝ) ≤ A.bottomWidth := by
          rw [hcoe]; exact le_trans (min_le_left _ _) (min_le_right _ _)
        simp only [ExtRectAnnulus.bottomWidth_eq_lower,
          lowerSideWidth_coe_coe, h1, h2, WithTop.coe_le_coe] at hle
        linarith
  have hIT_le_OT : iT + A.width ≤ oT := by
    dsimp only [oT, iT]
    cases h1 : A.outer.top with
    | top =>
      cases h2 : A.inner.top with
      | top => linarith
      | coe t => linarith [(hAbsLeK t (hITK t h2)).2]
    | coe a =>
      cases h2 : A.inner.top with
      | top =>
        have := A.top_le; rw [h1, h2] at this
        exact absurd this (not_le_of_gt (WithTop.coe_lt_top a))
      | coe t =>
        have hle : (A.width : WithTop ℝ) ≤ A.topWidth := by
          rw [hcoe]; exact le_trans (min_le_left _ _) (min_le_left _ _)
        simp only [ExtRectAnnulus.topWidth_eq_upper,
          upperSideWidth_coe_coe, h1, h2, WithTop.coe_le_coe] at hle
        linarith
  have hGuard : iL ≤ iR ∧ iB ≤ iT ∧ oL ≤ iL ∧ iR ≤ oR ∧ oB ≤ iB ∧ iT ≤ oT :=
    ⟨hIL_le_IR, hIB_le_IT, by linarith, by linarith, by linarith, by linarith⟩
  let B : RectAnnulus :=
    ⟨⟨oL, oR, oB, oT, by linarith, by linarith⟩,
     ⟨iL, iR, iB, iT, hIL_le_IR, hIB_le_IT⟩,
     by linarith, by linarith, by linarith, by linarith⟩
  have hRetEq : (realizeExtRectAnnulus pts A).ret = B := by
    unfold realizeExtRectAnnulus
    dsimp only
    split_ifs with hG
    · rfl
    · exact absurd hGuard hG
  have hInEq : ∀ p ∈ pts.toFinset, p ∈ B.inner.closedSet ↔ p ∈ A.inner.closedSet := fun p hp => by
    have ⟨hxP, hyP⟩ := hPM p hp
    have hxM : -M < p.1 ∧ p.1 < M := hAbsLeK p.1 (le_trans hxP (by linarith))
    have hyM : -M < p.2 ∧ p.2 < M := hAbsLeK p.2 (le_trans hyP (by linarith))
    simp only [B, Rect.mem_closedSet_iff, ExtRect.mem_closedSet_iff]
    have hL : iL ≤ p.1 ↔ A.inner.left ≤ (p.1 : WithBot ℝ) := by
      dsimp only [iL]; cases h : A.inner.left with
      | bot => simp only [bot_le, iff_true]; linarith
      | coe a => simp
    have hR : p.1 ≤ iR ↔ (p.1 : WithTop ℝ) ≤ A.inner.right := by
      dsimp only [iR]; cases h : A.inner.right with
      | top => simp only [le_top, iff_true]; linarith
      | coe a => simp
    have hB : iB ≤ p.2 ↔ A.inner.bottom ≤ (p.2 : WithBot ℝ) := by
      dsimp only [iB]; cases h : A.inner.bottom with
      | bot => simp only [bot_le, iff_true]; linarith
      | coe a => simp
    have hT : p.2 ≤ iT ↔ (p.2 : WithTop ℝ) ≤ A.inner.top := by
      dsimp only [iT]; cases h : A.inner.top with
      | top => simp only [le_top, iff_true]; linarith
      | coe a => simp
    tauto
  have hOutEq : ∀ p ∈ pts.toFinset, p ∈ B.outer.openSet ↔ p ∈ A.outer.openSet := fun p hp => by
    have ⟨hxP, hyP⟩ := hPM p hp
    have hxM : -(M + A.width) < p.1 ∧ p.1 < M + A.width := by
      have := hAbsLeK p.1 (le_trans hxP (by linarith)); constructor <;> linarith
    have hyM : -(M + A.width) < p.2 ∧ p.2 < M + A.width := by
      have := hAbsLeK p.2 (le_trans hyP (by linarith)); constructor <;> linarith
    simp only [B, Rect.mem_openSet_iff, ExtRect.mem_openSet_iff]
    have hL : oL < p.1 ↔ A.outer.left < (p.1 : WithBot ℝ) := by
      dsimp only [oL]; cases h : A.outer.left with
      | bot => simp only [WithBot.bot_lt_coe, iff_true]; exact hxM.1
      | coe a => simp
    have hR : p.1 < oR ↔ (p.1 : WithTop ℝ) < A.outer.right := by
      dsimp only [oR]; cases h : A.outer.right with
      | top => simp only [WithTop.coe_lt_top, iff_true]; exact hxM.2
      | coe a => simp
    have hB : oB < p.2 ↔ A.outer.bottom < (p.2 : WithBot ℝ) := by
      dsimp only [oB]; cases h : A.outer.bottom with
      | bot => simp only [WithBot.bot_lt_coe, iff_true]; exact hyM.1
      | coe a => simp
    have hT : p.2 < oT ↔ (p.2 : WithTop ℝ) < A.outer.top := by
      dsimp only [oT]; cases h : A.outer.top with
      | top => simp only [WithTop.coe_lt_top, iff_true]; exact hyM.2
      | coe a => simp
    tauto
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hRetEq]
    refine ⟨fun p hp hO => (hInEq p hp).mpr (hA.1 p hp ((hOutEq p hp).mp hO)), ?_, ?_⟩
    · obtain ⟨p, hp, hIn⟩ := hA.2.1; exact ⟨p, hp, (hInEq p hp).mpr hIn⟩
    · obtain ⟨q, hq, hOut⟩ := hA.2.2; exact ⟨q, hq, fun h => hOut ((hInEq q hq).mp h)⟩
  · rw [hRetEq]
    apply le_antisymm
    · have hmin : A.topWidth = (A.width : WithTop ℝ) ∨ A.bottomWidth = (A.width : WithTop ℝ) ∨
          A.leftWidth = (A.width : WithTop ℝ) ∨ A.rightWidth = (A.width : WithTop ℝ) := by
        rcases min_choice (min A.topWidth A.bottomWidth) (min A.leftWidth A.rightWidth) with
          h1 | h1
        · rcases min_choice A.topWidth A.bottomWidth with h2 | h2
          · exact Or.inl (by rw [← h2, ← h1]; exact hcoe.symm)
          · exact Or.inr (Or.inl (by rw [← h2, ← h1]; exact hcoe.symm))
        · rcases min_choice A.leftWidth A.rightWidth with h2 | h2
          · exact Or.inr (Or.inr (Or.inl (by rw [← h2, ← h1]; exact hcoe.symm)))
          · exact Or.inr (Or.inr (Or.inr (by rw [← h2, ← h1]; exact hcoe.symm)))
      rcases hmin with h | h | h | h
      · cases h1 : A.outer.top with
        | top => simp [ExtRectAnnulus.topWidth_eq_upper, h1] at h
        | coe a =>
          cases h2 : A.inner.top with
          | top =>
            have := A.top_le; rw [h1, h2] at this
            exact absurd this (not_le_of_gt (WithTop.coe_lt_top a))
          | coe b =>
            simp only [ExtRectAnnulus.topWidth_eq_upper,
              upperSideWidth_coe_coe, h1, h2, WithTop.coe_inj] at h
            calc B.width ≤ B.topWidth := le_trans (min_le_left _ _) (min_le_left _ _)
              _ = A.width := by simp [B, RectAnnulus.topWidth_eq_sub, oT, iT, h1, h2, h]
      · cases h1 : A.outer.bottom with
        | bot => simp [ExtRectAnnulus.bottomWidth_eq_lower, h1] at h
        | coe a =>
          cases h2 : A.inner.bottom with
          | bot =>
            have := A.bottom_le; rw [h1, h2] at this
            exact absurd this (not_le_of_gt (WithBot.bot_lt_coe a))
          | coe b =>
            simp only [ExtRectAnnulus.bottomWidth_eq_lower,
              lowerSideWidth_coe_coe, h1, h2, WithTop.coe_inj] at h
            calc B.width ≤ B.bottomWidth := le_trans (min_le_left _ _) (min_le_right _ _)
              _ = A.width := by simp [B, RectAnnulus.bottomWidth_eq_sub, oB, iB, h1, h2, h]
      · cases h1 : A.outer.left with
        | bot => simp [ExtRectAnnulus.leftWidth_eq_lower, h1] at h
        | coe a =>
          cases h2 : A.inner.left with
          | bot =>
            have := A.left_le; rw [h1, h2] at this
            exact absurd this (not_le_of_gt (WithBot.bot_lt_coe a))
          | coe b =>
            simp only [ExtRectAnnulus.leftWidth_eq_lower,
              lowerSideWidth_coe_coe, h1, h2, WithTop.coe_inj] at h
            calc B.width ≤ B.leftWidth := le_trans (min_le_right _ _) (min_le_left _ _)
              _ = A.width := by simp [B, RectAnnulus.leftWidth_eq_sub, oL, iL, h1, h2, h]
      · cases h1 : A.outer.right with
        | top => simp [ExtRectAnnulus.rightWidth_eq_upper, h1] at h
        | coe a =>
          cases h2 : A.inner.right with
          | top =>
            have := A.right_le; rw [h1, h2] at this
            exact absurd this (not_le_of_gt (WithTop.coe_lt_top a))
          | coe b =>
            simp only [ExtRectAnnulus.rightWidth_eq_upper,
              upperSideWidth_coe_coe, h1, h2, WithTop.coe_inj] at h
            calc B.width ≤ B.rightWidth := le_trans (min_le_right _ _) (min_le_right _ _)
              _ = A.width := by simp [B, RectAnnulus.rightWidth_eq_sub, oR, iR, h1, h2, h]
    · simp only [B, RectAnnulus.width_eq_min, RectAnnulus.topWidth_eq_sub,
      RectAnnulus.bottomWidth_eq_sub, RectAnnulus.leftWidth_eq_sub, RectAnnulus.rightWidth_eq_sub,
      le_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · unfold realizeExtRectAnnulus; dsimp only; split_ifs <;> (dsimp only; omega)
  · unfold realizeExtRectAnnulus; dsimp only; split_ifs <;> (dsimp only; omega)

/-! ### Top-level algorithm `computeMaxEmptyRectAnnulus`, Observations 2–4, and Theorem 3 -/

/-- Complete `O(n² log n)`-time, `O(n)`-space algorithm (`sec:rect`, `main.tex:1105–1134`)
computing a maximum-width empty axis-parallel rectangular annulus for a point set `pts`. -/
noncomputable def computeMaxEmptyRectAnnulus (pts : List (ℝ × ℝ)) : TimeSpaceM RectAnnulus :=
  let mOpt := optAllOrientations pts
  match mOpt.ret with
  | some A =>
    let mReal := realizeExtRectAnnulus pts A
    ⟨mReal.ret, mOpt.time + mReal.time + 1, max mOpt.space (mReal.space + 10)⟩
  | none =>
    ⟨trivialRectAnnulus, mOpt.time + 1, max mOpt.space 4⟩

/-- Exact correctness of `computeMaxEmptyRectAnnulus` for any `pts` with `2 ≤ pts.toFinset.card`. -/
theorem computeMaxEmptyRectAnnulus_correct (pts : List (ℝ × ℝ))
    (hCard : 2 ≤ pts.toFinset.card) :
    (computeMaxEmptyRectAnnulus pts).ret.IsMaxWidth pts.toFinset := by
  have hOpt := optAllOrientations_spec pts
  obtain ⟨Rpos, hRpos, hWpos⟩ := exists_pos_width_rectAnnulus hCard
  have hEpos : (ExtRectAnnulus.ofRectAnnulus Rpos).IsValidEmpty pts.toFinset :=
    (ExtRectAnnulus.isValidEmpty_ofRectAnnulus_iff Rpos pts.toFinset).mpr hRpos
  obtain ⟨W0, hW0, hW0w⟩ := hOpt.2.1 (ExtRectAnnulus.ofRectAnnulus Rpos) hEpos
    (by simpa using hWpos)
  unfold computeMaxEmptyRectAnnulus
  dsimp only
  rw [hW0]
  have hW0VE : W0.IsValidEmpty pts.toFinset := hOpt.1 W0 hW0
  obtain ⟨hBVE, hBW, _, _⟩ := realizeExtRectAnnulus_spec hW0VE
  refine ⟨hBVE, fun C hCVE => ?_⟩
  rw [hBW]
  by_cases hCpos : 0 < C.width
  · have hEC := (ExtRectAnnulus.isValidEmpty_ofRectAnnulus_iff C pts.toFinset).mpr hCVE
    obtain ⟨W1, hW1, hW1w⟩ := hOpt.2.1 (ExtRectAnnulus.ofRectAnnulus C) hEC (by simpa using hCpos)
    rw [hW0, Option.some.injEq] at hW1
    subst hW1
    simpa using hW1w
  · push Not at hCpos
    have hW0pos : 0 < W0.width := by
      have : Rpos.width ≤ W0.width := by simpa using hW0w
      linarith
    linarith

/-- Concrete `O(n² log n)` time bound for `computeMaxEmptyRectAnnulus`. -/
theorem computeMaxEmptyRectAnnulus_time (pts : List (ℝ × ℝ)) :
    (computeMaxEmptyRectAnnulus pts).time ≤
      (800 * pts.length ^ 2 + 408 * pts.length) * Nat.clog 2 (pts.length + 1) +
        1296 * pts.length ^ 2 + 716 * pts.length + 70 := by
  have hOpt := optAllOrientations_spec pts
  unfold computeMaxEmptyRectAnnulus
  dsimp only
  cases h : (optAllOrientations pts).ret with
  | none => dsimp only; omega
  | some A =>
    dsimp only
    have hR := (realizeExtRectAnnulus_spec (hOpt.1 A h)).2.2.1
    omega

/-- Concrete `O(n)` peak space bound for `computeMaxEmptyRectAnnulus`. -/
theorem computeMaxEmptyRectAnnulus_space (pts : List (ℝ × ℝ)) :
    (computeMaxEmptyRectAnnulus pts).space ≤ 57 * pts.length + 54 := by
  have hOpt := optAllOrientations_spec pts
  unfold computeMaxEmptyRectAnnulus
  dsimp only
  cases h : (optAllOrientations pts).ret with
  | none => dsimp only; omega
  | some A =>
    dsimp only
    have hR := (realizeExtRectAnnulus_spec (hOpt.1 A h)).2.2.2
    omega

/-- Every finite point set `P` with at least two distinct points admits a maximum-width empty
finite rectangular annulus. -/
theorem exists_maxWidth_rectAnnulus {P : Finset (ℝ × ℝ)} (hP : 2 ≤ P.card) :
    ∃ A : RectAnnulus, A.IsMaxWidth P := by
  have hCard : 2 ≤ P.toList.toFinset.card := by simpa [Finset.toList_toFinset] using hP
  refine ⟨(computeMaxEmptyRectAnnulus P.toList).ret, ?_⟩
  simpa [Finset.toList_toFinset] using computeMaxEmptyRectAnnulus_correct P.toList hCard

/-- Every finite point set `P` with at least two distinct points admits a maximum-width empty
extended rectangular annulus. -/
theorem exists_maxWidth_extRectAnnulus {P : Finset (ℝ × ℝ)} (hP : 2 ≤ P.card) :
    ∃ A : ExtRectAnnulus, A.IsMaxWidth P := by
  obtain ⟨B, hB⟩ := exists_maxWidth_rectAnnulus hP
  refine ⟨ExtRectAnnulus.ofRectAnnulus B,
    (ExtRectAnnulus.isValidEmpty_ofRectAnnulus_iff B P).mpr hB.1, fun C hC => ?_⟩
  obtain ⟨Cfin, hCfin, hCw⟩ := C.exists_finite_rectAnnulus hC
  rw [ExtRectAnnulus.width_ofRectAnnulus, ← hCw]
  exact hB.2 Cfin hCfin

/-- **Observation 2 (`obs:rect_conf1`, `main.tex:582–615`)**: for every finite point set `P` with
`2 ≤ P.card`, there exists a maximum-width empty extended rectangular annulus whose outer sides
each contain a point of `P` or lie at infinity, and every side of whose inner rectangle contains
a point of `P`. -/
theorem obs_rect_conf1 {P : Finset (ℝ × ℝ)} (hP : 2 ≤ P.card) :
    ∃ B : ExtRectAnnulus, B.IsMaxWidth P ∧
      B.outer.SidesHitOrInf P ∧ B.inner.AllSidesHit P :=
  obs_rect_conf1_of_exists (exists_maxWidth_extRectAnnulus hP)

/-- **Observation 3 (`obs:rect_conf_uniform`, `main.tex:631–649`)**: for every finite point set `P`
with `2 ≤ P.card`, there exists a uniform maximum-width empty extended rectangular annulus whose
outer sides each contain a point of `P` or lie at infinity, and at least one side of whose inner
rectangle contains a point of `P`. -/
theorem obs_rect_conf_uniform {P : Finset (ℝ × ℝ)} (hP : 2 ≤ P.card) :
    ∃ B : ExtRectAnnulus, B.IsMaxWidth P ∧ B.IsUniform ∧
      B.outer.SidesHitOrInf P ∧ B.inner.SomeSideHit P :=
  obs_rect_conf_uniform_of_exists hP (exists_maxWidth_extRectAnnulus hP)

/-- **Observation 4 (`obs:rect_conf_anchored`, `main.tex:665–688`)**: for every finite point set
`P` with `2 ≤ P.card`, there exists a uniform maximum-width empty extended rectangular annulus
satisfying Observation 3 that is top-, bottom-, left-, or right-anchored. -/
theorem obs_rect_conf_anchored {P : Finset (ℝ × ℝ)} (hP : 2 ≤ P.card) :
    ∃ B : ExtRectAnnulus, B.IsMaxWidth P ∧ B.IsUniform ∧
      B.outer.SidesHitOrInf P ∧ B.inner.SomeSideHit P ∧
      (B.IsTopAnchored P ∨ B.IsBottomAnchored P ∨ B.IsLeftAnchored P ∨ B.IsRightAnchored P) :=
  obs_rect_conf_anchored_of_exists hP (exists_maxWidth_extRectAnnulus hP)

/-- **Theorem 3 (`thm:rect`, `main.tex:1121–1134`)**: given a set `P` of `n` points in the plane
(`≥ 2` distinct points), `computeMaxEmptyRectAnnulus` computes a maximum-width empty axis-parallel
rectangular annulus in `O(n² log n)` time and `O(n)` space. -/
theorem thm_rect :
    (∀ pts : List (ℝ × ℝ), 2 ≤ pts.toFinset.card →
      (computeMaxEmptyRectAnnulus pts).ret.IsMaxWidth pts.toFinset) ∧
    (∃ f : ℕ → ℕ,
      (∀ pts : List (ℝ × ℝ), (computeMaxEmptyRectAnnulus pts).time ≤ f pts.length) ∧
      (fun n : ℕ => (f n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ => (n : ℝ) ^ 2 * Real.log (n : ℝ))) ∧
    (∃ g : ℕ → ℕ,
      (∀ pts : List (ℝ × ℝ), (computeMaxEmptyRectAnnulus pts).space ≤ g pts.length) ∧
      (fun n : ℕ => (g n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ))) := by
  refine ⟨computeMaxEmptyRectAnnulus_correct, ?_, ?_⟩
  · refine ⟨fun n => (800 * n ^ 2 + 408 * n) * Nat.clog 2 (n + 1) +
        1296 * n ^ 2 + 716 * n + 70, computeMaxEmptyRectAnnulus_time, ?_⟩
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp isBigO_clog_log
    rw [Asymptotics.isBigO_iff]
    rw [Filter.eventually_atTop] at hC
    obtain ⟨N, hN⟩ := hC
    refine ⟨max (1208 * C + 2082 / Real.log 2) 1,
      Filter.eventually_atTop.mpr ⟨max N 2, fun n hn => ?_⟩⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogn : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2R
    have hlognPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlogn
    have hnSqPos : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hnLeSq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hcl := hN n hnN
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (le_of_lt hlognPos)] at hcl
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt hlognPos))]
    have h1 : (Nat.clog 2 (n + 1) : ℝ) ≤ C * Real.log (n : ℝ) := by
      have : (Nat.clog 2 (n + 1) : ℝ) ≤ ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      linarith
    have h2 : (1296 * (n : ℝ) ^ 2 + 716 * (n : ℝ) + 70) ≤
        (2082 / Real.log 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
      have hdiv : (2082 : ℝ) ≤ 2082 / Real.log 2 * Real.log (n : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
        nlinarith
      nlinarith
    have h3 : (800 * (n : ℝ) ^ 2 + 408 * (n : ℝ)) * (Nat.clog 2 (n + 1) : ℝ) ≤
        1208 * C * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
      have hcoeff : 800 * (n : ℝ) ^ 2 + 408 * (n : ℝ) ≤ 1208 * (n : ℝ) ^ 2 := by linarith
      have hclogNN : (0 : ℝ) ≤ (Nat.clog 2 (n + 1) : ℝ) := Nat.cast_nonneg _
      calc (800 * (n : ℝ) ^ 2 + 408 * (n : ℝ)) * (Nat.clog 2 (n + 1) : ℝ)
          ≤ (1208 * (n : ℝ) ^ 2) * (Nat.clog 2 (n + 1) : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff hclogNN
        _ ≤ (1208 * (n : ℝ) ^ 2) * (C * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1208 * C * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by ring
    have hCge : 1208 * C + 2082 / Real.log 2 ≤ max (1208 * C + 2082 / Real.log 2) 1 :=
      le_max_left _ _
    have hcast : (((800 * n ^ 2 + 408 * n) * Nat.clog 2 (n + 1) +
          1296 * n ^ 2 + 716 * n + 70 : ℕ) : ℝ) =
        (800 * (n : ℝ) ^ 2 + 408 * (n : ℝ)) * (Nat.clog 2 (n + 1) : ℝ) +
          (1296 * (n : ℝ) ^ 2 + 716 * (n : ℝ) + 70) := by
      push_cast; ring
    rw [hcast]
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (le_of_lt hlognPos)]
  · refine ⟨fun n => 57 * n + 54, computeMaxEmptyRectAnnulus_space, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨111, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    linarith

/-! ### Non-degenerate intended-domain joint non-vacuity witness -/

/-- Concrete 5-point general-position witness certifying joint non-vacuity and strictly positive
optimal width for `obs_rect_conf1`, `obs_rect_conf_uniform`, `obs_rect_conf_anchored`, and
`thm_rect` on an intended-domain planar point set (all five `x`-coordinates and all five
`y`-coordinates pairwise distinct). -/
theorem rectAnnulus_nonvacuity_witness :
    let pts : List (ℝ × ℝ) := [(0, 0), (5, 1), (4, 6), (1, 5), (2, 3)]
    pts.toFinset.card = 5 ∧
    (pts.map Prod.fst).Nodup ∧
    (pts.map Prod.snd).Nodup ∧
    (computeMaxEmptyRectAnnulus pts).ret.IsMaxWidth pts.toFinset ∧
    0 < (computeMaxEmptyRectAnnulus pts).ret.width := by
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
  have hMax := computeMaxEmptyRectAnnulus_correct pts (by omega)
  obtain ⟨Rpos, hRpos, hWpos⟩ := exists_pos_width_rectAnnulus (by omega : 2 ≤ pts.toFinset.card)
  exact ⟨hCard, hNodupX, hNodupY, hMax, lt_of_lt_of_le hWpos (hMax.2 Rpos hRpos)⟩

end

end Papers.arxiv_1811_06217
