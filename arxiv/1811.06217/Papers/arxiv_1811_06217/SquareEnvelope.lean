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
public import Papers.arxiv_1811_06217.PWLFunc
public import Papers.arxiv_1811_06217.SquareEnvelopeG

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Time Construction of Upper Envelopes `G`, `H`, and `F` (Lemma 1)

This module formalizes Lemma 1 (`lem:sq_GH`, `main.tex:508–538`) of Sang Won Bae, Arpita Baral,
and Priya Ranjan Sinha Mahapatra, *"Maximum-Width Empty Square and Rectangular Annulus"*
(`arXiv:1811.06217`).

Given `pts : List (ℝ × ℝ)` sorted by nondecreasing `x`-coordinate with `|p.2 - yMid| < r` (`r > 0`):
* `computeG` constructs the explicit piecewise-linear upper envelope `G = max G⁻ G⁺` in `O(n)`
  time and `O(n)` space by computing the `-1`-slope envelope `G⁻` and `+1`-slope envelope `G⁺`
  in single linear scans and merging them via `PWLFunc.pwlMax`.
* `computeH` constructs the explicit piecewise-linear upper envelope `H` of equal-length (`2r`)
  horizontal segments in `O(n)` time and `O(n)` space via an array-backed monotonic deque sweep.
* `computeF` merges `G` and `H` via `PWLFunc.pwlMax` in `O(n)` time and `O(n)` space.

## Main definitions

* `computeG`, `computeH`, `computeF`: linear-time explicit `List PWLPiece` constructions.

## Main results

* `computeG_spec`, `computeG_time`, `computeG_space`.
* `computeH_spec`, `computeH_time`, `computeH_space`.
* `computeF_spec`, `computeF_time`, `computeF_space`.
* `lem_sq_GH`: Lemma 1 (`lem:sq_GH`) with explicit and asymptotic `O(n)` time and space bounds.
-/

public section

namespace Papers.arxiv_1811_06217

/-! ### Linear-Time Construction of `H` via Array-Backed Monotonic Deque -/

/-- Pop expired front entries (`exitX ≤ t`) from the monotonic deque. -/
noncomputable def dqPopFront (dq : Array (ℝ × ℝ)) (head : ℕ) (t : ℝ) : TimeSpaceM ℕ :=
  if h : head < dq.size then
    if dq[head].1 ≤ t then do
      TimeSpaceM.step 1 1
      dqPopFront dq (head + 1) t
    else
      ⟨head, 1, 1⟩
  else
    ⟨head, 1, 1⟩
termination_by dq.size - head

private theorem dqPopFront_spec (dq : Array (ℝ × ℝ)) (head : ℕ) (t : ℝ) (hle : head ≤ dq.size) :
    let h1 := (dqPopFront dq head t).ret
    head ≤ h1 ∧ h1 ≤ dq.size ∧
    (∀ i (hi : i < dq.size), head ≤ i → i < h1 → dq[i].1 ≤ t) ∧
    (∀ (hi : h1 < dq.size), t < dq[h1].1) ∧
    (dqPopFront dq head t).time = (h1 - head) + 1 ∧
    (dqPopFront dq head t).space ≤ 1 := by
  fun_induction dqPopFront dq head t with
  | case1 head hlt hleT ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (by omega)
    simp only [TimeSpaceM.ret_bind, TimeSpaceM.time_bind, TimeSpaceM.space_bind,
      TimeSpaceM.time_step, TimeSpaceM.space_step]
    refine ⟨by omega, h2, fun i hi hi1 hi2 => ?_, h4, by omega, by omega⟩
    by_cases heq : i = head
    · subst heq; exact hleT
    · exact h3 i hi (by omega) hi2
  | case2 head hlt hgtT =>
    dsimp only
    refine ⟨le_rfl, hle, fun i _ hi1 hi2 => by omega, fun _ => not_le.mp hgtT, by simp, by simp⟩
  | case3 head hge =>
    dsimp only
    refine ⟨le_rfl, hle, fun i _ hi1 hi2 => by omega, fun hi => by omega, by simp, by simp⟩

/-- Pop back entries dominated by height `hVal` (`entry.2 ≤ hVal`) from the monotonic deque. -/
noncomputable def dqPopBack (dq : Array (ℝ × ℝ)) (head : ℕ) (hVal : ℝ) :
    TimeSpaceM (Array (ℝ × ℝ)) :=
  if h : head < dq.size then
    if dq[dq.size - 1].2 ≤ hVal then do
      TimeSpaceM.step 1 (dq.size + 1)
      dqPopBack dq.pop head hVal
    else
      ⟨dq, 1, dq.size + 1⟩
  else
    ⟨dq, 1, dq.size + 1⟩
termination_by dq.size - head

private theorem dqPopBack_spec (dq : Array (ℝ × ℝ)) (head : ℕ) (hVal : ℝ) (hle : head ≤ dq.size) :
    head ≤ (dqPopBack dq head hVal).ret.size ∧
    (dqPopBack dq head hVal).ret.size ≤ dq.size ∧
    (∀ i (hi : i < (dqPopBack dq head hVal).ret.size) (hi' : i < dq.size),
      (dqPopBack dq head hVal).ret[i] = dq[i]) ∧
    (∀ i (hi : i < dq.size), (dqPopBack dq head hVal).ret.size ≤ i → dq[i].2 ≤ hVal) ∧
    (∀ (hi : head < (dqPopBack dq head hVal).ret.size),
      hVal < ((dqPopBack dq head hVal).ret[(dqPopBack dq head hVal).ret.size - 1]'(by omega)).2) ∧
    (dqPopBack dq head hVal).time = (dq.size - (dqPopBack dq head hVal).ret.size) + 1 ∧
    (dqPopBack dq head hVal).space ≤ dq.size + 1 := by
  fun_induction dqPopBack dq head hVal with
  | case1 dq hlt hdom ih =>
    have hpopSz : dq.pop.size = dq.size - 1 := Array.size_pop
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (by omega)
    unfold dqPopBack
    simp only [hlt, hdom, ↓reduceDIte, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.time_bind,
      TimeSpaceM.space_bind, TimeSpaceM.time_step, TimeSpaceM.space_step]
    refine ⟨h1, by omega, fun i hi hi' => ?_, fun i hi hiGe => ?_, h5, by omega, by omega⟩
    · rw [h3 i hi (by omega), Array.getElem_pop]
    · by_cases hlast : i = dq.size - 1
      · subst hlast; exact hdom
      · have hiPop : i < dq.pop.size := by omega
        have := h4 i hiPop hiGe
        simpa [Array.getElem_pop] using this
  | case2 dq hlt hgt =>
    unfold dqPopBack
    simp only [hlt, hgt, ↓reduceDIte, ↓reduceIte]
    refine ⟨hle, le_rfl, fun _ _ _ => trivial, fun i hi hiGe => by omega, fun _ => not_le.mp hgt,
      by omega, by omega⟩
  | case3 dq hge =>
    unfold dqPopBack
    simp only [hge, ↓reduceDIte]
    refine ⟨hle, le_rfl, fun _ _ _ => trivial, fun i hi hiGe => by omega, fun hi => False.elim hi,
      by omega, by omega⟩

/-- Deque invariant for `sweepH` relative to the already-entered point list `entered` and current
sweep coordinate `curT`. -/
private structure DQInv (yMid r curT : ℝ) (entered : List (ℝ × ℝ))
    (dq : Array (ℝ × ℝ)) (head : ℕ) : Prop where
  head_le : head ≤ dq.size
  gt_curT : ∀ i (hi : i < dq.size), head ≤ i → curT < dq[i].1 ∧ 0 ≤ dq[i].2
  mono : ∀ i j (hi : i < dq.size) (hj : j < dq.size), head ≤ i → i ≤ j →
    dq[i].1 ≤ dq[j].1 ∧ dq[j].2 ≤ dq[i].2
  sound : ∀ i (hi : i < dq.size), head ≤ i →
    ∃ p ∈ entered, p.1 + r = dq[i].1 ∧ |p.2 - yMid| = dq[i].2
  complete : ∀ p ∈ entered, curT < p.1 + r →
    ∃ i : ℕ, ∃ hi : i < dq.size, head ≤ i ∧ p.1 + r ≤ dq[i].1 ∧ |p.2 - yMid| ≤ dq[i].2

/-- Push all leading points of `entries` whose entry coordinate satisfies `p.1 - r ≤ t`. -/
noncomputable def dqPushEntries (yMid r t : ℝ) (entries : List (ℝ × ℝ))
    (dq : Array (ℝ × ℝ)) (head : ℕ) : TimeSpaceM (List (ℝ × ℝ) × Array (ℝ × ℝ)) :=
  match entries with
  | [] => ⟨([], dq), 1, dq.size + 1⟩
  | p :: rest =>
    if p.1 - r ≤ t then
      let hVal := |p.2 - yMid|
      let mPop := dqPopBack dq head hVal
      let dq2 := mPop.ret.push (p.1 + r, hVal)
      let mNext := dqPushEntries yMid r t rest dq2 head
      ⟨mNext.ret, mPop.time + 1 + mNext.time,
        max (max mPop.space (dq2.size + 1)) mNext.space⟩
    else
      ⟨(p :: rest, dq), 1, dq.size + 1⟩

private theorem dqPushEntries_bounds (yMid r t : ℝ) (entries : List (ℝ × ℝ))
    (dq : Array (ℝ × ℝ)) (head : ℕ) (hle : head ≤ dq.size) :
    let res := (dqPushEntries yMid r t entries dq head).ret
    head ≤ res.2.size ∧
    res.1.length ≤ entries.length ∧
    res.2.size + res.1.length ≤ dq.size + entries.length ∧
    (dqPushEntries yMid r t entries dq head).time + (res.2.size - head) ≤
      3 * (entries.length - res.1.length) + (dq.size - head) + 1 ∧
    (dqPushEntries yMid r t entries dq head).space ≤ dq.size + entries.length + 2 ∧
    (∀ p rest, entries = p :: rest → p.1 - r ≤ t → res.1.length < entries.length) ∧
    (∀ p rest, entries = p :: rest → ¬(p.1 - r ≤ t) → res = (p :: rest, dq)) := by
  fun_induction dqPushEntries yMid r t entries dq head with
  | case1 dq =>
    dsimp only
    refine ⟨hle, le_rfl, le_rfl, by omega, by omega,
      (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  | case2 dq p rest hleT hVal mPop dq2 mNext ih =>
    have hpb := dqPopBack_spec dq head hVal hle
    have hsz2 : dq2.size = mPop.ret.size + 1 := by simp [dq2]
    dsimp only [mPop] at hsz2 ⊢
    obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := ih (by omega)
    dsimp only [mPop, dq2, mNext, List.length_cons] at h1 h2 h3 h4 h5 hpb hsz2 ⊢
    refine ⟨h1, by omega, by omega, by omega, by omega, (fun a rs h _ => by cases h; omega),
      (fun a rs h hnot => by cases h; exact absurd hleT hnot)⟩
  | case3 dq p rest hgtT =>
    dsimp only
    refine ⟨hle, le_rfl, le_rfl, by omega, by omega,
      (fun a rs h hle' => by cases h; exact absurd hle' hgtT),
      (fun a rs h _ => by cases h; rfl)⟩

private theorem dqPushEntries_inv {yMid r t : ℝ} (hr : 0 < r)
    (entered entries : List (ℝ × ℝ)) (dq : Array (ℝ × ℝ)) (head : ℕ)
    (hInv : DQInv yMid r t entered dq head)
    (hSort : List.Pairwise (fun a b => a.1 ≤ b.1) entries)
    (hGe : ∀ p ∈ entries, t ≤ p.1 - r)
    (hOrd : ∀ p ∈ entered, ∀ q ∈ entries, p.1 ≤ q.1) :
    let res := (dqPushEntries yMid r t entries dq head).ret
    ∃ pushed : List (ℝ × ℝ),
      (∀ q, q ∈ entries ↔ q ∈ pushed ∨ q ∈ res.1) ∧
      (∀ q ∈ pushed, q.1 - r ≤ t) ∧
      (∀ q ∈ res.1, t < q.1 - r) ∧
      List.Pairwise (fun a b => a.1 ≤ b.1) res.1 ∧
      DQInv yMid r t (entered ++ pushed) res.2 head := by
  fun_induction dqPushEntries yMid r t entries dq head generalizing entered with
  | case1 dq =>
    exact ⟨[], fun _ => by simp, (fun _ h => by cases h), (fun _ h => by cases h),
      List.Pairwise.nil, by simpa using hInv⟩
  | case2 dq p rest hleT hVal mPop dq2 mNext ih =>
    have hpb := dqPopBack_spec dq head hVal hInv.head_le
    have hsz2 : dq2.size = mPop.ret.size + 1 := by simp [dq2]
    have hmp1 : head ≤ mPop.ret.size := hpb.1
    have hmp2 : mPop.ret.size ≤ dq.size := hpb.2.1
    have hmpEq : mPop.ret.size = (dqPopBack dq head hVal).ret.size := rfl
    have hInv2 : DQInv yMid r t (entered ++ [p]) dq2 head := by
      refine ⟨by omega, fun i hi hiGe => ?_, fun i j hi hj hiGe hij => ?_,
        fun i hi hiGe => ?_, fun q hq hqGt => ?_⟩
      · by_cases hilt : i < mPop.ret.size
        · rw [show dq2[i]'hi = mPop.ret[i]'hilt from Array.getElem_push_lt hilt,
            hpb.2.2.1 i hilt (by omega)]
          exact hInv.gt_curT i (by omega) hiGe
        · have hieq : i = mPop.ret.size := by omega
          subst hieq
          rw [show dq2[mPop.ret.size]'hi = (p.1 + r, hVal) from Array.getElem_push_eq]
          exact ⟨by linarith [hGe p (by simp)], abs_nonneg _⟩
      · by_cases hjlt : j < mPop.ret.size
        · have hilt : i < mPop.ret.size := by omega
          rw [show dq2[i]'hi = mPop.ret[i]'hilt from Array.getElem_push_lt hilt,
            show dq2[j]'hj = mPop.ret[j]'hjlt from Array.getElem_push_lt hjlt,
            hpb.2.2.1 i hilt (by omega), hpb.2.2.1 j hjlt (by omega)]
          exact hInv.mono i j (by omega) (by omega) hiGe hij
        · have hjeq : j = mPop.ret.size := by omega
          subst hjeq
          by_cases hilt : i < mPop.ret.size
          · rw [show dq2[i]'hi = mPop.ret[i]'hilt from Array.getElem_push_lt hilt,
              show dq2[mPop.ret.size]'hj = (p.1 + r, hVal) from Array.getElem_push_eq,
              hpb.2.2.1 i hilt (by omega)]
            obtain ⟨q0, hq0, hq0x, _⟩ := hInv.sound i (by omega) hiGe
            have hq0LeP : q0.1 ≤ p.1 := hOrd q0 hq0 p (by simp)
            have hLast : hVal < mPop.ret[mPop.ret.size - 1].2 := hpb.2.2.2.2.1 (by omega)
            have hMono := (hInv.mono i (mPop.ret.size - 1) (by omega) (by omega) hiGe (by omega)).2
            rw [hpb.2.2.1 (mPop.ret.size - 1) (by omega) (by omega)] at hLast
            exact ⟨by linarith, by linarith⟩
          · have hieq : i = mPop.ret.size := by omega
            subst hieq; exact ⟨le_rfl, le_rfl⟩
      · by_cases hilt : i < mPop.ret.size
        · rw [show dq2[i]'hi = mPop.ret[i]'hilt from Array.getElem_push_lt hilt,
            hpb.2.2.1 i hilt (by omega)]
          obtain ⟨q0, hq0, h1, h2⟩ := hInv.sound i (by omega) hiGe
          exact ⟨q0, List.mem_append_left _ hq0, h1, h2⟩
        · have hieq : i = mPop.ret.size := by omega
          subst hieq
          rw [show dq2[mPop.ret.size]'hi = (p.1 + r, hVal) from Array.getElem_push_eq]
          exact ⟨p, by simp, rfl, rfl⟩
      · rcases List.mem_append.mp hq with hqE | hqP
        · obtain ⟨i, hi, hiGe, hix, hih⟩ := hInv.complete q hqE hqGt
          by_cases hilt : i < mPop.ret.size
          · refine ⟨i, by omega, hiGe, ?_, ?_⟩
            · rw [show dq2[i] = mPop.ret[i] from Array.getElem_push_lt hilt,
                hpb.2.2.1 i hilt (by omega)]
              exact hix
            · rw [show dq2[i] = mPop.ret[i] from Array.getElem_push_lt hilt,
                hpb.2.2.1 i hilt (by omega)]
              exact hih
          · -- Element `i` was popped, so `dq[i].2 ≤ hVal` and `dq[i].1 ≤ p.1 + r`.
            obtain ⟨q0, hq0, hq0x, _⟩ := hInv.sound i hi hiGe
            have hq0LeP : q0.1 ≤ p.1 := hOrd q0 hq0 p (by simp)
            have hdom : dq[i].2 ≤ hVal := hpb.2.2.2.1 i hi (by omega)
            refine ⟨mPop.ret.size, by omega, hpb.1, ?_, ?_⟩
            · rw [show dq2[mPop.ret.size] = (p.1 + r, hVal) from Array.getElem_push_eq]; linarith
            · rw [show dq2[mPop.ret.size] = (p.1 + r, hVal) from Array.getElem_push_eq]; linarith
        · simp only [List.mem_singleton] at hqP; subst q
          refine ⟨mPop.ret.size, by omega, hpb.1, ?_, ?_⟩
          · rw [show dq2[mPop.ret.size] = (p.1 + r, hVal) from Array.getElem_push_eq]
          · rw [show dq2[mPop.ret.size] = (p.1 + r, hVal) from Array.getElem_push_eq]
    have hSortRest := (List.pairwise_cons.mp hSort).2
    have hHeadRest := (List.pairwise_cons.mp hSort).1
    have hOrd2 : ∀ q ∈ entered ++ [p], ∀ u ∈ rest, q.1 ≤ u.1 := by
      intro q hq u hu
      rcases List.mem_append.mp hq with hqE | hqP
      · exact hOrd q hqE u (List.mem_cons_of_mem _ hu)
      · simp only [List.mem_singleton] at hqP; subst q; exact hHeadRest u hu
    obtain ⟨pushed', hMem', hPush', hRem', hSort', hInv'⟩ :=
      ih (entered ++ [p]) hInv2 hSortRest (fun q hq => hGe q (List.mem_cons_of_mem _ hq)) hOrd2
    refine ⟨p :: pushed', fun q => ?_, fun q hq => ?_, hRem', hSort', ?_⟩
    · simp only [List.mem_cons, hMem']; tauto
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact hleT
      · exact hPush' q hq'
    · simpa [List.append_assoc] using hInv'
  | case3 dq p rest hgtT =>
    have hlt : t < p.1 - r := not_le.mp hgtT
    have hHead := (List.pairwise_cons.mp hSort).1
    refine ⟨[], fun _ => by simp, (fun _ h => by cases h), fun q hq => ?_, hSort,
      by simpa using hInv⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hlt
    · linarith [hHead q hq']

/-- Monotonic-deque sweep computing `H(x)` explicitly as a `List PWLPiece` in `O(n)` time and
space. -/
noncomputable def sweepH (yMid r : ℝ) (entries : List (ℝ × ℝ))
    (dq : Array (ℝ × ℝ)) (head : ℕ) (hle : head ≤ dq.size) : TimeSpaceM (List PWLPiece) :=
  match entries with
  | [] =>
    if h : head < dq.size then
      let t := dq[head].1
      let mFront := dqPopFront dq head t
      let head1 := mFront.ret
      let hAt := if h1 : head1 < dq.size then dq[head1].2 else 0
      let hle1 : head1 ≤ dq.size := (dqPopFront_spec dq head t hle).2.1
      let mTail := sweepH yMid r [] dq head1 hle1
      ⟨⟨t, hAt, 0, hAt⟩ :: mTail.ret,
        mFront.time + 1 + mTail.time,
        max (max mFront.space (dq.size + 2)) mTail.space⟩
    else
      ⟨[], 1, 1⟩
  | p :: rest =>
    let t := if h : head < dq.size then min (p.1 - r) dq[head].1 else p.1 - r
    let mFront := dqPopFront dq head t
    let head1 := mFront.ret
    let hAt := if h1 : head1 < dq.size then dq[head1].2 else 0
    let hle1 : head1 ≤ dq.size := (dqPopFront_spec dq head t hle).2.1
    let mPush := dqPushEntries yMid r t (p :: rest) dq head1
    let entries1 := mPush.ret.1
    let dq1 := mPush.ret.2
    let hAfter := if h2 : head1 < dq1.size then dq1[head1].2 else 0
    let hle2 : head1 ≤ dq1.size := (dqPushEntries_bounds yMid r t (p :: rest) dq head1 hle1).1
    let mTail := sweepH yMid r entries1 dq1 head1 hle2
    ⟨⟨t, hAt, 0, hAfter⟩ :: mTail.ret,
      mFront.time + mPush.time + 1 + mTail.time,
      max (max (max mFront.space mPush.space) (dq1.size + 2)) mTail.space⟩
termination_by 2 * entries.length + (dq.size - head)
decreasing_by
  · have hpf := dqPopFront_spec dq head dq[head].1 hle
    have hgt : head < (dqPopFront dq head dq[head].1).ret := by
      by_contra hnot
      have heq : (dqPopFront dq head dq[head].1).ret = head := by omega
      have := hpf.2.2.2.1 (by omega)
      simp only [heq] at this
      exact lt_irrefl _ this
    omega
  · have hpf := dqPopFront_spec dq head t hle
    have hpe := dqPushEntries_bounds yMid r t (p :: rest) dq head1 hpf.2.1
    by_cases hleP : p.1 - r ≤ t
    · have hltLen := hpe.2.2.2.2.2.1 p rest rfl hleP
      have _ := hpe.2.2.1
      change 2 * (dqPushEntries yMid r t (p :: rest) dq head1).ret.1.length +
          ((dqPushEntries yMid r t (p :: rest) dq head1).ret.2.size - head1) <
          2 * (p :: rest).length + (dq.size - head)
      have hhdEq : head1 = (dqPopFront dq head t).ret := rfl
      omega
    · have hgtP : t < p.1 - r := not_le.mp hleP
      have hheadLt : head < dq.size := by
        by_contra hnot
        simp only [t, hnot, ↓reduceDIte] at hgtP
        exact lt_irrefl _ hgtP
      have htLe : dq[head].1 ≤ t := by
        simp only [t, hheadLt, ↓reduceDIte] at hgtP ⊢
        rcases min_choice (p.1 - r) dq[head].1 with hm | hm
        · exfalso; linarith
        · exact le_of_eq hm.symm
      have hheadGt : head < (dqPopFront dq head t).ret := by
        by_contra hnot
        have heq : (dqPopFront dq head t).ret = head := by omega
        have := hpf.2.2.2.1 (by omega)
        simp only [heq] at this
        linarith
      have hEqRes := hpe.2.2.2.2.2.2 p rest rfl hleP
      change 2 * (dqPushEntries yMid r t (p :: rest) dq (dqPopFront dq head t).ret).ret.1.length +
          ((dqPushEntries yMid r t (p :: rest) dq (dqPopFront dq head t).ret).ret.2.size -
            (dqPopFront dq head t).ret) <
          2 * (p :: rest).length + (dq.size - head)
      rw [hEqRes]
      dsimp only
      omega

private theorem sweepH_time_space_len (yMid r : ℝ) (entries : List (ℝ × ℝ))
    (dq : Array (ℝ × ℝ)) (head : ℕ) (hle : head ≤ dq.size) :
    (sweepH yMid r entries dq head hle).time ≤ 9 * entries.length + 4 * (dq.size - head) + 1 ∧
    (sweepH yMid r entries dq head hle).space ≤ dq.size + entries.length + 2 ∧
    (sweepH yMid r entries dq head hle).ret.length ≤ 2 * entries.length + (dq.size - head) := by
  fun_induction sweepH yMid r entries dq head hle with
  | case1 dq head hle hlt t mFront head1 hAt hle1 mTail ih =>
    have hpf := dqPopFront_spec dq head t hle
    have hgt : head < (dqPopFront dq head t).ret := by
      by_contra hnot
      have heq : (dqPopFront dq head t).ret = head := by omega
      have := hpf.2.2.2.1 (by omega)
      simp only [heq] at this
      exact lt_irrefl _ this
    obtain ⟨ht, hs, hl⟩ := ih
    dsimp only [mFront, head1, mTail, List.length_nil, List.length_cons] at ht hs hl hpf hgt ⊢
    omega
  | case2 dq head hle hge =>
    dsimp only [List.length_nil]
    omega
  | case3 dq head hle p rest t mFront head1 hAt hle1 mPush entries1 dq1 hAfter hle2 mTail ih =>
    have hpf := dqPopFront_spec dq head t hle
    have hpe := dqPushEntries_bounds yMid r t (p :: rest) dq (dqPopFront dq head t).ret hpf.2.1
    have hProgress : head < (dqPopFront dq head t).ret ∨
        (dqPushEntries yMid r t (p :: rest) dq (dqPopFront dq head t).ret).ret.1.length <
          (p :: rest).length := by
      by_cases hleP : p.1 - r ≤ t
      · exact Or.inr (hpe.2.2.2.2.2.1 p rest rfl hleP)
      · left
        have hgtP : t < p.1 - r := not_le.mp hleP
        have hheadLt : head < dq.size := by
          by_contra hnot; simp only [t, hnot, ↓reduceDIte] at hgtP; exact lt_irrefl _ hgtP
        have htLe : dq[head].1 ≤ t := by
          simp only [t, hheadLt, ↓reduceDIte] at hgtP ⊢
          rcases min_choice (p.1 - r) dq[head].1 with hm | hm
          · exfalso; linarith
          · exact le_of_eq hm.symm
        by_contra hnot
        have heq : (dqPopFront dq head t).ret = head := by omega
        have := hpf.2.2.2.1 (by omega)
        simp only [heq] at this; linarith
    obtain ⟨ht, hs, hl⟩ := ih
    dsimp only [mFront, head1, mPush, entries1, dq1, mTail, List.length_cons] at *
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hpf.2.2.2.2.1
      have h2 := hpe.2.2.2.1
      have h3 := hpe.2.2.1
      rcases hProgress with hp1 | hp2 <;> omega
    · have h1 := hpf.2.2.2.2.2
      have h2 := hpe.2.2.2.2.1
      have h3 := hpe.2.2.1
      omega
    · have h3 := hpe.2.2.1
      rcases hProgress with hp1 | hp2 <;> omega

/-- Value of `envH` equals `dq[head].2` (or `0` if empty) on any point `x` strictly between `curT`
and the next event `nextT`. -/
private theorem envH_eq_dqFront {yMid r curT x : ℝ} {pts entered entries : List (ℝ × ℝ)}
    {dq : Array (ℝ × ℝ)} {head : ℕ}
    (hY : ∀ p ∈ pts, |p.2 - yMid| < r)
    (hPart : ∀ p, p ∈ pts ↔ p ∈ entered ∨ p ∈ entries)
    (hEnt : ∀ p ∈ entered, p.1 - r ≤ curT)
    (hRem : ∀ q ∈ entries, x ≤ q.1 - r)
    (hInv : DQInv yMid r curT entered dq head)
    (hx1 : curT < x)
    (hx2 : ∀ (hi : head < dq.size), x < dq[head].1) :
    envH yMid r pts x = if h : head < dq.size then dq[head].2 else 0 := by
  have hdist : ∀ p ∈ pts, dist p (x, yMid) < r ↔ p.1 - r < x ∧ x < p.1 + r := fun p hp => by
    rw [dist_prod_eq_max_abs, max_lt_iff, abs_lt]
    exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨by linarith, by linarith⟩,
           fun ⟨h1, h2⟩ => ⟨⟨by linarith, by linarith⟩, hY p hp⟩⟩
  split_ifs with hlt
  · apply le_antisymm
    · rw [envH_eq_listMax0, listMax0_le_iff]
      refine ⟨(hInv.gt_curT head hlt le_rfl).2, fun v hv => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      simp only [hPoint_eq_ite, hdist p hp]
      split_ifs with ha
      · have hpEnt : p ∈ entered := by
          rcases (hPart p).mp hp with h | h
          · exact h
          · exfalso; linarith [hRem p h, ha.1]
        obtain ⟨i, hi, hiGe, _, hih⟩ := hInv.complete p hpEnt (lt_trans hx1 ha.2)
        exact le_trans hih (hInv.mono head i hlt hi le_rfl hiGe).2
      · exact (hInv.gt_curT head hlt le_rfl).2
    · obtain ⟨p, hpEnt, hpx, hph⟩ := hInv.sound head hlt le_rfl
      have hpPts : p ∈ pts := (hPart p).mpr (Or.inl hpEnt)
      have ha : p.1 - r < x ∧ x < p.1 + r :=
        ⟨lt_of_le_of_lt (hEnt p hpEnt) hx1, by linarith [hx2 hlt]⟩
      have hmem : dq[head].2 ∈ pts.map (fun q => hPoint yMid r q x) :=
        List.mem_map.mpr ⟨p, hpPts, by simp [hPoint_eq_ite, hdist p hpPts, ha, hph]⟩
      exact le_listMax0_of_mem hmem
  · apply le_antisymm
    · rw [envH_eq_listMax0, listMax0_le_iff]
      refine ⟨le_rfl, fun v hv => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      simp only [hPoint_eq_ite, hdist p hp]
      split_ifs with ha
      · exfalso
        have hpEnt : p ∈ entered := by
          rcases (hPart p).mp hp with h | h
          · exact h
          · linarith [hRem p h, ha.1]
        obtain ⟨i, hi, hiGe, _, _⟩ := hInv.complete p hpEnt (lt_trans hx1 ha.2)
        omega
      · exact le_rfl
    · exact listMax0_nonneg _

private theorem sweepH_spec {yMid r : ℝ} (hr : 0 < r) (pts entered entries : List (ℝ × ℝ))
    (curT : ℝ) (dq : Array (ℝ × ℝ)) (head : ℕ) (hle : head ≤ dq.size)
    (hY : ∀ p ∈ pts, |p.2 - yMid| < r)
    (hPart : ∀ p, p ∈ pts ↔ p ∈ entered ∨ p ∈ entries)
    (hEnt : ∀ p ∈ entered, p.1 - r ≤ curT)
    (hRem : ∀ q ∈ entries, curT < q.1 - r)
    (hSort : List.Pairwise (fun a b => a.1 ≤ b.1) entries)
    (hInv : DQInv yMid r curT entered dq head) :
    let res := (sweepH yMid r entries dq head hle).ret
    let curH := if h : head < dq.size then dq[head].2 else 0
    (∀ x, curT < x → PWLFunc.evalFrom 0 curH res x = envH yMid r pts x) ∧
    PWLFunc.AllGt curT res ∧ PWLFunc.StrictlySorted res := by
  fun_induction sweepH yMid r entries dq head hle generalizing entered curT with
  | case1 dq head hle hlt t mFront head1 hAt hle1 mTail ih =>
    have hpf := dqPopFront_spec dq head t hle
    have hcurT_lt : curT < t := (hInv.gt_curT head hlt le_rfl).1
    have hInv1 : DQInv yMid r t entered dq head1 := by
      refine ⟨hle1, fun i hi hiGe => ?_,
        fun i j hi hj hiGe hij => hInv.mono i j hi hj (le_trans hpf.1 hiGe) hij,
        fun i hi hiGe => hInv.sound i hi (le_trans hpf.1 hiGe), fun p hp hpGt => ?_⟩
      · have h1 := hpf.2.2.2.1 (by omega : head1 < dq.size)
        have h2 := (hInv.mono head1 i (by omega) hi hpf.1 hiGe).1
        exact ⟨lt_of_lt_of_le h1 h2, (hInv.gt_curT i hi (le_trans hpf.1 hiGe)).2⟩
      · obtain ⟨i, hi, hiGe, hix, hih⟩ := hInv.complete p hp (lt_trans hcurT_lt hpGt)
        have hiGe1 : head1 ≤ i := by
          by_contra hlti
          linarith [hpf.2.2.1 i hi hiGe (not_le.mp hlti)]
        exact ⟨i, hi, hiGe1, hix, hih⟩
    obtain ⟨hEval, hGt, hS⟩ := ih entered t hPart
      (fun p hp => le_trans (hEnt p hp) (le_of_lt hcurT_lt))
      (fun _ h => by cases h) List.Pairwise.nil hInv1
    dsimp only
    refine ⟨fun x hx => ?_, fun r hr => ?_, ?_⟩
    · simp only [PWLFunc.evalFrom_cons, zero_mul, zero_add]
      by_cases hxt : x < t
      · simp only [hxt, ↓reduceIte]
        exact (envH_eq_dqFront hY hPart hEnt (fun _ h => by cases h) hInv hx
          (fun _ => hxt)).symm
      · by_cases hxeq : x = t
        · subst x; simp only [lt_irrefl, ↓reduceIte]
          symm
          have hdist : ∀ p ∈ pts, dist p (t, yMid) < r ↔ p.1 - r < t ∧ t < p.1 + r :=
            fun p hp => by
              rw [dist_prod_eq_max_abs, max_lt_iff, abs_lt]
              exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨by linarith, by linarith⟩,
                     fun ⟨h1, h2⟩ => ⟨⟨by linarith, by linarith⟩, hY p hp⟩⟩
          dsimp only [hAt]
          split_ifs with h1
          · apply le_antisymm
            · rw [envH_eq_listMax0, listMax0_le_iff]
              refine ⟨(hInv1.gt_curT head1 h1 le_rfl).2, fun v hv => ?_⟩
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
              simp only [hPoint_eq_ite, hdist p hp]
              split_ifs with ha
              · have hpEnt : p ∈ entered := by
                  rcases (hPart p).mp hp with h | h
                  · exact h
                  · cases h
                obtain ⟨i, hi, hiGe, _, hih⟩ := hInv1.complete p hpEnt ha.2
                exact le_trans hih (hInv1.mono head1 i h1 hi le_rfl hiGe).2
              · exact (hInv1.gt_curT head1 h1 le_rfl).2
            · obtain ⟨p, hpEnt, hpx, hph⟩ := hInv1.sound head1 h1 le_rfl
              have hpPts : p ∈ pts := (hPart p).mpr (Or.inl hpEnt)
              have ha : p.1 - r < t ∧ t < p.1 + r :=
                ⟨lt_of_le_of_lt (hEnt p hpEnt) hcurT_lt,
                 by linarith [(hInv1.gt_curT head1 h1 le_rfl).1]⟩
              exact le_listMax0_of_mem (List.mem_map.mpr
                ⟨p, hpPts, by simp [hPoint_eq_ite, hdist p hpPts, ha, hph]⟩)
          · apply le_antisymm
            · rw [envH_eq_listMax0, listMax0_le_iff]
              refine ⟨le_rfl, fun v hv => ?_⟩
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
              simp only [hPoint_eq_ite, hdist p hp]
              split_ifs with ha
              · exfalso
                have hpEnt : p ∈ entered := by
                  rcases (hPart p).mp hp with h | h
                  · exact h
                  · cases h
                obtain ⟨i, hi, hiGe, _, _⟩ := hInv1.complete p hpEnt ha.2
                omega
              · exact le_rfl
            · exact listMax0_nonneg _
        · simp only [hxt, hxeq, ↓reduceIte]
          exact hEval x (lt_of_le_of_ne (not_lt.mp hxt) (Ne.symm hxeq))
    · rcases List.mem_cons.mp hr with rfl | hr'
      · exact hcurT_lt
      · exact lt_trans hcurT_lt (hGt r hr')
    · cases htl : mTail.ret with
      | nil => trivial
      | cons a as => exact ⟨hGt a (by simp [mTail, htl]), by simpa [mTail, htl] using hS⟩
  | case2 dq head hle hge =>
    dsimp only
    refine ⟨fun x hx => ?_, (fun _ h => by cases h), trivial⟩
    simp only [PWLFunc.evalFrom_nil, zero_mul, zero_add]
    have := envH_eq_dqFront hY hPart hEnt (fun _ h => by cases h) hInv hx (fun hi => by omega)
    simpa [hge] using this.symm
  | case3 dq head hle p rest t mFront head1 hAt hle1 mPush entries1 dq1 hAfter hle2 mTail ih =>
    have hpf := dqPopFront_spec dq head t hle
    have hcurT_lt : curT < t := by
      dsimp only [t]
      split_ifs with hlt
      · exact lt_min (hRem p (by simp)) (hInv.gt_curT head hlt le_rfl).1
      · exact hRem p (by simp)
    have htLeP : t ≤ p.1 - r := by
      dsimp only [t]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have htLeQ : ∀ q ∈ p :: rest, t ≤ q.1 - r := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact htLeP
      · linarith [(List.pairwise_cons.mp hSort).1 q hq']
    have hInv1 : DQInv yMid r t entered dq head1 := by
      refine ⟨hle1, fun i hi hiGe => ?_,
        fun i j hi hj hiGe hij => hInv.mono i j hi hj (le_trans hpf.1 hiGe) hij,
        fun i hi hiGe => hInv.sound i hi (le_trans hpf.1 hiGe), fun q hq hqGt => ?_⟩
      · have h1 := hpf.2.2.2.1 (by omega : head1 < dq.size)
        have h2 := (hInv.mono head1 i (by omega) hi hpf.1 hiGe).1
        exact ⟨lt_of_lt_of_le h1 h2, (hInv.gt_curT i hi (le_trans hpf.1 hiGe)).2⟩
      · obtain ⟨i, hi, hiGe, hix, hih⟩ := hInv.complete q hq (lt_trans hcurT_lt hqGt)
        have hiGe1 : head1 ≤ i := by
          by_contra hlti; linarith [hpf.2.2.1 i hi hiGe (not_le.mp hlti)]
        exact ⟨i, hi, hiGe1, hix, hih⟩
    have hOrd : ∀ u ∈ entered, ∀ q ∈ p :: rest, u.1 ≤ q.1 := fun u hu q hq => by
      linarith [hEnt u hu, hRem q hq]
    obtain ⟨pushed, hPushMem, hPushLe, hRem1, hSort1, hInv2⟩ :=
      dqPushEntries_inv hr entered (p :: rest) dq head1 hInv1 hSort htLeQ hOrd
    have hPart2 : ∀ u, u ∈ pts ↔ u ∈ entered ++ pushed ∨ u ∈ entries1 := fun u => by
      rw [hPart u, List.mem_append, hPushMem u]; tauto
    have hEnt2 : ∀ u ∈ entered ++ pushed, u.1 - r ≤ t := fun u hu => by
      rcases List.mem_append.mp hu with h | h
      · exact le_trans (hEnt u h) (le_of_lt hcurT_lt)
      · exact hPushLe u h
    obtain ⟨hEval, hGt, hS⟩ := ih (entered ++ pushed) t hPart2 hEnt2 hRem1 hSort1 hInv2
    dsimp only
    refine ⟨fun x hx => ?_, fun u hu => ?_, ?_⟩
    · simp only [PWLFunc.evalFrom_cons, zero_mul, zero_add]
      by_cases hxt : x < t
      · simp only [hxt, ↓reduceIte]
        have hxLeRem : ∀ q ∈ p :: rest, x ≤ q.1 - r :=
          fun q hq => le_trans (le_of_lt hxt) (htLeQ q hq)
        have hxLtHead : ∀ (hi : head < dq.size), x < dq[head].1 := fun hi => by
          have htLeH : t ≤ dq[head].1 := by simp only [t, hi, ↓reduceDIte]; exact min_le_right _ _
          exact lt_of_lt_of_le hxt htLeH
        exact (envH_eq_dqFront hY hPart hEnt hxLeRem hInv hx hxLtHead).symm
      · by_cases hxeq : x = t
        · subst x; simp only [lt_irrefl, ↓reduceIte]
          symm
          have hdist : ∀ u ∈ pts, dist u (t, yMid) < r ↔ u.1 - r < t ∧ t < u.1 + r :=
            fun u hu => by
              rw [dist_prod_eq_max_abs, max_lt_iff, abs_lt]
              exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨by linarith, by linarith⟩,
                     fun ⟨h1, h2⟩ => ⟨⟨by linarith, by linarith⟩, hY u hu⟩⟩
          dsimp only [hAt]
          split_ifs with h1
          · apply le_antisymm
            · rw [envH_eq_listMax0, listMax0_le_iff]
              refine ⟨(hInv1.gt_curT head1 h1 le_rfl).2, fun v hv => ?_⟩
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
              simp only [hPoint_eq_ite, hdist u hu]
              split_ifs with ha
              · have huEnt : u ∈ entered := by
                  rcases (hPart u).mp hu with h | h
                  · exact h
                  · exfalso; linarith [htLeQ u h, ha.1]
                obtain ⟨i, hi, hiGe, _, hih⟩ := hInv1.complete u huEnt ha.2
                exact le_trans hih (hInv1.mono head1 i h1 hi le_rfl hiGe).2
              · exact (hInv1.gt_curT head1 h1 le_rfl).2
            · obtain ⟨u, huEnt, hux, huh⟩ := hInv1.sound head1 h1 le_rfl
              have huPts : u ∈ pts := (hPart u).mpr (Or.inl huEnt)
              have ha : u.1 - r < t ∧ t < u.1 + r :=
                ⟨lt_of_le_of_lt (hEnt u huEnt) hcurT_lt,
                 by linarith [(hInv1.gt_curT head1 h1 le_rfl).1]⟩
              exact le_listMax0_of_mem (List.mem_map.mpr
                ⟨u, huPts, by simp [hPoint_eq_ite, hdist u huPts, ha, huh]⟩)
          · apply le_antisymm
            · rw [envH_eq_listMax0, listMax0_le_iff]
              refine ⟨le_rfl, fun v hv => ?_⟩
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
              simp only [hPoint_eq_ite, hdist u hu]
              split_ifs with ha
              · exfalso
                have huEnt : u ∈ entered := by
                  rcases (hPart u).mp hu with h | h
                  · exact h
                  · linarith [htLeQ u h, ha.1]
                obtain ⟨i, hi, hiGe, _, _⟩ := hInv1.complete u huEnt ha.2
                omega
              · exact le_rfl
            · exact listMax0_nonneg _
        · simp only [hxt, hxeq, ↓reduceIte]
          exact hEval x (lt_of_le_of_ne (not_lt.mp hxt) (Ne.symm hxeq))
    · rcases List.mem_cons.mp hu with rfl | hu'
      · exact hcurT_lt
      · exact lt_trans hcurT_lt (hGt u hu')
    · cases htl : mTail.ret with
      | nil => trivial
      | cons a as => exact ⟨hGt a (by simp [mTail, htl]), by simpa [mTail, htl] using hS⟩

/-- Compute explicit piecewise-linear `H` for `pts` (sorted by `x`, `|p.2 - yMid| < r`) in `O(n)`
time and `O(n)` space. -/
noncomputable def computeH (yMid r : ℝ) (pts : List (ℝ × ℝ)) : TimeSpaceM (List PWLPiece) :=
  sweepH yMid r pts #[] 0 (Nat.zero_le _)

/-- Correctness, sortedness, and linear size bound for `computeH`. -/
theorem computeH_spec {yMid r : ℝ} (hr : 0 < r) {pts : List (ℝ × ℝ)}
    (hSort : List.Pairwise (fun a b => a.1 ≤ b.1) pts)
    (hY : ∀ p ∈ pts, |p.2 - yMid| < r) :
    (∀ t, PWLFunc.eval (computeH yMid r pts).ret t = envH yMid r pts t) ∧
    PWLFunc.StrictlySorted (computeH yMid r pts).ret ∧
    (computeH yMid r pts).ret.length ≤ 2 * pts.length := by
  have hLen := (sweepH_time_space_len yMid r pts #[] 0 (Nat.zero_le _)).2.2
  cases pts with
  | nil =>
    refine ⟨fun t => ?_, by simp [computeH, sweepH],
      by simp [computeH, sweepH]⟩
    simp [computeH, sweepH, PWLFunc.eval_eq_evalFrom, envH_eq_listMax0,
      listMax0_eq_foldl]
  | cons p0 ps =>
    let curT := p0.1 - r - 1
    have hRem : ∀ q ∈ p0 :: ps, curT < q.1 - r := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · dsimp only [curT]; linarith
      · have := (List.pairwise_cons.mp hSort).1 q hq'; dsimp only [curT]; linarith
    have hInv0 : DQInv yMid r curT [] #[] 0 :=
      ⟨le_rfl, fun _ hi _ => by simp at hi, fun _ _ hi _ _ _ => by simp at hi,
       fun _ hi _ => by simp at hi, fun _ h => by cases h⟩
    obtain ⟨hEval, hGt, hS⟩ := sweepH_spec hr (p0 :: ps) [] (p0 :: ps) curT #[] 0 (Nat.zero_le _)
      hY (fun _ => by simp) (fun _ h => by cases h) hRem hSort hInv0
    refine ⟨fun t => ?_, hS, by simpa [computeH] using hLen⟩
    by_cases ht : curT < t
    · simpa [computeH, PWLFunc.eval_eq_evalFrom] using hEval t ht
    · have hle : t ≤ curT := not_lt.mp ht
      have hEval0 : PWLFunc.eval (computeH yMid r (p0 :: ps)).ret t = 0 := by
        cases hres : (computeH yMid r (p0 :: ps)).ret with
        | nil => simp [PWLFunc.eval_eq_evalFrom]
        | cons a as =>
          have ha : curT < a.x := hGt a (by rw [← computeH, hres]; exact List.mem_cons_self)
          simp [PWLFunc.eval_eq_evalFrom, PWLFunc.evalFrom_cons, show t < a.x by linarith]
      rw [hEval0]
      symm; apply le_antisymm
      · rw [envH_eq_listMax0, listMax0_le_iff]
        refine ⟨le_rfl, fun v hv => ?_⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
        have hdist : ¬(dist q (t, yMid) < r) := by
          rw [dist_prod_eq_max_abs, max_lt_iff, abs_lt]
          intro ⟨⟨h1, _⟩, _⟩
          linarith [hRem q hq]
        simp [hPoint_eq_ite, hdist]
      · exact listMax0_nonneg _

/-- Time bound for `computeH`: `≤ 9 * pts.length + 1`. -/
theorem computeH_time (yMid r : ℝ) (pts : List (ℝ × ℝ)) :
    (computeH yMid r pts).time ≤ 9 * pts.length + 1 := by
  simpa [computeH] using (sweepH_time_space_len yMid r pts #[] 0 (Nat.zero_le _)).1

/-- Space bound for `computeH`: `≤ pts.length + 2`. -/
theorem computeH_space (yMid r : ℝ) (pts : List (ℝ × ℝ)) :
    (computeH yMid r pts).space ≤ pts.length + 2 := by
  simpa [computeH] using (sweepH_time_space_len yMid r pts #[] 0 (Nat.zero_le _)).2.1

/-! ### Explicit Upper Envelope `F = max G H` and Lemma 1 (`lem:sq_GH`) -/

/-- Compute explicit piecewise-linear `F = max G H` in `O(n)` time and `O(n)` space. -/
noncomputable def computeF (yMid r : ℝ) (pts : List (ℝ × ℝ)) : TimeSpaceM (List PWLPiece) := do
  let g ← computeG r pts
  let h ← TimeSpaceM.withSpace (8 * pts.length + 2) (computeH yMid r pts)
  TimeSpaceM.withSpace (10 * pts.length + 4) (PWLFunc.pwlMax g h)

/-- Correctness, sortedness, and linear size bound for `computeF`. -/
theorem computeF_spec {yMid r : ℝ} (hr : 0 < r) {pts : List (ℝ × ℝ)}
    (hSort : List.Pairwise (fun a b => a.1 ≤ b.1) pts)
    (hY : ∀ p ∈ pts, |p.2 - yMid| < r) :
    (∀ t, PWLFunc.eval (computeF yMid r pts).ret t = envF yMid r pts t) ∧
    PWLFunc.StrictlySorted (computeF yMid r pts).ret ∧
    (computeF yMid r pts).ret.length ≤ 20 * pts.length := by
  obtain ⟨hGe, hGs, hGl⟩ := computeG_spec hr hSort hY
  obtain ⟨hHe, hHs, hHl⟩ := computeH_spec hr hSort hY
  obtain ⟨hFe, hFs, hFl⟩ := PWLFunc.pwlMax_spec hGs hHs
  have hRet : (computeF yMid r pts).ret =
      (PWLFunc.pwlMax (computeG r pts).ret (computeH yMid r pts).ret).ret := rfl
  rw [hRet]
  refine ⟨fun t => ?_, hFs, by omega⟩
  rw [hFe t, hGe t, hHe t, envF_eq_max_envG_envH]

/-- Time bound for `computeF` on sorted interior points: `≤ 27 * pts.length + 7`. -/
theorem computeF_time {yMid r : ℝ} (hr : 0 < r) {pts : List (ℝ × ℝ)}
    (hSort : List.Pairwise (fun a b => a.1 ≤ b.1) pts)
    (hY : ∀ p ∈ pts, |p.2 - yMid| < r) :
    (computeF yMid r pts).time ≤ 27 * pts.length + 7 := by
  have hGt := computeG_time r pts
  have hGl := (computeG_spec hr hSort hY).2.2
  have hHt := computeH_time yMid r pts
  have hHl := (computeH_spec hr hSort hY).2.2
  have hMt := PWLFunc.pwlMax_time (computeG r pts).ret (computeH yMid r pts).ret
  simp only [computeF, TimeSpaceM.time_bind, TimeSpaceM.ret_withSpace,
    TimeSpaceM.time_withSpace]
  omega

/-- Space bound for `computeF` on sorted interior points: `≤ 30 * pts.length + 8`. -/
theorem computeF_space {yMid r : ℝ} (hr : 0 < r) {pts : List (ℝ × ℝ)}
    (hSort : List.Pairwise (fun a b => a.1 ≤ b.1) pts)
    (hY : ∀ p ∈ pts, |p.2 - yMid| < r) :
    (computeF yMid r pts).space ≤ 30 * pts.length + 8 := by
  have hGs := computeG_space r pts
  have hGl := (computeG_spec hr hSort hY).2.2
  have hHs := computeH_space yMid r pts
  have hHl := (computeH_spec hr hSort hY).2.2
  have hMs := PWLFunc.pwlMax_space (computeG r pts).ret (computeH yMid r pts).ret
  simp only [computeF, TimeSpaceM.space_bind, TimeSpaceM.ret_withSpace,
    TimeSpaceM.space_withSpace]
  omega

/-- **Lemma 1 (`lem:sq_GH`, `main.tex:508–533`)**: given `pts` sorted by `x`-coordinate with
`|p.2 - yMid| < r` (`r > 0`), the upper envelopes `G` and `H` (and hence `F = max G H`) are
explicitly computed as strictly sorted piecewise-linear functions of `O(n)` breakpoints in `O(n)`
time and `O(n)` space. -/
theorem lem_sq_GH :
    (∀ (yMid r : ℝ) (pts : List (ℝ × ℝ)), 0 < r →
      List.Pairwise (fun a b => a.1 ≤ b.1) pts → (∀ p ∈ pts, |p.2 - yMid| < r) →
      (∀ t, PWLFunc.eval (computeG r pts).ret t = envG yMid r pts t) ∧
      (∀ t, PWLFunc.eval (computeH yMid r pts).ret t = envH yMid r pts t) ∧
      (∀ t, PWLFunc.eval (computeF yMid r pts).ret t = envF yMid r pts t)) ∧
    (∃ f : ℕ → ℕ,
      (∀ (yMid r : ℝ) (pts : List (ℝ × ℝ)),
        (computeG r pts).time + (computeH yMid r pts).time ≤ f pts.length) ∧
      (fun n : ℕ => (f n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ))) ∧
    (∃ g : ℕ → ℕ,
      (∀ (yMid r : ℝ) (pts : List (ℝ × ℝ)),
        max (computeG r pts).space (computeH yMid r pts).space ≤ g pts.length) ∧
      (fun n : ℕ => (g n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ))) := by
  refine ⟨fun yMid r pts hr hSort hY =>
      ⟨(computeG_spec hr hSort hY).1, (computeH_spec hr hSort hY).1,
       (computeF_spec hr hSort hY).1⟩, ?_, ?_⟩
  · refine ⟨fun n => 17 * n + 6, fun yMid r pts => by
        have h1 := computeG_time r pts
        have h2 := computeH_time yMid r pts
        dsimp only; omega, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨23, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    push_cast; linarith
  · refine ⟨fun n => 14 * n + 8, fun yMid r pts => by
        have h1 := computeG_space r pts
        have h2 := computeH_space yMid r pts
        dsimp only; omega, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨22, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    push_cast; linarith

end Papers.arxiv_1811_06217
