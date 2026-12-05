module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Florin Manea, Radosław
   Serafin, "Fast and Longest Rollercoasters", arXiv:1810.07422,
   https://arxiv.org/abs/1810.07422. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_1810_07422.NK2Sweeps
public import Papers.arxiv_1810_07422.MaxQueue
import Mathlib.Order.Prod.Lex.Basic

/-!
# Opposite-Direction Monotone-Piles `MaxQueue` DP Sweep for Algorithm 2

This module implements and verifies `oppDirPilesSweep` (`main.tex:387-428`, extended for in-place
`i = k`), performing the intra-part DP transition across `r ≤ min(k, |S_ℓ|)` opposite-direction
monotone piles using the worst-case $O(1)$ `MaxQueue` from `MaxQueue.lean` in
$O((r + 1) |S_\ell|)$ time.

## Main definitions

* `Papers.arxiv_1810_07422.oppDirPilesSweep`: pile-order sweep across opposite-direction piles.

## Main results

* `Papers.arxiv_1810_07422.oppDirPilesSweep_spec`: soundness, optimality (including in-place
  transitivity for `i = k`), and $O((r + 1) |S_\ell|)$ time bound.
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib.Algorithms.Lean (TimeM)

section OppDirPilesSweep

variable {α : Type*} {n : ℕ}

/-- Score-index key stored in `MaxQueue` (`ℕ ×ₗ Fin n`), ordered primarily by `len`. -/
private abbrev MQKey (n : ℕ) := ℕ ×ₗ Fin n

/-- Push elements `pileB[right]` into `MaxQueue` while `right < pileB.size ∧ pileB[right] < j`. -/
private def pushRightLoop (srcOpt : Option (Array (DPEntry n))) (dst : Array (DPEntry n))
    (pileB : Array (Fin n)) (j : Fin n)
    (right : ℕ) (q : MaxQueue (MQKey n)) : TimeM ℕ (ℕ × MaxQueue (MQKey n)) :=
  if hr : right < pileB.size then
    let h := pileB[right]
    if h < j then do
      TimeM.tick 1
      let hlen := readDPLen srcOpt dst h
      let q' ← q.pushBack (toLex (hlen, h))
      pushRightLoop srcOpt dst pileB j (right + 1) q'
    else
      pure (right, q)
  else
    pure (right, q)
termination_by pileB.size - right

/-- Pop elements from `MaxQueue` while `left < right ∧ ¬ lt (S pileB[left]) (S j)`. -/
private def popLeftLoop (S : Fin n → α) (lt : α → α → Bool)
    (pileB : Array (Fin n)) (j : Fin n) (right : ℕ) (hr : right ≤ pileB.size)
    (left : ℕ) (q : MaxQueue (MQKey n)) : TimeM ℕ (ℕ × MaxQueue (MQKey n)) :=
  if hl : left < right then
    let h := pileB[left]'(by omega)
    if !lt (S h) (S j) then do
      TimeM.tick 1
      let (_, q') ← q.popFront
      popLeftLoop S lt pileB j right hr (left + 1) q'
    else
      pure (left, q)
  else
    pure (left, q)
termination_by right - left

/-- Sweep `pileA` against `pileB` (`b < a`) using `MaxQueue`, updating `dst` on `pileA`. -/
private def oppPairLoop (S : Fin n → α) (lt : α → α → Bool)
    (srcOpt : Option (Array (DPEntry n))) (pileA pileB : Array (Fin n))
    (predTag : Bool × ℕ) (t left right : ℕ) (q : MaxQueue (MQKey n))
    (dst : Array (DPEntry n)) : TimeM ℕ (Array (DPEntry n)) :=
  if ht : t < pileA.size then do
    TimeM.tick 2
    let j := pileA[t]
    let (right', q1) ← pushRightLoop srcOpt dst pileB j right q
    let (left', q2) ←
      if hr : right' ≤ pileB.size then popLeftLoop S lt pileB j right' hr left q1
      else pure (left, q1)
    let bestOpt ← q2.getMax
    let dst' := match bestOpt with
      | some key =>
        let (bl, bi) := ofLex key
        relaxDP dst j bl bi predTag
      | none => dst
    oppPairLoop S lt srcOpt pileA pileB predTag (t + 1) left' right' q2 dst'
  else
    pure dst
termination_by pileA.size - t

/-- Sweep `pileA = pilesArr[a]` against all earlier piles `b = 0, ..., a - 1`. -/
private def oppAgainstEarlier (S : Fin n → α) (lt : α → α → Bool)
    (srcOpt : Option (Array (DPEntry n))) (pilesArr : Array (Array (Fin n)))
    (predTag : Bool × ℕ) (a : ℕ) (ha : a < pilesArr.size) (b : ℕ)
    (dst : Array (DPEntry n)) : TimeM ℕ (Array (DPEntry n)) :=
  if hb : b < a then do
    let dst' ← oppPairLoop S lt srcOpt (pilesArr[a]'ha) (pilesArr[b]'(by omega))
      predTag 0 0 0 MaxQueue.empty dst
    oppAgainstEarlier S lt srcOpt pilesArr predTag a ha (b + 1) dst'
  else
    pure dst
termination_by a - b

/-- Outer loop processing piles `a = 0, 1, ..., pilesArr.size - 1` in order. -/
private def oppOuterLoop (S : Fin n → α) (lt : α → α → Bool)
    (srcOpt : Option (Array (DPEntry n))) (pilesArr : Array (Array (Fin n)))
    (predTag : Bool × ℕ) (a : ℕ) (dst : Array (DPEntry n)) : TimeM ℕ (Array (DPEntry n)) :=
  if ha : a < pilesArr.size then do
    let dst' ← oppAgainstEarlier S lt srcOpt pilesArr predTag a ha 0 dst
    oppOuterLoop S lt srcOpt pilesArr predTag (a + 1) dst'
  else
    pure dst
termination_by pilesArr.size - a

/-- Opposite-direction piles sweep (`main.tex:387-428`, including in-place `i = k`):
given a part `[l, r)` partitioned into `piles` whose elements increase in position and decrease
in `lt`-value, and obeying the patience pile-order property (`h < j ∧ lt (S h) (S j) → pile(h) <
pile(j)`), updates `dst` on `[l, r)` using `MaxQueue` in $O(r_p \cdot |S_\ell|)$ time. -/
def oppDirPilesSweep (S : Fin n → α) (lt : α → α → Bool)
    (piles : Array (List (Fin n)))
    (srcOpt : Option (Array (DPEntry n))) (dst : Array (DPEntry n))
    (predTag : Bool × ℕ) : TimeM ℕ (Array (DPEntry n)) := do
  let pilesArr ← pilesToArrays piles
  oppOuterLoop S lt srcOpt pilesArr predTag 0 dst

private theorem pushRightLoop_le (srcOpt : Option (Array (DPEntry n))) (dst : Array (DPEntry n))
    (pileB : Array (Fin n)) (j : Fin n) :
    ∀ (right : ℕ), right ≤ pileB.size → ∀ (q : MaxQueue (MQKey n)),
      (pushRightLoop srcOpt dst pileB j right q).ret.1 ≤ pileB.size := by
  intro right
  induction hrem : pileB.size - right generalizing right with
  | zero =>
    intro hr q
    have hnot : ¬ right < pileB.size := by omega
    rw [pushRightLoop]; simp [hnot, hr]
  | succ d ih =>
    intro hr q
    have hlt : right < pileB.size := by omega
    rw [pushRightLoop]
    simp only [hlt, ↓reduceDIte]
    split_ifs
    · simp only [TimeM.ret_bind]
      exact ih (right + 1) (by omega) (by omega) _
    · simpa using hr

private theorem popLeftLoop_le (S : Fin n → α) (lt : α → α → Bool)
    (pileB : Array (Fin n)) (j : Fin n) (right : ℕ) (hr : right ≤ pileB.size) :
    ∀ (left : ℕ), left ≤ right → ∀ (q : MaxQueue (MQKey n)),
      (popLeftLoop S lt pileB j right hr left q).ret.1 ≤ right := by
  intro left
  induction hrem : right - left generalizing left with
  | zero =>
    intro hlr q
    have hnot : ¬ left < right := by omega
    rw [popLeftLoop]; simp [hnot, hlr]
  | succ d ih =>
    intro hlr q
    have hlt : left < right := by omega
    rw [popLeftLoop]
    simp only [hlt, ↓reduceDIte]
    split_ifs
    · simp only [TimeM.ret_bind]
      exact ih (left + 1) (by omega) (by omega) _
    · simpa using hlr

private theorem oppPairLoop_size (S : Fin n → α) (lt : α → α → Bool)
    (srcOpt : Option (Array (DPEntry n))) (pileA pileB : Array (Fin n))
    (predTag : Bool × ℕ) :
    ∀ (t left right : ℕ) (q : MaxQueue (MQKey n)) (dst : Array (DPEntry n)),
      (oppPairLoop S lt srcOpt pileA pileB predTag t left right q dst).ret.size = dst.size := by
  intro t
  induction hrem : pileA.size - t generalizing t with
  | zero =>
    intro left right q dst
    have hnot : ¬ t < pileA.size := by omega
    rw [oppPairLoop]; simp [hnot]
  | succ d ih =>
    intro left right q dst
    have ht : t < pileA.size := by omega
    rw [oppPairLoop]
    simp only [ht, ↓reduceDIte, TimeM.ret_bind]
    split <;> (
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      rw [ih (t + 1) (by omega)]
      split
      · exact relaxDP_size dst (pileA[t]'ht) _ _ predTag
      · rfl)

private theorem oppAgainstEarlier_size (S : Fin n → α) (lt : α → α → Bool)
    (srcOpt : Option (Array (DPEntry n))) (pilesArr : Array (Array (Fin n)))
    (predTag : Bool × ℕ) (a : ℕ) (ha : a < pilesArr.size) :
    ∀ (b : ℕ) (dst : Array (DPEntry n)),
      (oppAgainstEarlier S lt srcOpt pilesArr predTag a ha b dst).ret.size = dst.size := by
  intro b
  induction hrem : a - b generalizing b with
  | zero =>
    intro dst
    have hnot : ¬ b < a := by omega
    rw [oppAgainstEarlier]; simp [hnot]
  | succ d ih =>
    intro dst
    have hb : b < a := by omega
    rw [oppAgainstEarlier]
    simp only [hb, ↓reduceDIte, TimeM.ret_bind]
    rw [ih (b + 1) (by omega), oppPairLoop_size]

private theorem oppOuterLoop_size (S : Fin n → α) (lt : α → α → Bool)
    (srcOpt : Option (Array (DPEntry n))) (pilesArr : Array (Array (Fin n)))
    (predTag : Bool × ℕ) :
    ∀ (a : ℕ) (dst : Array (DPEntry n)),
      (oppOuterLoop S lt srcOpt pilesArr predTag a dst).ret.size = dst.size := by
  intro a
  induction hrem : pilesArr.size - a generalizing a with
  | zero =>
    intro dst
    have hnot : ¬ a < pilesArr.size := by omega
    rw [oppOuterLoop]; simp [hnot]
  | succ d ih =>
    intro dst
    have ha : a < pilesArr.size := by omega
    rw [oppOuterLoop]
    simp only [ha, ↓reduceDIte, TimeM.ret_bind]
    rw [ih (a + 1) (by omega), oppAgainstEarlier_size]

/-- `oppDirPilesSweep` preserves the size of `dst`. -/
theorem oppDirPilesSweep_size (S : Fin n → α) (lt : α → α → Bool)
    (piles : Array (List (Fin n)))
    (srcOpt : Option (Array (DPEntry n))) (dst : Array (DPEntry n))
    (predTag : Bool × ℕ) :
    (oppDirPilesSweep S lt piles srcOpt dst predTag).ret.size = dst.size := by
  simp [oppDirPilesSweep, oppOuterLoop_size]

/-- Expected queue contents for slice `[left, right)` of `pileB` under frozen values `valFn`. -/
private def windowList (valFn : Fin n → ℕ) (pileB : Array (Fin n)) (left right : ℕ) :
    List (MQKey n) :=
  ((pileB.toList.take right).drop left).map fun h => toLex (valFn h, h)

private theorem windowList_push_right (valFn : Fin n → ℕ) (pileB : Array (Fin n))
    {left right : ℕ} (hlr : left ≤ right) (hr : right < pileB.size) :
    windowList valFn pileB left (right + 1) =
      windowList valFn pileB left right ++ [toLex (valFn (pileB[right]'hr), pileB[right]'hr)] := by
  unfold windowList
  have htake : pileB.toList.take (right + 1) = pileB.toList.take right ++ [pileB[right]'hr] := by
    have h1 := List.take_succ_eq_append_getElem (l := pileB.toList) (i := right) (by simpa using hr)
    rwa [Array.getElem_toList] at h1
  have hlen : (pileB.toList.take right).length = right := by simp; omega
  rw [htake, List.drop_append_of_le_length (by omega), List.map_append, List.map_singleton]

private theorem windowList_pop_left (valFn : Fin n → ℕ) (pileB : Array (Fin n))
    {left right : ℕ} (hlr : left < right) (hr : right ≤ pileB.size) :
    (windowList valFn pileB left right).tail = windowList valFn pileB (left + 1) right := by
  unfold windowList
  have hlt : left < (pileB.toList.take right).length := by simp; omega
  have hdrop : (pileB.toList.take right).drop left =
      (pileB.toList.take right)[left]'hlt :: (pileB.toList.take right).drop (left + 1) := by
    rw [← List.cons_getElem_drop_succ (h := hlt)]
  rw [hdrop, List.map_cons, List.tail_cons]

private theorem mem_windowList_iff (valFn : Fin n → ℕ) (pileB : Array (Fin n))
    {left right : ℕ} (hlr : left ≤ right) (hr : right ≤ pileB.size) (key : MQKey n) :
    key ∈ windowList valFn pileB left right ↔
      ∃ (u : ℕ) (hu : u < pileB.size), left ≤ u ∧ u < right ∧
        key = toLex (valFn (pileB[u]'hu), pileB[u]'hu) := by
  unfold windowList
  rw [List.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [List.mem_iff_getElem] at hh
    obtain ⟨d, hd, hget⟩ := hh
    have hlen : ((pileB.toList.take right).drop left).length = right - left := by
      simp [Nat.min_eq_left hr]
    have hd' : d < right - left := hlen ▸ hd
    have hu : left + d < pileB.size := by omega
    refine ⟨left + d, hu, by omega, by omega, ?_⟩
    have heq : pileB[left + d]'hu = h := by
      simpa only [List.getElem_drop, List.getElem_take, Array.getElem_toList] using hget
    rw [heq]
  · rintro ⟨u, hu, hlu, hur, rfl⟩
    refine ⟨pileB[u]'hu, ?_, rfl⟩
    rw [List.mem_iff_getElem]
    have hd : u - left < ((pileB.toList.take right).drop left).length := by
      simp [Nat.min_eq_left hr]; omega
    refine ⟨u - left, hd, ?_⟩
    simp only [List.getElem_drop, List.getElem_take, Array.getElem_toList]
    have heq : left + (u - left) = u := by omega
    congr 1

private theorem pushRightLoop_spec (srcOpt : Option (Array (DPEntry n))) (dst : Array (DPEntry n))
    (pileB : Array (Fin n)) (hpileB_inc : pileB.toList.Pairwise (· < ·)) (j : Fin n)
    (left : ℕ) :
    ∀ (right : ℕ), left ≤ right → ∀ (hr : right ≤ pileB.size) (q : MaxQueue (MQKey n)),
      q.Valid →
      q.toList = windowList (readDPLen srcOpt dst) pileB left right →
      (∀ u (hu : u < right), pileB[u]'(by omega) < j) →
      let out := pushRightLoop srcOpt dst pileB j right q
      let right' := out.ret.1
      let q' := out.ret.2
      right ≤ right' ∧ right' ≤ pileB.size ∧
        q'.Valid ∧
        q'.toList = windowList (readDPLen srcOpt dst) pileB left right' ∧
        (∀ u (hu : u < right'),
          have hle : right' ≤ pileB.size := pushRightLoop_le srcOpt dst pileB j right hr q
          pileB[u]'(by omega) < j) ∧
        (∀ u (hu : u < pileB.size), right' ≤ u → ¬ pileB[u]'hu < j) ∧
        out.time ≤ 6 * (right' - right) := by
  intro right
  induction hrem : pileB.size - right generalizing right with
  | zero =>
    intro hlr hr q hqv hql hlt_prev
    have hnot : ¬ right < pileB.size := by omega
    have hout_ret : (pushRightLoop srcOpt dst pileB j right q).ret = (right, q) := by
      rw [pushRightLoop]; simp [hnot]
    have hout_time : (pushRightLoop srcOpt dst pileB j right q).time = 0 := by
      rw [pushRightLoop]; simp [hnot]
    dsimp only
    simp only [hout_ret, hout_time]
    exact ⟨le_rfl, hr, hqv, hql, hlt_prev, fun u hu hge => by omega, Nat.zero_le _⟩
  | succ d ih =>
    intro hlr hr q hqv hql hlt_prev
    have hlt : right < pileB.size := by omega
    set h := pileB[right]'hlt
    by_cases hhj : h < j
    · have hpb := MaxQueue.pushBack_spec hqv (toLex (readDPLen srcOpt dst h, h))
      set q1 := (q.pushBack (toLex (readDPLen srcOpt dst h, h))).ret
      have hql1 : q1.toList = windowList (readDPLen srcOpt dst) pileB left (right + 1) := by
        rw [hpb.2.1, hql, windowList_push_right _ _ hlr hlt]
      have hlt_next : ∀ u (hu : u < right + 1), pileB[u]'(by omega) < j := by
        intro u hu
        by_cases h1 : u < right
        · exact hlt_prev u h1
        · have heq : u = right := by omega
          subst heq; exact hhj
      have hrec := ih (right + 1) (by omega) (by omega) (by omega) q1 hpb.1 hql1 hlt_next
      set recOut := pushRightLoop srcOpt dst pileB j (right + 1) q1
      have hout_ret : (pushRightLoop srcOpt dst pileB j right q).ret = recOut.ret := by
        rw [pushRightLoop]
        simp only [hlt, ↓reduceDIte, h, hhj, ↓reduceIte, TimeM.ret_bind, q1, recOut]
      have hout_time : (pushRightLoop srcOpt dst pileB j right q).time =
          1 + ((q.pushBack (toLex (readDPLen srcOpt dst h, h))).time + recOut.time) := by
        rw [pushRightLoop]
        simp only [hlt, ↓reduceDIte, h, hhj, ↓reduceIte, TimeM.time_bind, TimeM.time_tick,
          q1, recOut]
      dsimp only
      simp only [hout_ret, hout_time]
      have hge1 : right + 1 ≤ recOut.ret.1 := hrec.1
      refine ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, ?_⟩
      have ht1 := hpb.2.2
      have ht2 : recOut.time ≤ 6 * (recOut.ret.1 - (right + 1)) := hrec.2.2.2.2.2.2
      omega
    · have hout_ret : (pushRightLoop srcOpt dst pileB j right q).ret = (right, q) := by
        rw [pushRightLoop]; simp [hlt, h, hhj]
      have hout_time : (pushRightLoop srcOpt dst pileB j right q).time = 0 := by
        rw [pushRightLoop]; simp [hlt, h, hhj]
      dsimp only
      simp only [hout_ret, hout_time]
      refine ⟨le_rfl, hr, hqv, hql, hlt_prev, fun u hu hge hbad => ?_, Nat.zero_le _⟩
      by_cases hur : u = right
      · subst hur; exact hhj hbad
      · have hpw := (List.pairwise_iff_getElem.mp hpileB_inc) right u
          (by simpa using hlt) (by simpa using hu) (by omega)
        simp only [Array.getElem_toList] at hpw
        exact hhj (lt_trans hpw hbad)

private theorem popLeftLoop_spec (S : Fin n → α) (lt : α → α → Bool) (hcmp : StrictCmp lt)
    (valFn : Fin n → ℕ) (pileB : Array (Fin n))
    (hpileB_dec : pileB.toList.Pairwise (fun u v => lt (S v) (S u) = true))
    (j : Fin n) (right : ℕ) (hr : right ≤ pileB.size) :
    ∀ (left : ℕ) (hlr : left ≤ right) (q : MaxQueue (MQKey n)),
      q.Valid →
      q.toList = windowList valFn pileB left right →
      (∀ u (hu : u < left), lt (S (pileB[u]'(by omega))) (S j) = false) →
      let out := popLeftLoop S lt pileB j right hr left q
      let left' := out.ret.1
      let q' := out.ret.2
      left ≤ left' ∧ left' ≤ right ∧
        q'.Valid ∧
        q'.toList = windowList valFn pileB left' right ∧
        (∀ u (hu : u < left'),
          have hle : left' ≤ right := popLeftLoop_le S lt pileB j right hr left hlr q
          lt (S (pileB[u]'(by omega))) (S j) = false) ∧
        (∀ u (hu : u < right), left' ≤ u → lt (S (pileB[u]'(by omega))) (S j) = true) ∧
        out.time ≤ 6 * (left' - left) := by
  intro left
  induction hrem : right - left generalizing left with
  | zero =>
    intro hlr q hqv hql hnlt_prev
    have hnot : ¬ left < right := by omega
    have hout_ret : (popLeftLoop S lt pileB j right hr left q).ret = (left, q) := by
      rw [popLeftLoop]; simp [hnot]
    have hout_time : (popLeftLoop S lt pileB j right hr left q).time = 0 := by
      rw [popLeftLoop]; simp [hnot]
    dsimp only
    simp only [hout_ret, hout_time]
    exact ⟨le_rfl, hlr, hqv, hql, hnlt_prev, fun u hu hge => by omega, Nat.zero_le _⟩
  | succ d ih =>
    intro hlr q hqv hql hnlt_prev
    have hlt : left < right := by omega
    set h := pileB[left]'(by omega)
    cases hcond : lt (S h) (S j)
    · have hpop := MaxQueue.popFront_spec hqv
      set q1 := q.popFront.ret.2
      have hql1 : q1.toList = windowList valFn pileB (left + 1) right := by
        rw [hpop.2.2.1, hql, windowList_pop_left valFn pileB hlt hr]
      have hnlt_next : ∀ u (hu : u < left + 1),
          lt (S (pileB[u]'(by omega))) (S j) = false := by
        intro u hu
        by_cases h1 : u < left
        · exact hnlt_prev u h1
        · have heq : u = left := by omega
          subst heq; exact hcond
      have hrec := ih (left + 1) (by omega) (by omega) q1 hpop.1 hql1 hnlt_next
      set recOut := popLeftLoop S lt pileB j right hr (left + 1) q1
      have hout_ret : (popLeftLoop S lt pileB j right hr left q).ret = recOut.ret := by
        rw [popLeftLoop]
        simp only [hlt, ↓reduceDIte, h, hcond, Bool.not_false, ↓reduceIte, TimeM.ret_bind,
          q1, recOut]
      have hout_time : (popLeftLoop S lt pileB j right hr left q).time =
          1 + (q.popFront.time + recOut.time) := by
        rw [popLeftLoop]
        simp only [hlt, ↓reduceDIte, h, hcond, Bool.not_false, ↓reduceIte, TimeM.time_bind,
          TimeM.time_tick, q1, recOut]
      dsimp only
      simp only [hout_ret, hout_time]
      have hge1 : left + 1 ≤ recOut.ret.1 := hrec.1
      refine ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, ?_⟩
      have ht1 := hpop.2.2.2
      have ht2 : recOut.time ≤ 6 * (recOut.ret.1 - (left + 1)) := hrec.2.2.2.2.2.2
      omega
    · have hout_ret : (popLeftLoop S lt pileB j right hr left q).ret = (left, q) := by
        rw [popLeftLoop]; simp [hlt, h, hcond]
      have hout_time : (popLeftLoop S lt pileB j right hr left q).time = 0 := by
        rw [popLeftLoop]; simp [hlt, h, hcond]
      dsimp only
      simp only [hout_ret, hout_time]
      refine ⟨le_rfl, hlr, hqv, hql, hnlt_prev, fun u hu hge => ?_, Nat.zero_le _⟩
      by_cases hul : u = left
      · subst hul; exact hcond
      · have hpw := (List.pairwise_iff_getElem.mp hpileB_dec) left u
          (by simp; omega) (by simp; omega) (by omega)
        simp only [Array.getElem_toList] at hpw
        exact hcmp.trans _ (S h) (S j) hpw hcond

private theorem oppPairLoop_spec (S : Fin n → α) (lt : α → α → Bool) (hcmp : StrictCmp lt)
    (srcOpt : Option (Array (DPEntry n))) (pileA pileB : Array (Fin n)) (predTag : Bool × ℕ)
    (hsrc : ∀ s, srcOpt = some s → s.size = n)
    (hpileA_pw : pileA.toList.Pairwise (fun u v => u < v ∧ lt (S v) (S u) = true))
    (hpileB_pw : pileB.toList.Pairwise (fun u v => u < v ∧ lt (S v) (S u) = true))
    (hdisj : ∀ x ∈ pileA.toList, x ∉ pileB.toList) :
    ∀ (t left right : ℕ), t ≤ pileA.size → ∀ (hlr : left ≤ right) (hr : right ≤ pileB.size)
      (q : MaxQueue (MQKey n)) (dst : Array (DPEntry n)) (hdst : dst.size = n),
      q.Valid →
      q.toList = windowList (readDPLen srcOpt dst) pileB left right →
      (∀ (t' : ℕ) (ht' : t' < pileA.size), t ≤ t' →
        (∀ u (hu : u < right), pileB[u]'(by omega) < pileA[t']'ht') ∧
        (∀ u (hu : u < left), lt (S (pileB[u]'(by omega))) (S (pileA[t']'ht')) = false)) →
      let out := oppPairLoop S lt srcOpt pileA pileB predTag t left right q dst
      out.ret.size = n ∧
        (∀ u (hu : u < n), (∀ s (hs : s < pileA.size), t ≤ s → (pileA[s]'hs).val ≠ u) →
          out.ret[u]'(by rw [oppPairLoop_size]; omega) = dst[u]'(by omega)) ∧
        (∀ j : Fin n,
          (dst[j.val]'(by omega)).len ≤
            (out.ret[j.val]'(by rw [oppPairLoop_size]; omega)).len) ∧
        (∀ (t' : ℕ) (ht' : t' < pileA.size), t ≤ t' →
          let j := pileA[t']'ht'
          out.ret[j.val]'(by rw [oppPairLoop_size]; omega) = dst[j.val]'(by omega) ∨
          ∃ h ∈ pileB.toList, h < j ∧ lt (S h) (S j) = true ∧
            0 < readDPLen srcOpt dst h ∧
            out.ret[j.val]'(by rw [oppPairLoop_size]; omega) =
              ⟨readDPLen srcOpt dst h + 1, some (h, predTag.1, predTag.2)⟩) ∧
        (∀ (t' : ℕ) (ht' : t' < pileA.size), t ≤ t' →
          let j := pileA[t']'ht'
          ∀ h ∈ pileB.toList, h < j → lt (S h) (S j) = true →
            0 < readDPLen srcOpt dst h →
            readDPLen srcOpt dst h + 1 ≤
              (out.ret[j.val]'(by rw [oppPairLoop_size]; omega)).len) ∧
        out.time ≤ 3 * (pileA.size - t) + 6 * (pileB.size - left) + 6 * (pileB.size - right) := by
  have hpileB_inc : pileB.toList.Pairwise (· < ·) := hpileB_pw.imp (·.1)
  have hpileB_dec : pileB.toList.Pairwise (fun u v => lt (S v) (S u) = true) := hpileB_pw.imp (·.2)
  have hread_pileB : ∀ (d1 d2 : Array (DPEntry n)) (h : Fin n)
      (hd1 : d1.size = n) (hd2 : d2.size = n),
      (∀ u (hu : u < n), (∀ x ∈ pileA.toList, x.val ≠ u) → d2[u]'(by omega) = d1[u]'(by omega)) →
      h ∈ pileB.toList → readDPLen srcOpt d2 h = readDPLen srcOpt d1 h := by
    intro d1 d2 h hd1 hd2 hne hh
    rw [readDPLen_eq_of_size hd2 hsrc, readDPLen_eq_of_size hd1 hsrc]
    cases srcOpt with
    | some s => rfl
    | none =>
      dsimp only
      exact congrArg DPEntry.len
        (hne h.val h.isLt (fun x hx heq => hdisj x hx (Fin.ext heq ▸ hh)))
  intro t
  induction hrem : pileA.size - t generalizing t with
  | zero =>
    intro left right ht hlr hr q dst hdst _ _ _
    have hnot : ¬ t < pileA.size := by omega
    have hout_ret : (oppPairLoop S lt srcOpt pileA pileB predTag t left right q dst).ret = dst := by
      rw [oppPairLoop]; simp [hnot]
    have hout_time : (oppPairLoop S lt srcOpt pileA pileB predTag t left right q dst).time = 0 := by
      rw [oppPairLoop]; simp [hnot]
    dsimp only
    simp only [hout_ret, hout_time]
    exact ⟨hdst, fun _ _ _ => trivial, fun _ => le_rfl, fun t' ht' hge => by omega,
      fun t' ht' hge => by omega, Nat.zero_le _⟩
  | succ d ih =>
    intro left right ht hlr hr q dst hdst hqv hql hinv
    have ht_lt : t < pileA.size := by omega
    set j := pileA[t]'ht_lt
    have hj_memA : j ∈ pileA.toList := by
      have : t < pileA.toList.length := by simpa using ht_lt
      exact List.getElem_mem this
    have hpr := pushRightLoop_spec srcOpt dst pileB hpileB_inc j left right hlr hr q hqv hql
      (hinv t ht_lt le_rfl).1
    set prOut := pushRightLoop srcOpt dst pileB j right q
    set right' := prOut.ret.1
    set q1 := prOut.ret.2
    obtain ⟨hr_ge, hr'_le, hq1v, hq1l, hr'_lt, hr'_nlt, hpr_t⟩ := hpr
    have hr_ge' : right ≤ right' := hr_ge
    have hr'_le' : right' ≤ pileB.size := hr'_le
    have hpl := popLeftLoop_spec S lt hcmp (readDPLen srcOpt dst) pileB hpileB_dec j right' hr'_le'
      left (by omega) q1 hq1v hq1l (hinv t ht_lt le_rfl).2
    set plOut := popLeftLoop S lt pileB j right' hr'_le' left q1
    set left' := plOut.ret.1
    set q2 := plOut.ret.2
    obtain ⟨hl_ge, hl'_le, hq2v, hq2l, hl'_nlt, hl'_lt, hpl_t⟩ := hpl
    have hl_ge' : left ≤ left' := hl_ge
    have hl'_le' : left' ≤ right' := hl'_le
    have hl'_nlt' : ∀ u (hu : u < left'), lt (S (pileB[u]'(by omega))) (S j) = false := hl'_nlt
    have hgm := MaxQueue.getMax_spec hq2v
    set bestOpt := q2.getMax.ret
    set dst1 := match bestOpt with
      | some key => let (bl, bi) := ofLex key; relaxDP dst j bl bi predTag
      | none => dst
    have hdst1_sz : dst1.size = n := by
      dsimp only [dst1]; cases bestOpt with | none => exact hdst | some k => rw [relaxDP_size, hdst]
    have hdst1_ne : ∀ u (hu : u < n), u ≠ j.val → dst1[u]'(by omega) = dst[u]'(by omega) := by
      intro u hu hne
      cases hb : q2.getMax.ret with
      | none =>
        have hEq : dst1 = dst := by simp [dst1, bestOpt, hb]
        simp only [hEq]
      | some k =>
        have hEq : dst1 = relaxDP dst j (ofLex k).1 (ofLex k).2 predTag := by
          simp [dst1, bestOpt, hb]
        simp only [hEq]
        exact relaxDP_get_ne (by omega) hne
    have hdst1_neA : ∀ u (hu : u < n), (∀ x ∈ pileA.toList, x.val ≠ u) →
        dst1[u]'(by omega) = dst[u]'(by omega) := fun u hu hall =>
      hdst1_ne u hu (Ne.symm (hall j hj_memA))
    -- Window values unchanged in `dst1` since `pileA` and `pileB` are disjoint!
    have hql2_dst1 : q2.toList = windowList (readDPLen srcOpt dst1) pileB left' right' := by
      rw [hq2l]
      unfold windowList
      refine List.map_congr_left fun h hh => ?_
      have hhB : h ∈ pileB.toList := List.mem_of_mem_take (List.mem_of_mem_drop hh)
      rw [hread_pileB dst dst1 h hdst hdst1_sz hdst1_neA hhB]
    -- `dst1[j]` relaxation properties
    have hdst1_j :
        (dst[j.val]'(by omega)).len ≤ (dst1[j.val]'(by omega)).len ∧
        (dst1[j.val]'(by omega) = dst[j.val]'(by omega) ∨
          ∃ h ∈ pileB.toList, h < j ∧ lt (S h) (S j) = true ∧
            0 < readDPLen srcOpt dst h ∧
            dst1[j.val]'(by omega) =
              ⟨readDPLen srcOpt dst h + 1, some (h, predTag.1, predTag.2)⟩) ∧
        (∀ h ∈ pileB.toList, h < j → lt (S h) (S j) = true →
          0 < readDPLen srcOpt dst h →
          readDPLen srcOpt dst h + 1 ≤ (dst1[j.val]'(by omega)).len) := by
      cases hb : q2.getMax.ret with
      | none =>
        have hEq : dst1 = dst := by simp [dst1, bestOpt, hb]
        simp only [hEq]
        have hnil : q2.toList = [] := listMax?_eq_none_iff.mp (hgm.1.symm.trans hb)
        refine ⟨le_rfl, .inl trivial, fun h hh hltj hltS hpos => ?_⟩
        exfalso
        rw [List.mem_iff_getElem] at hh
        obtain ⟨u, hu, rfl⟩ := hh
        have hu' : u < pileB.size := by simpa using hu
        have hur : u < right' := by
          by_contra hnot; exact hr'_nlt u hu' (not_lt.mp hnot) (by simpa using hltj)
        have hlu : left' ≤ u := by
          by_contra hnot
          have hf := hl'_nlt' u (by omega)
          have ht : lt (S (pileB[u]'hu')) (S j) = true := by simpa using hltS
          rw [ht] at hf; exact Bool.noConfusion hf
        have hmem_w : toLex (readDPLen srcOpt dst (pileB[u]'hu'), pileB[u]'hu') ∈ q2.toList := by
          rw [hq2l, mem_windowList_iff _ _ hl'_le hr'_le]
          exact ⟨u, hu', hlu, hur, rfl⟩
        rw [hnil] at hmem_w; simp at hmem_w
      | some key =>
        have hEq : dst1 = relaxDP dst j (ofLex key).1 (ofLex key).2 predTag := by
          simp [dst1, bestOpt, hb]
        simp only [hEq]
        have hmax_eq : listMax? q2.toList = some key := hgm.1.symm.trans hb
        obtain ⟨hkey_mem, hkey_ge⟩ := listMax?_eq_some_iff.mp hmax_eq
        rw [hq2l, mem_windowList_iff _ _ hl'_le hr'_le] at hkey_mem
        obtain ⟨u, hu, hlu, hur, hkey_eq⟩ := hkey_mem
        have hof : ofLex key = (readDPLen srcOpt dst (pileB[u]'hu), pileB[u]'hu) := by
          rw [hkey_eq]; rfl
        have hrel := relaxDP_get_self (dst := dst) (j := j)
          (candLen := (ofLex key).1) (candPred := (ofLex key).2) (predTag := predTag) (by omega)
        have hu_memB : pileB[u]'hu ∈ pileB.toList := by
          have : u < pileB.toList.length := by simpa using hu
          exact List.getElem_mem this
        refine ⟨hrel.1, ?_, fun h hh hltj hltS hpos => ?_⟩
        · rcases hrel.2.2 with hsame | ⟨hpos_k, hnew⟩
          · exact .inl hsame
          · refine .inr ⟨pileB[u]'hu, hu_memB, hr'_lt u hur, hl'_lt u hur hlu, ?_, ?_⟩
            · rw [hof] at hpos_k; exact hpos_k
            · rw [hnew, hof]
        · rw [List.mem_iff_getElem] at hh
          obtain ⟨u', hu', rfl⟩ := hh
          have hu'' : u' < pileB.size := by simpa using hu'
          have hur' : u' < right' := by
            by_contra hnot; exact hr'_nlt u' hu'' (not_lt.mp hnot) (by simpa using hltj)
          have hlu' : left' ≤ u' := by
            by_contra hnot
            have hf := hl'_nlt' u' (by omega)
            have ht : lt (S (pileB[u']'hu'')) (S j) = true := by simpa using hltS
            rw [ht] at hf; exact Bool.noConfusion hf
          have hmem_w :
              toLex (readDPLen srcOpt dst (pileB[u']'hu''), pileB[u']'hu'') ∈ q2.toList := by
            rw [hq2l, mem_windowList_iff _ _ hl'_le hr'_le]
            exact ⟨u', hu'', hlu', hur', rfl⟩
          have hle_lex := hkey_ge _ hmem_w
          have hle_len : readDPLen srcOpt dst (pileB[u']'hu'') ≤ (ofLex key).1 := by
            rw [Prod.Lex.le_iff] at hle_lex
            rcases hle_lex with hlt1 | ⟨heq1, _⟩
            · exact le_of_lt hlt1
            · exact le_of_eq heq1
          have hpos_k : 0 < (ofLex key).1 := by simp only [Array.getElem_toList] at hpos; omega
          have := hrel.2.1 hpos_k
          simp only [Array.getElem_toList]
          omega
    -- Verify invariant for `t + 1`
    have hinv_next : ∀ (t' : ℕ) (ht' : t' < pileA.size), t + 1 ≤ t' →
        (∀ u (hu : u < right'), pileB[u]'(by omega) < pileA[t']'ht') ∧
        (∀ u (hu : u < left'), lt (S (pileB[u]'(by omega))) (S (pileA[t']'ht')) = false) := by
      intro t' ht' hge
      have hpw := (List.pairwise_iff_getElem.mp hpileA_pw) t t'
        (by simpa using ht_lt) (by simpa using ht') (by omega)
      simp only [Array.getElem_toList] at hpw
      refine ⟨fun u hu => lt_trans (hr'_lt u hu) hpw.1, fun u hu => ?_⟩
      by_contra hnot
      have htrue : lt (S (pileB[u]'(by omega))) (S (pileA[t']'ht')) = true :=
        Bool.eq_true_of_not_eq_false hnot
      have hcontra := hcmp.trans _ (S (pileA[t']'ht')) (S j) htrue hpw.2
      have hf := hl'_nlt u hu
      rw [hf] at hcontra; exact Bool.false_ne_true hcontra
    have hrec := ih (t + 1) (by omega) left' right' (by omega) hl'_le hr'_le q2 dst1 hdst1_sz
      hq2v hql2_dst1 hinv_next
    set recOut := oppPairLoop S lt srcOpt pileA pileB predTag (t + 1) left' right' q2 dst1
    have hout_ret : (oppPairLoop S lt srcOpt pileA pileB predTag t left right q dst).ret =
        recOut.ret := by
      rw [oppPairLoop]
      simp [ht_lt, j, prOut, right', q1, hr'_le, plOut, left', q2, bestOpt, dst1, recOut]
    have hout_time : (oppPairLoop S lt srcOpt pileA pileB predTag t left right q dst).time =
        2 + (prOut.time + (plOut.time + (q2.getMax.time + recOut.time))) := by
      rw [oppPairLoop]
      simp [ht_lt, j, prOut, right', q1, hr'_le, plOut, left', q2, bestOpt, dst1, recOut]
    have hj_not_later : ∀ (t' : ℕ) (ht' : t' < pileA.size), t + 1 ≤ t' →
        (pileA[t']'ht').val ≠ j.val := by
      intro t' ht' hge heq
      have hpw := (List.pairwise_iff_getElem.mp hpileA_pw) t t'
        (by simpa using ht_lt) (by simpa using ht') (by omega)
      simp only [Array.getElem_toList] at hpw
      exact ne_of_lt hpw.1 (Fin.ext heq).symm
    have hrec_unchanged_before : ∀ (u : ℕ) (hu : u < n),
        (∀ (s : ℕ) (hs : s < pileA.size), t + 1 ≤ s → (pileA[s]'hs).val ≠ u) →
        recOut.ret[u]'(by rw [oppPairLoop_size]; omega) = dst1[u]'(by omega) := hrec.2.1
    dsimp only
    simp only [hout_ret, hout_time]
    refine ⟨hrec.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu hall
      have h1 := hrec.2.1 u hu (fun s hs hge => hall s hs (by omega))
      rwa [hdst1_ne u hu (Ne.symm (hall t ht_lt le_rfl))] at h1
    · intro x
      have hle2 := hrec.2.2.1 x
      by_cases hx : x.val = j.val
      · have hxj : x = j := Fin.ext hx
        subst hxj
        exact le_trans hdst1_j.1 hle2
      · rw [hdst1_ne x.val x.isLt hx] at hle2; exact hle2
    · intro t' ht' hge
      by_cases hteq : t' = t
      · subst hteq
        rw [hrec_unchanged_before j.val j.isLt hj_not_later]
        exact hdst1_j.2.1
      · have h1 := hrec.2.2.2.1 t' ht' (by omega)
        have hne : (pileA[t']'ht').val ≠ j.val := hj_not_later t' ht' (by omega)
        simp only [hdst1_ne _ (pileA[t']'ht').isLt hne] at h1
        rcases h1 with hsame | ⟨h, hh, hlt1, hlt2, hpos, hnew⟩
        · exact .inl hsame
        · rw [hread_pileB dst dst1 h hdst hdst1_sz hdst1_neA hh] at hpos hnew
          exact .inr ⟨h, hh, hlt1, hlt2, hpos, hnew⟩
    · intro t' ht' hge h hh hlt1 hlt2 hpos
      by_cases hteq : t' = t
      · subst hteq
        exact le_trans (hdst1_j.2.2 h hh hlt1 hlt2 hpos) (hrec.2.2.1 j)
      · have hpos1 : 0 < readDPLen srcOpt dst1 h := by
          rwa [hread_pileB dst dst1 h hdst hdst1_sz hdst1_neA hh]
        have h1 := hrec.2.2.2.2.1 t' ht' (by omega) h hh hlt1 hlt2 hpos1
        rwa [hread_pileB dst dst1 h hdst hdst1_sz hdst1_neA hh] at h1
    · have ht_gm : q2.getMax.time = 1 := hgm.2
      have ht_rec : recOut.time ≤
          3 * d + 6 * (pileB.size - left') + 6 * (pileB.size - right') := hrec.2.2.2.2.2
      have hpr_t' : prOut.time ≤ 6 * (right' - right) := hpr_t
      have hpl_t' : plOut.time ≤ 6 * (left' - left) := hpl_t
      omega

private theorem oppAgainstEarlier_spec (S : Fin n → α) (lt : α → α → Bool) (hcmp : StrictCmp lt)
    (srcOpt : Option (Array (DPEntry n))) (pilesArr : Array (Array (Fin n))) (predTag : Bool × ℕ)
    (hsrc : ∀ s, srcOpt = some s → s.size = n)
    (hpiles_pw : ∀ (p : ℕ) (hp : p < pilesArr.size),
      (pilesArr[p]'hp).toList.Pairwise (fun u v => u < v ∧ lt (S v) (S u) = true))
    (hdisj : ∀ (p q : ℕ) (hp : p < pilesArr.size) (hq : q < pilesArr.size), p ≠ q →
      ∀ x ∈ (pilesArr[p]'hp).toList, x ∉ (pilesArr[q]'hq).toList)
    (a : ℕ) (ha : a < pilesArr.size) :
    ∀ (b : ℕ), b ≤ a → ∀ (dst : Array (DPEntry n)) (hdst : dst.size = n),
      let out := oppAgainstEarlier S lt srcOpt pilesArr predTag a ha b dst
      out.ret.size = n ∧
        (∀ u (hu : u < n), (∀ x ∈ (pilesArr[a]'ha).toList, x.val ≠ u) →
          out.ret[u]'(by rw [oppAgainstEarlier_size]; omega) = dst[u]'(by omega)) ∧
        (∀ j : Fin n,
          (dst[j.val]'(by omega)).len ≤
            (out.ret[j.val]'(by rw [oppAgainstEarlier_size]; omega)).len) ∧
        (∀ j ∈ (pilesArr[a]'ha).toList,
          out.ret[j.val]'(by rw [oppAgainstEarlier_size]; omega) = dst[j.val]'(by omega) ∨
          ∃ (b' : ℕ) (hb' : b' < a) (h : Fin n),
            b ≤ b' ∧ h ∈ (pilesArr[b']'(by omega)).toList ∧ h < j ∧ lt (S h) (S j) = true ∧
            0 < readDPLen srcOpt dst h ∧
            out.ret[j.val]'(by rw [oppAgainstEarlier_size]; omega) =
              ⟨readDPLen srcOpt dst h + 1, some (h, predTag.1, predTag.2)⟩) ∧
        (∀ j ∈ (pilesArr[a]'ha).toList, ∀ (b' : ℕ) (hb' : b' < a), b ≤ b' →
          ∀ h ∈ (pilesArr[b']'(by omega)).toList, h < j → lt (S h) (S j) = true →
          0 < readDPLen srcOpt dst h →
          readDPLen srcOpt dst h + 1 ≤
            (out.ret[j.val]'(by rw [oppAgainstEarlier_size]; omega)).len) ∧
        out.time ≤ 3 * (a - b) * (pilesArr[a]'ha).size +
          12 * (((pilesArr.toList.take a).drop b).map Array.size).sum := by
  have hread_earlier : ∀ (d1 d2 : Array (DPEntry n)) (b' : ℕ) (hb' : b' < a) (h : Fin n)
      (hd1 : d1.size = n) (hd2 : d2.size = n),
      (∀ u (hu : u < n), (∀ x ∈ (pilesArr[a]'ha).toList, x.val ≠ u) →
        d2[u]'(by omega) = d1[u]'(by omega)) →
      h ∈ (pilesArr[b']'(by omega)).toList →
      readDPLen srcOpt d2 h = readDPLen srcOpt d1 h := by
    intro d1 d2 b' hb' h hd1 hd2 hne hh
    rw [readDPLen_eq_of_size hd2 hsrc, readDPLen_eq_of_size hd1 hsrc]
    cases srcOpt with
    | some s => rfl
    | none =>
      dsimp only
      exact congrArg DPEntry.len (hne h.val h.isLt fun x hx heq =>
        hdisj a b' ha (by omega) (by omega) x hx (Fin.ext heq ▸ hh))
  intro b
  induction hrem : a - b generalizing b with
  | zero =>
    intro hb dst hdst
    have hnot : ¬ b < a := by omega
    have hout_ret : (oppAgainstEarlier S lt srcOpt pilesArr predTag a ha b dst).ret = dst := by
      rw [oppAgainstEarlier]; simp [hnot]
    have hout_time : (oppAgainstEarlier S lt srcOpt pilesArr predTag a ha b dst).time = 0 := by
      rw [oppAgainstEarlier]; simp [hnot]
    dsimp only
    simp only [hout_ret, hout_time]
    exact ⟨hdst, fun _ _ _ => trivial, fun _ => le_rfl, fun _ _ => .inl trivial,
      fun _ _ _ _ hge => by omega, Nat.zero_le _⟩
  | succ d ih =>
    intro hb dst hdst
    have hb_lt : b < a := by omega
    have hpair := oppPairLoop_spec S lt hcmp srcOpt (pilesArr[a]'ha) (pilesArr[b]'(by omega))
      predTag hsrc (hpiles_pw a ha) (hpiles_pw b (by omega))
      (hdisj a b ha (by omega) (by omega)) 0 0 0 (Nat.zero_le _) le_rfl (Nat.zero_le _)
      MaxQueue.empty dst hdst MaxQueue.valid_empty (by simp [MaxQueue.toList_empty, windowList])
      (fun _ _ _ => ⟨fun _ hu => by omega, fun _ hu => by omega⟩)
    set pOut := oppPairLoop S lt srcOpt (pilesArr[a]'ha) (pilesArr[b]'(by omega))
      predTag 0 0 0 MaxQueue.empty dst
    set dst1 := pOut.ret
    have hdst1_neA : ∀ u (hu : u < n), (∀ x ∈ (pilesArr[a]'ha).toList, x.val ≠ u) →
        dst1[u]'(by rw [hpair.1]; exact hu) = dst[u]'(by omega) := by
      intro u hu hall
      refine hpair.2.1 u hu fun s hs _ => hall (pilesArr[a]'ha)[s] ?_
      have : s < (pilesArr[a]'ha).toList.length := by simpa using hs
      exact List.getElem_mem this
    have hrec := ih (b + 1) (by omega) (by omega) dst1 hpair.1
    set recOut := oppAgainstEarlier S lt srcOpt pilesArr predTag a ha (b + 1) dst1
    have hout_ret :
        (oppAgainstEarlier S lt srcOpt pilesArr predTag a ha b dst).ret = recOut.ret := by
      rw [oppAgainstEarlier]; simp [hb_lt, pOut, dst1, recOut]
    have hout_time : (oppAgainstEarlier S lt srcOpt pilesArr predTag a ha b dst).time =
        pOut.time + recOut.time := by
      rw [oppAgainstEarlier]; simp [hb_lt, pOut, dst1, recOut]
    dsimp only
    simp only [hout_ret, hout_time]
    refine ⟨hrec.1, fun u hu hall => by rw [hrec.2.1 u hu hall, hdst1_neA u hu hall],
      fun j => le_trans (hpair.2.2.1 j) (hrec.2.2.1 j), fun j hj => ?_,
      fun j hj b' hb' hge h hh hlt1 hlt2 hpos => ?_, ?_⟩
    · rcases hrec.2.2.2.1 j hj with hsame | ⟨b', hb', h, hge', hh, hlt1, hlt2, hpos, hnew⟩
      · rw [hsame]
        rw [List.mem_iff_getElem] at hj
        obtain ⟨t', ht', rfl⟩ := hj
        have ht'' : t' < (pilesArr[a]'ha).size := by simpa using ht'
        rcases hpair.2.2.2.1 t' ht'' (Nat.zero_le _) with h0 | ⟨h, hh, hlt1, hlt2, hpos, hnew⟩
        · exact .inl (by simpa using h0)
        · exact .inr ⟨b, hb_lt, h, le_rfl, hh, by simpa using hlt1, by simpa using hlt2, hpos,
            hsame.trans (by simpa [dst1] using hnew)⟩
      · rw [hread_earlier dst dst1 b' hb' h hdst hpair.1 hdst1_neA hh] at hpos hnew
        exact .inr ⟨b', hb', h, by omega, hh, hlt1, hlt2, hpos, hnew⟩
    · by_cases hbb : b' = b
      · subst hbb
        rw [List.mem_iff_getElem] at hj
        obtain ⟨t', ht', rfl⟩ := hj
        have ht'' : t' < (pilesArr[a]'ha).size := by simpa using ht'
        have h1 := hpair.2.2.2.2.1 t' ht'' (Nat.zero_le _) h hh
          (by simpa using hlt1) (by simpa using hlt2) hpos
        exact le_trans (by simpa using h1) (hrec.2.2.1 _)
      · have hpos1 : 0 < readDPLen srcOpt dst1 h := by
          rwa [hread_earlier dst dst1 b' hb' h hdst hpair.1 hdst1_neA hh]
        have h1 := hrec.2.2.2.2.1 j hj b' hb' (by omega) h hh hlt1 hlt2 hpos1
        rwa [hread_earlier dst dst1 b' hb' h hdst hpair.1 hdst1_neA hh] at h1
    · have ht1 : pOut.time ≤ 3 * (pilesArr[a]'ha).size + 6 * (pilesArr[b]'(by omega)).size +
          6 * (pilesArr[b]'(by omega)).size := by
        simpa [Nat.sub_zero] using hpair.2.2.2.2.2
      have ht2 : recOut.time ≤ 3 * d * (pilesArr[a]'ha).size +
          12 * (((pilesArr.toList.take a).drop (b + 1)).map Array.size).sum := hrec.2.2.2.2.2
      have hdrop_eq : ((pilesArr.toList.take a).drop b) =
          (pilesArr[b]'(by omega)) :: ((pilesArr.toList.take a).drop (b + 1)) := by
        have hb_len : b < (pilesArr.toList.take a).length := by simp; omega
        rw [← List.cons_getElem_drop_succ (h := hb_len)]
        simp
      rw [hdrop_eq, List.map_cons, List.sum_cons]
      have hmul : 3 * (d + 1) * (pilesArr[a]'ha).size =
          3 * (pilesArr[a]'ha).size + 3 * d * (pilesArr[a]'ha).size := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
        omega
      omega

private theorem oppOuterLoop_spec (S : Fin n → α) (lt : α → α → Bool) (hcmp : StrictCmp lt)
    (srcOpt : Option (Array (DPEntry n))) (pilesArr : Array (Array (Fin n))) (predTag : Bool × ℕ)
    (hsrc : ∀ s, srcOpt = some s → s.size = n)
    (hpiles_pw : ∀ (p : ℕ) (hp : p < pilesArr.size),
      (pilesArr[p]'hp).toList.Pairwise (fun u v => u < v ∧ lt (S v) (S u) = true))
    (hdisj : ∀ (p q : ℕ) (hp : p < pilesArr.size) (hq : q < pilesArr.size), p ≠ q →
      ∀ x ∈ (pilesArr[p]'hp).toList, x ∉ (pilesArr[q]'hq).toList)
    (hpile_lt : ∀ (p q : ℕ) (hp : p < pilesArr.size) (hq : q < pilesArr.size) (u v : Fin n),
      u ∈ (pilesArr[p]'hp).toList → v ∈ (pilesArr[q]'hq).toList →
      u < v → lt (S u) (S v) = true → p < q) :
    ∀ (a : ℕ), a ≤ pilesArr.size → ∀ (dst : Array (DPEntry n)) (hdst : dst.size = n),
      let out := oppOuterLoop S lt srcOpt pilesArr predTag a dst
      out.ret.size = n ∧
        (∀ u (hu : u < n),
          (∀ (p : ℕ) (hp : p < pilesArr.size), a ≤ p →
            ∀ x ∈ (pilesArr[p]'hp).toList, x.val ≠ u) →
          out.ret[u]'(by rw [oppOuterLoop_size]; omega) = dst[u]'(by omega)) ∧
        (∀ j : Fin n,
          (dst[j.val]'(by omega)).len ≤
            (out.ret[j.val]'(by rw [oppOuterLoop_size]; omega)).len) ∧
        (∀ (p : ℕ) (hp : p < pilesArr.size), a ≤ p → ∀ j ∈ (pilesArr[p]'hp).toList,
          out.ret[j.val]'(by rw [oppOuterLoop_size]; omega) = dst[j.val]'(by omega) ∨
          ∃ (q : ℕ) (hq : q < p) (h : Fin n),
            h ∈ (pilesArr[q]'(by omega)).toList ∧ h < j ∧ lt (S h) (S j) = true ∧
            0 < readDPLen srcOpt out.ret h ∧
            out.ret[j.val]'(by rw [oppOuterLoop_size]; omega) =
              ⟨readDPLen srcOpt out.ret h + 1, some (h, predTag.1, predTag.2)⟩) ∧
        (∀ (p : ℕ) (hp : p < pilesArr.size), a ≤ p → ∀ j ∈ (pilesArr[p]'hp).toList,
          ∀ (q : ℕ) (hq : q < pilesArr.size), ∀ h ∈ (pilesArr[q]'hq).toList,
          h < j → lt (S h) (S j) = true → 0 < readDPLen srcOpt out.ret h →
          readDPLen srcOpt out.ret h + 1 ≤
            (out.ret[j.val]'(by rw [oppOuterLoop_size]; omega)).len) ∧
        out.time ≤ 3 * pilesArr.size * ((pilesArr.toList.drop a).map Array.size).sum +
          12 * (pilesArr.size - a) * (pilesArr.toList.map Array.size).sum := by
  have hread_lt_pile : ∀ (d1 d2 : Array (DPEntry n)) (cut q : ℕ) (hq : q < cut)
      (hql : q < pilesArr.size) (h : Fin n) (hd1 : d1.size = n) (hd2 : d2.size = n),
      (∀ u (hu : u < n), (∀ (p : ℕ) (hp : p < pilesArr.size), cut ≤ p →
        ∀ x ∈ (pilesArr[p]'hp).toList, x.val ≠ u) → d2[u]'(by omega) = d1[u]'(by omega)) →
      h ∈ (pilesArr[q]'hql).toList → readDPLen srcOpt d2 h = readDPLen srcOpt d1 h := by
    intro d1 d2 cut q hq hql h hd1 hd2 hne hh
    rw [readDPLen_eq_of_size hd2 hsrc, readDPLen_eq_of_size hd1 hsrc]
    cases srcOpt with
    | some s => rfl
    | none =>
      dsimp only
      exact congrArg DPEntry.len (hne h.val h.isLt fun p hp hge x hx heq =>
        hdisj p q hp hql (by omega) x hx (Fin.ext heq ▸ hh))
  intro a
  induction hrem : pilesArr.size - a generalizing a with
  | zero =>
    intro ha dst hdst
    have hnot : ¬ a < pilesArr.size := by omega
    have hout_ret : (oppOuterLoop S lt srcOpt pilesArr predTag a dst).ret = dst := by
      rw [oppOuterLoop]; simp [hnot]
    have hout_time : (oppOuterLoop S lt srcOpt pilesArr predTag a dst).time = 0 := by
      rw [oppOuterLoop]; simp [hnot]
    dsimp only
    simp only [hout_ret, hout_time]
    exact ⟨hdst, fun _ _ _ => trivial, fun _ => le_rfl, fun p hp hge => by omega,
      fun p hp hge => by omega, Nat.zero_le _⟩
  | succ d ih =>
    intro ha dst hdst
    have ha_lt : a < pilesArr.size := by omega
    have hearl := oppAgainstEarlier_spec S lt hcmp srcOpt pilesArr predTag hsrc hpiles_pw hdisj
      a ha_lt 0 (Nat.zero_le a) dst hdst
    set eOut := oppAgainstEarlier S lt srcOpt pilesArr predTag a ha_lt 0 dst
    set dst1 := eOut.ret
    have hrec := ih (a + 1) (by omega) (by omega) dst1 hearl.1
    set recOut := oppOuterLoop S lt srcOpt pilesArr predTag (a + 1) dst1
    have hout_ret : (oppOuterLoop S lt srcOpt pilesArr predTag a dst).ret = recOut.ret := by
      rw [oppOuterLoop]; simp [ha_lt, eOut, dst1, recOut]
    have hout_time : (oppOuterLoop S lt srcOpt pilesArr predTag a dst).time =
        eOut.time + recOut.time := by
      rw [oppOuterLoop]; simp [ha_lt, eOut, dst1, recOut]
    -- `recOut` does NOT touch pile `a` or any pile `< a`!
    have hrec_eq_a : ∀ j ∈ (pilesArr[a]'ha_lt).toList,
        recOut.ret[j.val]'(by rw [hrec.1]; exact j.isLt) =
          dst1[j.val]'(by rw [hearl.1]; exact j.isLt) := by
      intro j hj
      exact hrec.2.1 j.val j.isLt fun p hp hge x hx heq =>
        hdisj p a hp ha_lt (by omega) x hx (Fin.ext heq ▸ hj)
    have hread_rec_dst : ∀ (q : ℕ) (hq : q < a) (h : Fin n),
        h ∈ (pilesArr[q]'(by omega)).toList →
        readDPLen srcOpt recOut.ret h = readDPLen srcOpt dst h := by
      intro q hq h hh
      have h1 := hread_lt_pile dst1 recOut.ret (a + 1) q (by omega) (by omega) h hearl.1 hrec.1
        hrec.2.1 hh
      have h2 : readDPLen srcOpt dst1 h = readDPLen srcOpt dst h := by
        rw [readDPLen_eq_of_size hearl.1 hsrc, readDPLen_eq_of_size hdst hsrc]
        cases srcOpt with
        | some s => rfl
        | none =>
          dsimp only
          exact congrArg DPEntry.len (hearl.2.1 h.val h.isLt fun x hx heq =>
            hdisj a q ha_lt (by omega) (by omega) x hx (Fin.ext heq ▸ hh))
      exact h1.trans h2
    dsimp only
    simp only [hout_ret, hout_time]
    refine ⟨hrec.1, fun u hu hall => ?_, fun j => le_trans (hearl.2.2.1 j) (hrec.2.2.1 j),
      fun p hp hge j hj => ?_, fun p hp hge j hj q hq h hh hlt1 hlt2 hpos => ?_, ?_⟩
    · rw [hrec.2.1 u hu (fun p hp hge => hall p hp (by omega)),
        hearl.2.1 u hu (hall a ha_lt le_rfl)]
    · by_cases hpa : p = a
      · subst hpa
        rw [hrec_eq_a j hj]
        rcases hearl.2.2.2.1 j hj with hsame | ⟨q, hq, h, _, hh, hlt1, hlt2, hpos, hnew⟩
        · exact .inl hsame
        · have hrq := hread_rec_dst q hq h hh
          exact .inr ⟨q, hq, h, hh, hlt1, hlt2, hrq.symm ▸ hpos,
            (hrec_eq_a j hj).trans (hnew.trans (by rw [hrq]))⟩
      · have h1 := hrec.2.2.2.1 p hp (by omega) j hj
        have heq_dst : dst1[j.val]'(by rw [hearl.1]; exact j.isLt) = dst[j.val]'(by omega) :=
          hearl.2.1 j.val j.isLt fun x hx heq =>
            hdisj a p ha_lt hp (by omega) x hx (Fin.ext heq ▸ hj)
        rwa [heq_dst] at h1
    · by_cases hpa : p = a
      · subst hpa
        have hqa : q < p := hpile_lt q p hq ha_lt h j hh hj hlt1 hlt2
        rw [hread_rec_dst q hqa h hh] at hpos ⊢
        rw [hrec_eq_a j hj]
        exact hearl.2.2.2.2.1 j hj q hqa (Nat.zero_le _) h hh hlt1 hlt2 hpos
      · exact hrec.2.2.2.2.1 p hp (by omega) j hj q hq h hh hlt1 hlt2 hpos
    · have ht1 : eOut.time ≤ 3 * a * (pilesArr[a]'ha_lt).size +
          12 * ((pilesArr.toList.take a).map Array.size).sum := by
        simpa [Nat.sub_zero, List.drop_zero] using hearl.2.2.2.2.2
      have ht2 : recOut.time ≤
          3 * pilesArr.size * ((pilesArr.toList.drop (a + 1)).map Array.size).sum +
          12 * d * (pilesArr.toList.map Array.size).sum := hrec.2.2.2.2.2
      have htake_le : ((pilesArr.toList.take a).map Array.size).sum ≤
          (pilesArr.toList.map Array.size).sum := by
        have hsp : pilesArr.toList = pilesArr.toList.take a ++ pilesArr.toList.drop a :=
          (List.take_append_drop a _).symm
        conv_rhs => rw [hsp]
        rw [List.map_append, List.sum_append]
        omega
      have hdrop_eq : pilesArr.toList.drop a =
          (pilesArr[a]'ha_lt) :: pilesArr.toList.drop (a + 1) := by
        rw [← List.cons_getElem_drop_succ (h := by simpa using ha_lt)]; simp
      rw [hdrop_eq, List.map_cons, List.sum_cons]
      have hmul1 : 3 * pilesArr.size * ((pilesArr[a]'ha_lt).size +
            ((pilesArr.toList.drop (a + 1)).map Array.size).sum) =
          3 * pilesArr.size * (pilesArr[a]'ha_lt).size +
            3 * pilesArr.size * ((pilesArr.toList.drop (a + 1)).map Array.size).sum :=
        Nat.mul_add _ _ _
      have hmul2 : 12 * (d + 1) * (pilesArr.toList.map Array.size).sum =
          12 * (pilesArr.toList.map Array.size).sum +
            12 * d * (pilesArr.toList.map Array.size).sum := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
        omega
      have ha_mul :
          3 * a * (pilesArr[a]'ha_lt).size ≤ 3 * pilesArr.size * (pilesArr[a]'ha_lt).size :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (le_of_lt ha_lt))
      omega

/-- Specification of `oppDirPilesSweep` (`main.tex:387-428`, including in-place `i = k`):
for a part `[l, r)` partitioned into `piles` (each strictly increasing in index and strictly
decreasing in `lt`-value, satisfying the patience pile-order property), updates `dst` on `[l, r)`
soundly and optimally (using `srcOpt`, or in-place `dst'` when `srcOpt = none`) in at most
`(15 * piles.size + 1) * (r - l) + piles.size` ticks. -/
theorem oppDirPilesSweep_spec (S : Fin n → α) (lt : α → α → Bool) (hcmp : StrictCmp lt)
    (l r : ℕ) (hlr : l ≤ r) (hr : r ≤ n) (piles : Array (List (Fin n)))
    (srcOpt : Option (Array (DPEntry n))) (dst : Array (DPEntry n)) (predTag : Bool × ℕ)
    (hdst : dst.size = n) (hsrc : ∀ s, srcOpt = some s → s.size = n)
    (hpiles_pw : ∀ (p : ℕ) (hp : p < piles.size),
      (piles[p]'hp).Pairwise (fun u v => u < v ∧ lt (S v) (S u) = true))
    (hpiles_range : ∀ (p : ℕ) (hp : p < piles.size), InRange l r (piles[p]'hp))
    (hpiles_perm : piles.toList.flatten.Perm
      ((List.finRange n).filter fun j => decide (l ≤ j.val ∧ j.val < r)))
    (hpile_lt : ∀ (p q : ℕ) (hp : p < piles.size) (hq : q < piles.size) (u v : Fin n),
      u ∈ piles[p]'hp → v ∈ piles[q]'hq → u < v → lt (S u) (S v) = true → p < q) :
    let out := oppDirPilesSweep S lt piles srcOpt dst predTag
    out.ret.size = n ∧
      (∀ u (hu : u < n), (u < l ∨ r ≤ u) →
        out.ret[u]'(by rw [oppDirPilesSweep_size]; omega) = dst[u]'(by omega)) ∧
      (∀ j : Fin n,
        (dst[j.val]'(by omega)).len ≤
          (out.ret[j.val]'(by rw [oppDirPilesSweep_size]; omega)).len) ∧
      (∀ j : Fin n, l ≤ j.val → j.val < r →
        out.ret[j.val]'(by rw [oppDirPilesSweep_size]; omega) = dst[j.val]'(by omega) ∨
        ∃ h : Fin n, l ≤ h.val ∧ h < j ∧ lt (S h) (S j) = true ∧
          0 < readDPLen srcOpt out.ret h ∧
          out.ret[j.val]'(by rw [oppDirPilesSweep_size]; omega) =
            ⟨readDPLen srcOpt out.ret h + 1, some (h, predTag.1, predTag.2)⟩) ∧
      (∀ j : Fin n, l ≤ j.val → j.val < r →
        ∀ h : Fin n, l ≤ h.val → h < j → lt (S h) (S j) = true →
        0 < readDPLen srcOpt out.ret h →
        readDPLen srcOpt out.ret h + 1 ≤
          (out.ret[j.val]'(by rw [oppDirPilesSweep_size]; omega)).len) ∧
      out.time ≤ (15 * piles.size + 1) * (r - l) + piles.size := by
  have hnd_flat : piles.toList.flatten.Nodup :=
    hpiles_perm.nodup_iff.mpr ((List.nodup_finRange n).filter _)
  have hdisj : ∀ (p q : ℕ) (hp : p < piles.size) (hq : q < piles.size), p ≠ q →
      ∀ j ∈ piles[p]'hp, j ∉ piles[q]'hq := by
    intro p q hp hq hpq j hjp hjq
    have hpw := (List.nodup_flatten.mp hnd_flat).2
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact ((List.pairwise_iff_getElem.mp hpw) p q (by simpa using hp) (by simpa using hq) hlt)
        (by simpa using hjp) (by simpa using hjq)
    · exact ((List.pairwise_iff_getElem.mp hpw) q p (by simpa using hq) (by simpa using hp) hgt)
        (by simpa using hjq) (by simpa using hjp)
  have hmem_ex : ∀ j : Fin n, l ≤ j.val → j.val < r →
      ∃ (p : ℕ) (hp : p < piles.size), j ∈ piles[p]'hp := by
    intro j h1 h2
    have hmem : j ∈ piles.toList.flatten := by rw [hpiles_perm.mem_iff]; simp [h1, h2]
    rw [List.mem_flatten] at hmem
    obtain ⟨pile, hpile, hj⟩ := hmem
    rw [List.mem_iff_getElem] at hpile
    obtain ⟨p, hp, rfl⟩ := hpile
    exact ⟨p, by simpa using hp, by simpa using hj⟩
  have hflat_len : piles.toList.flatten.length = r - l := by
    rw [hpiles_perm.length_eq]
    have hfin : (List.finRange n).map Fin.val = List.range n := by
      apply List.ext_getElem <;> simp
    let p : ℕ → Bool := fun x => decide (l ≤ x ∧ x < r)
    have hmap : ((List.finRange n).filter (p ∘ Fin.val)).map Fin.val =
        (List.range n).filter p := by rw [← List.filter_map, hfin]
    have hlen1 : ((List.finRange n).filter fun j => decide (l ≤ j.val ∧ j.val < r)).length =
        ((List.range n).filter p).length := by rw [← hmap, List.length_map]; rfl
    rw [hlen1]
    have hgen : ∀ m, ((List.range m).filter p).length = min m r - min m l := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ih]
        simp only [List.filter_cons, List.filter_nil, p]
        by_cases hm : l ≤ m ∧ m < r
        · simp only [hm, and_self, decide_true, ↓reduceIte, List.length_singleton]; omega
        · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega
    rw [hgen n]; omega
  have hpa := pilesToArrays_spec piles
  set paOut := pilesToArrays piles
  set pilesArr := paOut.ret
  have houter := oppOuterLoop_spec S lt hcmp srcOpt pilesArr predTag hsrc
    (fun p hp => by
      have hp' : p < piles.size := by rw [← hpa.1]; exact hp
      rw [hpa.2.1 p hp']; exact hpiles_pw p hp')
    (fun p q hp hq hpq x hx => by
      have hp' : p < piles.size := by rw [← hpa.1]; exact hp
      have hq' : q < piles.size := by rw [← hpa.1]; exact hq
      rw [hpa.2.1 p hp'] at hx; rw [hpa.2.1 q hq']; exact hdisj p q hp' hq' hpq x hx)
    (fun p q hp hq u v hu hv => by
      have hp' : p < piles.size := by rw [← hpa.1]; exact hp
      have hq' : q < piles.size := by rw [← hpa.1]; exact hq
      rw [hpa.2.1 p hp'] at hu; rw [hpa.2.1 q hq'] at hv; exact hpile_lt p q hp' hq' u v hu hv)
    0 (Nat.zero_le _) dst hdst
  have hsum_arr : (pilesArr.toList.map Array.size).sum = r - l := by
    have hmap_eq : pilesArr.toList.map Array.size = piles.toList.map List.length := by
      apply List.ext_getElem
      · simp [pilesArr, paOut, pilesToArrays_size]
      · intro i hi1 hi2
        have hi' : i < piles.size := by
          simpa only [List.length_map, Array.length_toList] using hi2
        simp only [List.getElem_map, Array.getElem_toList]
        rw [← Array.length_toList, hpa.2.1 i hi']
    rw [hmap_eq, ← List.length_flatten, hflat_len]
  set outLoop := oppOuterLoop S lt srcOpt pilesArr predTag 0 dst
  have hout_ret : (oppDirPilesSweep S lt piles srcOpt dst predTag).ret = outLoop.ret := by
    simp [oppDirPilesSweep, paOut, pilesArr, outLoop]
  have hout_time : (oppDirPilesSweep S lt piles srcOpt dst predTag).time =
      paOut.time + outLoop.time := by
    simp [oppDirPilesSweep, paOut, pilesArr, outLoop]
  dsimp only
  simp only [hout_ret, hout_time]
  refine ⟨houter.1, ?_, houter.2.2.1, ?_, ?_, ?_⟩
  · intro u hu hor
    exact houter.2.1 u hu fun p hp _ x hx heq => by
      have hp' : p < piles.size := by rw [← hpa.1]; exact hp
      rw [hpa.2.1 p hp'] at hx
      have := inRange_iff.mp (hpiles_range p hp') x hx
      omega
  · intro j h1 h2
    obtain ⟨p, hp, hmem⟩ := hmem_ex j h1 h2
    have hpA : p < pilesArr.size := by rw [hpa.1]; exact hp
    have hmemA : j ∈ (pilesArr[p]'hpA).toList := by rw [hpa.2.1 p hp]; exact hmem
    rcases houter.2.2.2.1 p hpA (Nat.zero_le _) j hmemA with
      hsame | ⟨q, hq, h, hh, hlt1, hlt2, hpos, hnew⟩
    · exact .inl hsame
    · have hq' : q < piles.size := by omega
      rw [hpa.2.1 q hq'] at hh
      have hhr := inRange_iff.mp (hpiles_range q hq') h hh
      exact .inr ⟨h, hhr.1, hlt1, hlt2, hpos, hnew⟩
  · intro j h1 h2 h hh1 hlt1 hlt2 hpos
    obtain ⟨p, hp, hmem_j⟩ := hmem_ex j h1 h2
    obtain ⟨q, hq, hmem_h⟩ := hmem_ex h hh1 (lt_trans (Fin.lt_def.mp hlt1) h2)
    have hpA : p < pilesArr.size := by rw [hpa.1]; exact hp
    have hqA : q < pilesArr.size := by rw [hpa.1]; exact hq
    have hmjA : j ∈ (pilesArr[p]'hpA).toList := by rw [hpa.2.1 p hp]; exact hmem_j
    have hmhA : h ∈ (pilesArr[q]'hqA).toList := by rw [hpa.2.1 q hq]; exact hmem_h
    exact houter.2.2.2.2.1 p hpA (Nat.zero_le _) j hmjA q hqA h hmhA hlt1 hlt2 hpos
  · have ht1 : paOut.time = (r - l) + piles.size := by rw [hpa.2.2, hflat_len]
    have ht2_raw : outLoop.time ≤ 3 * pilesArr.size * (pilesArr.toList.map Array.size).sum +
        12 * pilesArr.size * (pilesArr.toList.map Array.size).sum := by
      simpa [List.drop_zero, Nat.sub_zero] using houter.2.2.2.2.2
    have hsz_eq : pilesArr.size = piles.size := hpa.1
    have h3m : 3 * pilesArr.size * (pilesArr.toList.map Array.size).sum =
        3 * piles.size * (r - l) := by rw [hsz_eq, hsum_arr]
    have h12m : 12 * pilesArr.size * (pilesArr.toList.map Array.size).sum =
        12 * piles.size * (r - l) := by rw [hsz_eq, hsum_arr]
    have hmul : (15 * piles.size + 1) * (r - l) =
        3 * piles.size * (r - l) + 12 * piles.size * (r - l) + (r - l) := by
      rw [Nat.add_mul, Nat.one_mul]
      have : 15 * piles.size = 3 * piles.size + 12 * piles.size := by omega
      rw [this, Nat.add_mul]
    omega

end OppDirPilesSweep

end Papers.arxiv_1810_07422
