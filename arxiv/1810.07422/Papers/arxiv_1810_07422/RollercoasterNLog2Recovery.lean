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

public import Papers.arxiv_1810_07422.PatienceLIS
public import Papers.arxiv_1810_07422.RollercoasterNLog2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructing a Longest $k$-Rollercoaster in $O(n \log n)$ Additional Time (Section 5)

This module formalizes Section 5's second recovery algorithm (`main.tex:814-831`) of
Gawrychowski, Manea, and Serafin, "Fast and Longest Rollercoasters" (`arXiv:1810.07422`):
given the final DP and predecessor tables `st : NLog2State` computed by the $O(n \log^2 n)$
algorithm `computeRollercoasterNLog2`, we trace `Pred_inc` and `Pred_dec` backwards in $O(n)$
time to partition the optimal rollercoaster into run ranges `S[n_{t-1}:n_t]`, compute an LIS or
LDS on each range via Algorithm 1 (`patienceLISRange` and its order dual), and glue consecutive
runs into an explicit optimal $k$-rollercoaster in $O(n \log n)$ total additional time.

## Main definitions

* `Papers.arxiv_1810_07422.patienceLDSRange`: order-dual of `patienceLISRange` computing an
  optimal LDS on `S[l..r)`.
* `Papers.arxiv_1810_07422.recoverRollercoasterNLog2`: $O(n \log n)$-time recovery of a
  longest $k$-rollercoaster from `NLog2State`.
* `Papers.arxiv_1810_07422.findLongestRollercoasterNLog2`: combined $O(n \log^2 n)$ algorithm
  returning an explicit longest $k$-rollercoaster.

## Main results

* `Papers.arxiv_1810_07422.recoverRollercoasterNLog2_spec` (Section 5, `main.tex:814-831`):
  recovers an explicit `k`-rollercoaster of length `maxKRollercoasterLength k S` in
  `≤ 2 * n * (Nat.log 2 n + 10) + 3` additional ticks ($O(n \log n)$).
* `Papers.arxiv_1810_07422.findLongestRollercoasterNLog2_spec`: full $O(n \log^2 n)$
  construction theorem.
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib.Algorithms.Lean (TimeM)

section Helpers

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Order-dual of `patienceLISRange`: computes an optimal decreasing subsequence of `S[l..r)` in
`≤ (r - l) * (Nat.log 2 (r - l) + 7)` ticks. -/
def patienceLDSRange (S : Fin n → α) (l r : ℕ) (hr : r ≤ n) : TimeM ℕ (List (Fin n)) :=
  patienceLISRange (OrderDual.toDual ∘ S) l r hr

/-- Exact specification of `patienceLDSRange`. -/
theorem patienceLDSRange_spec {S : Fin n → α} (hS : Function.Injective S)
    {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ n) :
    let out := patienceLDSRange S l r hr
    InRange l r out.ret ∧
      IsDecSubseq S out.ret ∧
      out.ret.length = ldsRange S l r ∧
      out.time ≤ (r - l) * (Nat.log 2 (r - l) + 7) := by
  have hS' : Function.Injective (OrderDual.toDual ∘ S) := OrderDual.toDual.injective.comp hS
  have h := patienceLISRange_spec hS' hlr hr
  simpa only [patienceLDSRange, isDecSubseq_iff_dual, ldsRange_eq_lisRange_dual] using h

private theorem getElem_congr_rec {β : Type*} {l : List β} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- Explicit gluing of a `k`-rollercoaster ending decreasing (`A`) with an increasing run (`r`)
dropping `r.head` if it coincides with `A.getLast`. -/
private def glueTwoRuns (A r : List (Fin n)) : List (Fin n) :=
  match A.getLast?, r with
  | some a, b :: bs => if a = b then A ++ bs else A ++ (b :: bs)
  | _, _ => A ++ r

private theorem glueTwoRuns_spec_inc {k i x : ℕ} {S : Fin n → α} (hk : 2 ≤ k)
    (hS : Function.Injective S) (hix : i < x)
    {A r : List (Fin n)}
    (hA_rg : InRange 0 (i + 1) A) (hA_rc : IsKRollercoasterSubseq k S A)
    (hA_dec : EndsDec (A.map S))
    (hr_rg : InRange i x r) (hr_inc : IsIncSubseq S r) (hr_len : k ≤ r.length) :
    InRange 0 x (glueTwoRuns A r) ∧
      IsKRollercoasterSubseq k S (glueTwoRuns A r) ∧
      EndsInc ((glueTwoRuns A r).map S) ∧
      A.length + r.length - 1 ≤ (glueTwoRuns A r).length := by
  obtain ⟨hAlen, hAdec⟩ := endsDec_iff.mp hA_dec
  simp only [List.length_map] at hAlen
  have hrlen : 2 ≤ r.length := le_trans hk hr_len
  have hA_ne : A ≠ [] := by intro h; simp [h] at hAlen
  have hr_ne : r ≠ [] := by intro h; simp [h] at hrlen
  have hAlast_lt : A.length - 1 < A.length := by omega
  have hr0_lt : 0 < r.length := by omega
  have hgetLast : A.getLast? = some (A[A.length - 1]'hAlast_lt) := by
    rw [List.getLast?_eq_some_getLast hA_ne, List.getLast_eq_getElem]
  have hglue_eq : glueTwoRuns A r =
      if A[A.length - 1]'hAlast_lt = r[0]'hr0_lt then A ++ r.tail else A ++ r := by
    revert hr0_lt
    rcases List.exists_cons_of_ne_nil hr_ne with ⟨b, bs, rfl⟩
    intro _
    unfold glueTwoRuns; rw [hgetLast]; rfl
  rw [hglue_eq]
  have hA_rc' := isKRollercoasterSubseq_iff.mp hA_rc
  have hr_rc : IsKRollercoaster k (r.map S) :=
    isKRollercoaster_of_strictInc hr_inc.pairwise_lt_map (by simpa using hr_len)
  have hr_start : StartsInc (r.map S) := startsInc_iff.mpr <| by
    refine ⟨by simpa using hrlen, ?_⟩
    rw [List.getElem_map, List.getElem_map]
    exact ((List.pairwise_iff_getElem.mp (isIncSubseq_iff.mp hr_inc))
      0 1 (by omega) (by omega) (by omega)).2
  have hr_end_val : S (r[r.length - 2]'(by omega)) < S (r[r.length - 1]'(by omega)) :=
    ((List.pairwise_iff_getElem.mp (isIncSubseq_iff.mp hr_inc)) (r.length - 2) (r.length - 1)
      (by omega) (by omega) (by omega)).2
  have hA_le_r : ∀ u ∈ A, ∀ v ∈ r, u ≤ v := by
    intro u hu v hv
    have h1 := (inRange_iff.mp hA_rg u hu).2
    have h2 := (inRange_iff.mp hr_rg v hv).1
    exact Fin.le_iff_val_le_val.mpr (by omega)
  split_ifs with hEq
  · refine ⟨?_, ?_, ?_, by simp; omega⟩
    · rw [inRange_iff]; intro u hu
      rcases List.mem_append.mp hu with huA | hur
      · exact ⟨Nat.zero_le _, lt_of_lt_of_le (inRange_iff.mp hA_rg u huA).2 (by omega)⟩
      · exact ⟨Nat.zero_le _, (inRange_iff.mp hr_rg u (List.mem_of_mem_tail hur)).2⟩
    · refine isKRollercoasterSubseq_iff.mpr ⟨?_, ?_⟩
      · rw [isSubseqIdx_iff, List.pairwise_append]
        refine ⟨isSubseqIdx_iff.mp hA_rc'.1, (isSubseqIdx_iff.mp hr_inc.isSubseqIdx).tail,
          fun u hu v hv => ?_⟩
        have hv_gt : r[0]'hr0_lt < v := by
          obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hv
          simp only [List.length_tail] at ht
          rw [List.getElem_tail]
          exact (List.pairwise_iff_getElem.mp (isSubseqIdx_iff.mp hr_inc.isSubseqIdx))
            0 (t + 1) hr0_lt (by omega) (by omega)
        exact lt_of_le_of_lt (hA_le_r u hu (r[0]'hr0_lt) (List.getElem_mem hr0_lt)) hv_gt
      · rw [List.map_append, List.map_tail]
        exact glue_shared_endsDec_startsInc (hA_rc'.1.adjDistinct_map hS)
          (hr_inc.isSubseqIdx.adjDistinct_map hS) hA_rc'.2 hr_rc
          (endsDec_iff.mpr ⟨by simpa using hAlen, hAdec⟩) hr_start (by simpa using congrArg S hEq)
    · rw [endsInc_iff]
      have hlenC : ((A ++ r.tail).map S).length = A.length + (r.length - 1) := by simp
      refine ⟨by omega, ?_⟩
      rw [List.getElem_map, List.getElem_map]
      by_cases hr2 : r.length = 2
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
          List.getElem_tail]
        rw [getElem_congr_rec (by omega) hAlast_lt (by omega), hEq,
          getElem_congr_rec (by omega) (by omega) (show 0 = r.length - 2 by omega),
          getElem_congr_rec (by omega) (by omega)
            (show ((A ++ r.tail).map S).length - 1 - A.length + 1 = r.length - 1 by omega)]
        exact hr_end_val
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
          List.getElem_tail, List.getElem_tail]
        rw [getElem_congr_rec (by omega) (by omega)
            (show ((A ++ r.tail).map S).length - 2 - A.length + 1 = r.length - 2 by omega),
          getElem_congr_rec (by omega) (by omega)
            (show ((A ++ r.tail).map S).length - 1 - A.length + 1 = r.length - 1 by omega)]
        exact hr_end_val
  · have hA_lt_r : ∀ u ∈ A, ∀ v ∈ r, u < v := by
      intro u hu v hv
      have hle := hA_le_r u hu v hv
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact hlt
      · exfalso
        have hu_le : u ≤ A[A.length - 1]'hAlast_lt := by
          obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hu
          rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hp) with rfl | hlt
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_iff_getElem.mp (isSubseqIdx_iff.mp hA_rc'.1))
              p (A.length - 1) hp hAlast_lt hlt)
        have hr0_le : r[0]'hr0_lt ≤ u := by
          obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hv
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_iff_getElem.mp
              (isSubseqIdx_iff.mp hr_inc.isSubseqIdx)) 0 q hr0_lt hq hpos)
        have hlast_le := hA_le_r _ (List.getElem_mem hAlast_lt) _ (List.getElem_mem hr0_lt)
        exact hEq (le_antisymm hlast_le (le_trans hr0_le hu_le))
    refine ⟨?_, ?_, ?_, by simp⟩
    · rw [inRange_iff]; intro u hu
      rcases List.mem_append.mp hu with huA | hur
      · exact ⟨Nat.zero_le _, lt_of_lt_of_le (inRange_iff.mp hA_rg u huA).2 (by omega)⟩
      · exact ⟨Nat.zero_le _, (inRange_iff.mp hr_rg u hur).2⟩
    · refine isKRollercoasterSubseq_iff.mpr ⟨?_, ?_⟩
      · rw [isSubseqIdx_iff, List.pairwise_append]
        exact ⟨isSubseqIdx_iff.mp hA_rc'.1, isSubseqIdx_iff.mp hr_inc.isSubseqIdx, hA_lt_r⟩
      · rw [List.map_append]
        exact glue_disjoint_endsDec_startsInc (hA_rc'.1.adjDistinct_map hS)
          (hr_inc.isSubseqIdx.adjDistinct_map hS) hA_rc'.2 hr_rc
          (endsDec_iff.mpr ⟨by simpa using hAlen, hAdec⟩) hr_start
          (by simpa using fun h => hEq (hS h))
    · rw [endsInc_iff]
      have hlenC : ((A ++ r).map S).length = A.length + r.length := by simp
      refine ⟨by omega, ?_⟩
      rw [List.getElem_map, List.getElem_map,
        List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      rw [getElem_congr_rec (by omega) (by omega)
          (show ((A ++ r).map S).length - 2 - A.length = r.length - 2 by omega),
        getElem_congr_rec (by omega) (by omega)
          (show ((A ++ r).map S).length - 1 - A.length = r.length - 1 by omega)]
      exact hr_end_val

private theorem glueTwoRuns_spec_dec {k i x : ℕ} {S : Fin n → α} (hk : 2 ≤ k)
    (hS : Function.Injective S) (hix : i < x)
    {A r : List (Fin n)}
    (hA_rg : InRange 0 (i + 1) A) (hA_rc : IsKRollercoasterSubseq k S A)
    (hA_inc : EndsInc (A.map S))
    (hr_rg : InRange i x r) (hr_dec : IsDecSubseq S r) (hr_len : k ≤ r.length) :
    InRange 0 x (glueTwoRuns A r) ∧
      IsKRollercoasterSubseq k S (glueTwoRuns A r) ∧
      EndsDec ((glueTwoRuns A r).map S) ∧
      A.length + r.length - 1 ≤ (glueTwoRuns A r).length := by
  have hS' : Function.Injective (OrderDual.toDual ∘ S) := OrderDual.toDual.injective.comp hS
  have hA_rc_p := isKRollercoasterSubseq_iff.mp hA_rc
  have hA_rc' : IsKRollercoasterSubseq k (OrderDual.toDual ∘ S) A :=
    isKRollercoasterSubseq_iff.mpr
      ⟨hA_rc_p.1, by rw [← List.map_map]; exact isKRollercoaster_map_toDual_iff.mpr hA_rc_p.2⟩
  have hA_dec' : EndsDec (A.map (OrderDual.toDual ∘ S)) := by
    rw [← List.map_map]; exact endsDec_map_toDual_iff.mpr hA_inc
  obtain ⟨hCr, hCrc, hCinc, hClen⟩ := glueTwoRuns_spec_inc hk hS' hix hA_rg hA_rc' hA_dec'
    hr_rg (isDecSubseq_iff_dual.mp hr_dec) hr_len
  have hCrc_p := isKRollercoasterSubseq_iff.mp hCrc
  refine ⟨hCr, isKRollercoasterSubseq_iff.mpr ⟨hCrc_p.1, ?_⟩, ?_, hClen⟩
  · exact isKRollercoaster_map_toDual_iff.mp (by rw [List.map_map]; exact hCrc_p.2)
  · exact endsInc_map_toDual_iff.mp (by rw [List.map_map]; exact hCinc)

private def pushListToArr {β : Type*} (acc : Array β) (xs : List β) : TimeM ℕ (Array β) :=
  match xs with
  | [] => pure acc
  | y :: ys => do
    TimeM.tick 1
    pushListToArr (acc.push y) ys

private theorem pushListToArr_spec {β : Type*} (xs : List β) :
    ∀ acc : Array β,
      (pushListToArr acc xs).ret.toList = acc.toList ++ xs ∧
      (pushListToArr acc xs).time = xs.length := by
  induction xs with
  | nil => intro acc; simp [pushListToArr]
  | cons y ys ih =>
    intro acc
    have h := ih (acc.push y)
    simp only [pushListToArr, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    refine ⟨?_, by omega⟩
    rw [h.1, Array.toList_push, List.append_assoc, List.singleton_append]

end Helpers

section Recovery

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- A single run segment `(lo, hi, isInc)` specifying an LIS (`isInc = true`) or LDS
(`isInc = false`) on `S[lo..hi)`. -/
private structure RunSeg where
  lo : ℕ
  hi : ℕ
  isInc : Bool

/-- Trace `st.predInc` / `st.predDec` backwards from `(x, isInc)` to collect run segments in
left-to-right order in `≤ x` ticks. -/
private def tracePredLoop (st : NLog2State) (x : ℕ) (isInc : Bool)
    (acc : List RunSeg) : TimeM ℕ (List RunSeg) := do
  TimeM.tick 1
  let pred : Option ℕ :=
    if isInc then (st.predInc[x]?).join else (st.predDec[x]?).join
  match pred with
  | none => return (⟨0, x, isInc⟩ :: acc)
  | some p =>
    if hlt : p < x then
      tracePredLoop st p (!isInc) (⟨p - 1, x, isInc⟩ :: acc)
    else
      return (⟨0, x, isInc⟩ :: acc)
termination_by x

private def segRangeSum : List RunSeg → ℕ
  | [] => 0
  | s :: rest => (s.hi - s.lo) + segRangeSum rest

/-- Step-wise validity of a segment list `segs` starting from prefix `(prevHi, prevDir)` (when
`prevHi > 0`) or from scratch (`prevHi = 0`), reaching target `(endHi, endDir)`. -/
private def SegSuffixValid (k : ℕ) (S : Fin n → α) :
    ℕ → Bool → List RunSeg → ℕ → Bool → Prop
  | prevHi, prevDir, [], endHi, endDir => prevHi = endHi ∧ prevDir = endDir ∧ 1 ≤ prevHi
  | prevHi, prevDir, s :: rest, endHi, endDir =>
    s.hi ≤ n ∧
    (if prevHi = 0 then
      s.lo = 0 ∧ 1 ≤ s.hi ∧
      (if s.isInc then k ≤ lisRange S 0 s.hi ∧ incLen k S s.hi = lisRange S 0 s.hi
       else k ≤ ldsRange S 0 s.hi ∧ decLen k S s.hi = ldsRange S 0 s.hi)
    else
      1 ≤ prevHi ∧ prevHi < s.hi ∧ s.lo = prevHi - 1 ∧ s.isInc = !prevDir ∧
      (if s.isInc then
        0 < decLen k S prevHi ∧ k ≤ lisRange S (prevHi - 1) s.hi ∧
        incLen k S s.hi = decLen k S prevHi + lisRange S (prevHi - 1) s.hi - 1
      else
        0 < incLen k S prevHi ∧ k ≤ ldsRange S (prevHi - 1) s.hi ∧
        decLen k S s.hi = incLen k S prevHi + ldsRange S (prevHi - 1) s.hi - 1)) ∧
    SegSuffixValid k S s.hi s.isInc rest endHi endDir

private theorem tracePredLoop_spec {k : ℕ} {S : Fin n → α} {st : NLog2State} {hsz : st.Sized n}
    (hincF : ∀ x (hx : x ≤ n), 1 ≤ x → PredIncFinal k S st hsz x hx)
    (hdecF : ∀ x (hx : x ≤ n), 1 ≤ x → PredDecFinal k S st hsz x hx) :
    ∀ (x : ℕ), 1 ≤ x → x ≤ n → ∀ (isInc : Bool) (acc : List RunSeg)
      (endHi : ℕ) (endDir : Bool),
      (if isInc then 0 < incLen k S x else 0 < decLen k S x) →
      SegSuffixValid k S x isInc acc endHi endDir →
      let out := tracePredLoop st x isInc acc
      SegSuffixValid k S 0 false out.ret endHi endDir ∧
        segRangeSum out.ret ≤ (2 * x - 1) + segRangeSum acc ∧
        out.time ≤ x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx1 hxn isInc acc endHi endDir hpos hacc
    cases isInc with
    | true =>
      simp only [↓reduceIte] at hpos
      have hf := hincF x hxn hx1
      have hidx : x < st.predInc.size := by rw [hsz.predInc_sz]; omega
      have hjoin : (st.predInc[x]?).join = st.predInc[x]'hidx := by
        rw [Array.getElem?_eq_getElem hidx]; rfl
      cases hp : st.predInc[x]'hidx with
      | none =>
        have hret : (tracePredLoop st x true acc).ret = ⟨0, x, true⟩ :: acc := by
          rw [tracePredLoop.eq_def]; simp [hjoin, hp]
        have htime : (tracePredLoop st x true acc).time = 1 := by
          rw [tracePredLoop.eq_def]; simp [hjoin, hp]
        dsimp only; rw [hret, htime]
        have hs := hf.pred_spec; rw [hp] at hs
        have hsingle_eq : incLen k S x = incSingle k S x := hf.inc_eq.symm.trans hs
        have hklis : k ≤ lisRange S 0 x := by
          by_contra hlt
          have h0 := incSingle_of_lt (k := k) (S := S) (x := x) (Nat.lt_of_not_ge hlt)
          omega
        have hlen_eq : incLen k S x = lisRange S 0 x :=
          hsingle_eq.trans (incSingle_of_ge hklis)
        refine ⟨⟨hxn, ?_, hacc⟩, ?_, by omega⟩
        · simp [hx1, hklis, hlen_eq]
        · simp [segRangeSum]; omega
      | some p =>
        have hs := hf.pred_spec; rw [hp] at hs
        obtain ⟨hp1, hpx, hklis, hdec_pos, hlen_eq⟩ := hs
        have hinc_eq : incLen k S x = decLen k S p + lisRange S (p - 1) x - 1 :=
          hf.inc_eq.symm.trans hlen_eq
        have hacc' : SegSuffixValid k S p false (⟨p - 1, x, true⟩ :: acc) endHi endDir := by
          refine ⟨hxn, ?_, hacc⟩
          have hpne : p ≠ 0 := by omega
          simp [hpne, hp1, hpx, hdec_pos, hklis, hinc_eq]
        have hrec := ih p hpx hp1 (by omega) false (⟨p - 1, x, true⟩ :: acc) endHi endDir
          (by simpa using hdec_pos) hacc'
        have hret : (tracePredLoop st x true acc).ret =
            (tracePredLoop st p false (⟨p - 1, x, true⟩ :: acc)).ret := by
          rw [tracePredLoop.eq_def]; simp [hjoin, hp, hpx]
        have htime : (tracePredLoop st x true acc).time =
            1 + (tracePredLoop st p false (⟨p - 1, x, true⟩ :: acc)).time := by
          rw [tracePredLoop.eq_def]; simp [hjoin, hp, hpx]
        dsimp only; rw [hret, htime]
        refine ⟨hrec.1, ?_, by have := hrec.2.2; omega⟩
        have hsum := hrec.2.1
        simp only [segRangeSum] at hsum
        omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hpos
      have hf := hdecF x hxn hx1
      have hidx : x < st.predDec.size := by rw [hsz.predDec_sz]; omega
      have hjoin : (st.predDec[x]?).join = st.predDec[x]'hidx := by
        rw [Array.getElem?_eq_getElem hidx]; rfl
      cases hp : st.predDec[x]'hidx with
      | none =>
        have hret : (tracePredLoop st x false acc).ret = ⟨0, x, false⟩ :: acc := by
          rw [tracePredLoop.eq_def]; simp [hjoin, hp]
        have htime : (tracePredLoop st x false acc).time = 1 := by
          rw [tracePredLoop.eq_def]; simp [hjoin, hp]
        dsimp only; rw [hret, htime]
        have hs := hf.pred_spec; rw [hp] at hs
        have hsingle_eq : decLen k S x = decSingle k S x := hf.dec_eq.symm.trans hs
        have hklds : k ≤ ldsRange S 0 x := by
          by_contra hlt
          have h0 := decSingle_of_lt (k := k) (S := S) (x := x) (Nat.lt_of_not_ge hlt)
          omega
        have hlen_eq : decLen k S x = ldsRange S 0 x :=
          hsingle_eq.trans (decSingle_of_ge hklds)
        refine ⟨⟨hxn, ?_, hacc⟩, ?_, by omega⟩
        · simp [hx1, hklds, hlen_eq]
        · simp [segRangeSum]; omega
      | some p =>
        have hs := hf.pred_spec; rw [hp] at hs
        obtain ⟨hp1, hpx, hklds, hinc_pos, hlen_eq⟩ := hs
        have hdec_eq : decLen k S x = incLen k S p + ldsRange S (p - 1) x - 1 :=
          hf.dec_eq.symm.trans hlen_eq
        have hacc' : SegSuffixValid k S p true (⟨p - 1, x, false⟩ :: acc) endHi endDir := by
          refine ⟨hxn, ?_, hacc⟩
          have hpne : p ≠ 0 := by omega
          simp [hpne, hp1, hpx, hinc_pos, hklds, hdec_eq]
        have hrec := ih p hpx hp1 (by omega) true (⟨p - 1, x, false⟩ :: acc) endHi endDir
          (by simpa using hinc_pos) hacc'
        have hret : (tracePredLoop st x false acc).ret =
            (tracePredLoop st p true (⟨p - 1, x, false⟩ :: acc)).ret := by
          rw [tracePredLoop.eq_def]; simp [hjoin, hp, hpx]
        have htime : (tracePredLoop st x false acc).time =
            1 + (tracePredLoop st p true (⟨p - 1, x, false⟩ :: acc)).time := by
          rw [tracePredLoop.eq_def]; simp [hjoin, hp, hpx]
        dsimp only; rw [hret, htime]
        refine ⟨hrec.1, ?_, by have := hrec.2.2; omega⟩
        have hsum := hrec.2.1
        simp only [segRangeSum] at hsum
        omega

/-- Build and glue all runs in `segs` left-to-right onto `acc : Array (Fin n)`. -/
private def buildRunsLoop (S : Fin n → α) (segs : List RunSeg) (acc : Array (Fin n)) :
    TimeM ℕ (Array (Fin n)) :=
  match segs with
  | [] => pure acc
  | s :: rest =>
    if h : s.lo ≤ s.hi ∧ s.hi ≤ n then do
      let r ← if s.isInc then patienceLISRange S s.lo s.hi h.2
              else patienceLDSRange S s.lo s.hi h.2
      TimeM.tick 1
      let toPush :=
        match acc.back?, r with
        | some a, b :: bs => if a = b then bs else b :: bs
        | _, _ => r
      let acc' ← pushListToArr acc toPush
      buildRunsLoop S rest acc'
    else
      pure acc

private theorem array_back?_eq_toList_getLast? {β : Type*} (a : Array β) :
    a.back? = a.toList.getLast? := by
  rw [Array.back?, List.getLast?_eq_getElem?, ← Array.getElem?_toList, Array.length_toList]

private theorem buildRunsLoop_spec {k : ℕ} {S : Fin n → α} (hk : 2 ≤ k)
    (hS : Function.Injective S) (segs : List RunSeg) :
    ∀ (prevHi : ℕ) (prevDir : Bool) (endHi : ℕ) (endDir : Bool) (acc : Array (Fin n)),
      SegSuffixValid k S prevHi prevDir segs endHi endDir →
      (prevHi = 0 → acc.toList = []) →
      (1 ≤ prevHi →
        InRange 0 prevHi acc.toList ∧
        IsKRollercoasterSubseq k S acc.toList ∧
        (if prevDir then EndsInc (acc.toList.map S) ∧ acc.toList.length = incLen k S prevHi
         else EndsDec (acc.toList.map S) ∧ acc.toList.length = decLen k S prevHi)) →
      let out := buildRunsLoop S segs acc
      InRange 0 endHi out.ret.toList ∧
        IsKRollercoasterSubseq k S out.ret.toList ∧
        (if endDir then EndsInc (out.ret.toList.map S) ∧ out.ret.toList.length = incLen k S endHi
         else EndsDec (out.ret.toList.map S) ∧ out.ret.toList.length = decLen k S endHi) ∧
        out.time ≤ segRangeSum segs * (Nat.log 2 n + 9) := by
  induction segs with
  | nil =>
    intro prevHi prevDir endHi endDir acc hval _ hacc1
    obtain ⟨rfl, rfl, hp1⟩ := hval
    obtain ⟨hrg, hrc, hend⟩ := hacc1 hp1
    simp only [buildRunsLoop, segRangeSum, TimeM.ret_pure, TimeM.time_pure, zero_mul, le_refl,
      and_true]
    exact ⟨hrg, hrc, hend⟩
  | cons s rest ih =>
    intro prevHi prevDir endHi endDir acc hval hacc0 hacc1
    obtain ⟨hhi_n, hstep, hrest⟩ := hval
    have hlo_hi : s.lo ≤ s.hi := by
      split_ifs at hstep with hp0 <;> omega
    have hh : s.lo ≤ s.hi ∧ s.hi ≤ n := ⟨hlo_hi, hhi_n⟩
    let rOut : TimeM ℕ (List (Fin n)) :=
      if s.isInc then patienceLISRange S s.lo s.hi hh.2
      else patienceLDSRange S s.lo s.hi hh.2
    let toPush : List (Fin n) :=
      match acc.back?, rOut.ret with
      | some a, b :: bs => if a = b then bs else b :: bs
      | _, _ => rOut.ret
    let pOut := pushListToArr acc toPush
    have hpSpec := pushListToArr_spec toPush acc
    have hglue_list : pOut.ret.toList = glueTwoRuns acc.toList rOut.ret := by
      rw [hpSpec.1]
      unfold glueTwoRuns
      rw [← array_back?_eq_toList_getLast?]
      dsimp only [toPush]
      generalize acc.back? = mb
      generalize rOut.ret = mr
      cases mb with
      | none => rfl
      | some a =>
        cases mr with
        | nil => rfl
        | cons b bs =>
          dsimp only
          split_ifs <;> rfl
    have htoPush_le : toPush.length ≤ rOut.ret.length := by
      dsimp only [toPush]
      generalize acc.back? = mb
      generalize rOut.ret = mr
      cases mb with
      | none => exact le_rfl
      | some a =>
        cases mr with
        | nil => exact le_rfl
        | cons b bs =>
          dsimp only
          split_ifs <;> simp
    -- Analyze the glued prefix `pOut.ret.toList` and time of this step:
    have hstep_ok :
        1 ≤ s.hi ∧
        InRange 0 s.hi pOut.ret.toList ∧
        IsKRollercoasterSubseq k S pOut.ret.toList ∧
        (if s.isInc then EndsInc (pOut.ret.toList.map S) ∧ pOut.ret.toList.length = incLen k S s.hi
         else EndsDec (pOut.ret.toList.map S) ∧ pOut.ret.toList.length = decLen k S s.hi) ∧
        rOut.time + 1 + pOut.time ≤ (s.hi - s.lo) * (Nat.log 2 n + 9) := by
      have hlog_mono : Nat.log 2 (s.hi - s.lo) ≤ Nat.log 2 n :=
        Nat.log_mono_right (by omega)
      by_cases hp0 : prevHi = 0
      · simp only [hp0, ↓reduceIte] at hstep
        obtain ⟨hlo0, hhi1, hdir⟩ := hstep
        have hacc_nil : acc.toList = [] := hacc0 hp0
        have hgl_nil : glueTwoRuns acc.toList rOut.ret = rOut.ret := by
          simp [glueTwoRuns, hacc_nil]
        rw [hglue_list, hgl_nil]
        cases hsdir : s.isInc with
        | true =>
          simp only [hsdir, ↓reduceIte] at hdir ⊢
          have hr := patienceLISRange_spec hS hlo_hi hhi_n
          have hr_eq : rOut = patienceLISRange S s.lo s.hi hh.2 := by simp [rOut, hsdir]
          rw [hr_eq]
          have hrg0 : InRange 0 s.hi (patienceLISRange S s.lo s.hi hh.2).ret := by
            simpa [hlo0] using hr.1
          have hlen_r : (patienceLISRange S s.lo s.hi hh.2).ret.length = lisRange S 0 s.hi := by
            simpa [hlo0] using hr.2.2.1
          have hklis : k ≤ (patienceLISRange S s.lo s.hi hh.2).ret.length := by omega
          have hrc : IsKRollercoasterSubseq k S (patienceLISRange S s.lo s.hi hh.2).ret :=
            isKRollercoasterSubseq_iff.mpr
              ⟨hr.2.1.isSubseqIdx,
                isKRollercoaster_of_strictInc hr.2.1.pairwise_lt_map (by simpa using hklis)⟩
          have hends : EndsInc ((patienceLISRange S s.lo s.hi hh.2).ret.map S) :=
            endsInc_iff.mpr <| by
              refine ⟨by simp; omega, ?_⟩
              rw [List.getElem_map, List.getElem_map]
              simp only [List.length_map]
              exact ((List.pairwise_iff_getElem.mp (isIncSubseq_iff.mp hr.2.1)) _ _
                (by omega) (by omega) (by omega)).2
          have hlen_le_sub : (patienceLISRange S s.lo s.hi hh.2).ret.length ≤ s.hi - s.lo := by
            rw [hr.2.2.1]; exact lisRange_le_sub S s.lo s.hi
          have hsub_ge : 1 ≤ s.hi - s.lo := by omega
          have hpt : pOut.time ≤ s.hi - s.lo := by
            rw [hpSpec.2]; exact le_trans htoPush_le (by rw [hr_eq]; exact hlen_le_sub)
          have hrt : (patienceLISRange S s.lo s.hi hh.2).time ≤
              (s.hi - s.lo) * (Nat.log 2 n + 7) :=
            le_trans hr.2.2.2 (Nat.mul_le_mul_left _ (by omega))
          refine ⟨hhi1, hrg0, hrc, ⟨hends, by omega⟩, ?_⟩
          have hmul : (s.hi - s.lo) * (Nat.log 2 n + 9) =
              (s.hi - s.lo) * (Nat.log 2 n + 7) + 2 * (s.hi - s.lo) := by ring
          omega
        | false =>
          simp only [hsdir, Bool.false_eq_true, ↓reduceIte] at hdir ⊢
          have hr := patienceLDSRange_spec hS hlo_hi hhi_n
          have hr_eq : rOut = patienceLDSRange S s.lo s.hi hh.2 := by simp [rOut, hsdir]
          rw [hr_eq]
          have hrg0 : InRange 0 s.hi (patienceLDSRange S s.lo s.hi hh.2).ret := by
            simpa [hlo0] using hr.1
          have hlen_r : (patienceLDSRange S s.lo s.hi hh.2).ret.length = ldsRange S 0 s.hi := by
            simpa [hlo0] using hr.2.2.1
          have hklds : k ≤ (patienceLDSRange S s.lo s.hi hh.2).ret.length := by omega
          have hrc : IsKRollercoasterSubseq k S (patienceLDSRange S s.lo s.hi hh.2).ret :=
            isKRollercoasterSubseq_iff.mpr
              ⟨hr.2.1.isSubseqIdx,
                isKRollercoaster_of_strictDec hr.2.1.pairwise_gt_map (by simpa using hklds)⟩
          have hends : EndsDec ((patienceLDSRange S s.lo s.hi hh.2).ret.map S) :=
            endsDec_iff.mpr <| by
              refine ⟨by simp; omega, ?_⟩
              rw [List.getElem_map, List.getElem_map]
              simp only [List.length_map]
              exact ((List.pairwise_iff_getElem.mp (isDecSubseq_iff.mp hr.2.1)) _ _
                (by omega) (by omega) (by omega)).2
          have hlen_le_sub : (patienceLDSRange S s.lo s.hi hh.2).ret.length ≤ s.hi - s.lo := by
            rw [hr.2.2.1, ldsRange_eq_lisRange_dual]; exact lisRange_le_sub _ s.lo s.hi
          have hsub_ge : 1 ≤ s.hi - s.lo := by omega
          have hpt : pOut.time ≤ s.hi - s.lo := by
            rw [hpSpec.2]; exact le_trans htoPush_le (by rw [hr_eq]; exact hlen_le_sub)
          have hrt : (patienceLDSRange S s.lo s.hi hh.2).time ≤
              (s.hi - s.lo) * (Nat.log 2 n + 7) :=
            le_trans hr.2.2.2 (Nat.mul_le_mul_left _ (by omega))
          refine ⟨hhi1, hrg0, hrc, ⟨hends, by omega⟩, ?_⟩
          have hmul : (s.hi - s.lo) * (Nat.log 2 n + 9) =
              (s.hi - s.lo) * (Nat.log 2 n + 7) + 2 * (s.hi - s.lo) := by ring
          omega
      · simp only [hp0, ↓reduceIte] at hstep
        obtain ⟨hp1, hplt, hlo_eq, hdir_opp, hdir⟩ := hstep
        obtain ⟨hA_rg, hA_rc, hA_end⟩ := hacc1 hp1
        have hsub1 : (prevHi - 1) + 1 = prevHi := by omega
        rw [hglue_list]
        cases hsdir : s.isInc with
        | true =>
          have hpd : prevDir = false := by cases prevDir <;> simp_all
          simp only [hsdir, ↓reduceIte] at hdir ⊢
          simp only [hpd, Bool.false_eq_true, ↓reduceIte] at hA_end
          have hr := patienceLISRange_spec hS hlo_hi hhi_n
          have hr_eq : rOut = patienceLISRange S s.lo s.hi hh.2 := by simp [rOut, hsdir]
          rw [hr_eq]
          have hgl := glueTwoRuns_spec_inc hk hS (by omega : prevHi - 1 < s.hi)
            (hsub1.symm ▸ hA_rg) hA_rc hA_end.1 (hlo_eq ▸ hr.1) hr.2.1
            (by rw [hr.2.2.1, hlo_eq]; exact hdir.2.1)
          have hle_opt := length_le_incLen hgl.1 hgl.2.1 hgl.2.2.1
          have hlen_eq : (glueTwoRuns acc.toList (patienceLISRange S s.lo s.hi hh.2).ret).length =
              incLen k S s.hi := by
            have h1 := hA_end.2
            have h2 : (patienceLISRange S s.lo s.hi hh.2).ret.length =
                lisRange S (prevHi - 1) s.hi := hr.2.2.1.trans (by rw [hlo_eq])
            have h3 := hgl.2.2.2
            have h4 := hdir.2.2
            omega
          have hlen_le_sub : (patienceLISRange S s.lo s.hi hh.2).ret.length ≤ s.hi - s.lo := by
            rw [hr.2.2.1]; exact lisRange_le_sub S s.lo s.hi
          have hsub_ge : 1 ≤ s.hi - s.lo := by omega
          have hpt : pOut.time ≤ s.hi - s.lo := by
            rw [hpSpec.2]; exact le_trans htoPush_le (by rw [hr_eq]; exact hlen_le_sub)
          have hrt : (patienceLISRange S s.lo s.hi hh.2).time ≤
              (s.hi - s.lo) * (Nat.log 2 n + 7) :=
            le_trans hr.2.2.2 (Nat.mul_le_mul_left _ (by omega))
          refine ⟨by omega, hgl.1, hgl.2.1, ⟨hgl.2.2.1, hlen_eq⟩, ?_⟩
          have hmul : (s.hi - s.lo) * (Nat.log 2 n + 9) =
              (s.hi - s.lo) * (Nat.log 2 n + 7) + 2 * (s.hi - s.lo) := by ring
          omega
        | false =>
          have hpd : prevDir = true := by cases prevDir <;> simp_all
          simp only [hsdir, Bool.false_eq_true, ↓reduceIte] at hdir ⊢
          simp only [hpd, ↓reduceIte] at hA_end
          have hr := patienceLDSRange_spec hS hlo_hi hhi_n
          have hr_eq : rOut = patienceLDSRange S s.lo s.hi hh.2 := by simp [rOut, hsdir]
          rw [hr_eq]
          have hgl := glueTwoRuns_spec_dec hk hS (by omega : prevHi - 1 < s.hi)
            (hsub1.symm ▸ hA_rg) hA_rc hA_end.1 (hlo_eq ▸ hr.1) hr.2.1
            (by rw [hr.2.2.1, hlo_eq]; exact hdir.2.1)
          have hle_opt := length_le_decLen hgl.1 hgl.2.1 hgl.2.2.1
          have hlen_eq : (glueTwoRuns acc.toList (patienceLDSRange S s.lo s.hi hh.2).ret).length =
              decLen k S s.hi := by
            have h1 := hA_end.2
            have h2 : (patienceLDSRange S s.lo s.hi hh.2).ret.length =
                ldsRange S (prevHi - 1) s.hi := hr.2.2.1.trans (by rw [hlo_eq])
            have h3 := hgl.2.2.2
            have h4 := hdir.2.2
            omega
          have hlen_le_sub : (patienceLDSRange S s.lo s.hi hh.2).ret.length ≤ s.hi - s.lo := by
            rw [hr.2.2.1, ldsRange_eq_lisRange_dual]; exact lisRange_le_sub _ s.lo s.hi
          have hsub_ge : 1 ≤ s.hi - s.lo := by omega
          have hpt : pOut.time ≤ s.hi - s.lo := by
            rw [hpSpec.2]; exact le_trans htoPush_le (by rw [hr_eq]; exact hlen_le_sub)
          have hrt : (patienceLDSRange S s.lo s.hi hh.2).time ≤
              (s.hi - s.lo) * (Nat.log 2 n + 7) :=
            le_trans hr.2.2.2 (Nat.mul_le_mul_left _ (by omega))
          refine ⟨by omega, hgl.1, hgl.2.1, ⟨hgl.2.2.1, hlen_eq⟩, ?_⟩
          have hmul : (s.hi - s.lo) * (Nat.log 2 n + 9) =
              (s.hi - s.lo) * (Nat.log 2 n + 7) + 2 * (s.hi - s.lo) := by ring
          omega
    have hrec := ih s.hi s.isInc endHi endDir pOut.ret hrest (by omega)
      (fun _ => ⟨hstep_ok.2.1, hstep_ok.2.2.1, hstep_ok.2.2.2.1⟩)
    have hret : (buildRunsLoop S (s :: rest) acc).ret = (buildRunsLoop S rest pOut.ret).ret := by
      cases hsdir : s.isInc <;> simp [buildRunsLoop, hh, rOut, toPush, pOut, hsdir]
    have htime : (buildRunsLoop S (s :: rest) acc).time =
        rOut.time + (1 + (pOut.time + (buildRunsLoop S rest pOut.ret).time)) := by
      cases hsdir : s.isInc <;> simp [buildRunsLoop, hh, rOut, toPush, pOut, hsdir]
    dsimp only; rw [hret, htime]
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_⟩
    simp only [segRangeSum, Nat.add_mul]
    have h1 := hstep_ok.2.2.2.2
    have h2 := hrec.2.2.2
    omega

/-- **Section 5 Recovery Algorithm** (`main.tex:814-831`):
given `st : NLog2State` computed by `computeRollercoasterNLog2`, reconstructs an explicit longest
`k`-rollercoaster of `S` in $O(n \log n)$ additional time. -/
def recoverRollercoasterNLog2 (S : Fin n → α) (st : NLog2State) : TimeM ℕ (List (Fin n)) := do
  TimeM.tick 1
  if n = 0 then
    return []
  else
    let incN := st.inc[n]?.getD 0
    let decN := st.dec[n]?.getD 0
    if max incN decN = 0 then
      return []
    else do
      let startInc : Bool := decide (decN ≤ incN)
      let segs ← tracePredLoop st n startInc []
      let arr ← buildRunsLoop S segs #[]
      TimeM.tick arr.size
      return arr.toList

/-- **Section 5 Recovery Theorem** (`main.tex:814-831`):
from any valid final `NLog2State`, `recoverRollercoasterNLog2` constructs an explicit
`k`-rollercoaster of exact length `maxKRollercoasterLength k S` in
`≤ 2 * n * (Nat.log 2 n + 10) + 1` additional ticks ($O(n \log n)$). -/
theorem recoverRollercoasterNLog2_spec {k : ℕ} {S : Fin n → α} {st : NLog2State}
    {hsz : st.Sized n} (hk : 2 ≤ k) (hS : Function.Injective S)
    (hincF : ∀ x (hx : x ≤ n), 1 ≤ x → PredIncFinal k S st hsz x hx)
    (hdecF : ∀ x (hx : x ≤ n), 1 ≤ x → PredDecFinal k S st hsz x hx) :
    let out := recoverRollercoasterNLog2 S st
    IsKRollercoasterSubseq k S out.ret ∧
      out.ret.length = maxKRollercoasterLength k S ∧
      out.time ≤ 2 * n * (Nat.log 2 n + 10) + 1 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hret : (recoverRollercoasterNLog2 S st).ret = [] := by
      simp [recoverRollercoasterNLog2]
    have htime : (recoverRollercoasterNLog2 S st).time = 1 := by
      simp [recoverRollercoasterNLog2]
    dsimp only; rw [hret, htime]
    refine ⟨isKRollercoasterSubseq_iff.mpr
      ⟨isSubseqIdx_iff.mpr (by simp), by simp [isKRollercoaster_nil]⟩, ?_, by omega⟩
    symm
    obtain ⟨idx, _, hlen⟩ := exists_maxKRollercoaster k S
    cases idx with
    | nil => simpa using hlen.symm
    | cons a _ => exact Fin.elim0 a
  · have hn1 : 1 ≤ n := by omega
    have hinc_n : st.inc[n]?.getD 0 = incLen k S n := by
      have hlt : n < st.inc.size := by rw [hsz.inc_sz]; omega
      rw [Array.getElem?_eq_getElem hlt, Option.getD_some]
      exact (hincF n le_rfl hn1).inc_eq
    have hdec_n : st.dec[n]?.getD 0 = decLen k S n := by
      have hlt : n < st.dec.size := by rw [hsz.dec_sz]; omega
      rw [Array.getElem?_eq_getElem hlt, Option.getD_some]
      exact (hdecF n le_rfl hn1).dec_eq
    have hmax_eq : max (st.inc[n]?.getD 0) (st.dec[n]?.getD 0) = maxKRollercoasterLength k S := by
      rw [hinc_n, hdec_n, max_comm, max_decLen_incLen_eq_maxKRollercoasterLength hk hS]
    by_cases hzero : max (st.inc[n]?.getD 0) (st.dec[n]?.getD 0) = 0
    · have hret : (recoverRollercoasterNLog2 S st).ret = [] := by
        simp [recoverRollercoasterNLog2, hn0, hzero]
      have htime : (recoverRollercoasterNLog2 S st).time = 1 := by
        simp [recoverRollercoasterNLog2, hn0, hzero]
      dsimp only; rw [hret, htime]
      refine ⟨isKRollercoasterSubseq_iff.mpr
        ⟨isSubseqIdx_iff.mpr (by simp), by simp [isKRollercoaster_nil]⟩, ?_, by omega⟩
      simp [← hmax_eq, hzero]
    · let startInc : Bool := decide (st.dec[n]?.getD 0 ≤ st.inc[n]?.getD 0)
      have hpos : if startInc then 0 < incLen k S n else 0 < decLen k S n := by
        dsimp only [startInc]
        by_cases hle : st.dec[n]?.getD 0 ≤ st.inc[n]?.getD 0
        · simp only [hle, decide_true, ↓reduceIte]; rw [← hinc_n]; omega
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [← hdec_n]; omega
      have htr := tracePredLoop_spec hincF hdecF n hn1 le_rfl startInc [] n startInc hpos
        ⟨rfl, rfl, hn1⟩
      set segOut := tracePredLoop st n startInc []
      have hbl := buildRunsLoop_spec hk hS segOut.ret 0 false n startInc #[] htr.1
        (fun _ => rfl) (fun h => by omega)
      set arrOut := buildRunsLoop S segOut.ret #[]
      have hret : (recoverRollercoasterNLog2 S st).ret = arrOut.ret.toList := by
        simp [recoverRollercoasterNLog2, hn0, hzero, startInc, segOut, arrOut]
      have htime : (recoverRollercoasterNLog2 S st).time =
          1 + (segOut.time + (arrOut.time + arrOut.ret.size)) := by
        simp [recoverRollercoasterNLog2, hn0, hzero, startInc, segOut, arrOut]
      dsimp only; rw [hret, htime]
      have hlen_ans : arrOut.ret.toList.length = maxKRollercoasterLength k S := by
        have h1 := hbl.2.2.1
        rw [← hmax_eq, hinc_n, hdec_n]
        dsimp only [startInc] at h1
        by_cases hle : st.dec[n]?.getD 0 ≤ st.inc[n]?.getD 0
        · simp only [hle, decide_true, ↓reduceIte] at h1
          rw [h1.2]; rw [hinc_n, hdec_n] at hle; omega
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte] at h1
          rw [h1.2]; rw [hinc_n, hdec_n] at hle; omega
      have hsz_le : arrOut.ret.size ≤ n := by
        have hnodup := (isKRollercoasterSubseq_iff.mp hbl.2.1).1.nodup
        have hcard := List.toFinset_card_of_nodup hnodup
        have hle_fin : arrOut.ret.toList.toFinset.card ≤ Fintype.card (Fin n) :=
          Finset.card_le_univ _
        rw [Fintype.card_fin, hcard, Array.length_toList] at hle_fin
        exact hle_fin
      refine ⟨hbl.2.1, hlen_ans, ?_⟩
      have hseg_sum : segRangeSum segOut.ret ≤ 2 * n := by
        have := htr.2.1; simp only [segRangeSum, Nat.add_zero] at this; omega
      have hbl_t : arrOut.time ≤ 2 * n * (Nat.log 2 n + 9) :=
        le_trans hbl.2.2.2 (Nat.mul_le_mul_right _ hseg_sum)
      have htr_t : segOut.time ≤ n := htr.2.2
      have hmul : 2 * n * (Nat.log 2 n + 10) = 2 * n * (Nat.log 2 n + 9) + 2 * n := by ring
      omega

/-- Combined $O(n \log^2 n)$ algorithm computing an explicit longest $k$-rollercoaster. -/
def findLongestRollercoasterNLog2 (k : ℕ) (S : Fin n → α) : TimeM ℕ (List (Fin n)) := do
  let (_, st) ← computeRollercoasterNLog2 k S
  recoverRollercoasterNLog2 S st

/-- End-to-end $O(n \log^2 n)$ construction theorem combining Theorem 4 and Section 5 recovery. -/
theorem findLongestRollercoasterNLog2_spec {k : ℕ} {S : Fin n → α} (hk : 3 ≤ k)
    (hS : Function.Injective S) :
    let out := findLongestRollercoasterNLog2 k S
    IsKRollercoasterSubseq k S out.ret ∧
      out.ret.length = maxKRollercoasterLength k S ∧
      out.time ≤ 425 * n * ((Nat.clog 2 n + 1) ^ 2) + 55 := by
  have h1 := rollercoaster_nlog2_theorem hk hS
  set dpOut := computeRollercoasterNLog2 k S
  obtain ⟨_, ⟨hsz, hincF, hdecF⟩, hdp_t⟩ := h1
  have h2 := recoverRollercoasterNLog2_spec (by omega) hS hincF hdecF
  set recOut := recoverRollercoasterNLog2 S dpOut.ret.2
  have hret : (findLongestRollercoasterNLog2 k S).ret = recOut.ret := by
    simp [findLongestRollercoasterNLog2, dpOut, recOut]
  have htime : (findLongestRollercoasterNLog2 k S).time = dpOut.time + recOut.time := by
    simp [findLongestRollercoasterNLog2, dpOut, recOut]
  dsimp only; rw [hret, htime]
  refine ⟨h2.1, h2.2.1, ?_⟩
  have hlog_le : Nat.log 2 n ≤ Nat.clog 2 n := Nat.log_le_clog 2 n
  have hrec_le : 2 * n * (Nat.log 2 n + 10) ≤ 25 * n * (Nat.clog 2 n + 1) ^ 2 := by
    have hsq : 2 * (Nat.log 2 n + 10) ≤ 25 * (Nat.clog 2 n + 1) ^ 2 := by nlinarith
    nlinarith
  have htot : 425 * n * (Nat.clog 2 n + 1) ^ 2 =
      400 * n * (Nat.clog 2 n + 1) ^ 2 + 25 * n * (Nat.clog 2 n + 1) ^ 2 := by ring
  have hrt := h2.2.2
  omega

end Recovery

end Papers.arxiv_1810_07422
