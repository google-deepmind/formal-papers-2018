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

public import Papers.arxiv_1810_07422.NK2Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cross-Part and Intra-Part Sweep Phases of Algorithm 2

This module builds and verifies the two per-part DP update phases of **Algorithm 2**
(`\label{alg:nk2}`, `main.tex:282-445`) on top of `NK2Sweeps`, `NK2SameDirSweep`, `NK2OppSweep`,
and `NK2Core`:
1. **Cross-part phase** (`crossPartOffsetsLoop`): two-pointer sweeps from parts `S_{ℓ - d}`
   (`d ∈ {1, 2, 3, 4}`) to `S_ℓ` for all levels `i = 2..k` plus the `k → k` extension.
2. **Intra-part phase** (`relaxInitRange`, `intraPartIter`): `i = 1` initialization from opposite
   `k`-entries followed by monotone-pile sweeps (`oppDirPilesSweep` / `sameDirPilesSweep`) for
   all `i = 2..k` and in-place `k → k`, proving the single-run propagation lemma.

## Main definitions

* `Papers.arxiv_1810_07422.buildRevSortedLoop`: precomputes descending sorted index lists per
  part in $O(n)$ total time.
* `Papers.arxiv_1810_07422.crossPartOffsetsLoop`: cross-part DP sweep across offsets `d ∈ ds`.
* `Papers.arxiv_1810_07422.relaxInitRange`, `intraPartIter`: one iteration of the intra-part DP
  update loop.

## Main results

* `Papers.arxiv_1810_07422.buildRevSortedLoop_spec`: correctness and linear time bound.
* `Papers.arxiv_1810_07422.crossPartOffsetsLoop_spec`: DP validity, monotonicity, cross-part
  optimality, and $O(k(|S_\ell| + |S_{\ell-d}|))$ time bound.
* `Papers.arxiv_1810_07422.relaxInitRange_spec`, `intraPartIter_spec`: DP validity,
  monotonicity, single-run propagation, and $O(k^2 |S_\ell|)$ time bound.
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib.Algorithms.Lean (TimeM)

section Helpers

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Unified strict comparator for direction `dir` (`true` for `<`, `false` for `>`). -/
private def dirLt (dir : Bool) (a b : α) : Bool :=
  if dir then decide (a < b) else decide (b < a)

private theorem strictCmp_dirLt (dir : Bool) : StrictCmp (dirLt (α := α) dir) := by
  cases dir
  · change StrictCmp (fun a b : α => decide (b < a))
    exact strictCmp_gt (α := α)
  · change StrictCmp (fun a b : α => decide (a < b))
    exact strictCmp_lt (α := α)

private theorem dirLt_eq_true_iff (dir : Bool) (a b : α) :
    dirLt dir a b = true ↔ (if dir then a < b else b < a) := by
  cases dir <;> simp [dirLt]

/-- Read row `i` in direction `dir` from `NK2State`. -/
private def NK2State.getRow (st : NK2State n) (dir : Bool) (i : ℕ) : Array (DPEntry n) :=
  (if dir then st.inc else st.dec)[i]?.getD #[]

private theorem NK2State.getRow_size {k : ℕ} {S : Fin n → α} {st : NK2State n}
    (hv : DPTableValid k S st) (dir : Bool) {i : ℕ} (hi : i < k + 1) :
    (st.getRow dir i).size = n := by
  cases dir
  · have hi1 : i < st.dec.size := hv.dec_size.symm ▸ hi
    simp only [NK2State.getRow, Bool.false_eq_true, ↓reduceIte, Array.getElem?_eq_getElem hi1,
      Option.getD_some]
    exact hv.dec_row_size i hi
  · have hi1 : i < st.inc.size := hv.inc_size.symm ▸ hi
    simp only [NK2State.getRow, ↓reduceIte, Array.getElem?_eq_getElem hi1, Option.getD_some]
    exact hv.inc_row_size i hi

private theorem NK2State.getRow_getElem {k : ℕ} {S : Fin n → α} {st : NK2State n}
    (hv : DPTableValid k S st) (dir : Bool) {i : ℕ} (hi : i < k + 1) (j : Fin n) :
    (st.getRow dir i)[j.val]'(by rw [st.getRow_size hv dir hi]; exact j.isLt) =
      st.getCell dir i j := by
  cases dir
  · rw [NK2State.getCell_eq_dec hv hi j]
    have hi1 : i < st.dec.size := hv.dec_size.symm ▸ hi
    simp only [NK2State.getRow, Bool.false_eq_true, ↓reduceIte, Array.getElem?_eq_getElem hi1,
      Option.getD_some]
  · rw [NK2State.getCell_eq_inc hv hi j]
    have hi1 : i < st.inc.size := hv.inc_size.symm ▸ hi
    simp only [NK2State.getRow, ↓reduceIte, Array.getElem?_eq_getElem hi1, Option.getD_some]

/-- Timed list reversal of each part's sorted list for decreasing cross-part sweeps. -/
def buildRevSortedLoop (parts : Array (DecompPart n)) (cur : ℕ)
    (acc : Array (List (Fin n))) : TimeM ℕ (Array (List (Fin n))) :=
  if h : cur < parts.size then do
    let s := parts[cur].sorted
    TimeM.tick (s.length + 1)
    buildRevSortedLoop parts (cur + 1) (acc.push s.reverse)
  else
    pure acc
termination_by parts.size - cur

/-- Output size of `buildRevSortedLoop`. -/
theorem buildRevSortedLoop_size (parts : Array (DecompPart n)) :
    ∀ (cur : ℕ) (acc : Array (List (Fin n))),
      (buildRevSortedLoop parts cur acc).ret.size = acc.size + (parts.size - cur) := by
  intro cur
  induction hrem : parts.size - cur generalizing cur with
  | zero =>
    intro acc
    have hnot : ¬ cur < parts.size := by omega
    rw [buildRevSortedLoop]; simp [hnot]
  | succ d ih =>
    intro acc
    have hlt : cur < parts.size := by omega
    rw [buildRevSortedLoop]
    simp only [hlt, ↓reduceDIte, TimeM.ret_bind]
    rw [ih (cur + 1) (by omega) _]
    simp; omega

/-- Specification of `buildRevSortedLoop`: reverses each part's sorted list in linear time. -/
theorem buildRevSortedLoop_spec (parts : Array (DecompPart n)) :
    ∀ (cur : ℕ) (hcur : cur ≤ parts.size) (acc : Array (List (Fin n))) (hacc : acc.size = cur),
      (∀ (t : ℕ) (ht : t < cur), acc[t]'(by omega) = (parts[t]'(by omega)).sorted.reverse) →
      let out := buildRevSortedLoop parts cur acc
      out.ret.size = parts.size ∧
        (∀ (t : ℕ) (ht : t < parts.size),
          out.ret[t]'(by rw [buildRevSortedLoop_size]; omega) = (parts[t]'ht).sorted.reverse) ∧
        out.time = ((parts.toList.drop cur).map fun p => p.sorted.length + 1).sum := by
  intro cur
  induction hrem : parts.size - cur generalizing cur with
  | zero =>
    intro hcur acc hacc hprev
    have hnot : ¬ cur < parts.size := by omega
    have hret : (buildRevSortedLoop parts cur acc).ret = acc := by
      rw [buildRevSortedLoop]; simp [hnot]
    have htime : (buildRevSortedLoop parts cur acc).time = 0 := by
      rw [buildRevSortedLoop]; simp [hnot]
    dsimp only
    simp only [hret, htime]
    refine ⟨by omega, fun t ht => hprev t (by omega), ?_⟩
    have hdrop : parts.toList.drop cur = [] := List.drop_eq_nil_of_le (by simp; omega)
    simp [hdrop]
  | succ d ih =>
    intro hcur acc hacc hprev
    have hlt : cur < parts.size := by omega
    let s := (parts[cur]'hlt).sorted
    have hrec := ih (cur + 1) (by omega) (by omega) (acc.push s.reverse) (by simp [hacc])
      (fun t ht => by
        by_cases hlt' : t < cur
        · rw [Array.getElem_push_lt (by omega)]
          exact hprev t hlt'
        · have heq : t = cur := by omega
          subst heq
          simp only [← hacc, Array.getElem_push_eq, s])
    have hret : (buildRevSortedLoop parts cur acc).ret =
        (buildRevSortedLoop parts (cur + 1) (acc.push s.reverse)).ret := by
      rw [buildRevSortedLoop]
      simp only [hlt, ↓reduceDIte, TimeM.ret_bind, s]
    have htime : (buildRevSortedLoop parts cur acc).time =
        (s.length + 1) + (buildRevSortedLoop parts (cur + 1) (acc.push s.reverse)).time := by
      rw [buildRevSortedLoop]
      simp only [hlt, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, s]
    dsimp only
    simp only [hret, htime]
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    rw [hrec.2.2]
    conv_rhs => rw [List.drop_eq_getElem_cons (by simp; omega)]
    simp [s]

/-- The sorted index list of a valid decomposition part has length `part.r - part.l`. -/
theorem decompPart_sorted_length {k : ℕ} {S : Fin n → α} {part : DecompPart n}
    (hv : DecompPartValid k S part) : part.sorted.length = part.r - part.l := by
  rw [hv.sorted_perm.length_eq]
  have hfin : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  let p : ℕ → Bool := fun x => decide (part.l ≤ x ∧ x < part.r)
  have hmap : ((List.finRange n).filter (p ∘ Fin.val)).map Fin.val =
      (List.range n).filter p := by rw [← List.filter_map, hfin]
  have hlen1 :
      ((List.finRange n).filter fun j => decide (part.l ≤ j.val ∧ j.val < part.r)).length =
      ((List.range n).filter p).length := by rw [← hmap, List.length_map]; rfl
  rw [hlen1]
  have hgen : ∀ m, ((List.range m).filter p).length = min m part.r - min m part.l := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      simp only [List.filter_cons, List.filter_nil, p]
      by_cases hm : part.l ≤ m ∧ m < part.r
      · simp only [hm, and_self, decide_true, ↓reduceIte, List.length_singleton]; omega
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega
  rw [hgen n]
  have := hv.lt_r
  have := hv.r_le
  omega

private theorem decompPart_mem_sorted_iff {k : ℕ} {S : Fin n → α} {part : DecompPart n}
    (hv : DecompPartValid k S part) (j : Fin n) :
    j ∈ part.sorted ↔ part.l ≤ j.val ∧ j.val < part.r := by
  rw [hv.sorted_perm.mem_iff]
  simp

private theorem decompPart_sorted_nodup {k : ℕ} {S : Fin n → α} {part : DecompPart n}
    (hv : DecompPartValid k S part) : part.sorted.Nodup :=
  hv.sorted_perm.nodup_iff.mpr ((List.nodup_finRange n).filter _)

private theorem decompPart_sorted_pairwise_dir {k : ℕ} {S : Fin n → α} {part : DecompPart n}
    (hv : DecompPartValid k S part) (dir : Bool) :
    (if dir then part.sorted else part.sorted.reverse).Pairwise
      (fun a b => dirLt dir (S a) (S b) = true) := by
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_reverse, dirLt]
    exact hv.sorted_strict.imp fun h => decide_eq_true h
  · simp only [↓reduceIte, dirLt]
    exact hv.sorted_strict.imp fun h => decide_eq_true h

end Helpers

section CrossPartPhase

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- One cross-part sweep updating row `dstIdx` from row `srcIdx` in direction `dir`. -/
private def crossPartSweepDir (S : Fin n → α) (dir : Bool) (srcIdx dstIdx : ℕ)
    (srcList dstList : List (Fin n)) (st : NK2State n) : TimeM ℕ (NK2State n) := do
  let row ← crossPartSweep S (dirLt dir) srcList dstList
    (st.getRow dir srcIdx) (st.getRow dir dstIdx) (dir, srcIdx)
  return st.setRow dir dstIdx row

private theorem crossPartSweepDir_spec {k : ℕ} {S : Fin n → α} {st : NK2State n}
    (hv : DPTableValid k S st) (dir : Bool) {srcIdx dstIdx : ℕ}
    (hsrc1 : 1 ≤ srcIdx) (hsrck : srcIdx ≤ k) (hdst2 : 2 ≤ dstIdx) (hdstk : dstIdx ≤ k)
    (hsrc_lt : dstIdx < k → srcIdx = dstIdx - 1)
    (hsrc_k : dstIdx = k → srcIdx = k - 1 ∨ srcIdx = k)
    {srcList dstList : List (Fin n)}
    (hsrc_pw : srcList.Pairwise (fun a b => dirLt dir (S a) (S b) = true))
    (hdst_pw : dstList.Pairwise (fun a b => dirLt dir (S a) (S b) = true))
    (hdst_nd : dstList.Nodup)
    (horder : ∀ h ∈ srcList, ∀ j ∈ dstList, h < j) :
    let out := crossPartSweepDir S dir srcIdx dstIdx srcList dstList st
    DPTableValid k S out.ret ∧
      (∀ d' i' j, (st.getCell d' i' j).len ≤ (out.ret.getCell d' i' j).len) ∧
      (∀ u : Fin n, u ∉ dstList → ∀ d' i', out.ret.getCell d' i' u = st.getCell d' i' u) ∧
      (∀ j ∈ dstList, ∀ h ∈ srcList, (if dir then S h < S j else S j < S h) →
        0 < (st.getCell dir srcIdx h).len →
        (st.getCell dir srcIdx h).len + 1 ≤ (out.ret.getCell dir dstIdx j).len) ∧
      out.time ≤ dstList.length + srcList.length := by
  have hsrc_sz : (st.getRow dir srcIdx).size = n := st.getRow_size hv dir (by omega)
  have hdst_sz : (st.getRow dir dstIdx).size = n := st.getRow_size hv dir (by omega)
  have hsw := crossPartSweep_spec S (dirLt dir) (strictCmp_dirLt dir) srcList dstList
    (st.getRow dir srcIdx) (st.getRow dir dstIdx) (dir, srcIdx)
    hsrc_sz hdst_sz hsrc_pw hdst_pw hdst_nd
  set swOut := crossPartSweep S (dirLt dir) srcList dstList
    (st.getRow dir srcIdx) (st.getRow dir dstIdx) (dir, srcIdx)
  have hout_ret : (crossPartSweepDir S dir srcIdx dstIdx srcList dstList st).ret =
      st.setRow dir dstIdx swOut.ret := by simp [crossPartSweepDir, swOut]
  have hout_time :
      (crossPartSweepDir S dir srcIdx dstIdx srcList dstList st).time = swOut.time := by
    simp [crossPartSweepDir, swOut]
  have hrow_sz : swOut.ret.size = n := hsw.1
  have hmono_row : ∀ j : Fin n,
      (st.getCell dir dstIdx j).len ≤ (swOut.ret[j.val]'(hrow_sz.symm ▸ j.isLt)).len := by
    intro j
    rw [← st.getRow_getElem hv dir (by omega) j]
    exact hsw.2.2.1 j
  have hmono_all : ∀ d' i' j,
      (st.getCell d' i' j).len ≤ ((st.setRow dir dstIdx swOut.ret).getCell d' i' j).len := by
    intro d' i' j
    by_cases hsame : d' = dir ∧ i' = dstIdx
    · rcases hsame with ⟨hd, hi⟩
      subst d'; subst i'
      rw [NK2State.getCell_setRow_eq hv (by omega) hrow_sz]
      exact hmono_row j
    · rw [NK2State.getCell_setRow_ne j (by
        by_cases hd : d' = dir
        · exact .inr (fun hi => hsame ⟨hd, hi⟩)
        · exact .inl hd)]
  have hv' : DPTableValid k S (st.setRow dir dstIdx swOut.ret) := by
    refine dpTableValid_setRow hv (by omega) hdstk hrow_sz hmono_row (fun j hne hpos => ?_)
    have hj_mem : j ∈ dstList := by
      by_contra hnot
      have heq := hsw.2.1 j.val j.isLt (fun j' hj' hval => hnot (Fin.ext hval ▸ hj'))
      rw [st.getRow_getElem hv dir (by omega) j] at heq
      exact hne heq
    rcases hsw.2.2.2.1 j hj_mem with hsame | ⟨h, hh_src, hlt_dir, hpos_src, heq_new⟩
    · rw [st.getRow_getElem hv dir (by omega) j] at hsame
      exact absurd hsame hne
    · rw [st.getRow_getElem hv dir (by omega) h] at hpos_src heq_new
      have hhj : h < j := horder h hh_src j hj_mem
      have hval : if dir then S h < S j else S j < S h :=
        (dirLt_eq_true_iff dir (S h) (S j)).mp hlt_dir
      have hle_src : (st.getCell dir srcIdx h).len ≤
          ((st.setRow dir dstIdx swOut.ret).getCell dir srcIdx h).len := hmono_all dir srcIdx h
      refine ⟨fun h1 => by omega, fun _ hlt_k => ?_, fun heq_k => ?_⟩
      · have hs : srcIdx = dstIdx - 1 := hsrc_lt hlt_k
        subst srcIdx
        refine ⟨h, ?_, hhj, hval, by omega, ?_⟩
        · rw [heq_new]
        · rw [heq_new]; dsimp only; omega
      · refine ⟨h, srcIdx, ?_, hhj, hval, hsrc_k heq_k, by omega, ?_⟩
        · rw [heq_new]
        · rw [heq_new]; dsimp only; omega
  dsimp only
  rw [hout_ret, hout_time]
  refine ⟨hv', hmono_all, fun u hu d' i' => ?_, fun j hj h hh hval hpos => ?_, hsw.2.2.2.2.2⟩
  · by_cases hsame : d' = dir ∧ i' = dstIdx
    · rcases hsame with ⟨hd, hi⟩
      subst d'; subst i'
      rw [NK2State.getCell_setRow_eq hv (by omega) hrow_sz]
      have heq := hsw.2.1 u.val u.isLt (fun j' hj' hval => hu (Fin.ext hval ▸ hj'))
      rwa [st.getRow_getElem hv dir (by omega) u] at heq
    · exact NK2State.getCell_setRow_ne u (by
        by_cases hd : d' = dir
        · exact .inr (fun hi => hsame ⟨hd, hi⟩)
        · exact .inl hd)
  · rw [NK2State.getCell_setRow_eq hv (by omega) hrow_sz]
    have h1 := hsw.2.2.2.2.1 j hj h hh ((dirLt_eq_true_iff dir (S h) (S j)).mpr hval)
      (by rwa [st.getRow_getElem hv dir (by omega) h])
    rwa [st.getRow_getElem hv dir (by omega) h] at h1

/-- Sweep levels `i = cur..k` (both directions) for one cross-part offset `srcPart → dstPart`. -/
private def crossPartLevelsLoop (S : Fin n → α) (k : ℕ)
    (srcInc srcDec dstInc dstDec : List (Fin n)) (cur : ℕ) (st : NK2State n) :
    TimeM ℕ (NK2State n) :=
  if _h : cur ≤ k then do
    let st1 ← crossPartSweepDir S true (cur - 1) cur srcInc dstInc st
    let st2 ← crossPartSweepDir S false (cur - 1) cur srcDec dstDec st1
    crossPartLevelsLoop S k srcInc srcDec dstInc dstDec (cur + 1) st2
  else
    pure st
termination_by k + 1 - cur

private theorem crossPartLevelsLoop_spec {k : ℕ} {S : Fin n → α} (hk : 3 ≤ k)
    {srcInc srcDec dstInc dstDec : List (Fin n)}
    (hsi_pw : srcInc.Pairwise (fun a b => dirLt true (S a) (S b) = true))
    (hdi_pw : dstInc.Pairwise (fun a b => dirLt true (S a) (S b) = true))
    (hdi_nd : dstInc.Nodup)
    (hsd_pw : srcDec.Pairwise (fun a b => dirLt false (S a) (S b) = true))
    (hdd_pw : dstDec.Pairwise (fun a b => dirLt false (S a) (S b) = true))
    (hdd_nd : dstDec.Nodup)
    (hord_i : ∀ h ∈ srcInc, ∀ j ∈ dstInc, h < j)
    (hord_d : ∀ h ∈ srcDec, ∀ j ∈ dstDec, h < j)
    (hdisj_i : ∀ h ∈ srcInc, h ∉ dstInc ∧ h ∉ dstDec)
    (hdisj_d : ∀ h ∈ srcDec, h ∉ dstInc ∧ h ∉ dstDec)
    (hsi_len : srcInc.length = srcDec.length) (hdi_len : dstInc.length = dstDec.length) :
    ∀ (cur : ℕ), 2 ≤ cur → cur ≤ k + 1 → ∀ (st : NK2State n),
      DPTableValid k S st →
      let out := crossPartLevelsLoop S k srcInc srcDec dstInc dstDec cur st
      DPTableValid k S out.ret ∧
        (∀ d' i' j, (st.getCell d' i' j).len ≤ (out.ret.getCell d' i' j).len) ∧
        (∀ u : Fin n, u ∉ dstInc → u ∉ dstDec → ∀ d' i',
          out.ret.getCell d' i' u = st.getCell d' i' u) ∧
        (∀ i, cur ≤ i → i ≤ k →
          (∀ j ∈ dstInc, ∀ h ∈ srcInc, S h < S j →
            0 < (st.getCell true (i - 1) h).len →
            (st.getCell true (i - 1) h).len + 1 ≤ (out.ret.getCell true i j).len) ∧
          (∀ j ∈ dstDec, ∀ h ∈ srcDec, S j < S h →
            0 < (st.getCell false (i - 1) h).len →
            (st.getCell false (i - 1) h).len + 1 ≤ (out.ret.getCell false i j).len)) ∧
        out.time ≤ 2 * (k + 1 - cur) * (dstInc.length + srcInc.length) := by
  intro cur
  induction hrem : k + 1 - cur generalizing cur with
  | zero =>
    intro hcur2 hcurk st hv
    have hnot : ¬ cur ≤ k := by omega
    have hret : (crossPartLevelsLoop S k srcInc srcDec dstInc dstDec cur st).ret = st := by
      rw [crossPartLevelsLoop]; simp [hnot]
    have htime : (crossPartLevelsLoop S k srcInc srcDec dstInc dstDec cur st).time = 0 := by
      rw [crossPartLevelsLoop]; simp [hnot]
    dsimp only
    rw [hret, htime]
    exact ⟨hv, fun _ _ _ => le_rfl, fun _ _ _ _ _ => rfl, fun i hi1 hi2 => by omega, Nat.zero_le _⟩
  | succ d ih =>
    intro hcur2 hcurk st hv
    have hle : cur ≤ k := by omega
    have h1 := crossPartSweepDir_spec hv true (by omega) (by omega) hcur2 hle
      (fun _ => rfl) (fun heq => .inl (by omega)) hsi_pw hdi_pw hdi_nd hord_i
    set out1 := crossPartSweepDir S true (cur - 1) cur srcInc dstInc st
    have h2 := crossPartSweepDir_spec h1.1 false (by omega) (by omega) hcur2 hle
      (fun _ => rfl) (fun heq => .inl (by omega)) hsd_pw hdd_pw hdd_nd hord_d
    set out2 := crossPartSweepDir S false (cur - 1) cur srcDec dstDec out1.ret
    have hrec := ih (cur + 1) (by omega) (by omega) (by omega) out2.ret h2.1
    set recOut := crossPartLevelsLoop S k srcInc srcDec dstInc dstDec (cur + 1) out2.ret
    have hret : (crossPartLevelsLoop S k srcInc srcDec dstInc dstDec cur st).ret = recOut.ret := by
      rw [crossPartLevelsLoop]
      simp only [hle, ↓reduceDIte, TimeM.ret_bind, out1, out2, recOut]
    have htime : (crossPartLevelsLoop S k srcInc srcDec dstInc dstDec cur st).time =
        out1.time + (out2.time + recOut.time) := by
      rw [crossPartLevelsLoop]
      simp only [hle, ↓reduceDIte, TimeM.time_bind, out1, out2, recOut]
    dsimp only
    rw [hret, htime]
    refine ⟨hrec.1, fun d' i' j => le_trans (h1.2.1 d' i' j) (le_trans (h2.2.1 d' i' j)
        (hrec.2.1 d' i' j)), fun u hui hud d' i' => ?_, fun i hi1 hi2 => ?_, ?_⟩
    · rw [hrec.2.2.1 u hui hud d' i', h2.2.2.1 u hud d' i', h1.2.2.1 u hui d' i']
    · by_cases hEq : i = cur
      · subst hEq
        constructor
        · intro j hj h hh hval hpos
          exact le_trans (h1.2.2.2.1 j hj h hh hval hpos)
            (le_trans (h2.2.1 true i j) (hrec.2.1 true i j))
        · intro j hj h hh hval hpos
          have hst1 : out1.ret.getCell false (i - 1) h = st.getCell false (i - 1) h :=
            h1.2.2.1 h (hdisj_d h hh).1 false (i - 1)
          have h2' := h2.2.2.2.1 j hj h hh hval (by rwa [hst1])
          rw [hst1] at h2'
          exact le_trans h2' (hrec.2.1 false i j)
      · have hgt : cur + 1 ≤ i := by omega
        constructor
        · intro j hj h hh hval hpos
          have hst1 : out1.ret.getCell true (i - 1) h = st.getCell true (i - 1) h :=
            h1.2.2.1 h (hdisj_i h hh).1 true (i - 1)
          have hst2 : out2.ret.getCell true (i - 1) h = out1.ret.getCell true (i - 1) h :=
            h2.2.2.1 h (hdisj_i h hh).2 true (i - 1)
          have hr := (hrec.2.2.2.1 i hgt hi2).1 j hj h hh hval (by rwa [hst2, hst1])
          rwa [hst2, hst1] at hr
        · intro j hj h hh hval hpos
          have hst1 : out1.ret.getCell false (i - 1) h = st.getCell false (i - 1) h :=
            h1.2.2.1 h (hdisj_d h hh).1 false (i - 1)
          have hst2 : out2.ret.getCell false (i - 1) h = out1.ret.getCell false (i - 1) h :=
            h2.2.2.1 h (hdisj_d h hh).2 false (i - 1)
          have hr := (hrec.2.2.2.1 i hgt hi2).2 j hj h hh hval (by rwa [hst2, hst1])
          rwa [hst2, hst1] at hr
    · have ht1 : out1.time ≤ dstInc.length + srcInc.length := h1.2.2.2.2
      have ht2 : out2.time ≤ dstDec.length + srcDec.length := h2.2.2.2.2
      have htr : recOut.time ≤ 2 * d * (dstInc.length + srcInc.length) := hrec.2.2.2.2
      nlinarith

/-- All cross-part sweeps (`i = 2..k` plus extra `k → k`, both directions) from part `ℓ'` to `ℓ`. -/
private def crossPartOneOffset (S : Fin n → α) (k : ℕ)
    (srcInc srcDec dstInc dstDec : List (Fin n)) (st : NK2State n) : TimeM ℕ (NK2State n) := do
  let st1 ← crossPartLevelsLoop S k srcInc srcDec dstInc dstDec 2 st
  let st2 ← crossPartSweepDir S true k k srcInc dstInc st1
  crossPartSweepDir S false k k srcDec dstDec st2

private theorem crossPartOneOffset_spec {k : ℕ} {S : Fin n → α} (hk : 3 ≤ k)
    {srcPart dstPart : DecompPart n}
    (hsrcV : DecompPartValid k S srcPart) (hdstV : DecompPartValid k S dstPart)
    (hord : srcPart.r ≤ dstPart.l)
    {st : NK2State n} (hv : DPTableValid k S st) :
    let out := crossPartOneOffset S k srcPart.sorted srcPart.sorted.reverse
      dstPart.sorted dstPart.sorted.reverse st
    DPTableValid k S out.ret ∧
      (∀ d' i' j, (st.getCell d' i' j).len ≤ (out.ret.getCell d' i' j).len) ∧
      (∀ u : Fin n, (u.val < dstPart.l ∨ dstPart.r ≤ u.val) → ∀ d' i',
        out.ret.getCell d' i' u = st.getCell d' i' u) ∧
      (∀ (dir : Bool) (j h : Fin n),
        dstPart.l ≤ j.val → j.val < dstPart.r → srcPart.l ≤ h.val → h.val < srcPart.r →
        (if dir then S h < S j else S j < S h) →
        (∀ i, 2 ≤ i → i ≤ k → 0 < (st.getCell dir (i - 1) h).len →
          (st.getCell dir (i - 1) h).len + 1 ≤ (out.ret.getCell dir i j).len) ∧
        (0 < (st.getCell dir k h).len →
          (st.getCell dir k h).len + 1 ≤ (out.ret.getCell dir k j).len)) ∧
      out.time ≤ 2 * k * ((dstPart.r - dstPart.l) + (srcPart.r - srcPart.l)) := by
  have hsi_pw := decompPart_sorted_pairwise_dir hsrcV true
  have hdi_pw := decompPart_sorted_pairwise_dir hdstV true
  have hsd_pw := decompPart_sorted_pairwise_dir hsrcV false
  have hdd_pw := decompPart_sorted_pairwise_dir hdstV false
  simp only [↓reduceIte, Bool.false_eq_true] at hsi_pw hdi_pw hsd_pw hdd_pw
  have hdi_nd : dstPart.sorted.Nodup := decompPart_sorted_nodup hdstV
  have hdd_nd : dstPart.sorted.reverse.Nodup := List.nodup_reverse.mpr hdi_nd
  have hord_i : ∀ h ∈ srcPart.sorted, ∀ j ∈ dstPart.sorted, h < j := by
    intro h hh j hj
    have h1 := (decompPart_mem_sorted_iff hsrcV h).mp hh
    have h2 := (decompPart_mem_sorted_iff hdstV j).mp hj
    exact Fin.lt_def.mpr (by omega)
  have hord_d : ∀ h ∈ srcPart.sorted.reverse, ∀ j ∈ dstPart.sorted.reverse, h < j := by
    intro h hh j hj
    exact hord_i h (List.mem_reverse.mp hh) j (List.mem_reverse.mp hj)
  have hdisj_i : ∀ h ∈ srcPart.sorted,
      h ∉ dstPart.sorted ∧ h ∉ dstPart.sorted.reverse := by
    intro h hh
    have h1 := (decompPart_mem_sorted_iff hsrcV h).mp hh
    exact ⟨fun hm => by have := (decompPart_mem_sorted_iff hdstV h).mp hm; omega,
      fun hm => by have := (decompPart_mem_sorted_iff hdstV h).mp (List.mem_reverse.mp hm); omega⟩
  have hdisj_d : ∀ h ∈ srcPart.sorted.reverse,
      h ∉ dstPart.sorted ∧ h ∉ dstPart.sorted.reverse := fun h hh =>
    hdisj_i h (List.mem_reverse.mp hh)
  have h1 := crossPartLevelsLoop_spec hk hsi_pw hdi_pw hdi_nd hsd_pw hdd_pw hdd_nd
    hord_i hord_d hdisj_i hdisj_d (by simp) (by simp) 2 le_rfl (by omega) st hv
  set out1 := crossPartLevelsLoop S k srcPart.sorted srcPart.sorted.reverse
    dstPart.sorted dstPart.sorted.reverse 2 st
  have h2 := crossPartSweepDir_spec h1.1 true (by omega) le_rfl (by omega) le_rfl
    (fun h => by omega) (fun _ => .inr rfl) hsi_pw hdi_pw hdi_nd hord_i
  set out2 := crossPartSweepDir S true k k srcPart.sorted dstPart.sorted out1.ret
  have h3 := crossPartSweepDir_spec h2.1 false (by omega) le_rfl (by omega) le_rfl
    (fun h => by omega) (fun _ => .inr rfl) hsd_pw hdd_pw hdd_nd hord_d
  set out3 := crossPartSweepDir S false k k srcPart.sorted.reverse dstPart.sorted.reverse out2.ret
  have hret : (crossPartOneOffset S k srcPart.sorted srcPart.sorted.reverse
      dstPart.sorted dstPart.sorted.reverse st).ret = out3.ret := by
    simp [crossPartOneOffset, out1, out2, out3]
  have htime : (crossPartOneOffset S k srcPart.sorted srcPart.sorted.reverse
      dstPart.sorted dstPart.sorted.reverse st).time = out1.time + (out2.time + out3.time) := by
    simp [crossPartOneOffset, out1, out2, out3]
  dsimp only
  rw [hret, htime]
  refine ⟨h3.1, fun d' i' j => le_trans (h1.2.1 d' i' j)
      (le_trans (h2.2.1 d' i' j) (h3.2.1 d' i' j)), fun u hu d' i' => ?_,
      fun dir j h hj1 hj2 hh1 hh2 hval => ?_, ?_⟩
  · have hunot : u ∉ dstPart.sorted := fun hm => by
      have := (decompPart_mem_sorted_iff hdstV u).mp hm; omega
    have hunotr : u ∉ dstPart.sorted.reverse := fun hm => hunot (List.mem_reverse.mp hm)
    rw [h3.2.2.1 u hunotr d' i', h2.2.2.1 u hunot d' i', h1.2.2.1 u hunot hunotr d' i']
  · have hj_m : j ∈ dstPart.sorted := (decompPart_mem_sorted_iff hdstV j).mpr ⟨hj1, hj2⟩
    have hh_m : h ∈ srcPart.sorted := (decompPart_mem_sorted_iff hsrcV h).mpr ⟨hh1, hh2⟩
    have hj_mr : j ∈ dstPart.sorted.reverse := List.mem_reverse.mpr hj_m
    have hh_mr : h ∈ srcPart.sorted.reverse := List.mem_reverse.mpr hh_m
    cases dir
    · simp only [Bool.false_eq_true, ↓reduceIte] at hval
      constructor
      · intro i hi2 hik hpos
        exact le_trans ((h1.2.2.2.1 i hi2 hik).2 j hj_mr h hh_mr hval hpos)
          (le_trans (h2.2.1 false i j) (h3.2.1 false i j))
      · intro hpos
        have hst1 : out1.ret.getCell false k h = st.getCell false k h :=
          h1.2.2.1 h (hdisj_i h hh_m).1 (hdisj_i h hh_m).2 false k
        have hst2 : out2.ret.getCell false k h = out1.ret.getCell false k h :=
          h2.2.2.1 h (hdisj_i h hh_m).1 false k
        have h3' := h3.2.2.2.1 j hj_mr h hh_mr hval (by rwa [hst2, hst1])
        rwa [hst2, hst1] at h3'
    · simp only [↓reduceIte] at hval
      constructor
      · intro i hi2 hik hpos
        exact le_trans ((h1.2.2.2.1 i hi2 hik).1 j hj_m h hh_m hval hpos)
          (le_trans (h2.2.1 true i j) (h3.2.1 true i j))
      · intro hpos
        have hst1 : out1.ret.getCell true k h = st.getCell true k h :=
          h1.2.2.1 h (hdisj_i h hh_m).1 (hdisj_i h hh_m).2 true k
        have h2' := h2.2.2.2.1 j hj_m h hh_m hval (by rwa [hst1])
        rw [hst1] at h2'
        exact le_trans h2' (h3.2.1 true k j)
  · have hlen_d : dstPart.sorted.length = dstPart.r - dstPart.l := decompPart_sorted_length hdstV
    have hlen_s : srcPart.sorted.length = srcPart.r - srcPart.l := decompPart_sorted_length hsrcV
    have ht1 : out1.time ≤ 2 * (k + 1 - 2) * (dstPart.sorted.length + srcPart.sorted.length) :=
      h1.2.2.2.2
    have ht2 : out2.time ≤ dstPart.sorted.length + srcPart.sorted.length := h2.2.2.2.2
    have ht3 : out3.time ≤ dstPart.sorted.reverse.length + srcPart.sorted.reverse.length :=
      h3.2.2.2.2
    simp only [List.length_reverse] at ht3
    rw [hlen_d, hlen_s] at ht1 ht2 ht3
    have hk_eq : k + 1 - 2 + 1 = k := by omega
    nlinarith

/-- Phase A on part `ℓ`: cross-part sweeps from `S_{ℓ-d}` for each `d ∈ ds` with `d ≤ ℓ`. -/
def crossPartOffsetsLoop (S : Fin n → α) (k : ℕ)
    (parts : Array (DecompPart n)) (revSorted : Array (List (Fin n))) (ℓ : ℕ)
    (hℓ : ℓ < parts.size) (hrev : revSorted.size = parts.size) :
    List ℕ → NK2State n → TimeM ℕ (NK2State n)
  | [], st => pure st
  | d :: ds, st =>
    if hd : 0 < d ∧ d ≤ ℓ then do
      let src := parts[ℓ - d]'(by omega)
      let srcRev := revSorted[ℓ - d]'(by omega)
      let dst := parts[ℓ]'hℓ
      let dstRev := revSorted[ℓ]'(by omega)
      let st1 ← crossPartOneOffset S k src.sorted srcRev dst.sorted dstRev st
      crossPartOffsetsLoop S k parts revSorted ℓ hℓ hrev ds st1
    else
      crossPartOffsetsLoop S k parts revSorted ℓ hℓ hrev ds st

/-- Specification of `crossPartOffsetsLoop`: preserves `DPTableValid`, is monotonic, leaves cells
outside `S_ℓ` untouched, achieves cross-part optimality for all `d ∈ ds`, and runs in
`∑ 2k(|S_ℓ| + |S_{ℓ-d}|)` ticks. -/
theorem crossPartOffsetsLoop_spec {k : ℕ} {S : Fin n → α} (hk : 3 ≤ k)
    (parts : Array (DecompPart n)) (revSorted : Array (List (Fin n)))
    (hrev : revSorted.size = parts.size)
    (hrev_eq : ∀ (t : ℕ) (ht : t < parts.size),
      revSorted[t]'(hrev.symm ▸ ht) = (parts[t]'ht).sorted.reverse)
    (hpartsV : ∀ (t : ℕ) (ht : t < parts.size), DecompPartValid k S (parts[t]'ht))
    (hbounds : ∀ (a b : ℕ) (ha : a < parts.size) (hb : b < parts.size),
      a < b → (parts[a]'ha).r ≤ (parts[b]'hb).l)
    (ℓ : ℕ) (hℓ : ℓ < parts.size) :
    ∀ (ds : List ℕ) (st : NK2State n),
      DPTableValid k S st →
      let out := crossPartOffsetsLoop S k parts revSorted ℓ hℓ hrev ds st
      DPTableValid k S out.ret ∧
        (∀ d' i' j, (st.getCell d' i' j).len ≤ (out.ret.getCell d' i' j).len) ∧
        (∀ u : Fin n, (u.val < (parts[ℓ]'hℓ).l ∨ (parts[ℓ]'hℓ).r ≤ u.val) → ∀ d' i',
          out.ret.getCell d' i' u = st.getCell d' i' u) ∧
        (∀ d ∈ ds, 0 < d → d ≤ ℓ →
          ∀ (dir : Bool) (j h : Fin n),
            (parts[ℓ]'hℓ).l ≤ j.val → j.val < (parts[ℓ]'hℓ).r →
            (parts[ℓ - d]'(by omega)).l ≤ h.val → h.val < (parts[ℓ - d]'(by omega)).r →
            (if dir then S h < S j else S j < S h) →
            (∀ i, 2 ≤ i → i ≤ k → 0 < (st.getCell dir (i - 1) h).len →
              (st.getCell dir (i - 1) h).len + 1 ≤ (out.ret.getCell dir i j).len) ∧
            (0 < (st.getCell dir k h).len →
              (st.getCell dir k h).len + 1 ≤ (out.ret.getCell dir k j).len)) ∧
        out.time ≤
          (ds.map fun d =>
            if h : 0 < d ∧ d ≤ ℓ then
              2 * k * (((parts[ℓ]'hℓ).r - (parts[ℓ]'hℓ).l) +
                ((parts[ℓ - d]'(by omega)).r - (parts[ℓ - d]'(by omega)).l))
            else 0).sum := by
  intro ds
  induction ds with
  | nil =>
    intro st hv
    simp [crossPartOffsetsLoop, hv]
  | cons d ds ih =>
    intro st hv
    by_cases hd : 0 < d ∧ d ≤ ℓ
    · have hlt_src : ℓ - d < parts.size := by omega
      have hsrcV := hpartsV (ℓ - d) hlt_src
      have hdstV := hpartsV ℓ hℓ
      have hord : (parts[ℓ - d]'hlt_src).r ≤ (parts[ℓ]'hℓ).l :=
        hbounds (ℓ - d) ℓ hlt_src hℓ (by omega)
      have h1 := crossPartOneOffset_spec hk hsrcV hdstV hord hv
      rw [← hrev_eq (ℓ - d) hlt_src, ← hrev_eq ℓ hℓ] at h1
      set out1 := crossPartOneOffset S k (parts[ℓ - d]'hlt_src).sorted
        (revSorted[ℓ - d]'(hrev.symm ▸ hlt_src)) (parts[ℓ]'hℓ).sorted
        (revSorted[ℓ]'(hrev.symm ▸ hℓ)) st
      have hrec := ih out1.ret h1.1
      set recOut := crossPartOffsetsLoop S k parts revSorted ℓ hℓ hrev ds out1.ret
      have hret : (crossPartOffsetsLoop S k parts revSorted ℓ hℓ hrev (d :: ds) st).ret =
          recOut.ret := by
        simp [crossPartOffsetsLoop, hd, out1, recOut]
      have htime : (crossPartOffsetsLoop S k parts revSorted ℓ hℓ hrev (d :: ds) st).time =
          out1.time + recOut.time := by
        simp [crossPartOffsetsLoop, hd, out1, recOut]
      dsimp only
      rw [hret, htime]
      refine ⟨hrec.1, fun d' i' j => le_trans (h1.2.1 d' i' j) (hrec.2.1 d' i' j),
        fun u hu d' i' => (hrec.2.2.1 u hu d' i').trans (h1.2.2.1 u hu d' i'),
        fun d0 hd0 hd0_pos hd0_le dir j h hj1 hj2 hh1 hh2 hval => ?_, ?_⟩
      · rcases List.mem_cons.mp hd0 with rfl | hd0'
        · have hop := h1.2.2.2.1 dir j h hj1 hj2 hh1 hh2 hval
          exact ⟨fun i hi2 hik hpos => le_trans (hop.1 i hi2 hik hpos) (hrec.2.1 dir i j),
            fun hpos => le_trans (hop.2 hpos) (hrec.2.1 dir k j)⟩
        · have hord0 : (parts[ℓ - d0]'(by omega)).r ≤ (parts[ℓ]'hℓ).l :=
            hbounds (ℓ - d0) ℓ (by omega) hℓ (by omega)
          have hst1_eq : ∀ i', out1.ret.getCell dir i' h = st.getCell dir i' h := fun i' =>
            h1.2.2.1 h (.inl (by omega)) dir i'
          have hop := hrec.2.2.2.1 d0 hd0' hd0_pos hd0_le dir j h hj1 hj2 hh1 hh2 hval
          exact ⟨fun i hi2 hik hpos => by
              have := hop.1 i hi2 hik (by rwa [hst1_eq (i - 1)])
              rwa [hst1_eq (i - 1)] at this,
            fun hpos => by
              have := hop.2 (by rwa [hst1_eq k])
              rwa [hst1_eq k] at this⟩
      · simp only [List.map_cons, List.sum_cons, hd, and_self, ↓reduceDIte]
        have ht1 := h1.2.2.2.2
        have htr := hrec.2.2.2.2
        omega
    · have hrec := ih st hv
      have hret : (crossPartOffsetsLoop S k parts revSorted ℓ hℓ hrev (d :: ds) st).ret =
          (crossPartOffsetsLoop S k parts revSorted ℓ hℓ hrev ds st).ret := by
        simp [crossPartOffsetsLoop, hd]
      have htime : (crossPartOffsetsLoop S k parts revSorted ℓ hℓ hrev (d :: ds) st).time =
          (crossPartOffsetsLoop S k parts revSorted ℓ hℓ hrev ds st).time := by
        simp [crossPartOffsetsLoop, hd]
      dsimp only
      rw [hret, htime]
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun d0 hd0 hpos hle => ?_, ?_⟩
      · rcases List.mem_cons.mp hd0 with rfl | hd0'
        · exact absurd ⟨hpos, hle⟩ hd
        · exact hrec.2.2.2.1 d0 hd0' hpos hle
      · simp only [List.map_cons, List.sum_cons, hd, ↓reduceDIte, Nat.zero_add]
        exact hrec.2.2.2.2

end CrossPartPhase

section IntraPartPhase

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Monotonic update of `L_+[j, 1]` from `L_-[j, k]` (or `1`), preserving `DPTableValid`. -/
private def relaxInitEntry (curEntry oppK : DPEntry n) : DPEntry n :=
  let cand := if 1 < oppK.len then oppK else ⟨1, none⟩
  if curEntry.len < cand.len then cand else curEntry

private def relaxInitLoop (r : ℕ) (hr : r ≤ n) (oppKRow : Array (DPEntry n))
    (cur : ℕ) (row : Array (DPEntry n)) : TimeM ℕ (Array (DPEntry n)) :=
  if h : cur < r then do
    TimeM.tick 1
    let row' :=
      if hcur : cur < row.size then
        let oppK := oppKRow[cur]?.getD ⟨0, none⟩
        row.set cur (relaxInitEntry (row[cur]'hcur) oppK) hcur
      else row
    relaxInitLoop r hr oppKRow (cur + 1) row'
  else
    pure row
termination_by r - cur

private theorem relaxInitLoop_size (r : ℕ) (hr : r ≤ n) (oppKRow : Array (DPEntry n)) :
    ∀ (cur : ℕ) (row : Array (DPEntry n)),
      (relaxInitLoop r hr oppKRow cur row).ret.size = row.size := by
  intro cur
  induction hrem : r - cur generalizing cur with
  | zero =>
    intro row
    have hnot : ¬ cur < r := by omega
    rw [relaxInitLoop]; simp [hnot]
  | succ d ih =>
    intro row
    have hlt : cur < r := by omega
    rw [relaxInitLoop]
    simp only [hlt, ↓reduceDIte, TimeM.ret_bind]
    rw [ih (cur + 1) (by omega) _]
    split_ifs <;> simp

private theorem relaxInitLoop_spec (r : ℕ) (hr : r ≤ n) (oppKRow : Array (DPEntry n))
    (hopp : oppKRow.size = n) :
    ∀ (cur : ℕ) (_hcur : cur ≤ r) (row : Array (DPEntry n)) (hrow : row.size = n),
      let out := relaxInitLoop r hr oppKRow cur row
      out.ret.size = n ∧
        (∀ u (hu : u < n), (u < cur ∨ r ≤ u) →
          out.ret[u]'(by rw [relaxInitLoop_size]; omega) = row[u]'(by omega)) ∧
        (∀ u (hu : u < n), cur ≤ u → u < r →
          out.ret[u]'(by rw [relaxInitLoop_size]; omega) =
            relaxInitEntry (row[u]'(by omega)) (oppKRow[u]'(by omega))) ∧
        out.time = r - cur := by
  intro cur
  induction hrem : r - cur generalizing cur with
  | zero =>
    intro _hcur row hrow
    have hnot : ¬ cur < r := by omega
    have hret : (relaxInitLoop r hr oppKRow cur row).ret = row := by
      rw [relaxInitLoop]; simp [hnot]
    have htime : (relaxInitLoop r hr oppKRow cur row).time = 0 := by
      rw [relaxInitLoop]; simp [hnot]
    dsimp only
    simp only [hret, htime]
    exact ⟨hrow, fun _ _ _ => trivial, fun _ _ _ _ => by omega, trivial⟩
  | succ d ih =>
    intro _hcur row hrow
    have hlt : cur < r := by omega
    have hcur_row : cur < row.size := by omega
    have hcur_opp : cur < oppKRow.size := by omega
    let eNew := relaxInitEntry (row[cur]'hcur_row) (oppKRow[cur]'hcur_opp)
    let row1 := row.set cur eNew hcur_row
    have hrow1_sz : row1.size = n := by simp [row1, hrow]
    have hrec := ih (cur + 1) (by omega) (by omega) row1 hrow1_sz
    have hret : (relaxInitLoop r hr oppKRow cur row).ret =
        (relaxInitLoop r hr oppKRow (cur + 1) row1).ret := by
      rw [relaxInitLoop]
      simp only [hlt, ↓reduceDIte, TimeM.ret_bind, hcur_row,
        Array.getElem?_eq_getElem hcur_opp, Option.getD_some, eNew, row1]
    have htime : (relaxInitLoop r hr oppKRow cur row).time =
        1 + (relaxInitLoop r hr oppKRow (cur + 1) row1).time := by
      rw [relaxInitLoop]
      simp only [hlt, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, hcur_row,
        Array.getElem?_eq_getElem hcur_opp, Option.getD_some, eNew, row1]
    dsimp only
    simp only [hret, htime]
    refine ⟨hrec.1, fun u hu hor => ?_, fun u hu h1 h2 => ?_, by omega⟩
    · have h1' := hrec.2.1 u hu (by omega)
      rw [h1']
      exact Array.getElem_set_ne hcur_row (by omega) (by omega)
    · by_cases hEq : u = cur
      · subst hEq
        have h1' := hrec.2.1 u hu (.inl (by omega))
        rw [h1']
        simp only [row1, Array.getElem_set_self, eNew]
      · have h1' := hrec.2.2.1 u hu (by omega) h2
        rw [h1', Array.getElem_set_ne hcur_row (by omega) (Ne.symm hEq)]

/-- Update `L_+[j, 1]` from `L_-[j, k]` and `L_-[j, 1]` from `L_+[j, k]` for `j ∈ [l, r)`. -/
def relaxInitRange (k l r : ℕ) (hr : r ≤ n) (st : NK2State n) : TimeM ℕ (NK2State n) := do
  let rowInc ← relaxInitLoop r hr (st.getRow false k) l (st.getRow true 1)
  let st1 := st.setRow true 1 rowInc
  let rowDec ← relaxInitLoop r hr (st1.getRow true k) l (st1.getRow false 1)
  return st1.setRow false 1 rowDec

/-- Specification of `relaxInitRange`: preserves `DPTableValid`, is monotonic, ensures
`1 ≤ L_±[j, 1]` and `L_∓[j, k] ≤ L_±[j, 1]` on `[l, r)`, and runs in `2 * (r - l)` ticks. -/
theorem relaxInitRange_spec {k l r : ℕ} {S : Fin n → α} (hk : 3 ≤ k)
    (hlr : l ≤ r) (hr : r ≤ n) {st : NK2State n} (hv : DPTableValid k S st) :
    let out := relaxInitRange k l r hr st
    DPTableValid k S out.ret ∧
      (∀ d' i' j, (st.getCell d' i' j).len ≤ (out.ret.getCell d' i' j).len) ∧
      (∀ (dir : Bool) (j : Fin n), l ≤ j.val → j.val < r →
        1 ≤ (out.ret.getCell dir 1 j).len ∧
        (st.getCell (!dir) k j).len ≤ (out.ret.getCell dir 1 j).len) ∧
      out.time = 2 * (r - l) := by
  have hstep : ∀ (dir : Bool) (st0 : NK2State n) (hv0 : DPTableValid k S st0),
      let out0 := relaxInitLoop r hr (st0.getRow (!dir) k) l (st0.getRow dir 1)
      let st' := st0.setRow dir 1 out0.ret
      DPTableValid k S st' ∧
        (∀ d' i' j, (st0.getCell d' i' j).len ≤ (st'.getCell d' i' j).len) ∧
        (∀ j : Fin n, l ≤ j.val → j.val < r →
          1 ≤ (st'.getCell dir 1 j).len ∧
          (st0.getCell (!dir) k j).len ≤ (st'.getCell dir 1 j).len) ∧
        out0.time = r - l := by
    intro dir st0 hv0
    have hopp_sz : (st0.getRow (!dir) k).size = n := st0.getRow_size hv0 (!dir) (by omega)
    have hcur_sz : (st0.getRow dir 1).size = n := st0.getRow_size hv0 dir (by omega)
    have hlp := relaxInitLoop_spec r hr (st0.getRow (!dir) k) hopp_sz l hlr
      (st0.getRow dir 1) hcur_sz
    set out0 := relaxInitLoop r hr (st0.getRow (!dir) k) l (st0.getRow dir 1)
    have hrow_sz : out0.ret.size = n := hlp.1
    have hmono_row : ∀ j : Fin n,
        (st0.getCell dir 1 j).len ≤ (out0.ret[j.val]'(hrow_sz.symm ▸ j.isLt)).len := by
      intro j
      by_cases hj : l ≤ j.val ∧ j.val < r
      · rw [hlp.2.2.1 j.val j.isLt hj.1 hj.2, st0.getRow_getElem hv0 dir (by omega) j]
        dsimp only [relaxInitEntry]; split_ifs <;> omega
      · rw [hlp.2.1 j.val j.isLt (by omega), st0.getRow_getElem hv0 dir (by omega) j]
    have hv' : DPTableValid k S (st0.setRow dir 1 out0.ret) := by
      refine dpTableValid_setRow hv0 le_rfl (by omega) hrow_sz hmono_row (fun j hne hpos => ?_)
      refine ⟨fun _ => ?_, fun h2 => by omega, fun hk1 => by omega⟩
      have hj : l ≤ j.val ∧ j.val < r := by
        by_contra hnot
        have heq := hlp.2.1 j.val j.isLt (by omega)
        rw [st0.getRow_getElem hv0 dir (by omega) j] at heq
        exact hne heq
      have heq := hlp.2.2.1 j.val j.isLt hj.1 hj.2
      rw [st0.getRow_getElem hv0 dir (by omega) j,
        st0.getRow_getElem hv0 (!dir) (by omega) j] at heq
      dsimp only [relaxInitEntry] at heq
      split_ifs at heq with hgt hlt
      · right
        have hpos_opp : 0 < (st0.getCell (!dir) k j).len := by omega
        obtain ⟨j', ip, hp, hltj, hval, hip, hpos', hle'⟩ :=
          (hv0.cell_valid (!dir) k (by omega) le_rfl j hpos_opp).2.2 rfl
        have hne_d : (!dir) ≠ dir := by cases dir <;> decide
        refine ⟨j', ip, by rw [heq]; exact hp, hltj, hval, hip, ?_, ?_⟩
        · rw [NK2State.getCell_setRow_ne j' (.inl hne_d)]; exact hpos'
        · rw [NK2State.getCell_setRow_ne j' (.inl hne_d), heq]; exact hle'
      · exact absurd heq hne
      · left; rw [heq]; exact ⟨rfl, rfl⟩
      · exact absurd heq hne
    refine ⟨hv', fun d' i' j => ?_, fun j hj1 hj2 => ?_, hlp.2.2.2⟩
    · by_cases hsame : d' = dir ∧ i' = 1
      · rcases hsame with ⟨hd, hi⟩
        subst d'; subst i'
        rw [NK2State.getCell_setRow_eq hv0 (by omega) hrow_sz]
        exact hmono_row j
      · rw [NK2State.getCell_setRow_ne j (by
          by_cases hd : d' = dir
          · exact .inr (fun hi => hsame ⟨hd, hi⟩)
          · exact .inl hd)]
    · rw [NK2State.getCell_setRow_eq hv0 (by omega) hrow_sz,
        hlp.2.2.1 j.val j.isLt hj1 hj2, st0.getRow_getElem hv0 dir (by omega) j,
        st0.getRow_getElem hv0 (!dir) (by omega) j]
      dsimp only [relaxInitEntry]
      split_ifs <;> dsimp only at * <;> constructor <;> omega
  have h1 := hstep true st hv
  set out1 := relaxInitLoop r hr (st.getRow false k) l (st.getRow true 1)
  set st1 := st.setRow true 1 out1.ret
  have h2 := hstep false st1 h1.1
  set out2 := relaxInitLoop r hr (st1.getRow true k) l (st1.getRow false 1)
  have hret : (relaxInitRange k l r hr st).ret = st1.setRow false 1 out2.ret := by
    simp [relaxInitRange, out1, st1, out2]
  have htime : (relaxInitRange k l r hr st).time = out1.time + out2.time := by
    simp [relaxInitRange, out1, st1, out2]
  dsimp only
  rw [hret, htime]
  refine ⟨h2.1, fun d' i' j => le_trans (h1.2.1 d' i' j) (h2.2.1 d' i' j), fun dir j hj1 hj2 => ?_,
    ?_⟩
  · cases dir
    · have hst1_k : st1.getCell true k j = st.getCell true k j :=
        NK2State.getCell_setRow_ne j (.inr (by omega))
      have h2' := h2.2.2.1 j hj1 hj2
      simpa [hst1_k] using h2'
    · have h1' := h1.2.2.1 j hj1 hj2
      have hm := h2.2.1 true 1 j
      exact ⟨le_trans h1'.1 hm, le_trans h1'.2 hm⟩
  · have ht1 : out1.time = r - l := h1.2.2.2
    have ht2 : out2.time = r - l := h2.2.2.2
    omega

/-- Dispatching intra-part pile sweep for a raw optional source row. -/
private def intraPartRawSweep (S : Fin n → α) (part : DecompPart n) (hr : part.r ≤ n)
    (dir : Bool) (srcOpt : Option (Array (DPEntry n))) (dstRow : Array (DPEntry n))
    (predIdx : ℕ) : TimeM ℕ (Array (DPEntry n)) :=
  if part.isOdd == dir then
    oppDirPilesSweep S (dirLt dir) part.piles srcOpt dstRow (dir, predIdx)
  else
    sameDirPilesSweep S (dirLt dir) part.l part.r hr part.piles srcOpt dstRow (dir, predIdx)

private theorem intraPartRawSweep_spec {k : ℕ} {S : Fin n → α}
    {part : DecompPart n} (hpv : DecompPartValid k S part) (hr : part.r ≤ n)
    (dir : Bool) (srcOpt : Option (Array (DPEntry n))) (dstRow : Array (DPEntry n))
    (predIdx : ℕ) (hdst_sz : dstRow.size = n) (hsrc_sz : ∀ s, srcOpt = some s → s.size = n) :
    let rawOut := intraPartRawSweep S part hr dir srcOpt dstRow predIdx
    ∃ (hsz : rawOut.ret.size = n),
      (∀ u (hu : u < n), (u < part.l ∨ part.r ≤ u) →
        rawOut.ret[u]'(hsz.symm ▸ hu) = dstRow[u]'(hdst_sz.symm ▸ hu)) ∧
      (∀ j : Fin n,
        (dstRow[j.val]'(hdst_sz.symm ▸ j.isLt)).len ≤
          (rawOut.ret[j.val]'(hsz.symm ▸ j.isLt)).len) ∧
      (∀ j : Fin n, part.l ≤ j.val → j.val < part.r →
        rawOut.ret[j.val]'(hsz.symm ▸ j.isLt) = dstRow[j.val]'(hdst_sz.symm ▸ j.isLt) ∨
        ∃ h : Fin n, part.l ≤ h.val ∧ h < j ∧ dirLt dir (S h) (S j) = true ∧
          0 < readDPLen srcOpt rawOut.ret h ∧
          rawOut.ret[j.val]'(hsz.symm ▸ j.isLt) =
            ⟨readDPLen srcOpt rawOut.ret h + 1, some (h, dir, predIdx)⟩) ∧
      (∀ j : Fin n, part.l ≤ j.val → j.val < part.r →
        ∀ h : Fin n, part.l ≤ h.val → h < j → dirLt dir (S h) (S j) = true →
        0 < readDPLen srcOpt rawOut.ret h →
        readDPLen srcOpt rawOut.ret h + 1 ≤
          (rawOut.ret[j.val]'(hsz.symm ▸ j.isLt)).len) ∧
      rawOut.time ≤ (15 * k + 4) * (part.r - part.l) := by
  have hpiles_k : part.piles.size ≤ k := hpv.piles_size_le_k
  have hpiles_len : part.piles.size ≤ part.r - part.l := hpv.piles_size_le_len
  unfold intraPartRawSweep
  by_cases hmode : (part.isOdd == dir) = true
  · simp only [hmode, ↓reduceIte]
    have hpw : ∀ (p : ℕ) (hp : p < part.piles.size),
        (part.piles[p]'hp).Pairwise (fun u v => u < v ∧ dirLt dir (S v) (S u) = true) := by
      intro p hp
      cases hodd : part.isOdd <;> cases dir <;> simp only [hodd, beq_self_eq_true, Bool.true_beq,
        Bool.false_beq, Bool.not_true, Bool.false_eq_true] at hmode
      · exact (isIncSubseq_iff.mp ((hpv.even_piles hodd).1 p hp).1).imp fun h =>
          ⟨h.1, by simp [dirLt, h.2]⟩
      · exact (isDecSubseq_iff.mp ((hpv.odd_piles hodd).1 p hp).1).imp fun h =>
          ⟨h.1, by simp [dirLt, h.2]⟩
    have hrg : ∀ (p : ℕ) (hp : p < part.piles.size), InRange part.l part.r (part.piles[p]'hp) := by
      intro p hp
      cases hodd : part.isOdd
      · exact ((hpv.even_piles hodd).1 p hp).2
      · exact ((hpv.odd_piles hodd).1 p hp).2
    have hplt : ∀ (p q : ℕ) (hp : p < part.piles.size) (hq : q < part.piles.size) (u v : Fin n),
        u ∈ part.piles[p]'hp → v ∈ part.piles[q]'hq → u < v →
        dirLt dir (S u) (S v) = true → p < q := by
      intro p q hp hq u v hu hv huv hlt
      cases hodd : part.isOdd <;> cases dir <;> simp only [hodd, beq_self_eq_true, Bool.true_beq,
        Bool.false_beq, Bool.not_true, Bool.false_eq_true] at hmode
      · simp only [dirLt, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hlt
        exact (hpv.even_piles hodd).2 p q hp hq u v hu hv huv hlt
      · simp only [dirLt, ↓reduceIte, decide_eq_true_eq] at hlt
        exact (hpv.odd_piles hodd).2 p q hp hq u v hu hv huv hlt
    have hsp := oppDirPilesSweep_spec S (dirLt dir) (strictCmp_dirLt dir) part.l part.r
      (le_of_lt hpv.lt_r) hr part.piles srcOpt dstRow (dir, predIdx) hdst_sz hsrc_sz
      hpw hrg hpv.piles_perm hplt
    refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, ?_⟩
    have ht := hsp.2.2.2.2.2
    nlinarith
  · simp only [hmode, Bool.false_eq_true, ↓reduceIte]
    have hpw : ∀ (p : ℕ) (hp : p < part.piles.size),
        (part.piles[p]'hp).Pairwise (fun u v => u < v ∧ dirLt dir (S u) (S v) = true) := by
      intro p hp
      cases hodd : part.isOdd <;> cases dir <;> simp only [hodd, beq_self_eq_true, Bool.true_beq,
        Bool.false_beq, Bool.not_true, Bool.false_eq_true, not_true_eq_false] at hmode
      · exact (isIncSubseq_iff.mp ((hpv.even_piles hodd).1 p hp).1).imp fun h =>
          ⟨h.1, by simp [dirLt, h.2]⟩
      · exact (isDecSubseq_iff.mp ((hpv.odd_piles hodd).1 p hp).1).imp fun h =>
          ⟨h.1, by simp [dirLt, h.2]⟩
    have hrg : ∀ (p : ℕ) (hp : p < part.piles.size), InRange part.l part.r (part.piles[p]'hp) := by
      intro p hp
      cases hodd : part.isOdd
      · exact ((hpv.even_piles hodd).1 p hp).2
      · exact ((hpv.odd_piles hodd).1 p hp).2
    have hsp := sameDirPilesSweep_spec S (dirLt dir) (strictCmp_dirLt dir) part.l part.r
      (le_of_lt hpv.lt_r) hr part.piles srcOpt dstRow (dir, predIdx) hdst_sz hsrc_sz
      hpw hrg hpv.piles_perm
    refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, ?_⟩
    have ht := hsp.2.2.2.2.2
    have hsq : part.piles.size * part.piles.size ≤ k * (part.r - part.l) :=
      Nat.mul_le_mul hpiles_k hpiles_len
    nlinarith

/-- Single intra-part pile sweep for direction `dir`: supports both `srcIdxOpt = some (i - 1)`
and in-place `srcIdxOpt = none` (for `i = k`). -/
private def intraPartSweepDir (S : Fin n → α) (part : DecompPart n) (hr : part.r ≤ n)
    (dir : Bool) (srcIdxOpt : Option ℕ) (dstIdx predIdx : ℕ) (st : NK2State n) :
    TimeM ℕ (NK2State n) := do
  let row ← intraPartRawSweep S part hr dir (srcIdxOpt.map (st.getRow dir))
    (st.getRow dir dstIdx) predIdx
  return st.setRow dir dstIdx row

private theorem intraPartSweepDir_spec {k : ℕ} {S : Fin n → α} (hk : 3 ≤ k)
    {part : DecompPart n} (hpv : DecompPartValid k S part) (hr : part.r ≤ n)
    (dir : Bool) {srcIdxOpt : Option ℕ} {dstIdx predIdx : ℕ}
    (hdst2 : 2 ≤ dstIdx) (hdstk : dstIdx ≤ k)
    (hpred_spec : match srcIdxOpt with
      | some s => 1 ≤ s ∧ s ≤ k ∧ predIdx = s ∧
          (dstIdx < k → s = dstIdx - 1) ∧ (dstIdx = k → s = k - 1 ∨ s = k) ∧ s ≠ dstIdx
      | none => dstIdx = k ∧ predIdx = k)
    {st : NK2State n} (hv : DPTableValid k S st) :
    let out := intraPartSweepDir S part hr dir srcIdxOpt dstIdx predIdx st
    DPTableValid k S out.ret ∧
      (∀ d' i' j, (st.getCell d' i' j).len ≤ (out.ret.getCell d' i' j).len) ∧
      (∀ j h : Fin n, part.l ≤ h.val → h < j → j.val < part.r →
        (if dir then S h < S j else S j < S h) →
        match srcIdxOpt with
        | some s => 0 < (st.getCell dir s h).len →
            (st.getCell dir s h).len + 1 ≤ (out.ret.getCell dir dstIdx j).len
        | none => 0 < (out.ret.getCell dir dstIdx h).len →
            (out.ret.getCell dir dstIdx h).len + 1 ≤ (out.ret.getCell dir dstIdx j).len) ∧
      out.time ≤ (15 * k + 4) * (part.r - part.l) := by
  cases srcIdxOpt with
  | none =>
    rcases hpred_spec with ⟨hdst_k, hpred_k⟩
    subst dstIdx; subst predIdx
    have hdst_sz : (st.getRow dir k).size = n := st.getRow_size hv dir (by omega)
    have hsrc_sz : ∀ s, (none : Option (Array (DPEntry n))) = some s → s.size = n :=
      fun _ h => by cases h
    obtain ⟨hsz, hout_out, hmono_raw, hnew_raw, hopt_raw, htime_raw⟩ :=
      intraPartRawSweep_spec hpv hr dir none (st.getRow dir k) k hdst_sz hsrc_sz
    set rawOut := intraPartRawSweep S part hr dir none (st.getRow dir k) k
    have hout_ret : (intraPartSweepDir S part hr dir none k k st).ret =
        st.setRow dir k rawOut.ret := by simp [intraPartSweepDir, rawOut]
    have hout_time : (intraPartSweepDir S part hr dir none k k st).time = rawOut.time := by
      simp [intraPartSweepDir, rawOut]
    have hread_eq : ∀ h : Fin n,
        readDPLen none rawOut.ret h = ((st.setRow dir k rawOut.ret).getCell dir k h).len := by
      intro h
      rw [readDPLen_eq_of_size hsz hsrc_sz, NK2State.getCell_setRow_eq hv (by omega) hsz]
    have hmono_row : ∀ j : Fin n,
        (st.getCell dir k j).len ≤ (rawOut.ret[j.val]'(hsz.symm ▸ j.isLt)).len := by
      intro j
      rw [← st.getRow_getElem hv dir (by omega) j]
      exact hmono_raw j
    have hv' : DPTableValid k S (st.setRow dir k rawOut.ret) := by
      refine dpTableValid_setRow hv (by omega) le_rfl hsz hmono_row (fun j hne _ => ?_)
      have hj : part.l ≤ j.val ∧ j.val < part.r := by
        by_contra hnot
        have heq := hout_out j.val j.isLt (by omega)
        rw [st.getRow_getElem hv dir (by omega) j] at heq
        exact hne heq
      rcases hnew_raw j hj.1 hj.2 with hsame | ⟨h, _, hhj, hlt_dir, hpos_r, heq_new⟩
      · rw [st.getRow_getElem hv dir (by omega) j] at hsame
        exact absurd hsame hne
      · have hval : if dir then S h < S j else S j < S h :=
          (dirLt_eq_true_iff dir (S h) (S j)).mp hlt_dir
        refine ⟨fun h1 => by omega, fun _ hlt_k => by omega, fun _ => ?_⟩
        refine ⟨h, k, by rw [heq_new], hhj, hval, .inr rfl, ?_, ?_⟩
        · rwa [← hread_eq h]
        · rw [heq_new, ← hread_eq h]
    dsimp only
    rw [hout_ret, hout_time]
    refine ⟨hv', fun d' i' j => ?_, fun j h hh1 hhj hj2 hval hpos => ?_, htime_raw⟩
    · by_cases hsame : d' = dir ∧ i' = k
      · rcases hsame with ⟨hd, hi⟩; subst d'; subst i'
        rw [NK2State.getCell_setRow_eq hv (by omega) hsz]
        exact hmono_row j
      · rw [NK2State.getCell_setRow_ne j (by
          by_cases hd : d' = dir
          · exact .inr (fun hi => hsame ⟨hd, hi⟩)
          · exact .inl hd)]
    · have hj1 : part.l ≤ j.val := by have := Fin.lt_def.mp hhj; omega
      have hopt := hopt_raw j hj1 hj2 h hh1 hhj ((dirLt_eq_true_iff dir (S h) (S j)).mpr hval)
        (by rwa [hread_eq h])
      rw [NK2State.getCell_setRow_eq hv (by omega) hsz j]
      rwa [hread_eq h] at hopt
  | some s =>
    rcases hpred_spec with ⟨hs1, hsk, hpred_s, hslt, hsk_or, hsne⟩
    subst predIdx
    have hdst_sz : (st.getRow dir dstIdx).size = n := st.getRow_size hv dir (by omega)
    have hsrc_sz : ∀ arr, some (st.getRow dir s) = some arr → arr.size = n := by
      intro arr harr; cases harr; exact st.getRow_size hv dir (by omega)
    obtain ⟨hsz, hout_out, hmono_raw, hnew_raw, hopt_raw, htime_raw⟩ :=
      intraPartRawSweep_spec hpv hr dir (some (st.getRow dir s)) (st.getRow dir dstIdx) s
        hdst_sz hsrc_sz
    set rawOut := intraPartRawSweep S part hr dir (some (st.getRow dir s))
      (st.getRow dir dstIdx) s
    have hout_ret : (intraPartSweepDir S part hr dir (some s) dstIdx s st).ret =
        st.setRow dir dstIdx rawOut.ret := by simp [intraPartSweepDir, rawOut]
    have hout_time : (intraPartSweepDir S part hr dir (some s) dstIdx s st).time =
        rawOut.time := by simp [intraPartSweepDir, rawOut]
    have hread_eq : ∀ h : Fin n,
        readDPLen (some (st.getRow dir s)) rawOut.ret h = (st.getCell dir s h).len := by
      intro h
      rw [readDPLen_eq_of_size hsz hsrc_sz]
      dsimp only
      rw [st.getRow_getElem hv dir (by omega) h]
    have hmono_row : ∀ j : Fin n,
        (st.getCell dir dstIdx j).len ≤ (rawOut.ret[j.val]'(hsz.symm ▸ j.isLt)).len := by
      intro j
      rw [← st.getRow_getElem hv dir (by omega) j]
      exact hmono_raw j
    have hv' : DPTableValid k S (st.setRow dir dstIdx rawOut.ret) := by
      refine dpTableValid_setRow hv (by omega) hdstk hsz hmono_row (fun j hne _ => ?_)
      have hj : part.l ≤ j.val ∧ j.val < part.r := by
        by_contra hnot
        have heq := hout_out j.val j.isLt (by omega)
        rw [st.getRow_getElem hv dir (by omega) j] at heq
        exact hne heq
      rcases hnew_raw j hj.1 hj.2 with hsame | ⟨h, _, hhj, hlt_dir, hpos_r, heq_new⟩
      · rw [st.getRow_getElem hv dir (by omega) j] at hsame
        exact absurd hsame hne
      · have hval : if dir then S h < S j else S j < S h :=
          (dirLt_eq_true_iff dir (S h) (S j)).mp hlt_dir
        have hst'_s : (st.setRow dir dstIdx rawOut.ret).getCell dir s h = st.getCell dir s h :=
          NK2State.getCell_setRow_ne h (.inr hsne)
        rw [hread_eq h] at hpos_r heq_new
        refine ⟨fun h1 => by omega, fun _ hlt_k => ?_, fun heq_k => ?_⟩
        · have hs_eq : s = dstIdx - 1 := hslt hlt_k
          refine ⟨h, by rw [heq_new, hs_eq], hhj, hval, by rw [← hs_eq, hst'_s]; exact hpos_r,
            by rw [heq_new, ← hs_eq, hst'_s]⟩
        · refine ⟨h, s, by rw [heq_new], hhj, hval, hsk_or heq_k, by rw [hst'_s]; exact hpos_r,
            by rw [heq_new, hst'_s]⟩
    dsimp only
    rw [hout_ret, hout_time]
    refine ⟨hv', fun d' i' j => ?_, fun j h hh1 hhj hj2 hval hpos => ?_, htime_raw⟩
    · by_cases hsame : d' = dir ∧ i' = dstIdx
      · rcases hsame with ⟨hd, hi⟩; subst d'; subst i'
        rw [NK2State.getCell_setRow_eq hv (by omega) hsz]
        exact hmono_row j
      · rw [NK2State.getCell_setRow_ne j (by
          by_cases hd : d' = dir
          · exact .inr (fun hi => hsame ⟨hd, hi⟩)
          · exact .inl hd)]
    · have hj1 : part.l ≤ j.val := by have := Fin.lt_def.mp hhj; omega
      have hopt := hopt_raw j hj1 hj2 h hh1 hhj ((dirLt_eq_true_iff dir (S h) (S j)).mpr hval)
        (by rwa [hread_eq h])
      rw [NK2State.getCell_setRow_eq hv (by omega) hsz j]
      rwa [hread_eq h] at hopt

/-- Intra-part levels loop `i = cur..k` (reading `i - 1 → i`) followed by in-place `k → k`. -/
private def intraPartLevelsLoop (S : Fin n → α) (part : DecompPart n) (hr : part.r ≤ n)
    (dir : Bool) (k cur : ℕ) (st : NK2State n) : TimeM ℕ (NK2State n) :=
  if _h : cur ≤ k then do
    let st1 ← intraPartSweepDir S part hr dir (some (cur - 1)) cur (cur - 1) st
    intraPartLevelsLoop S part hr dir k (cur + 1) st1
  else
    pure st
termination_by k + 1 - cur

private def intraPartDirSweep (S : Fin n → α) (part : DecompPart n) (hr : part.r ≤ n)
    (dir : Bool) (k : ℕ) (st : NK2State n) : TimeM ℕ (NK2State n) := do
  let st1 ← intraPartLevelsLoop S part hr dir k 2 st
  intraPartSweepDir S part hr dir none k k st1

private theorem intraPartLevelsLoop_spec {k : ℕ} {S : Fin n → α} (hk : 3 ≤ k)
    {part : DecompPart n} (hpv : DecompPartValid k S part) (hr : part.r ≤ n) (dir : Bool) :
    ∀ (cur : ℕ), 2 ≤ cur → cur ≤ k + 1 → ∀ (st : NK2State n),
      DPTableValid k S st →
      let out := intraPartLevelsLoop S part hr dir k cur st
      DPTableValid k S out.ret ∧
        (∀ d' i' j, (st.getCell d' i' j).len ≤ (out.ret.getCell d' i' j).len) ∧
        (∀ (chain : List (Fin n)) (startLvl : ℕ),
          cur - 1 ≤ startLvl → startLvl + chain.length - 1 ≤ k →
          ∀ (hlen : 0 < chain.length),
          InRange part.l part.r chain →
          chain.Pairwise (fun u v => u < v ∧ (if dir then S u < S v else S v < S u)) →
          0 < (st.getCell dir startLvl (chain[0]'hlen)).len →
          ∀ (t : ℕ) (ht : t < chain.length),
            (st.getCell dir startLvl (chain[0]'hlen)).len + t ≤
              (out.ret.getCell dir (startLvl + t) (chain[t]'ht)).len) ∧
        out.time ≤ (k + 1 - cur) * ((15 * k + 4) * (part.r - part.l)) := by
  intro cur
  induction hrem : k + 1 - cur generalizing cur with
  | zero =>
    intro hcur2 hcurk st hv
    have hnot : ¬ cur ≤ k := by omega
    have hret : (intraPartLevelsLoop S part hr dir k cur st).ret = st := by
      rw [intraPartLevelsLoop]; simp [hnot]
    have htime : (intraPartLevelsLoop S part hr dir k cur st).time = 0 := by
      rw [intraPartLevelsLoop]; simp [hnot]
    dsimp only
    rw [hret, htime]
    refine ⟨hv, fun _ _ _ => le_rfl, fun chain startLvl hs1 hsk hlen _ _ _ t ht => ?_,
      Nat.zero_le _⟩
    have ht0 : t = 0 := by omega
    subst ht0
    simp
  | succ d ih =>
    intro hcur2 hcurk st hv
    have hle : cur ≤ k := by omega
    have h1 := intraPartSweepDir_spec hk hpv hr dir (srcIdxOpt := some (cur - 1))
      (dstIdx := cur) (predIdx := cur - 1) hcur2 hle
      ⟨by omega, by omega, rfl, fun _ => rfl, fun heq => .inl (by omega), by omega⟩ hv
    set out1 := intraPartSweepDir S part hr dir (some (cur - 1)) cur (cur - 1) st
    have hrec := ih (cur + 1) (by omega) (by omega) (by omega) out1.ret h1.1
    set recOut := intraPartLevelsLoop S part hr dir k (cur + 1) out1.ret
    have hret : (intraPartLevelsLoop S part hr dir k cur st).ret = recOut.ret := by
      rw [intraPartLevelsLoop]
      simp only [hle, ↓reduceDIte, TimeM.ret_bind, out1, recOut]
    have htime : (intraPartLevelsLoop S part hr dir k cur st).time = out1.time + recOut.time := by
      rw [intraPartLevelsLoop]
      simp only [hle, ↓reduceDIte, TimeM.time_bind, out1, recOut]
    dsimp only
    rw [hret, htime]
    refine ⟨hrec.1, fun d' i' j => le_trans (h1.2.1 d' i' j) (hrec.2.1 d' i' j),
      fun chain startLvl hs1 hsk hlen hrg hpw hpos0 t ht => ?_, ?_⟩
    · by_cases hs_gt : cur ≤ startLvl
      · have hpos1 : 0 < (out1.ret.getCell dir startLvl (chain[0]'hlen)).len :=
          lt_of_lt_of_le hpos0 (h1.2.1 dir startLvl _)
        have hr := hrec.2.2.1 chain startLvl (by omega) hsk hlen hrg hpw hpos1 t ht
        have hm := h1.2.1 dir startLvl (chain[0]'hlen)
        omega
      · have hseq : startLvl = cur - 1 := by omega
        cases t with
        | zero =>
          simpa using le_trans (h1.2.1 dir startLvl (chain[0]'ht))
            (hrec.2.1 dir startLvl (chain[0]'ht))
        | succ t' =>
          have hpair := (List.pairwise_iff_getElem.mp hpw) 0 1 hlen (by omega) (by omega)
          have hrg0 := inRange_iff.mp hrg (chain[0]'hlen) (List.getElem_mem _)
          have hrg1 := inRange_iff.mp hrg (chain[1]'(by omega)) (List.getElem_mem _)
          have hstep1 : (st.getCell dir startLvl (chain[0]'hlen)).len + 1 ≤
              (out1.ret.getCell dir cur (chain[1]'(by omega))).len := by
            have := h1.2.2.1 (chain[1]'(by omega)) (chain[0]'hlen) hrg0.1 hpair.1 hrg1.2
              hpair.2 (by rwa [← hseq])
            rwa [← hseq] at this
          have htail_len : 0 < chain.tail.length := by simp; omega
          have htail_rg : InRange part.l part.r chain.tail :=
            inRange_iff.mpr fun x hx => inRange_iff.mp hrg x (List.mem_of_mem_tail hx)
          have htail_pw : chain.tail.Pairwise
              (fun u v => u < v ∧ (if dir then S u < S v else S v < S u)) := by
            cases chain with
            | nil => simp at hlen
            | cons _ _ => exact (List.pairwise_cons.mp hpw).2
          have htail0 : chain.tail[0]'htail_len = chain[1]'(by omega) := by
            cases chain with
            | nil => simp at hlen
            | cons _ _ => rfl
          have hpos1 : 0 < (out1.ret.getCell dir cur (chain.tail[0]'htail_len)).len := by
            rw [htail0]; omega
          have htail_t : chain.tail[t']'(by simp; omega) = chain[t' + 1]'ht := by
            cases chain with
            | nil => simp at hlen
            | cons _ _ => rfl
          have hr := hrec.2.2.1 chain.tail cur (by omega) (by simp; omega) htail_len htail_rg
            htail_pw hpos1 t' (by simp; omega)
          rw [htail0, htail_t] at hr
          have heq_lvl : startLvl + (t' + 1) = cur + t' := by omega
          rw [heq_lvl]
          omega
    · have ht1 := h1.2.2.2
      have htr := hrec.2.2.2
      nlinarith

/-- One full iteration of the `repeat 4 times` intra-part phase (`main.tex:304-319`). -/
def intraPartIter (S : Fin n → α) (k : ℕ) (part : DecompPart n) (hr : part.r ≤ n)
    (st : NK2State n) : TimeM ℕ (NK2State n) := do
  let st1 ← relaxInitRange k part.l part.r hr st
  let st2 ← intraPartDirSweep S part hr true k st1
  intraPartDirSweep S part hr false k st2

/-- Specification of one `intraPartIter`: preserves `DPTableValid`, is monotonic, runs in
`(30 * k * k + 8 * k + 2) * (part.r - part.l)` ticks, and propagates coverage across an entire
monotone run `[a, b]` inside `[part.l, part.r)`. -/
theorem intraPartIter_spec {k : ℕ} {S : Fin n → α} (hk : 3 ≤ k)
    {part : DecompPart n} (hpv : DecompPartValid k S part) (hr : part.r ≤ n)
    {st : NK2State n} (hv : DPTableValid k S st) :
    let out := intraPartIter S k part hr st
    DPTableValid k S out.ret ∧
      (∀ d' i' j, (st.getCell d' i' j).len ≤ (out.ret.getCell d' i' j).len) ∧
      (∀ (dir : Bool) (idx : List (Fin n)), IsSubseqIdx idx →
        ∀ (a b startPos : ℕ) (has : a ≤ startPos) (hsb : startPos ≤ b) (hbl : b < idx.length),
          (∀ i j (hi : i < idx.length) (hj : j < idx.length), a ≤ i → i < j → j ≤ b →
            if dir then S (idx[i]'hi) < S (idx[j]'hj) else S (idx[j]'hj) < S (idx[i]'hi)) →
          part.l ≤ (idx[startPos]'(by omega)).val →
          ((startPos = a ∧ (a = 0 ∨ a + 1 ≤ (st.getCell (!dir) k (idx[a]'(by omega))).len)) ∨
            (a < startPos ∧
              startPos + 1 ≤
                (st.getCell dir (min (startPos - a + 1) k) (idx[startPos]'(by omega))).len)) →
          ∀ (pos : ℕ) (hpos : pos < idx.length), startPos ≤ pos → pos ≤ b →
            (idx[pos]'hpos).val < part.r →
            (pos = a → pos + 1 ≤ (out.ret.getCell dir 1 (idx[pos]'hpos)).len) ∧
            (a < pos →
              pos + 1 ≤ (out.ret.getCell dir (min (pos - a + 1) k) (idx[pos]'hpos)).len)) ∧
      out.time ≤ (30 * k * k + 8 * k + 2) * (part.r - part.l) := by
  have h1 := relaxInitRange_spec hk (le_of_lt hpv.lt_r) hr hv
  set out1 := relaxInitRange k part.l part.r hr st
  have hdir_spec : ∀ (dir : Bool) (st0 : NK2State n) (hv0 : DPTableValid k S st0),
      let outD := intraPartDirSweep S part hr dir k st0
      DPTableValid k S outD.ret ∧
        (∀ d' i' j, (st0.getCell d' i' j).len ≤ (outD.ret.getCell d' i' j).len) ∧
        (∀ (idx : List (Fin n)), IsSubseqIdx idx →
          ∀ (a b startPos : ℕ) (has : a ≤ startPos) (hsb : startPos ≤ b) (hbl : b < idx.length),
            (∀ i j (hi : i < idx.length) (hj : j < idx.length), a ≤ i → i < j → j ≤ b →
              if dir then S (idx[i]'hi) < S (idx[j]'hj) else S (idx[j]'hj) < S (idx[i]'hi)) →
            part.l ≤ (idx[startPos]'(by omega)).val →
            startPos + 1 ≤
              (st0.getCell dir (min (startPos - a + 1) k) (idx[startPos]'(by omega))).len →
            ∀ (pos : ℕ) (hpos : pos < idx.length), startPos ≤ pos → pos ≤ b →
              (idx[pos]'hpos).val < part.r →
              pos + 1 ≤ (outD.ret.getCell dir (min (pos - a + 1) k) (idx[pos]'hpos)).len) ∧
        outD.time ≤ k * ((15 * k + 4) * (part.r - part.l)) := by
    intro dir st0 hv0
    have hlv := intraPartLevelsLoop_spec hk hpv hr dir 2 le_rfl (by omega) st0 hv0
    set lvOut := intraPartLevelsLoop S part hr dir k 2 st0
    have hex := intraPartSweepDir_spec hk hpv hr dir (srcIdxOpt := none)
      (dstIdx := k) (predIdx := k) (by omega) le_rfl ⟨rfl, rfl⟩ hlv.1
    set exOut := intraPartSweepDir S part hr dir none k k lvOut.ret
    have hret : (intraPartDirSweep S part hr dir k st0).ret = exOut.ret := by
      simp [intraPartDirSweep, lvOut, exOut]
    have htime : (intraPartDirSweep S part hr dir k st0).time = lvOut.time + exOut.time := by
      simp [intraPartDirSweep, lvOut, exOut]
    dsimp only
    rw [hret, htime]
    refine ⟨hex.1, fun d' i' j => le_trans (hlv.2.1 d' i' j) (hex.2.1 d' i' j),
      fun idx hsub a b startPos has hsb hbl hmono_run hstart_l hstart_cov pos hpos hsp hpb hpos_r =>
        ?_, ?_⟩
    · have hpw_idx := List.pairwise_iff_getElem.mp (isSubseqIdx_iff.mp hsub)
      have hin_range : ∀ p (hp : p < idx.length), startPos ≤ p → p ≤ pos →
          part.l ≤ (idx[p]'hp).val ∧ (idx[p]'hp).val < part.r := by
        intro p hp h1' h2'
        constructor
        · by_cases heq : startPos = p
          · subst heq; exact hstart_l
          · exact le_trans hstart_l (le_of_lt (Fin.lt_def.mp (hpw_idx startPos p (by omega) hp
              (by omega))))
        · by_cases heq : p = pos
          · subst heq; exact hpos_r
          · exact lt_trans (Fin.lt_def.mp (hpw_idx p pos hp hpos (by omega))) hpos_r
      have hphase1 : ∀ p (hp : p < idx.length), startPos ≤ p → p ≤ pos → p - a + 1 ≤ k →
          p + 1 ≤ (exOut.ret.getCell dir (p - a + 1) (idx[p]'hp)).len := by
        intro p hp hsp' hpp' hpk
        set chain := (idx.take (p + 1)).drop startPos
        have hch_len : chain.length = p - startPos + 1 := by simp [chain]; omega
        have hch_get : ∀ (t : ℕ) (ht : t < chain.length),
            chain[t]'ht = idx[startPos + t]'(by omega) := fun t ht => by simp [chain]
        have hch_rg : InRange part.l part.r chain := by
          rw [inRange_iff]
          intro x hx
          rw [List.mem_iff_getElem] at hx
          obtain ⟨t, ht, rfl⟩ := hx
          rw [hch_get t ht]
          exact hin_range (startPos + t) (by omega) (by omega) (by omega)
        have hch_pw : chain.Pairwise
            (fun u v => u < v ∧ (if dir then S u < S v else S v < S u)) := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          rw [hch_get i hi, hch_get j hj]
          exact ⟨hpw_idx (startPos + i) (startPos + j) (by omega) (by omega) (by omega),
            hmono_run (startPos + i) (startPos + j) (by omega) (by omega)
              (by omega) (by omega) (by omega)⟩
        have hch0 : chain[0]'(by omega) = idx[startPos]'(by omega) := by
          simpa using hch_get 0 (by omega)
        have hmin_s : min (startPos - a + 1) k = startPos - a + 1 := by omega
        have hpos0 : 0 < (st0.getCell dir (startPos - a + 1) (chain[0]'(by omega))).len := by
          rw [hch0]; rw [hmin_s] at hstart_cov; omega
        have hres := hlv.2.2.1 chain (startPos - a + 1) (by omega) (by omega) (by omega)
          hch_rg hch_pw hpos0 (p - startPos) (by omega)
        rw [hch0, hch_get (p - startPos) (by omega)] at hres
        have hidx_p : idx[startPos + (p - startPos)]'(by omega) = idx[p]'hp := by
          congr 1; omega
        have hlvl_p : startPos - a + 1 + (p - startPos) = p - a + 1 := by omega
        rw [hidx_p, hlvl_p] at hres
        rw [hmin_s] at hstart_cov
        exact le_trans (by omega) (le_trans hres (hex.2.1 dir (p - a + 1) (idx[p]'hp)))
      by_cases hpk : pos - a + 1 ≤ k
      · have hmin : min (pos - a + 1) k = pos - a + 1 := by omega
        rw [hmin]
        exact hphase1 pos hpos hsp le_rfl hpk
      · have hmin : min (pos - a + 1) k = k := by omega
        rw [hmin]
        let basePos := max startPos (a + k - 1)
        have hbase_le : basePos ≤ pos := by omega
        have hbase_cov :
            basePos + 1 ≤ (exOut.ret.getCell dir k (idx[basePos]'(by omega))).len := by
          by_cases hst_ge : a + k - 1 ≤ startPos
          · have hbeq : basePos = startPos := by omega
            have hmin_s : min (startPos - a + 1) k = k := by omega
            rw [hmin_s] at hstart_cov
            have h1' := le_trans hstart_cov (le_trans (hlv.2.1 dir k (idx[startPos]'(by omega)))
              (hex.2.1 dir k (idx[startPos]'(by omega))))
            have hidx_b : idx[basePos]'(by omega) = idx[startPos]'(by omega) := by congr 1
            rw [hidx_b, hbeq]; exact h1'
          · have hbeq : basePos = a + k - 1 := by omega
            have h1' := hphase1 basePos (by omega) (by omega) hbase_le (by omega)
            have hk_eq : basePos - a + 1 = k := by omega
            rwa [hk_eq] at h1'
        have hind : ∀ (d : ℕ) (hd : basePos + d ≤ pos),
            basePos + d + 1 ≤ (exOut.ret.getCell dir k (idx[basePos + d]'(by omega))).len := by
          intro d
          induction d with
          | zero => intro _; simpa using hbase_cov
          | succ d ihd =>
            intro hdle
            have hprev := ihd (by omega)
            have hrg_prev := hin_range (basePos + d) (by omega) (by omega) (by omega)
            have hrg_cur := hin_range (basePos + d + 1) (by omega) (by omega) (by omega)
            have hlt_idx := hpw_idx (basePos + d) (basePos + d + 1) (by omega) (by omega) (by omega)
            have hlt_val := hmono_run (basePos + d) (basePos + d + 1) (by omega) (by omega)
              (by omega) (by omega) (by omega)
            have hstep := hex.2.2.1 (idx[basePos + d + 1]'(by omega))
              (idx[basePos + d]'(by omega)) hrg_prev.1 hlt_idx hrg_cur.2 hlt_val (by omega)
            have hidx_eq : idx[basePos + (d + 1)]'(by omega) = idx[basePos + d + 1]'(by omega) := by
              congr 1
            rw [hidx_eq]
            omega
        have hfin := hind (pos - basePos) (by omega)
        have hpos_eq : basePos + (pos - basePos) = pos := by omega
        have hidx_pos : idx[basePos + (pos - basePos)]'(by omega) = idx[pos]'hpos := by congr 1
        rw [hidx_pos, hpos_eq] at hfin
        exact hfin
    · have ht1 := hlv.2.2.2
      have ht2 := hex.2.2.2
      have hk_eq : k + 1 - 2 + 1 = k := by omega
      nlinarith
  have h2 := hdir_spec true out1.ret h1.1
  set out2 := intraPartDirSweep S part hr true k out1.ret
  have h3 := hdir_spec false out2.ret h2.1
  set out3 := intraPartDirSweep S part hr false k out2.ret
  have hret : (intraPartIter S k part hr st).ret = out3.ret := by
    simp [intraPartIter, out1, out2, out3]
  have htime : (intraPartIter S k part hr st).time = out1.time + (out2.time + out3.time) := by
    simp [intraPartIter, out1, out2, out3]
  dsimp only
  rw [hret, htime]
  refine ⟨h3.1, fun d' i' j => le_trans (h1.2.1 d' i' j)
      (le_trans (h2.2.1 d' i' j) (h3.2.1 d' i' j)),
      fun dir idx hsub a b startPos has hsb hbl hmono_run hstart_l hstart_cov
        pos hpos hsp hpb hpos_r => ?_, ?_⟩
  · have hstart_r : (idx[startPos]'(by omega)).val < part.r := by
      by_cases heq : startPos = pos
      · subst heq; exact hpos_r
      · exact lt_trans (Fin.lt_def.mp ((List.pairwise_iff_getElem.mp (isSubseqIdx_iff.mp hsub))
          startPos pos (by omega) hpos (by omega))) hpos_r
    have hcov1 : startPos + 1 ≤
        (out1.ret.getCell dir (min (startPos - a + 1) k) (idx[startPos]'(by omega))).len := by
      rcases hstart_cov with ⟨hsa_eq, ha0 | hak⟩ | ⟨hlt, hcov⟩
      · subst startPos
        have hmin1 : min (a - a + 1) k = 1 := by omega
        rw [hmin1]
        have hr1 := h1.2.2.1 dir (idx[a]'(by omega)) hstart_l hstart_r
        rcases ha0 with rfl
        exact hr1.1
      · subst startPos
        have hmin1 : min (a - a + 1) k = 1 := by omega
        rw [hmin1]
        have hr1 := h1.2.2.1 dir (idx[a]'(by omega)) hstart_l hstart_r
        exact le_trans hak hr1.2
      · exact le_trans hcov (h1.2.1 dir (min (startPos - a + 1) k) (idx[startPos]'(by omega)))
    have hcov_pos : pos + 1 ≤
        (out3.ret.getCell dir (min (pos - a + 1) k) (idx[pos]'hpos)).len := by
      cases dir
      · have hcov2 := le_trans hcov1 (h2.2.1 false (min (startPos - a + 1) k)
          (idx[startPos]'(by omega)))
        exact h3.2.2.1 idx hsub a b startPos has hsb hbl hmono_run hstart_l hcov2
          pos hpos hsp hpb hpos_r
      · have hcov2 := h2.2.2.1 idx hsub a b startPos has hsb hbl hmono_run hstart_l hcov1
          pos hpos hsp hpb hpos_r
        exact le_trans hcov2 (h3.2.1 true (min (pos - a + 1) k) (idx[pos]'hpos))
    refine ⟨fun ha => ?_, fun _ => hcov_pos⟩
    have hmin1 : min (pos - a + 1) k = 1 := by omega
    rwa [hmin1] at hcov_pos
  · have ht1 : out1.time = 2 * (part.r - part.l) := h1.2.2.2
    have ht2 : out2.time ≤ k * ((15 * k + 4) * (part.r - part.l)) := h2.2.2.2
    have ht3 : out3.time ≤ k * ((15 * k + 4) * (part.r - part.l)) := h3.2.2.2
    nlinarith

end IntraPartPhase

end Papers.arxiv_1810_07422
