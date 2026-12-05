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

/-!
# Alternating $k$-Decomposition and Combinatorial Structure (Lemma 1, Proposition 1, Lemma 2)

This module formalizes the preprocessing and combinatorial structure for Section 3 of
Gawrychowski, Manea, and Serafin, "Fast and Longest Rollercoasters" (`arXiv:1810.07422`):
* Definition of an alternating $k$-decomposition (`IsAlternatingKDecomp`, `main.tex:188-197`).
* **Lemma 1** (`\label{lem:decompose}`, `main.tex:198-206`): computing an alternating
  $k$-decomposition together with each part's partition into at most $k$ monotone subsequences
  (decreasing on odd parts, increasing on even parts) and its sorted value list $P_\ell$, in
  $O(n \log k)$ time.
* **Proposition 1** (`\label{prop:alternations}`, `main.tex:208-221`): every part $S_\ell$ contains
  elements of at most four consecutive runs of any $k$-rollercoaster (and more generally of any
  subsequence whose non-final runs have length at least $k$).
* **Lemma 2** (`\label{lem:split}`, `main.tex:232-267`): in a longest $k$-rollercoaster, the
  predecessor of any non-first element of an increasing (or decreasing) run in $S_i$ lies in $S_i$
  or in one of $S_{i-4}, S_{i-3}, S_{i-2}, S_{i-1}$.

## Main definitions

* `Papers.arxiv_1810_07422.IsAlternatingKDecomp`: alternating $k$-decomposition predicate.
* `Papers.arxiv_1810_07422.DecompPart`: algorithmic part holding `[l, r)`, parity, monotone
  piles, and sorted index list $P_\ell$.
* `Papers.arxiv_1810_07422.alternatingKDecomp`: $O(n \log k)$ algorithm in `TimeM ℕ`.

## Main results

* `Papers.arxiv_1810_07422.alternatingKDecomp_spec` (Lemma 1).
* `Papers.arxiv_1810_07422.prop_alternations` (Proposition 1).
* `Papers.arxiv_1810_07422.lemma_split_inc`, `lemma_split_dec` (Lemma 2).
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib.Algorithms.Lean (TimeM)

section AlternatingDecomp

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- A partition of `[0, n)` into contiguous nonempty half-open parts `S_1, ..., S_m` (0-indexed:
index `t` with `t % 2 = 0` is an odd 1-indexed part $S_{t+1}$, and `t % 2 = 1` is an even part)
forming an **alternating $k$-decomposition** (`main.tex:188-197`):
* Odd parts have `LIS ≤ k` (equal to `k` unless final) and `LIS < k` after removing the last entry.
* Even parts have `LDS ≤ k` (equal to `k` unless final) and `LDS < k` after removing the last
  entry. -/
structure IsAlternatingKDecomp (k : ℕ) (S : Fin n → α) (parts : List (ℕ × ℕ)) : Prop where
  empty_iff : parts = [] ↔ n = 0
  start_zero : ∀ h : 0 < parts.length, (parts[0]'h).1 = 0
  end_n : ∀ h : 0 < parts.length, (parts[parts.length - 1]'(by omega)).2 = n
  nonempty_part : ∀ (t : ℕ) (ht : t < parts.length), (parts[t]'ht).1 < (parts[t]'ht).2
  contiguous : ∀ (t : ℕ) (ht : t + 1 < parts.length),
    (parts[t]'(by omega)).2 = (parts[t + 1]'ht).1
  odd_cap : ∀ (t : ℕ) (ht : t < parts.length), t % 2 = 0 →
    lisRange S (parts[t]'ht).1 (parts[t]'ht).2 ≤ k ∧
      (t + 1 < parts.length → lisRange S (parts[t]'ht).1 (parts[t]'ht).2 = k) ∧
      lisRange S (parts[t]'ht).1 ((parts[t]'ht).2 - 1) < k
  even_cap : ∀ (t : ℕ) (ht : t < parts.length), t % 2 = 1 →
    ldsRange S (parts[t]'ht).1 (parts[t]'ht).2 ≤ k ∧
      (t + 1 < parts.length → ldsRange S (parts[t]'ht).1 (parts[t]'ht).2 = k) ∧
      ldsRange S (parts[t]'ht).1 ((parts[t]'ht).2 - 1) < k

theorem IsAlternatingKDecomp.bounds_mono {k : ℕ} {S : Fin n → α} {parts : List (ℕ × ℕ)}
    (h : IsAlternatingKDecomp k S parts) :
    ∀ (a b : ℕ) (ha : a < parts.length) (hb : b < parts.length),
      a < b → (parts[a]'ha).2 ≤ (parts[b]'hb).1 := by
  intro a b ha hb hab
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hEq : a = b
    · subst hEq; exact le_of_eq (h.contiguous a hb)
    · exact le_trans (ih (by omega) (by omega))
        (le_of_lt (lt_of_lt_of_le (h.nonempty_part b (by omega))
          (le_of_eq (h.contiguous b hb))))

theorem IsAlternatingKDecomp.snd_le_n {k : ℕ} {S : Fin n → α} {parts : List (ℕ × ℕ)}
    (h : IsAlternatingKDecomp k S parts) {t : ℕ} (ht : t < parts.length) :
    (parts[t]'ht).2 ≤ n := by
  by_cases hlast : t = parts.length - 1
  · rw [← h.end_n (by omega)]
    exact le_of_eq (by congr 1; simp [hlast])
  · have hlt : t < parts.length - 1 := by omega
    have hle := h.bounds_mono t (parts.length - 1) ht (by omega) hlt
    have hlt2 := h.nonempty_part (parts.length - 1) (by omega)
    have hend := h.end_n (by omega)
    omega

/-- Every index `j : Fin n` lies in a unique part `parts[t]` of an alternating $k$-decomposition. -/
theorem IsAlternatingKDecomp.exists_unique_part {k : ℕ} {S : Fin n → α} {parts : List (ℕ × ℕ)}
    (h : IsAlternatingKDecomp k S parts) (j : Fin n) :
    ∃ (t : ℕ) (ht : t < parts.length),
      (parts[t]'ht).1 ≤ j.val ∧ j.val < (parts[t]'ht).2 := by
  have hpos : 0 < parts.length := by
    by_contra h0
    have hnil : parts = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hn0 : n = 0 := h.empty_iff.mp hnil
    exact Nat.not_lt_zero j.val (hn0 ▸ j.isLt)
  have hreach : ∀ (m : ℕ) (hm : m < parts.length),
      j.val < (parts[m]'hm).2 →
      ∃ (t : ℕ) (ht : t < parts.length),
        (parts[t]'ht).1 ≤ j.val ∧ j.val < (parts[t]'ht).2 := by
    intro m
    induction m with
    | zero =>
      intro hm hj
      exact ⟨0, hm, by rw [h.start_zero hm]; exact Nat.zero_le _, hj⟩
    | succ m ih =>
      intro hm hj
      by_cases hlt : j.val < (parts[m]'(by omega)).2
      · exact ih (by omega) hlt
      · have hcont := h.contiguous m hm
        exact ⟨m + 1, hm, by omega, hj⟩
  have hlast : j.val < (parts[parts.length - 1]'(by omega)).2 := by
    rw [h.end_n hpos]; exact j.isLt
  exact hreach (parts.length - 1) (by omega) hlast

theorem IsAlternatingKDecomp.part_unique {k : ℕ} {S : Fin n → α} {parts : List (ℕ × ℕ)}
    (h : IsAlternatingKDecomp k S parts) {a b : ℕ} (ha : a < parts.length) (hb : b < parts.length)
    {j : Fin n} (hja : (parts[a]'ha).1 ≤ j.val ∧ j.val < (parts[a]'ha).2)
    (hjb : (parts[b]'hb).1 ≤ j.val ∧ j.val < (parts[b]'hb).2) : a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have := h.bounds_mono a b ha hb hab; omega
  · rfl
  · have := h.bounds_mono b a hb ha hba; omega

/-- Algorithmic part of an alternating $k$-decomposition: stores `[l, r)`, parity (`isOdd = true`
for 1-indexed odd LIS-capped parts, `false` for even LDS-capped parts), the partition into `≤ k`
monotone subsequences (`piles`), and the value-sorted index list `sorted` ($P_\ell$). -/
structure DecompPart (n : ℕ) where
  /-- Inclusive start index `l`. -/
  l : ℕ
  /-- Exclusive end index `r` (`l < r ≤ n`). -/
  r : ℕ
  /-- `true` for 1-indexed odd parts (LIS-capped, decreasing piles), `false` for even parts. -/
  isOdd : Bool
  /-- Partition of `[l, r)` into `≤ k` monotone subsequences. -/
  piles : Array (List (Fin n))
  /-- All indices in `[l, r)` sorted strictly increasingly by `S`. -/
  sorted : List (Fin n)

/-- Reverse each list in a list of lists, charging `1` tick per element plus `1` per list. -/
private def reverseListOfLists {β : Type*} : List (List β) → TimeM ℕ (List (List β))
  | [] => pure []
  | xs :: rest => do
    TimeM.tick (xs.length + 1)
    let rest' ← reverseListOfLists rest
    return xs.reverse :: rest'

private theorem reverseListOfLists_spec {β : Type*} (ls : List (List β)) :
    (reverseListOfLists ls).ret = ls.map List.reverse ∧
      (reverseListOfLists ls).time = ls.flatten.length + ls.length := by
  induction ls with
  | nil => simp [reverseListOfLists]
  | cons xs rest ih =>
    simp only [reverseListOfLists, TimeM.ret_bind, TimeM.ret_pure,
      TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.map_cons, List.flatten_cons,
      List.length_append, List.length_cons]
    refine ⟨by rw [ih.1], by rw [ih.2]; omega⟩

/-- One step of alternating $k$-decomposition starting at `cur < n`. -/
private def decompStep (S : Fin n → α) (k cur : ℕ) (isOdd : Bool) :
    TimeM ℕ (DecompPart n) := do
  if isOdd then
    let res ← patienceLISCap S cur n k le_rfl
    let revPiles ← reverseListOfLists res.piles.toList
    let sorted ← kWayMerge (fun a b => decide (S a ≤ S b)) revPiles
    return ⟨cur, res.stop, true, res.piles, sorted⟩
  else
    let res ← patienceLISCap (OrderDual.toDual ∘ S) cur n k le_rfl
    let sorted ← kWayMerge (fun a b => decide (S a ≤ S b)) res.piles.toList
    return ⟨cur, res.stop, false, res.piles, sorted⟩

/-- Fuel-bounded loop building the alternating $k$-decomposition from `cur` to `n`. -/
private def decompLoop (S : Fin n → α) (k : ℕ) :
    ℕ → ℕ → Bool → TimeM ℕ (List (DecompPart n))
  | 0, _, _ => pure []
  | fuel + 1, cur, isOdd =>
    if cur < n then do
      let part ← decompStep S k cur isOdd
      let rest ← decompLoop S k fuel part.r (!isOdd)
      return part :: rest
    else
      pure []

/-- **Lemma 1** (`\label{lem:decompose}`, `main.tex:198-206`, `223-227`): compute an alternating
$k$-decomposition of `S` together with each part's decomposition into at most $k$ monotone
subsequences and its value-sorted index list $P_\ell$ in $O(n \log k)$ time. -/
def alternatingKDecomp (k : ℕ) (S : Fin n → α) : TimeM ℕ (List (DecompPart n)) :=
  decompLoop S k n 0 true

/-- Per-part structural invariant produced by `alternatingKDecomp`. -/
structure DecompPartValid (k : ℕ) (S : Fin n → α) (part : DecompPart n) : Prop where
  lt_r : part.l < part.r
  r_le : part.r ≤ n
  piles_size_le_k : part.piles.size ≤ k
  piles_size_le_len : part.piles.size ≤ part.r - part.l
  piles_perm : part.piles.toList.flatten.Perm
    ((List.finRange n).filter fun j => decide (part.l ≤ j.val ∧ j.val < part.r))
  sorted_perm : part.sorted.Perm
    ((List.finRange n).filter fun j => decide (part.l ≤ j.val ∧ j.val < part.r))
  sorted_strict : part.sorted.Pairwise (fun a b => S a < S b)
  odd_piles : part.isOdd = true →
    (∀ (p : ℕ) (hp : p < part.piles.size),
      IsDecSubseq S (part.piles[p]'hp) ∧ InRange part.l part.r (part.piles[p]'hp)) ∧
    (∀ (p q : ℕ) (hp : p < part.piles.size) (hq : q < part.piles.size) (u v : Fin n),
      u ∈ part.piles[p]'hp → v ∈ part.piles[q]'hq → u < v → S u < S v → p < q)
  even_piles : part.isOdd = false →
    (∀ (p : ℕ) (hp : p < part.piles.size),
      IsIncSubseq S (part.piles[p]'hp) ∧ InRange part.l part.r (part.piles[p]'hp)) ∧
    (∀ (p q : ℕ) (hp : p < part.piles.size) (hq : q < part.piles.size) (u v : Fin n),
      u ∈ part.piles[p]'hp → v ∈ part.piles[q]'hq → u < v → S v < S u → p < q)

private theorem pairwise_lt_of_pairwise_le_nodup {S : Fin n → α} (hS : Function.Injective S)
    {l : List (Fin n)} (hle : l.Pairwise (fun a b => decide (S a ≤ S b) = true))
    (hnd : l.Nodup) : l.Pairwise (fun a b => S a < S b) := by
  exact (hle.and hnd).imp fun ⟨h1, h2⟩ =>
    lt_of_le_of_ne (decide_eq_true_eq.mp h1) (fun heq => h2 (hS heq))

private theorem clog_two_le_log_two_add_one (m : ℕ) : Nat.clog 2 m ≤ Nat.log 2 m + 1 := by
  by_cases hm : m ≤ 1
  · have h0 : Nat.clog 2 m = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl <;> simp
    omega
  · have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
    exact Nat.clog_le_of_le_pow (le_of_lt hlt)

private theorem decompStep_spec {S : Fin n → α} (hS : Function.Injective S)
    {k cur : ℕ} (hk : 1 ≤ k) (hcur : cur < n) (isOdd : Bool) :
    let out := decompStep S k cur isOdd
    let part := out.ret
    part.l = cur ∧ part.isOdd = isOdd ∧
      DecompPartValid k S part ∧
      (isOdd = true → lisRange S cur part.r ≤ k ∧
        (part.r < n → lisRange S cur part.r = k) ∧
        lisRange S cur (part.r - 1) < k) ∧
      (isOdd = false → ldsRange S cur part.r ≤ k ∧
        (part.r < n → ldsRange S cur part.r = k) ∧
        ldsRange S cur (part.r - 1) < k) ∧
      out.time ≤ (part.r - cur) * (3 * Nat.log 2 k + 10) := by
  have htotal : ∀ a b : Fin n, decide (S a ≤ S b) = true ∨ decide (S b ≤ S a) = true := by
    intro a b; simp [le_total]
  have htrans : ∀ a b c : Fin n,
      decide (S a ≤ S b) = true → decide (S b ≤ S c) = true → decide (S a ≤ S c) = true := by
    intro a b c h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h1 h2
  have hclog_k : Nat.clog 2 k ≤ Nat.log 2 k + 1 := clog_two_le_log_two_add_one k
  cases isOdd
  · -- Even part (`isOdd = false`): run patience sorting on `OrderDual.toDual ∘ S`
    have hSdual : Function.Injective (OrderDual.toDual ∘ S) :=
      OrderDual.toDual.injective.comp hS
    have hspec := patienceLISCap_spec hSdual (l := cur) (r := n) (cap := k) (le_of_lt hcur) le_rfl
    have hpile_lt := patienceLISCap_pile_lt hSdual (l := cur) (r := n) (cap := k)
      (le_of_lt hcur) le_rfl
    set capOut := patienceLISCap (OrderDual.toDual ∘ S) cur n k le_rfl
    set res := capOut.ret
    have hstop_ge : cur ≤ res.stop := hspec.1
    have hstop_le : res.stop ≤ n := hspec.2.1
    have htails_eq : res.tails.size = lisRange (OrderDual.toDual ∘ S) cur res.stop := hspec.2.2.1
    have hpiles_sz : res.piles.size = res.tails.size := hspec.2.2.2.1
    have hpiles_ok := hspec.2.2.2.2.1
    have hperm : res.piles.toList.flatten.Perm
        ((List.finRange n).filter fun j => decide (cur ≤ j.val ∧ j.val < res.stop)) :=
      hspec.2.2.2.2.2.1
    have hcap := hspec.2.2.2.2.2.2.1 (by omega)
    have htime_cap : capOut.time ≤ (res.stop - cur) * (Nat.log 2 k + 6) := by
      have ht := hspec.2.2.2.2.2.2.2.2.1
      simpa [capOut, res, show k > 0 by omega] using ht
    have hcur_lt_stop : cur < res.stop := by
      by_contra hnot
      have heq : res.stop = cur := by omega
      have hlt_n : res.stop < n := by omega
      have hszk : res.tails.size = k := hcap.2.1 hlt_n
      have h0 : lisRange (OrderDual.toDual ∘ S) cur cur = 0 := by
        have := lisRange_le_sub (OrderDual.toDual ∘ S) cur cur; omega
      rw [heq, h0] at htails_eq
      omega
    have hsorted_piles : ∀ l ∈ res.piles.toList,
        l.Pairwise (fun a b => decide (S a ≤ S b) = true) := by
      intro l hl
      rw [List.mem_iff_getElem] at hl
      obtain ⟨p, hp, rfl⟩ := hl
      have hp' : p < res.piles.size := by simpa using hp
      have hdec := (hpiles_ok p hp').1
      rw [Array.getElem_toList]
      have hinc : IsIncSubseq S (res.piles[p]'hp') := by
        rw [isDecSubseq_iff_dual] at hdec; exact hdec
      exact (isIncSubseq_iff.mp hinc).imp fun ⟨_, hlt⟩ => decide_eq_true (le_of_lt hlt)
    have hkm := kWayMerge_spec (fun a b => decide (S a ≤ S b)) htotal htrans
      res.piles.toList hsorted_piles
    set mergeOut := kWayMerge (fun a b => decide (S a ≤ S b)) res.piles.toList
    have hsorted_perm : mergeOut.ret.Perm
        ((List.finRange n).filter fun j => decide (cur ≤ j.val ∧ j.val < res.stop)) :=
      hkm.1.trans hperm
    have hsorted_nd : mergeOut.ret.Nodup :=
      hsorted_perm.nodup_iff.mpr ((List.nodup_finRange n).filter _)
    have hsorted_strict : mergeOut.ret.Pairwise (fun a b => S a < S b) :=
      pairwise_lt_of_pairwise_le_nodup hS hkm.2.1 hsorted_nd
    have hflat_len : res.piles.toList.flatten.length = res.stop - cur := by
      rw [hperm.length_eq]
      have hnodup : ((List.finRange n).filter fun j =>
          decide (cur ≤ j.val ∧ j.val < res.stop)).Nodup := (List.nodup_finRange n).filter _
      have hfin : (List.finRange n).map Fin.val = List.range n := by
        apply List.ext_getElem <;> simp
      let p : ℕ → Bool := fun x => decide (cur ≤ x ∧ x < res.stop)
      have hmap : ((List.finRange n).filter (p ∘ Fin.val)).map Fin.val =
          (List.range n).filter p := by rw [← List.filter_map, hfin]
      have hlen1 : ((List.finRange n).filter fun j =>
          decide (cur ≤ j.val ∧ j.val < res.stop)).length = ((List.range n).filter p).length := by
        rw [← hmap, List.length_map]; rfl
      rw [hlen1]
      have hgen : ∀ m, ((List.range m).filter p).length = min m res.stop - min m cur := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.filter_append, List.length_append, ih]
          simp only [List.filter_cons, List.filter_nil, p]
          by_cases hm : cur ≤ m ∧ m < res.stop
          · simp only [hm, and_self, decide_true, ↓reduceIte, List.length_singleton]; omega
          · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega
      rw [hgen n]; omega
    have hout_ret :
        (decompStep S k cur false).ret = ⟨cur, res.stop, false, res.piles, mergeOut.ret⟩ := by
      simp [decompStep, capOut, res, mergeOut]
    have hout_time : (decompStep S k cur false).time = capOut.time + mergeOut.time := by
      simp [decompStep, capOut, res, mergeOut]
    dsimp only
    rw [hout_ret, hout_time]
    refine ⟨rfl, rfl, ?_, (fun h => by cases h), (fun _ => ?_), ?_⟩
    · exact
        { lt_r := hcur_lt_stop
          r_le := hstop_le
          piles_size_le_k := by rw [hpiles_sz]; exact hcap.1
          piles_size_le_len := by
            rw [hpiles_sz, htails_eq]; exact lisRange_le_sub (OrderDual.toDual ∘ S) cur res.stop
          piles_perm := hperm
          sorted_perm := hsorted_perm
          sorted_strict := hsorted_strict
          odd_piles := fun h => by cases h
          even_piles := fun _ =>
            ⟨fun p hp => ⟨by have := (hpiles_ok p hp).1; rwa [isDecSubseq_iff_dual] at this,
              (hpiles_ok p hp).2⟩,
             fun p q hp hq u v hu hv huv hSvu =>
              hpile_lt p q hp hq u v hu hv huv hSvu⟩ }
    · rw [ldsRange_eq_lisRange_dual, ldsRange_eq_lisRange_dual, ← htails_eq]
      exact ⟨hcap.1, hcap.2.1, hcap.2.2 hcur_lt_stop⟩
    · have hkm_t : mergeOut.time ≤ (res.stop - cur + 1) * Nat.clog 2 k := by
        have ht := hkm.2.2
        rw [hflat_len] at ht
        have hle_k : res.tails.size ≤ k := hcap.1
        have hlen_le : res.piles.toList.length ≤ k := by
          rw [Array.length_toList, hpiles_sz]; exact hle_k
        have hcm : Nat.clog 2 res.piles.toList.length ≤ Nat.clog 2 k :=
          Nat.clog_mono_right 2 hlen_le
        exact le_trans ht (Nat.mul_le_mul_left _ hcm)
      have hd1 : res.stop - cur + 1 ≤ 2 * (res.stop - cur) := by omega
      have hkm_t2 : mergeOut.time ≤ 2 * (res.stop - cur) * (Nat.log 2 k + 1) :=
        le_trans hkm_t (Nat.mul_le_mul hd1 hclog_k)
      have hmul : (res.stop - cur) * (3 * Nat.log 2 k + 10) =
          (res.stop - cur) * (Nat.log 2 k + 6) + 2 * (res.stop - cur) * (Nat.log 2 k + 1) +
            2 * (res.stop - cur) := by
        have h1 : 3 * Nat.log 2 k + 10 = (Nat.log 2 k + 6) + 2 * (Nat.log 2 k + 1) + 2 := by omega
        rw [h1, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (res.stop - cur) 2]
      dsimp only
      omega
  · -- Odd part (`isOdd = true`): run patience sorting on `S`
    have hspec := patienceLISCap_spec hS (l := cur) (r := n) (cap := k) (le_of_lt hcur) le_rfl
    have hpile_lt := patienceLISCap_pile_lt hS (l := cur) (r := n) (cap := k)
      (le_of_lt hcur) le_rfl
    set capOut := patienceLISCap S cur n k le_rfl
    set res := capOut.ret
    have hstop_ge : cur ≤ res.stop := hspec.1
    have hstop_le : res.stop ≤ n := hspec.2.1
    have htails_eq : res.tails.size = lisRange S cur res.stop := hspec.2.2.1
    have hpiles_sz : res.piles.size = res.tails.size := hspec.2.2.2.1
    have hpiles_ok := hspec.2.2.2.2.1
    have hperm : res.piles.toList.flatten.Perm
        ((List.finRange n).filter fun j => decide (cur ≤ j.val ∧ j.val < res.stop)) :=
      hspec.2.2.2.2.2.1
    have hcap := hspec.2.2.2.2.2.2.1 (by omega)
    have htime_cap : capOut.time ≤ (res.stop - cur) * (Nat.log 2 k + 6) := by
      have ht := hspec.2.2.2.2.2.2.2.2.1
      simpa [capOut, res, show k > 0 by omega] using ht
    have hcur_lt_stop : cur < res.stop := by
      by_contra hnot
      have heq : res.stop = cur := by omega
      have hlt_n : res.stop < n := by omega
      have hszk : res.tails.size = k := hcap.2.1 hlt_n
      have h0 : lisRange S cur cur = 0 := by
        have := lisRange_le_sub S cur cur; omega
      rw [heq, h0] at htails_eq
      omega
    have hrev := reverseListOfLists_spec res.piles.toList
    set revOut := reverseListOfLists res.piles.toList
    have hsorted_piles : ∀ l ∈ revOut.ret,
        l.Pairwise (fun a b => decide (S a ≤ S b) = true) := by
      intro l hl
      rw [hrev.1, List.mem_map] at hl
      obtain ⟨pile, hpile, rfl⟩ := hl
      rw [List.mem_iff_getElem] at hpile
      obtain ⟨p, hp, rfl⟩ := hpile
      have hp' : p < res.piles.size := by simpa using hp
      have hdec := (hpiles_ok p hp').1
      rw [Array.getElem_toList, List.pairwise_reverse]
      exact (isDecSubseq_iff.mp hdec).imp fun ⟨_, hlt⟩ => decide_eq_true (le_of_lt hlt)
    have hkm := kWayMerge_spec (fun a b => decide (S a ≤ S b)) htotal htrans
      revOut.ret hsorted_piles
    set mergeOut := kWayMerge (fun a b => decide (S a ≤ S b)) revOut.ret
    have hrev_perm : revOut.ret.flatten.Perm res.piles.toList.flatten := by
      rw [hrev.1]
      induction res.piles.toList with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.flatten_cons]
        exact (List.reverse_perm hd).append ih
    have hsorted_perm : mergeOut.ret.Perm
        ((List.finRange n).filter fun j => decide (cur ≤ j.val ∧ j.val < res.stop)) :=
      (hkm.1.trans hrev_perm).trans hperm
    have hsorted_nd : mergeOut.ret.Nodup :=
      hsorted_perm.nodup_iff.mpr ((List.nodup_finRange n).filter _)
    have hsorted_strict : mergeOut.ret.Pairwise (fun a b => S a < S b) :=
      pairwise_lt_of_pairwise_le_nodup hS hkm.2.1 hsorted_nd
    have hflat_len : res.piles.toList.flatten.length = res.stop - cur := by
      rw [hperm.length_eq]
      have hfin : (List.finRange n).map Fin.val = List.range n := by
        apply List.ext_getElem <;> simp
      let p : ℕ → Bool := fun x => decide (cur ≤ x ∧ x < res.stop)
      have hmap : ((List.finRange n).filter (p ∘ Fin.val)).map Fin.val =
          (List.range n).filter p := by rw [← List.filter_map, hfin]
      have hlen1 : ((List.finRange n).filter fun j =>
          decide (cur ≤ j.val ∧ j.val < res.stop)).length = ((List.range n).filter p).length := by
        rw [← hmap, List.length_map]; rfl
      rw [hlen1]
      have hgen : ∀ m, ((List.range m).filter p).length = min m res.stop - min m cur := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.filter_append, List.length_append, ih]
          simp only [List.filter_cons, List.filter_nil, p]
          by_cases hm : cur ≤ m ∧ m < res.stop
          · simp only [hm, and_self, decide_true, ↓reduceIte, List.length_singleton]; omega
          · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega
      rw [hgen n]; omega
    have hout_ret :
        (decompStep S k cur true).ret = ⟨cur, res.stop, true, res.piles, mergeOut.ret⟩ := by
      simp [decompStep, capOut, res, revOut, mergeOut]
    have hout_time : (decompStep S k cur true).time =
        capOut.time + revOut.time + mergeOut.time := by
      simp [decompStep, capOut, res, revOut, mergeOut, Nat.add_assoc]
    dsimp only
    rw [hout_ret, hout_time]
    refine ⟨rfl, rfl, ?_, (fun _ => ?_), (fun h => by cases h), ?_⟩
    · exact
        { lt_r := hcur_lt_stop
          r_le := hstop_le
          piles_size_le_k := by rw [hpiles_sz]; exact hcap.1
          piles_size_le_len := by rw [hpiles_sz, htails_eq]; exact lisRange_le_sub S cur res.stop
          piles_perm := hperm
          sorted_perm := hsorted_perm
          sorted_strict := hsorted_strict
          odd_piles := fun _ => ⟨hpiles_ok, hpile_lt⟩
          even_piles := fun h => by cases h }
    · rw [← htails_eq]
      exact ⟨hcap.1, hcap.2.1, hcap.2.2 hcur_lt_stop⟩
    · have hrev_flat_len : revOut.ret.flatten.length = res.stop - cur :=
        hrev_perm.length_eq.trans hflat_len
      have hrev_len : revOut.ret.length = res.piles.size := by simp [hrev.1]
      have hrev_t : revOut.time ≤ 2 * (res.stop - cur) := by
        rw [hrev.2, hflat_len]
        have hle1 : res.piles.toList.length ≤ res.stop - cur := by
          simp only [Array.length_toList, hpiles_sz, htails_eq]
          exact lisRange_le_sub S cur res.stop
        omega
      have hkm_t : mergeOut.time ≤ (res.stop - cur + 1) * Nat.clog 2 k := by
        have ht := hkm.2.2
        rw [hrev_flat_len, hrev_len] at ht
        have hlen_le : res.piles.size ≤ k := by rw [hpiles_sz]; exact hcap.1
        exact le_trans ht (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 hlen_le))
      have hd1 : res.stop - cur + 1 ≤ 2 * (res.stop - cur) := by omega
      have hkm_t2 : mergeOut.time ≤ 2 * (res.stop - cur) * (Nat.log 2 k + 1) :=
        le_trans hkm_t (Nat.mul_le_mul hd1 hclog_k)
      have hmul : (res.stop - cur) * (3 * Nat.log 2 k + 10) =
          (res.stop - cur) * (Nat.log 2 k + 6) + 2 * (res.stop - cur) * (Nat.log 2 k + 1) +
            2 * (res.stop - cur) := by
        have h1 : 3 * Nat.log 2 k + 10 = (Nat.log 2 k + 6) + 2 * (Nat.log 2 k + 1) + 2 := by omega
        rw [h1, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (res.stop - cur) 2]
      dsimp only
      omega

private theorem decompLoop_spec {S : Fin n → α} (hS : Function.Injective S) {k : ℕ} (hk : 1 ≤ k) :
    ∀ (fuel cur : ℕ) (isOdd : Bool),
      cur ≤ n → n - cur ≤ fuel →
      let out := decompLoop S k fuel cur isOdd
      let ps := out.ret
      (ps = [] ↔ cur = n) ∧
      (∀ h : 0 < ps.length, (ps[0]'h).l = cur) ∧
      (∀ h : 0 < ps.length, (ps[ps.length - 1]'(by omega)).r = n) ∧
      (∀ (t : ℕ) (ht : t + 1 < ps.length), (ps[t]'(by omega)).r = (ps[t + 1]'ht).l) ∧
      (∀ (t : ℕ) (ht : t < ps.length),
        (ps[t]'ht).isOdd = (if t % 2 = 0 then isOdd else !isOdd) ∧
        DecompPartValid k S (ps[t]'ht) ∧
        ((ps[t]'ht).isOdd = true →
          lisRange S (ps[t]'ht).l (ps[t]'ht).r ≤ k ∧
          (t + 1 < ps.length → lisRange S (ps[t]'ht).l (ps[t]'ht).r = k) ∧
          lisRange S (ps[t]'ht).l ((ps[t]'ht).r - 1) < k) ∧
        ((ps[t]'ht).isOdd = false →
          ldsRange S (ps[t]'ht).l (ps[t]'ht).r ≤ k ∧
          (t + 1 < ps.length → ldsRange S (ps[t]'ht).l (ps[t]'ht).r = k) ∧
          ldsRange S (ps[t]'ht).l ((ps[t]'ht).r - 1) < k)) ∧
      out.time ≤ (n - cur) * (3 * Nat.log 2 k + 10) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur isOdd hle hfuel
    have heq : cur = n := by omega
    simp only [decompLoop, TimeM.ret_pure, TimeM.time_pure, heq, Nat.sub_self, Nat.zero_mul]
    exact ⟨by simp, fun h => by simp at h, fun h => by simp at h,
      fun _ h => by simp at h, fun _ h => by simp at h, le_rfl⟩
  | succ fuel ih =>
    intro cur isOdd hle hfuel
    by_cases hlt : cur < n
    · have hstep := decompStep_spec hS hk hlt isOdd
      set stepOut := decompStep S k cur isOdd
      set part := stepOut.ret
      have hpl : part.l = cur := hstep.1
      have hpodd : part.isOdd = isOdd := hstep.2.1
      have hpval : DecompPartValid k S part := hstep.2.2.1
      have hcur_lt_r : cur < part.r := hpl ▸ hpval.lt_r
      have hrec := ih part.r (!isOdd) hpval.r_le (by omega)
      set recOut := decompLoop S k fuel part.r (!isOdd)
      set rest := recOut.ret
      have hret_eq : (decompLoop S k (fuel + 1) cur isOdd).ret = part :: rest := by
        simp [decompLoop, hlt, stepOut, part, recOut, rest]
      have htime_eq : (decompLoop S k (fuel + 1) cur isOdd).time =
          stepOut.time + recOut.time := by
        simp [decompLoop, hlt, stepOut, part, recOut]
      dsimp only
      simp only [hret_eq, htime_eq]
      refine ⟨⟨(fun h => by cases h), (fun h => by omega)⟩, fun _ => hpl, ?_, ?_, ?_, ?_⟩
      · intro hlen
        by_cases hnil : rest = []
        · have hreq : part.r = n := hrec.1.mp hnil
          simp [hnil, hreq]
        · have hpos : 0 < rest.length := List.length_pos_of_ne_nil hnil
          have hlast := hrec.2.2.1 hpos
          have hget : (part :: rest)[(part :: rest).length - 1]'(by omega) =
              rest[rest.length - 1]'(by omega) := by
            have hidx : (part :: rest).length - 1 = (rest.length - 1) + 1 := by simp; omega
            rw [show (part :: rest)[(part :: rest).length - 1]'(by omega) =
                (part :: rest)[(rest.length - 1) + 1]'(by simp; omega) by
              congr 1]
            simp
          rw [hget]
          exact hlast
      · intro t ht
        cases t with
        | zero =>
          have hpos : 0 < rest.length := by simp at ht; omega
          exact (hrec.2.1 hpos).symm
        | succ t =>
          exact hrec.2.2.2.1 t (by simp at ht; omega)
      · intro t ht
        cases t with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.zero_mod, ↓reduceIte]
          refine ⟨hpodd, hpval, fun ho => ?_, fun he => ?_⟩
          · have h1 := hstep.2.2.2.1 (hpodd.symm.trans ho)
            rw [hpl]
            refine ⟨h1.1, fun hmore => h1.2.1 ?_, h1.2.2⟩
            have hne : rest ≠ [] := by
              intro hnil; rw [hnil] at hmore; simp at hmore
            have hne_n : part.r ≠ n := fun heq => hne (hrec.1.mpr heq)
            exact lt_of_le_of_ne hpval.r_le hne_n
          · have h1 := hstep.2.2.2.2.1 (hpodd.symm.trans he)
            rw [hpl]
            refine ⟨h1.1, fun hmore => h1.2.1 ?_, h1.2.2⟩
            have hne : rest ≠ [] := by
              intro hnil; rw [hnil] at hmore; simp at hmore
            have hne_n : part.r ≠ n := fun heq => hne (hrec.1.mpr heq)
            exact lt_of_le_of_ne hpval.r_le hne_n
        | succ t =>
          have ht' : t < rest.length := by simp at ht; omega
          have h1 := hrec.2.2.2.2.1 t ht'
          simp only [List.getElem_cons_succ]
          refine ⟨?_, h1.2.1, fun ho => ?_, fun he => ?_⟩
          · rw [h1.1]
            by_cases hmod : t % 2 = 0
            · have hmod' : (t + 1) % 2 ≠ 0 := by omega
              simp [hmod, hmod']
            · have hmod' : (t + 1) % 2 = 0 := by omega
              simp [hmod, hmod']
          · have h2 := h1.2.2.1 ho
            exact ⟨h2.1, fun hm => h2.2.1 (by simp at hm; omega), h2.2.2⟩
          · have h2 := h1.2.2.2 he
            exact ⟨h2.1, fun hm => h2.2.1 (by simp at hm; omega), h2.2.2⟩
      · have ht1 : stepOut.time ≤ (part.r - cur) * (3 * Nat.log 2 k + 10) := hstep.2.2.2.2.2
        have ht2 : recOut.time ≤ (n - part.r) * (3 * Nat.log 2 k + 10) := hrec.2.2.2.2.2
        have hadd : (part.r - cur) * (3 * Nat.log 2 k + 10) +
            (n - part.r) * (3 * Nat.log 2 k + 10) = (n - cur) * (3 * Nat.log 2 k + 10) := by
          rw [← Nat.add_mul]
          have : (part.r - cur) + (n - part.r) = n - cur := by have := hpval.r_le; omega
          rw [this]
        omega
    · have heq : cur = n := by omega
      subst heq
      simp [decompLoop]

/-- **Lemma 1** (`\label{lem:decompose}`, `main.tex:198-206`, `223-227`): `alternatingKDecomp k S`
computes a valid alternating $k$-decomposition of `S`, together with each part's partition into at
most $k$ monotone subsequences (with the patience pile-order property) and its value-sorted index
list $P_\ell$, in $O(n \log k)$ time (`≤ n * (3 * Nat.log 2 k + 10)` ticks). -/
theorem alternatingKDecomp_spec {S : Fin n → α} (hS : Function.Injective S)
    {k : ℕ} (hk : 1 ≤ k) :
    let out := alternatingKDecomp k S
    let ps := out.ret
    IsAlternatingKDecomp k S (ps.map fun p => (p.l, p.r)) ∧
      (∀ (t : ℕ) (ht : t < ps.length),
        (ps[t]'ht).isOdd = decide (t % 2 = 0) ∧ DecompPartValid k S (ps[t]'ht)) ∧
      out.time ≤ n * (3 * Nat.log 2 k + 10) := by
  have h := decompLoop_spec hS hk n 0 true (Nat.zero_le n) (by omega)
  set out := decompLoop S k n 0 true
  set ps := out.ret
  have h1 : IsAlternatingKDecomp k S (ps.map fun p => (p.l, p.r)) :=
    { empty_iff := by rw [List.map_eq_nil_iff, h.1, eq_comm]
      start_zero := fun hpos => by simpa using h.2.1 (by simpa using hpos)
      end_n := fun hpos => by
        have hpos' : 0 < ps.length := by simpa using hpos
        simpa using h.2.2.1 hpos'
      nonempty_part := fun t ht => by
        have ht' : t < ps.length := by simpa using ht
        simpa using (h.2.2.2.2.1 t ht').2.1.lt_r
      contiguous := fun t ht => by
        have ht' : t + 1 < ps.length := by simpa using ht
        simpa using h.2.2.2.1 t ht'
      odd_cap := fun t ht hmod => by
        have ht' : t < ps.length := by simpa using ht
        have hp := h.2.2.2.2.1 t ht'
        have ho : (ps[t]'ht').isOdd = true := by rw [hp.1]; simp [hmod]
        have hcap := hp.2.2.1 ho
        simpa using hcap
      even_cap := fun t ht hmod => by
        have ht' : t < ps.length := by simpa using ht
        have hp := h.2.2.2.2.1 t ht'
        have he : (ps[t]'ht').isOdd = false := by
          rw [hp.1]; simp [show t % 2 ≠ 0 by omega]
        have hcap := hp.2.2.2 he
        simpa using hcap }
  refine ⟨h1, fun t ht => ?_, by simpa [alternatingKDecomp] using h.2.2.2.2.2⟩
  dsimp only [alternatingKDecomp]
  have hp := h.2.2.2.2.1 t ht
  refine ⟨?_, hp.2.1⟩
  change (ps[t]'ht).isOdd = decide (t % 2 = 0)
  rw [hp.1]
  by_cases hmod : t % 2 = 0 <;> simp [hmod]

end AlternatingDecomp

section Combinatorics

variable {α : Type*} [LinearOrder α] {n : ℕ}

private theorem list_getElem_congr' {β : Type*} {l : List β} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- Helper: two consecutive runs `[p₁, p₂]` and `[p₂, p₃]` in a sequence have opposite directions:
one is increasing and the other is decreasing. -/
private theorem consecutive_runs_opposite {l : List α} {p₁ p₂ p₃ : ℕ}
    (hr₁ : IsRun l p₁ p₂) (hr₂ : IsRun l p₂ p₃) (hp₁₂ : p₁ < p₂) (hp₂₃ : p₂ < p₃) :
    (IsIncSlice l p₁ p₂ ∧ IsDecSlice l p₂ p₃) ∨ (IsDecSlice l p₁ p₂ ∧ IsIncSlice l p₂ p₃) := by
  have hp₃l : p₃ < l.length := hr₂.lt_length
  have h1 := isRun_iff.mp hr₁
  have h2 := isRun_iff.mp hr₂
  rcases isMonotoneSlice_iff.mp h1.1 with hinc₁ | hdec₁ <;>
    rcases isMonotoneSlice_iff.mp h2.1 with hinc₂ | hdec₂
  · exfalso
    have hmerge : IsIncSlice l p₁ p₃ := isIncSlice_iff.mpr <|
      ⟨by omega, hp₃l, fun i j hi hj h1' hij h2' => by
        by_cases hjp : j ≤ p₂
        · exact hinc₁.lt_of_lt hi hj h1' hij hjp
        · by_cases hip : p₂ ≤ i
          · exact hinc₂.lt_of_lt hi hj hip hij h2'
          · exact lt_trans (hinc₁.lt_of_lt hi (by omega) h1' (by omega) le_rfl)
              (hinc₂.lt_of_lt (by omega) hj le_rfl (by omega) h2')⟩
    have heq := h1.2 p₁ p₃ le_rfl (le_of_lt hp₂₃) (isMonotoneSlice_iff.mpr (.inl hmerge))
    omega
  · exact .inl ⟨hinc₁, hdec₂⟩
  · exact .inr ⟨hdec₁, hinc₂⟩
  · exfalso
    have hmerge : IsDecSlice l p₁ p₃ := isDecSlice_iff.mpr <|
      ⟨by omega, hp₃l, fun i j hi hj h1' hij h2' => by
        by_cases hjp : j ≤ p₂
        · exact hdec₁.gt_of_lt hi hj h1' hij hjp
        · by_cases hip : p₂ ≤ i
          · exact hdec₂.gt_of_lt hi hj hip hij h2'
          · exact lt_trans (hdec₂.gt_of_lt (by omega) hj le_rfl (by omega) h2')
              (hdec₁.gt_of_lt hi (by omega) h1' (by omega) le_rfl)⟩
    have heq := h1.2 p₁ p₃ le_rfl (le_of_lt hp₂₃) (isMonotoneSlice_iff.mpr (.inr hmerge))
    omega

/-- Slice of a subsequence `idx` on positions `[a, b]` has length `b - a + 1`, stays strictly
increasing in index, and inherits monotonicity from `idx.map S`. -/
private theorem slice_inc_subseq {S : Fin n → α} {idx : List (Fin n)} (hsub : IsSubseqIdx idx)
    {a b : ℕ} (hinc : IsIncSlice (idx.map S) a b) :
    let sl := (idx.take (b + 1)).drop a
    sl.length = b - a + 1 ∧ IsIncSubseq S sl ∧
      ∀ x ∈ sl, idx[a]'(by have := hinc.le; have := hinc.lt_length; simp at this; omega) ≤ x ∧
        x ≤ idx[b]'(by have := hinc.lt_length; simp at this; omega) := by
  have hab : a ≤ b := hinc.le
  have hbl : b < idx.length := by have := hinc.lt_length; simpa using this
  set sl := (idx.take (b + 1)).drop a
  have hsl_len : sl.length = b - a + 1 := by simp [sl]; omega
  have hsl_get : ∀ (t : ℕ) (ht : t < sl.length), sl[t]'ht = idx[a + t]'(by omega) := by
    intro t ht; simp [sl]
  refine ⟨hsl_len, isIncSubseq_iff.mpr ?_, fun x hx => ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hsl_get i hi, hsl_get j hj]
    have hidx_lt : idx[a + i]'(by omega) < idx[a + j]'(by omega) :=
      (List.pairwise_iff_getElem.mp (isSubseqIdx_iff.mp hsub)) (a + i) (a + j)
        (by omega) (by omega) (by omega)
    have hval_lt : S (idx[a + i]'(by omega)) < S (idx[a + j]'(by omega)) := by
      have h1 := hinc.lt_of_lt (i := a + i) (j := a + j) (by simp; omega) (by simp; omega)
        (by omega) (by omega) (by omega)
      simp only [List.getElem_map] at h1
      exact h1
    exact ⟨hidx_lt, hval_lt⟩
  · rw [List.mem_iff_getElem] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [hsl_get t ht]
    constructor
    · by_cases ht0 : t = 0
      · subst ht0; exact le_of_eq (list_getElem_congr' (by omega) (by omega) (by omega))
      · exact le_of_lt ((List.pairwise_iff_getElem.mp (isSubseqIdx_iff.mp hsub)) a (a + t)
          (by omega) (by omega) (by omega))
    · by_cases htb : a + t = b
      · exact le_of_eq (list_getElem_congr' (by omega) (by omega) htb)
      · exact le_of_lt ((List.pairwise_iff_getElem.mp (isSubseqIdx_iff.mp hsub)) (a + t) b
          (by omega) (by omega) (by omega))

private theorem slice_dec_subseq {S : Fin n → α} {idx : List (Fin n)} (hsub : IsSubseqIdx idx)
    {a b : ℕ} (hdec : IsDecSlice (idx.map S) a b) :
    let sl := (idx.take (b + 1)).drop a
    sl.length = b - a + 1 ∧ IsDecSubseq S sl ∧
      ∀ x ∈ sl, idx[a]'(by have := hdec.le; have := hdec.lt_length; simp at this; omega) ≤ x ∧
        x ≤ idx[b]'(by have := hdec.lt_length; simp at this; omega) := by
  have hinc_dual : IsIncSlice (idx.map (OrderDual.toDual ∘ S)) a b := by
    rw [isIncSlice_iff]
    refine ⟨hdec.le, by simpa using hdec.lt_length, fun i j hi hj h1 hij h2 => ?_⟩
    have hgt := hdec.gt_of_lt (by simpa using hi) (by simpa using hj) h1 hij h2
    simp only [List.getElem_map] at hgt ⊢
    exact hgt
  have h := slice_inc_subseq (S := OrderDual.toDual ∘ S) hsub hinc_dual
  exact ⟨h.1, isDecSubseq_iff_dual.mpr h.2.1, h.2.2⟩

/-- Generalized **Proposition 1** (`\label{prop:alternations}`, `main.tex:208-221`):
if `idx` is a subsequence whose second and third runs among five consecutive runs
`[p₀, p₁], [p₁, p₂], [p₂, p₃], [p₃, p₄], [p₄, p₅]` have length `≥ k` (which holds both for every
$k$-rollercoaster and for every $(k, i)_\pm$-rollercoaster), then no single part `S_ℓ` of an
alternating $k$-decomposition can contain elements of all five runs. -/
theorem prop_alternations_general {k : ℕ} {S : Fin n → α} {parts : List (ℕ × ℕ)}
    (hk : 2 ≤ k) (hdec : IsAlternatingKDecomp k S parts)
    {idx : List (Fin n)} (hsub : IsSubseqIdx idx)
    {p₀ p₁ p₂ p₃ p₄ p₅ : ℕ}
    (hr₁ : IsRun (idx.map S) p₁ p₂) (hr₂ : IsRun (idx.map S) p₂ p₃)
    (hr₃ : IsRun (idx.map S) p₃ p₄)
    (hlen₁ : k ≤ p₂ - p₁ + 1) (hlen₂ : k ≤ p₃ - p₂ + 1)
    (hp₀₁ : p₀ ≤ p₁) (hp₃₄ : p₃ < p₄) (hp₄₅ : p₄ ≤ p₅) (hp₅ : p₅ < idx.length)
    {ℓ : ℕ} (hℓ : ℓ < parts.length)
    {u v : ℕ} (hu : u < idx.length) (hv : v < idx.length)
    (hu_run : p₀ ≤ u ∧ u ≤ p₁) (hv_run : p₄ ≤ v ∧ v ≤ p₅)
    (hu_part : (parts[ℓ]'hℓ).1 ≤ (idx[u]'hu).val)
    (hv_part : (idx[v]'hv).val < (parts[ℓ]'hℓ).2) : False := by
  have hp₁₂ : p₁ < p₂ := by omega
  have hp₂₃ : p₂ < p₃ := by omega
  have hpw := List.pairwise_iff_getElem.mp (isSubseqIdx_iff.mp hsub)
  have hle_p₁ : (parts[ℓ]'hℓ).1 ≤ (idx[p₁]'(by omega)).val := by
    by_cases hEq : u = p₁
    · subst hEq; exact hu_part
    · exact le_trans hu_part (le_of_lt (Fin.lt_def.mp (hpw u p₁ hu (by omega) (by omega))))
  have hlt_p₄ : (idx[p₄]'(by omega)).val < (parts[ℓ]'hℓ).2 := by
    by_cases hEq : p₄ = v
    · subst hEq; exact hv_part
    · exact lt_trans (Fin.lt_def.mp (hpw p₄ v (by omega) hv (by omega))) hv_part
  have hlt_p₃ : (idx[p₃]'(by omega)).val < (parts[ℓ]'hℓ).2 - 1 := by
    have h34 := Fin.lt_def.mp (hpw p₃ p₄ (by omega) (by omega) hp₃₄)
    omega
  have hle_p₂ : (parts[ℓ]'hℓ).1 ≤ (idx[p₂]'(by omega)).val :=
    le_trans hle_p₁ (le_of_lt (Fin.lt_def.mp (hpw p₁ p₂ (by omega) (by omega) hp₁₂)))
  have hlt_p₂ : (idx[p₂]'(by omega)).val < (parts[ℓ]'hℓ).2 - 1 :=
    lt_trans (Fin.lt_def.mp (hpw p₂ p₃ (by omega) (by omega) hp₂₃)) hlt_p₃
  have h_opp := consecutive_runs_opposite hr₁ hr₂ hp₁₂ hp₂₃
  -- Both `lisRange S l (r - 1) ≥ k` and `ldsRange S l (r - 1) ≥ k`!
  have hboth : k ≤ lisRange S (parts[ℓ]'hℓ).1 ((parts[ℓ]'hℓ).2 - 1) ∧
      k ≤ ldsRange S (parts[ℓ]'hℓ).1 ((parts[ℓ]'hℓ).2 - 1) := by
    rcases h_opp with ⟨hinc₁, hdec₂⟩ | ⟨hdec₁, hinc₂⟩
    · have s₁ := slice_inc_subseq hsub hinc₁
      have s₂ := slice_dec_subseq hsub hdec₂
      refine ⟨?_, ?_⟩
      · have hrg : InRange (parts[ℓ]'hℓ).1 ((parts[ℓ]'hℓ).2 - 1) ((idx.take (p₂ + 1)).drop p₁) :=
          inRange_iff.mpr fun x hx => by
            have ⟨h1, h2⟩ := s₁.2.2 x hx
            exact ⟨le_trans hle_p₁ (Fin.le_def.mp h1), lt_of_le_of_lt (Fin.le_def.mp h2) hlt_p₂⟩
        exact le_trans hlen₁ (s₁.1 ▸ length_le_lisRange hrg s₁.2.1)
      · have hrg : InRange (parts[ℓ]'hℓ).1 ((parts[ℓ]'hℓ).2 - 1) ((idx.take (p₃ + 1)).drop p₂) :=
          inRange_iff.mpr fun x hx => by
            have ⟨h1, h2⟩ := s₂.2.2 x hx
            exact ⟨le_trans hle_p₂ (Fin.le_def.mp h1), lt_of_le_of_lt (Fin.le_def.mp h2) hlt_p₃⟩
        exact le_trans hlen₂ (s₂.1 ▸ length_le_ldsRange hrg s₂.2.1)
    · have s₁ := slice_dec_subseq hsub hdec₁
      have s₂ := slice_inc_subseq hsub hinc₂
      refine ⟨?_, ?_⟩
      · have hrg : InRange (parts[ℓ]'hℓ).1 ((parts[ℓ]'hℓ).2 - 1) ((idx.take (p₃ + 1)).drop p₂) :=
          inRange_iff.mpr fun x hx => by
            have ⟨h1, h2⟩ := s₂.2.2 x hx
            exact ⟨le_trans hle_p₂ (Fin.le_def.mp h1), lt_of_le_of_lt (Fin.le_def.mp h2) hlt_p₃⟩
        exact le_trans hlen₂ (s₂.1 ▸ length_le_lisRange hrg s₂.2.1)
      · have hrg : InRange (parts[ℓ]'hℓ).1 ((parts[ℓ]'hℓ).2 - 1) ((idx.take (p₂ + 1)).drop p₁) :=
          inRange_iff.mpr fun x hx => by
            have ⟨h1, h2⟩ := s₁.2.2 x hx
            exact ⟨le_trans hle_p₁ (Fin.le_def.mp h1), lt_of_le_of_lt (Fin.le_def.mp h2) hlt_p₂⟩
        exact le_trans hlen₁ (s₁.1 ▸ length_le_ldsRange hrg s₁.2.1)
  have _ := hr₃
  by_cases hmod : ℓ % 2 = 0
  · have hlt_k := (hdec.odd_cap ℓ hℓ hmod).2.2
    omega
  · have hmod1 : ℓ % 2 = 1 := by omega
    have hlt_k := (hdec.even_cap ℓ hℓ hmod1).2.2
    omega

/-- **Proposition 1** (`\label{prop:alternations}`, `main.tex:208-221`):
Let $A$ be a $k$-rollercoaster in $S$. No single part $S_\ell$ of an alternating $k$-decomposition
can contain elements of five consecutive runs of $A$. -/
theorem prop_alternations {k : ℕ} {S : Fin n → α} {parts : List (ℕ × ℕ)}
    (hk : 2 ≤ k) (hdec : IsAlternatingKDecomp k S parts)
    {idx : List (Fin n)} (hrc : IsKRollercoasterSubseq k S idx)
    {p₀ p₁ p₂ p₃ p₄ p₅ : ℕ}
    (hr₀ : IsRun (idx.map S) p₀ p₁) (hr₁ : IsRun (idx.map S) p₁ p₂)
    (hr₂ : IsRun (idx.map S) p₂ p₃) (hr₃ : IsRun (idx.map S) p₃ p₄)
    (hr₄ : IsRun (idx.map S) p₄ p₅)
    {ℓ : ℕ} (hℓ : ℓ < parts.length)
    {u v : ℕ} (hu : u < idx.length) (hv : v < idx.length)
    (hu_run : p₀ ≤ u ∧ u ≤ p₁) (hv_run : p₄ ≤ v ∧ v ≤ p₅)
    (hu_part : (parts[ℓ]'hℓ).1 ≤ (idx[u]'hu).val)
    (hv_part : (idx[v]'hv).val < (parts[ℓ]'hℓ).2) : False := by
  have hrc' := isKRollercoasterSubseq_iff.mp hrc
  have hlen₀ : k ≤ p₁ - p₀ + 1 := hrc'.2.run_len_ge hr₀
  have hlen₁ : k ≤ p₂ - p₁ + 1 := hrc'.2.run_len_ge hr₁
  have hlen₂ : k ≤ p₃ - p₂ + 1 := hrc'.2.run_len_ge hr₂
  have hlen₃ : k ≤ p₄ - p₃ + 1 := hrc'.2.run_len_ge hr₃
  have hlen₄ : k ≤ p₅ - p₄ + 1 := hrc'.2.run_len_ge hr₄
  have hp₅ : p₅ < idx.length := by
    have h := hr₄.lt_length; simpa using h
  exact prop_alternations_general hk hdec hrc'.1 hr₁ hr₂ hr₃ hlen₁ hlen₂
    (by omega) (by omega) (by omega) hp₅ hℓ hu hv hu_run hv_run hu_part hv_part

/-! ### Helper lemmas for Lemma 2 -/

private theorem isSubseqIdx_append {xs ys : List (Fin n)}
    (hx : IsSubseqIdx xs) (hy : IsSubseqIdx ys)
    (hxy : ∀ a ∈ xs, ∀ b ∈ ys, a < b) : IsSubseqIdx (xs ++ ys) :=
  isSubseqIdx_iff.mpr (List.pairwise_append.mpr ⟨isSubseqIdx_iff.mp hx, isSubseqIdx_iff.mp hy, hxy⟩)

private theorem take_mid_isKRollercoaster_of_isIncRun {k : ℕ} {l : List α} (hk : 2 ≤ k)
    (hnd : l.Nodup) (hrc : IsKRollercoaster k l) {a b pos : ℕ}
    (hrun : IsIncRun l a b) (hapos : a ≤ pos) (hposb : pos ≤ b) (hlen : k ≤ pos - a + 1) :
    IsKRollercoaster k (l.take (pos + 1)) ∧ EndsInc (l.take (pos + 1)) := by
  have hadj : AdjDistinct l := AdjDistinct.of_nodup hnd
  have hbl : b < l.length := hrun.isIncSlice.lt_length
  have hl2 : 2 ≤ l.length := by omega
  set seg := (l.take (pos + 1)).drop a
  have hseg_inc : seg.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [seg, List.length_drop, List.length_take] at hi hj
    simp only [seg, List.getElem_drop, List.getElem_take]
    exact hrun.isIncSlice.lt_of_lt (by omega) (by omega) (by omega) (by omega) (by omega)
  have hseg_len : seg.length = pos - a + 1 := by simp [seg]; omega
  have hseg_rc : IsKRollercoaster k seg := isKRollercoaster_of_strictInc hseg_inc (by omega)
  have hend : EndsInc (l.take (pos + 1)) := by
    refine endsInc_iff.mpr ⟨by simp; omega, ?_⟩
    simp only [List.getElem_take]
    have hlt := hrun.isIncSlice.lt_of_lt (i := pos - 1) (j := pos) (by omega) (by omega)
      (by omega) (by omega) hposb
    have hlenT : (l.take (pos + 1)).length = pos + 1 := by simp; omega
    rw [list_getElem_congr' (by omega) (by omega)
          (show (l.take (pos + 1)).length - 2 = pos - 1 by omega),
        list_getElem_congr' (by omega) (by omega)
          (show (l.take (pos + 1)).length - 1 = pos by omega)]
    exact hlt
  by_cases ha0 : a = 0
  · subst ha0
    simp only [seg, List.drop_zero] at hseg_rc
    exact ⟨hseg_rc, hend⟩
  · have ha_pos : 0 < a := by omega
    have hpref := take_isKRollercoaster_of_isIncRun hadj hl2 hrc hrun ha_pos
    have hadj_pref : AdjDistinct (l.take (a + 1)) := AdjDistinct.of_nodup (hnd.take)
    have hadj_seg : AdjDistinct seg := AdjDistinct.of_nodup (hseg_inc.imp ne_of_lt)
    have hstart_seg : StartsInc seg := by
      refine startsInc_iff.mpr ⟨by omega, ?_⟩
      simp only [seg, List.getElem_drop, List.getElem_take]
      exact hrun.isIncSlice.lt_of_lt (by omega) (by omega) (by omega) (by omega) (by omega)
    have htake_len : (l.take (a + 1)).length = a + 1 := by simp; omega
    have hjoin : (l.take (a + 1))[(l.take (a + 1)).length - 1]'(by omega) =
        seg[0]'(by omega) := by
      simp only [seg, List.getElem_take, List.getElem_drop]
      exact list_getElem_congr' (by omega) (by omega) (by omega)
    have hglue := glue_shared_endsDec_startsInc hadj_pref hadj_seg hpref.1 hseg_rc hpref.2
      hstart_seg hjoin
    have heq : l.take (a + 1) ++ seg.tail = l.take (pos + 1) := by
      apply List.ext_getElem
      · simp [seg]; omega
      · intro i hi1 hi2
        have hlen_p : (l.take (pos + 1)).length = pos + 1 := by simp; omega
        by_cases hi : i < (l.take (a + 1)).length
        · rw [List.getElem_append_left hi, List.getElem_take, List.getElem_take]
        · rw [List.getElem_append_right (not_lt.mp hi), List.getElem_tail]
          simp only [seg, List.getElem_drop, List.getElem_take]
          exact list_getElem_congr' (by omega) (by omega) (by omega)
    rw [heq] at hglue
    exact ⟨hglue, hend⟩

private theorem drop_mid_isKRollercoaster_of_isIncRun {k : ℕ} {l : List α} (hk : 2 ≤ k)
    (hnd : l.Nodup) (hrc : IsKRollercoaster k l) {a b pos : ℕ}
    (hrun : IsIncRun l a b) (hapos : a ≤ pos) (hposb : pos < b) (hlen : k ≤ b - pos) :
    IsKRollercoaster k (l.drop (pos + 1)) ∧ StartsInc (l.drop (pos + 1)) := by
  have hadj : AdjDistinct l := AdjDistinct.of_nodup hnd
  have hbl : b < l.length := hrun.isIncSlice.lt_length
  have hl2 : 2 ≤ l.length := by omega
  set seg := (l.drop (pos + 1)).take (b - pos)
  have hseg_inc : seg.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [seg, List.length_take, List.length_drop] at hi hj
    simp only [seg, List.getElem_take, List.getElem_drop]
    exact hrun.isIncSlice.lt_of_lt (by omega) (by omega) (by omega) (by omega) (by omega)
  have hseg_len : seg.length = b - pos := by simp [seg]; omega
  have hseg_rc : IsKRollercoaster k seg := isKRollercoaster_of_strictInc hseg_inc (by omega)
  have hstart : StartsInc (l.drop (pos + 1)) := by
    refine startsInc_iff.mpr ⟨by simp; omega, ?_⟩
    simp only [List.getElem_drop]
    exact hrun.isIncSlice.lt_of_lt (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hbend : b + 1 = l.length
  · have htake_eq : seg = l.drop (pos + 1) := List.take_of_length_le (by simp; omega)
    rw [htake_eq] at hseg_rc
    exact ⟨hseg_rc, hstart⟩
  · have hblt : b + 1 < l.length := by omega
    have hsuff := drop_isKRollercoaster_of_isIncRun hadj hl2 hrc hrun hblt
    have hadj_seg : AdjDistinct seg := AdjDistinct.of_nodup (hseg_inc.imp ne_of_lt)
    have hadj_suff : AdjDistinct (l.drop b) := AdjDistinct.of_nodup (hnd.drop)
    have hend_seg : EndsInc seg := by
      refine endsInc_iff.mpr ⟨by omega, ?_⟩
      have h1 : seg[seg.length - 2]'(by omega) = l[pos + 1 + (b - pos - 2)]'(by omega) := by
        rw [list_getElem_congr' (by omega) (by omega) (show seg.length - 2 = b - pos - 2 by omega)]
        simp [seg]
      have h2 : seg[seg.length - 1]'(by omega) = l[pos + 1 + (b - pos - 1)]'(by omega) := by
        rw [list_getElem_congr' (by omega) (by omega) (show seg.length - 1 = b - pos - 1 by omega)]
        simp [seg]
      rw [h1, h2]
      exact hrun.isIncSlice.lt_of_lt (by omega) (by omega) (by omega) (by omega) (by omega)
    have hjoin : seg[seg.length - 1]'(by omega) = (l.drop b)[0]'(by simp; omega) := by
      rw [list_getElem_congr' (by omega) (by omega) (show seg.length - 1 = b - pos - 1 by omega)]
      simp only [seg, List.getElem_take, List.getElem_drop]
      exact list_getElem_congr' (by omega) (by omega) (by omega)
    have hglue := glue_shared_endsInc_startsDec hadj_seg hadj_suff hseg_rc hsuff.1 hend_seg
      hsuff.2 hjoin
    have heq : seg ++ (l.drop b).tail = l.drop (pos + 1) := by
      apply List.ext_getElem
      · simp [seg]; omega
      · intro i hi1 hi2
        have hlen_d : (l.drop (pos + 1)).length = l.length - (pos + 1) := by simp
        by_cases hi : i < seg.length
        · rw [List.getElem_append_left hi]
          simp only [seg, List.getElem_take, List.getElem_drop]
        · rw [List.getElem_append_right (not_lt.mp hi), List.getElem_tail, List.getElem_drop,
            List.getElem_drop]
          exact list_getElem_congr' (by omega) (by omega) (by omega)
    rw [heq] at hglue
    exact ⟨hglue, hstart⟩

/-- Core 4-case contradiction for Lemma 2: given a longest $k$-rollercoaster `idx` with an
increasing run `[a, b]` and position `a ≤ pos < b`, there cannot exist three disjoint strictly
ordered subsequences `(I₁, D₂, I₃)` of lengths `k` (increasing, decreasing, increasing) strictly
between `idx[pos]` and `idx[pos + 1]`. -/
private theorem lemma_split_core {k : ℕ} {S : Fin n → α} (hk : 2 ≤ k) (hS : Function.Injective S)
    {idx : List (Fin n)} (hrc : IsKRollercoasterSubseq k S idx)
    (hmax : idx.length = maxKRollercoasterLength k S)
    {a b pos : ℕ} (hrun : IsIncRun (idx.map S) a b) (hapos : a ≤ pos) (hposb : pos < b)
    {I₁ D₂ I₃ : List (Fin n)}
    (hI₁ : IsIncSubseq S I₁) (hD₂ : IsDecSubseq S D₂) (hI₃ : IsIncSubseq S I₃)
    (hlI₁ : I₁.length = k) (hlD₂ : D₂.length = k) (hlI₃ : I₃.length = k)
    (h_yI₁ : ∀ u ∈ I₁, idx[pos]'(by have := hrun.isIncSlice.lt_length; simp at this; omega) < u)
    (h_I₁D₂ : ∀ u ∈ I₁, ∀ v ∈ D₂, u < v)
    (h_D₂I₃ : ∀ v ∈ D₂, ∀ w ∈ I₃, v < w)
    (h_I₃x : ∀ w ∈ I₃,
      w < idx[pos + 1]'(by have := hrun.isIncSlice.lt_length; simp at this; omega)) :
    False := by
  have hrc' := isKRollercoasterSubseq_iff.mp hrc
  have hsub := hrc'.1
  have hpw := List.pairwise_iff_getElem.mp (isSubseqIdx_iff.mp hsub)
  have hbl : b < idx.length := by have := hrun.isIncSlice.lt_length; simpa using this
  have hl2 : 2 ≤ (idx.map S).length := by simp; omega
  have hnd : (idx.map S).Nodup := hsub.nodup.map hS
  have hadj : AdjDistinct (idx.map S) := AdjDistinct.of_nodup hnd
  -- Helper: glue two disjoint `IsKRollercoasterSubseq`s
  have glue_DI : ∀ {X Y : List (Fin n)},
      IsKRollercoasterSubseq k S X → IsKRollercoasterSubseq k S Y →
      EndsDec (X.map S) → StartsInc (Y.map S) → (∀ u ∈ X, ∀ v ∈ Y, u < v) →
      IsKRollercoasterSubseq k S (X ++ Y) := by
    intro X Y hX hY heX hsY hXY
    have hX' := isKRollercoasterSubseq_iff.mp hX
    have hY' := isKRollercoasterSubseq_iff.mp hY
    have hX2 : 2 ≤ X.length := by have := (endsDec_iff.mp heX).1; simpa using this
    have hY2 : 2 ≤ Y.length := by have := (startsInc_iff.mp hsY).1; simpa using this
    have hne : (X.map S)[(X.map S).length - 1]'(by simp; omega) ≠
        (Y.map S)[0]'(by simp; omega) := by
      simp only [List.getElem_map, List.length_map]
      have hlt := hXY (X[X.length - 1]'(by omega)) (List.getElem_mem _)
        (Y[0]'(by omega)) (List.getElem_mem _)
      exact fun heq => ne_of_lt hlt (hS heq)
    exact isKRollercoasterSubseq_iff.mpr ⟨isSubseqIdx_append hX'.1 hY'.1 hXY, by
      rw [List.map_append]
      exact glue_disjoint_endsDec_startsInc (hX'.1.adjDistinct_map hS)
        (hY'.1.adjDistinct_map hS) hX'.2 hY'.2 heX hsY hne⟩
  have glue_ID : ∀ {X Y : List (Fin n)},
      IsKRollercoasterSubseq k S X → IsKRollercoasterSubseq k S Y →
      EndsInc (X.map S) → StartsDec (Y.map S) → (∀ u ∈ X, ∀ v ∈ Y, u < v) →
      IsKRollercoasterSubseq k S (X ++ Y) := by
    intro X Y hX hY heX hsY hXY
    have hX' := isKRollercoasterSubseq_iff.mp hX
    have hY' := isKRollercoasterSubseq_iff.mp hY
    have hX2 : 2 ≤ X.length := by have := (endsInc_iff.mp heX).1; simpa using this
    have hY2 : 2 ≤ Y.length := by have := (startsDec_iff.mp hsY).1; simpa using this
    have hne : (X.map S)[(X.map S).length - 1]'(by simp; omega) ≠
        (Y.map S)[0]'(by simp; omega) := by
      simp only [List.getElem_map, List.length_map]
      have hlt := hXY (X[X.length - 1]'(by omega)) (List.getElem_mem _)
        (Y[0]'(by omega)) (List.getElem_mem _)
      exact fun heq => ne_of_lt hlt (hS heq)
    exact isKRollercoasterSubseq_iff.mpr ⟨isSubseqIdx_append hX'.1 hY'.1 hXY, by
      rw [List.map_append]
      exact glue_disjoint_endsInc_startsDec (hX'.1.adjDistinct_map hS)
        (hY'.1.adjDistinct_map hS) hX'.2 hY'.2 heX hsY hne⟩
  -- `EndsInc`/`EndsDec` preserved by appending a nonempty list of length ≥ 2
  have endsInc_append : ∀ {X Y : List (Fin n)}, EndsInc (Y.map S) → EndsInc ((X ++ Y).map S) := by
    intro X Y hY
    obtain ⟨hY2, hlt⟩ := endsInc_iff.mp hY
    have hY2' : 2 ≤ Y.length := by simpa using hY2
    refine endsInc_iff.mpr ⟨by simp; omega, ?_⟩
    simp only [List.getElem_map, List.length_map, List.length_append] at hlt ⊢
    have hlen1 : X.length + Y.length - 2 = X.length + (Y.length - 2) := by omega
    have hlen2 : X.length + Y.length - 1 = X.length + (Y.length - 1) := by omega
    rw [list_getElem_congr' (by simp; omega) (by simp; omega) hlen1,
      list_getElem_congr' (by simp; omega) (by simp; omega) hlen2,
      List.getElem_append_right (Nat.le_add_right _ _),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simpa using hlt
  have endsDec_append : ∀ {X Y : List (Fin n)}, EndsDec (Y.map S) → EndsDec ((X ++ Y).map S) := by
    intro X Y hY
    obtain ⟨hY2, hlt⟩ := endsDec_iff.mp hY
    have hY2' : 2 ≤ Y.length := by simpa using hY2
    refine endsDec_iff.mpr ⟨by simp; omega, ?_⟩
    simp only [List.getElem_map, List.length_map, List.length_append] at hlt ⊢
    have hlen1 : X.length + Y.length - 2 = X.length + (Y.length - 2) := by omega
    have hlen2 : X.length + Y.length - 1 = X.length + (Y.length - 1) := by omega
    rw [list_getElem_congr' (by simp; omega) (by simp; omega) hlen1,
      list_getElem_congr' (by simp; omega) (by simp; omega) hlen2,
      List.getElem_append_right (Nat.le_add_right _ _),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simpa using hlt
  -- Properties of `I₁`, `D₂`, `I₃` as `k`-rollercoasters
  have hrcI₁ : IsKRollercoasterSubseq k S I₁ :=
    isKRollercoasterSubseq_iff.mpr ⟨hI₁.isSubseqIdx,
      isKRollercoaster_of_strictInc hI₁.pairwise_lt_map (by simp [hlI₁])⟩
  have hrcD₂ : IsKRollercoasterSubseq k S D₂ :=
    isKRollercoasterSubseq_iff.mpr ⟨hD₂.isSubseqIdx,
      isKRollercoaster_of_strictDec hD₂.pairwise_gt_map (by simp [hlD₂])⟩
  have hrcI₃ : IsKRollercoasterSubseq k S I₃ :=
    isKRollercoasterSubseq_iff.mpr ⟨hI₃.isSubseqIdx,
      isKRollercoaster_of_strictInc hI₃.pairwise_lt_map (by simp [hlI₃])⟩
  have hsI₁ : StartsInc (I₁.map S) := startsInc_iff.mpr ⟨by simp [hlI₁]; omega,
    (List.pairwise_iff_getElem.mp hI₁.pairwise_lt_map) 0 1 (by simp [hlI₁]; omega)
      (by simp [hlI₁]; omega) (by omega)⟩
  have heI₁ : EndsInc (I₁.map S) := endsInc_iff.mpr ⟨by simp [hlI₁]; omega,
    (List.pairwise_iff_getElem.mp hI₁.pairwise_lt_map) _ _ (by simp [hlI₁]; omega)
      (by simp [hlI₁]; omega) (by simp [hlI₁]; omega)⟩
  have hsD₂ : StartsDec (D₂.map S) := startsDec_iff.mpr ⟨by simp [hlD₂]; omega,
    (List.pairwise_iff_getElem.mp hD₂.pairwise_gt_map) 0 1 (by simp [hlD₂]; omega)
      (by simp [hlD₂]; omega) (by omega)⟩
  have heD₂ : EndsDec (D₂.map S) := endsDec_iff.mpr ⟨by simp [hlD₂]; omega,
    (List.pairwise_iff_getElem.mp hD₂.pairwise_gt_map) _ _ (by simp [hlD₂]; omega)
      (by simp [hlD₂]; omega) (by simp [hlD₂]; omega)⟩
  have hsI₃ : StartsInc (I₃.map S) := startsInc_iff.mpr ⟨by simp [hlI₃]; omega,
    (List.pairwise_iff_getElem.mp hI₃.pairwise_lt_map) 0 1 (by simp [hlI₃]; omega)
      (by simp [hlI₃]; omega) (by omega)⟩
  have heI₃ : EndsInc (I₃.map S) := endsInc_iff.mpr ⟨by simp [hlI₃]; omega,
    (List.pairwise_iff_getElem.mp hI₃.pairwise_lt_map) _ _ (by simp [hlI₃]; omega)
      (by simp [hlI₃]; omega) (by simp [hlI₃]; omega)⟩
  -- Helper: elements of `idx.take m` (`m ≤ pos + 1`) are `≤ idx[pos]`
  have htake_le : ∀ {m : ℕ} (hm : m ≤ pos + 1),
      ∀ u ∈ idx.take m, u ≤ idx[pos]'(by omega) := by
    intro m hm u hu
    rw [List.mem_iff_getElem] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    simp only [List.length_take] at ht
    simp only [List.getElem_take]
    by_cases htp : t = pos
    · exact le_of_eq (list_getElem_congr' (by omega) (by omega) htp)
    · exact le_of_lt (hpw t pos (by omega) (by omega) (by omega))
  -- Helper: elements of `idx.drop m` (`pos + 1 ≤ m`) are `≥ idx[pos + 1]`
  have hdrop_ge : ∀ {m : ℕ} (hm : pos + 1 ≤ m),
      ∀ v ∈ idx.drop m, idx[pos + 1]'(by omega) ≤ v := by
    intro m hm v hv
    rw [List.mem_iff_getElem] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    simp only [List.length_drop] at ht
    simp only [List.getElem_drop]
    by_cases htp : m + t = pos + 1
    · exact le_of_eq (list_getElem_congr' (by omega) (by omega) htp.symm)
    · exact le_of_lt (hpw (pos + 1) (m + t) (by omega) (by omega) (by omega))
  -- Prefix `P_pref ++ I₁` (handles both `a = 0` and `a > 0`)
  have exists_pref_I₁ : ∃ P : List (Fin n),
      IsKRollercoasterSubseq k S P ∧ EndsInc (P.map S) ∧
      a + k ≤ P.length ∧ (∀ u ∈ P, ∀ v ∈ D₂, u < v) := by
    by_cases ha0 : a = 0
    · exact ⟨I₁, hrcI₁, heI₁, by omega, h_I₁D₂⟩
    · have hp_rc := take_isKRollercoaster_of_isIncRun hadj hl2 hrc'.2 hrun (by omega)
      have hp_sub : IsKRollercoasterSubseq k S (idx.take (a + 1)) :=
        isKRollercoasterSubseq_iff.mpr ⟨isSubseqIdx_iff.mpr (isSubseqIdx_iff.mp hsub).take,
          by rw [List.map_take]; exact hp_rc.1⟩
      have hPI₁ : ∀ u ∈ idx.take (a + 1), ∀ v ∈ I₁, u < v := fun u hu v hv =>
        lt_of_le_of_lt (htake_le (by omega) u hu) (h_yI₁ v hv)
      refine ⟨idx.take (a + 1) ++ I₁, glue_DI hp_sub hrcI₁ (by rw [List.map_take]; exact hp_rc.2)
        hsI₁ hPI₁, endsInc_append heI₁, by simp [hlI₁]; omega, fun u hu v hv => ?_⟩
      rcases List.mem_append.mp hu with hu1 | hu2
      · obtain ⟨w, hw⟩ : ∃ w, w ∈ I₁ :=
          ⟨I₁[0]'(by omega), List.getElem_mem (by omega)⟩
        exact lt_trans (hPI₁ u hu1 w hw) (h_I₁D₂ w hw v hv)
      · exact h_I₁D₂ u hu2 v hv
  -- Suffix `I₃ ++ Q_suff` (handles both `b + 1 = idx.length` and `b + 1 < idx.length`)
  have exists_I₃_suff : ∃ Q : List (Fin n),
      IsKRollercoasterSubseq k S Q ∧ StartsInc (Q.map S) ∧
      k + (idx.length - (b + 1)) ≤ Q.length ∧ (∀ v ∈ D₂, ∀ w ∈ Q, v < w) := by
    by_cases hbend : b + 1 = idx.length
    · exact ⟨I₃, hrcI₃, hsI₃, by rw [hbend, hlI₃]; omega, h_D₂I₃⟩
    · have hq_rc := drop_isKRollercoaster_of_isIncRun hadj hl2 hrc'.2 hrun (by simp; omega)
      have hq_sub : IsKRollercoasterSubseq k S (idx.drop b) :=
        isKRollercoasterSubseq_iff.mpr ⟨isSubseqIdx_iff.mpr (isSubseqIdx_iff.mp hsub).drop,
          by rw [List.map_drop]; exact hq_rc.1⟩
      have hI₃Q : ∀ u ∈ I₃, ∀ v ∈ idx.drop b, u < v := fun u hu v hv =>
        lt_of_lt_of_le (h_I₃x u hu) (hdrop_ge (by omega) v hv)
      have hsQ : StartsInc ((I₃ ++ idx.drop b).map S) := by
        obtain ⟨h2, hlt⟩ := startsInc_iff.mp hsI₃
        refine startsInc_iff.mpr ⟨by simp [hlI₃]; omega, ?_⟩
        simp only [List.getElem_map] at hlt ⊢
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        exact hlt
      refine ⟨I₃ ++ idx.drop b, glue_ID hrcI₃ hq_sub heI₃ (by rw [List.map_drop]; exact hq_rc.2)
        hI₃Q, hsQ, by simp [hlI₃]; omega, fun v hv w hw => ?_⟩
      rcases List.mem_append.mp hw with hw1 | hw2
      · exact h_D₂I₃ v hv w hw1
      · obtain ⟨u, hu⟩ : ∃ u, u ∈ I₃ := ⟨I₃[0]'(by omega), List.getElem_mem (by omega)⟩
        exact lt_trans (h_D₂I₃ v hv u hu) (hI₃Q u hu w hw2)
  -- Case split on `pos - a + 1` vs `k` and `b - pos` vs `k`!
  by_cases hleft : pos - a + 1 < k
  · by_cases hright : b - pos < k
    · -- Case 1: `P ++ D₂ ++ Q`
      obtain ⟨P, hP_rc, hP_end, hP_len, hPD⟩ := exists_pref_I₁
      obtain ⟨Q, hQ_rc, hQ_start, hQ_len, hDQ⟩ := exists_I₃_suff
      have hPD_rc := glue_ID hP_rc hrcD₂ hP_end hsD₂ hPD
      have hPD_Q : ∀ u ∈ P ++ D₂, ∀ w ∈ Q, u < w := fun u hu w hw => by
        rcases List.mem_append.mp hu with hu1 | hu2
        · obtain ⟨v, hv⟩ : ∃ v, v ∈ D₂ := ⟨D₂[0]'(by omega), List.getElem_mem (by omega)⟩
          exact lt_trans (hPD u hu1 v hv) (hDQ v hv w hw)
        · exact hDQ u hu2 w hw
      have hfinal := glue_DI hPD_rc hQ_rc (endsDec_append heD₂) hQ_start hPD_Q
      have hle := length_le_maxKRollercoasterLength hfinal
      simp only [List.length_append, hlD₂] at hle
      omega
    · -- Case 2: `P ++ D₂ ++ idx.drop (pos + 1)`
      obtain ⟨P, hP_rc, hP_end, hP_len, hPD⟩ := exists_pref_I₁
      have hR_rc := drop_mid_isKRollercoaster_of_isIncRun hk hnd hrc'.2 hrun hapos hposb (by omega)
      have hR_sub : IsKRollercoasterSubseq k S (idx.drop (pos + 1)) :=
        isKRollercoasterSubseq_iff.mpr ⟨isSubseqIdx_iff.mpr (isSubseqIdx_iff.mp hsub).drop,
          by rw [List.map_drop]; exact hR_rc.1⟩
      have hD₂R : ∀ v ∈ D₂, ∀ w ∈ idx.drop (pos + 1), v < w := fun v hv w hw => by
        obtain ⟨u, hu⟩ : ∃ u, u ∈ I₃ := ⟨I₃[0]'(by omega), List.getElem_mem (by omega)⟩
        exact lt_of_lt_of_le (lt_trans (h_D₂I₃ v hv u hu) (h_I₃x u hu)) (hdrop_ge le_rfl w hw)
      have hPD_rc := glue_ID hP_rc hrcD₂ hP_end hsD₂ hPD
      have hPD_R : ∀ u ∈ P ++ D₂, ∀ w ∈ idx.drop (pos + 1), u < w := fun u hu w hw => by
        rcases List.mem_append.mp hu with hu1 | hu2
        · obtain ⟨v, hv⟩ : ∃ v, v ∈ D₂ := ⟨D₂[0]'(by omega), List.getElem_mem (by omega)⟩
          exact lt_trans (hPD u hu1 v hv) (hD₂R v hv w hw)
        · exact hD₂R u hu2 w hw
      have hfinal := glue_DI hPD_rc hR_sub (endsDec_append heD₂)
        (by rw [List.map_drop]; exact hR_rc.2) hPD_R
      have hle := length_le_maxKRollercoasterLength hfinal
      simp only [List.length_append, List.length_drop, hlD₂] at hle
      omega
  · by_cases hright : b - pos < k
    · -- Case 3: `idx.take (pos + 1) ++ D₂ ++ Q`
      obtain ⟨Q, hQ_rc, hQ_start, hQ_len, hDQ⟩ := exists_I₃_suff
      have hL_rc := take_mid_isKRollercoaster_of_isIncRun hk hnd hrc'.2 hrun hapos
        (le_of_lt hposb) (by omega)
      have hL_sub : IsKRollercoasterSubseq k S (idx.take (pos + 1)) :=
        isKRollercoasterSubseq_iff.mpr ⟨isSubseqIdx_iff.mpr (isSubseqIdx_iff.mp hsub).take,
          by rw [List.map_take]; exact hL_rc.1⟩
      have hLD₂ : ∀ u ∈ idx.take (pos + 1), ∀ v ∈ D₂, u < v := fun u hu v hv => by
        obtain ⟨w, hw⟩ : ∃ w, w ∈ I₁ := ⟨I₁[0]'(by omega), List.getElem_mem (by omega)⟩
        exact lt_trans (lt_of_le_of_lt (htake_le le_rfl u hu) (h_yI₁ w hw)) (h_I₁D₂ w hw v hv)
      have hLD_rc := glue_ID hL_sub hrcD₂ (by rw [List.map_take]; exact hL_rc.2) hsD₂ hLD₂
      have hLD_Q : ∀ u ∈ idx.take (pos + 1) ++ D₂, ∀ w ∈ Q, u < w := fun u hu w hw => by
        rcases List.mem_append.mp hu with hu1 | hu2
        · obtain ⟨v, hv⟩ : ∃ v, v ∈ D₂ := ⟨D₂[0]'(by omega), List.getElem_mem (by omega)⟩
          exact lt_trans (hLD₂ u hu1 v hv) (hDQ v hv w hw)
        · exact hDQ u hu2 w hw
      have hfinal := glue_DI hLD_rc hQ_rc (endsDec_append heD₂) hQ_start hLD_Q
      have hle := length_le_maxKRollercoasterLength hfinal
      simp only [List.length_append, List.length_take, hlD₂] at hle
      omega
    · -- Case 4: `idx.take (pos + 1) ++ D₂ ++ idx.drop (pos + 1)`
      have hL_rc := take_mid_isKRollercoaster_of_isIncRun hk hnd hrc'.2 hrun hapos
        (le_of_lt hposb) (by omega)
      have hR_rc := drop_mid_isKRollercoaster_of_isIncRun hk hnd hrc'.2 hrun hapos hposb (by omega)
      have hL_sub : IsKRollercoasterSubseq k S (idx.take (pos + 1)) :=
        isKRollercoasterSubseq_iff.mpr ⟨isSubseqIdx_iff.mpr (isSubseqIdx_iff.mp hsub).take,
          by rw [List.map_take]; exact hL_rc.1⟩
      have hR_sub : IsKRollercoasterSubseq k S (idx.drop (pos + 1)) :=
        isKRollercoasterSubseq_iff.mpr ⟨isSubseqIdx_iff.mpr (isSubseqIdx_iff.mp hsub).drop,
          by rw [List.map_drop]; exact hR_rc.1⟩
      have hLD₂ : ∀ u ∈ idx.take (pos + 1), ∀ v ∈ D₂, u < v := fun u hu v hv => by
        obtain ⟨w, hw⟩ : ∃ w, w ∈ I₁ := ⟨I₁[0]'(by omega), List.getElem_mem (by omega)⟩
        exact lt_trans (lt_of_le_of_lt (htake_le le_rfl u hu) (h_yI₁ w hw)) (h_I₁D₂ w hw v hv)
      have hD₂R : ∀ v ∈ D₂, ∀ w ∈ idx.drop (pos + 1), v < w := fun v hv w hw => by
        obtain ⟨u, hu⟩ : ∃ u, u ∈ I₃ := ⟨I₃[0]'(by omega), List.getElem_mem (by omega)⟩
        exact lt_of_lt_of_le (lt_trans (h_D₂I₃ v hv u hu) (h_I₃x u hu)) (hdrop_ge le_rfl w hw)
      have hLD_rc := glue_ID hL_sub hrcD₂ (by rw [List.map_take]; exact hL_rc.2) hsD₂ hLD₂
      have hLD_R : ∀ u ∈ idx.take (pos + 1) ++ D₂, ∀ w ∈ idx.drop (pos + 1), u < w :=
        fun u hu w hw => by
          rcases List.mem_append.mp hu with hu1 | hu2
          · obtain ⟨v, hv⟩ : ∃ v, v ∈ D₂ := ⟨D₂[0]'(by omega), List.getElem_mem (by omega)⟩
            exact lt_trans (hLD₂ u hu1 v hv) (hD₂R v hv w hw)
          · exact hD₂R u hu2 w hw
      have hfinal := glue_DI hLD_rc hR_sub (endsDec_append heD₂)
        (by rw [List.map_drop]; exact hR_rc.2) hLD_R
      have hle := length_le_maxKRollercoasterLength hfinal
      simp only [List.length_append, List.length_take, List.length_drop, hlD₂] at hle
      omega

/-- **Lemma 2** (`\label{lem:split}`, `main.tex:232-267`, increasing run case):
Suppose $x = S[j]$ is a non-first element in an increasing run of a longest $k$-rollercoaster and
$y = S[j']$ is its predecessor in the same run. In any alternating $k$-decomposition
$S_1, \dots, S_m$ of $S$, if $x \in S_i$ and $y \in S_p$, then $p \le i \le p + 4$ (i.e., $y$ lies
in $S_i$ or in one of $S_{i-4}, S_{i-3}, S_{i-2}, S_{i-1}$). -/
theorem lemma_split_inc {k : ℕ} {S : Fin n → α} {parts : List (ℕ × ℕ)}
    (hk : 2 ≤ k) (hS : Function.Injective S) (hdec : IsAlternatingKDecomp k S parts)
    {idx : List (Fin n)} (hrc : IsKRollercoasterSubseq k S idx)
    (hmax : idx.length = maxKRollercoasterLength k S)
    {a b pos : ℕ} (hrun : IsIncRun (idx.map S) a b) (hapos : a ≤ pos) (hposb : pos < b)
    {py px : ℕ} (hpy : py < parts.length) (hpx : px < parts.length)
    (hy_mem : (parts[py]'hpy).1 ≤ (idx[pos]'(by
        have := hrun.isIncSlice.lt_length; simp at this; omega)).val ∧
      (idx[pos]'(by have := hrun.isIncSlice.lt_length; simp at this; omega)).val <
        (parts[py]'hpy).2)
    (hx_mem : (parts[px]'hpx).1 ≤ (idx[pos + 1]'(by
        have := hrun.isIncSlice.lt_length; simp at this; omega)).val ∧
      (idx[pos + 1]'(by have := hrun.isIncSlice.lt_length; simp at this; omega)).val <
        (parts[px]'hpx).2) :
    py ≤ px ∧ px ≤ py + 4 := by
  have hbl : b < idx.length := by have := hrun.isIncSlice.lt_length; simpa using this
  have hsub := (isKRollercoasterSubseq_iff.mp hrc).1
  have hyx : idx[pos]'(by omega) < idx[pos + 1]'(by omega) :=
    (List.pairwise_iff_getElem.mp (isSubseqIdx_iff.mp hsub)) pos (pos + 1)
      (by omega) (by omega) (by omega)
  have hpy_le_px : py ≤ px := by
    by_contra hnot
    have := hdec.bounds_mono px py hpx hpy (by omega)
    have := Fin.lt_def.mp hyx
    omega
  refine ⟨hpy_le_px, ?_⟩
  by_contra hfar
  -- `py + 5 ≤ px`: pick `i' ∈ {py + 1, py + 2}` with `i' % 2 = 0` so `i', i'+1, i'+2` are
  -- `(odd, even, odd)`, all strictly between `py` and `px`!
  let i' : ℕ := if (py + 1) % 2 = 0 then py + 1 else py + 2
  have hi'_mod : i' % 2 = 0 := by dsimp only [i']; split_ifs <;> omega
  have hi'1_mod : (i' + 1) % 2 = 1 := by omega
  have hi'2_mod : (i' + 2) % 2 = 0 := by omega
  have hi'_gt : py < i' := by dsimp only [i']; split_ifs <;> omega
  have hi'2_lt : i' + 2 < px := by dsimp only [i']; split_ifs <;> omega
  have hi' : i' < parts.length := by omega
  have hi'1 : i' + 1 < parts.length := by omega
  have hi'2 : i' + 2 < parts.length := by omega
  obtain ⟨I₁, hI₁_r, hI₁_inc, hI₁_len⟩ :=
    exists_lisRange (S := S) (parts[i']'hi').1 (parts[i']'hi').2
  obtain ⟨D₂, hD₂_r, hD₂_dec, hD₂_len⟩ :=
    exists_ldsRange (S := S) (parts[i' + 1]'hi'1).1 (parts[i' + 1]'hi'1).2
  obtain ⟨I₃, hI₃_r, hI₃_inc, hI₃_len⟩ :=
    exists_lisRange (S := S) (parts[i' + 2]'hi'2).1 (parts[i' + 2]'hi'2).2
  have hlI₁ : I₁.length = k := hI₁_len.trans ((hdec.odd_cap i' hi' hi'_mod).2.1 (by omega))
  have hlD₂ : D₂.length = k := hD₂_len.trans ((hdec.even_cap (i' + 1) hi'1 hi'1_mod).2.1 (by omega))
  have hlI₃ : I₃.length = k := hI₃_len.trans ((hdec.odd_cap (i' + 2) hi'2 hi'2_mod).2.1 (by omega))
  have hb0 := hdec.bounds_mono py i' hpy hi' hi'_gt
  have hb1 := hdec.bounds_mono i' (i' + 1) hi' hi'1 (by omega)
  have hb2 := hdec.bounds_mono (i' + 1) (i' + 2) hi'1 hi'2 (by omega)
  have hb3 := hdec.bounds_mono (i' + 2) px hi'2 hpx hi'2_lt
  exact lemma_split_core hk hS hrc hmax hrun hapos hposb hI₁_inc hD₂_dec hI₃_inc hlI₁ hlD₂ hlI₃
    (fun u hu => Fin.lt_def.mpr (by have := inRange_iff.mp hI₁_r u hu; omega))
    (fun u hu v hv => Fin.lt_def.mpr (by
      have := inRange_iff.mp hI₁_r u hu; have := inRange_iff.mp hD₂_r v hv; omega))
    (fun v hv w hw => Fin.lt_def.mpr (by
      have := inRange_iff.mp hD₂_r v hv; have := inRange_iff.mp hI₃_r w hw; omega))
    (fun w hw => Fin.lt_def.mpr (by have := inRange_iff.mp hI₃_r w hw; omega))

/-- **Lemma 2** (`\label{lem:split}`, `main.tex:232-267`, decreasing run case):
Order-dual companion to `lemma_split_inc` for a decreasing run of a longest $k$-rollercoaster. -/
theorem lemma_split_dec {k : ℕ} {S : Fin n → α} {parts : List (ℕ × ℕ)}
    (hk : 2 ≤ k) (hS : Function.Injective S) (hdec : IsAlternatingKDecomp k S parts)
    {idx : List (Fin n)} (hrc : IsKRollercoasterSubseq k S idx)
    (hmax : idx.length = maxKRollercoasterLength k S)
    {a b pos : ℕ} (hrun : IsDecRun (idx.map S) a b) (hapos : a ≤ pos) (hposb : pos < b)
    {py px : ℕ} (hpy : py < parts.length) (hpx : px < parts.length)
    (hy_mem : (parts[py]'hpy).1 ≤ (idx[pos]'(by
        have := hrun.isDecSlice.lt_length; simp at this; omega)).val ∧
      (idx[pos]'(by have := hrun.isDecSlice.lt_length; simp at this; omega)).val <
        (parts[py]'hpy).2)
    (hx_mem : (parts[px]'hpx).1 ≤ (idx[pos + 1]'(by
        have := hrun.isDecSlice.lt_length; simp at this; omega)).val ∧
      (idx[pos + 1]'(by have := hrun.isDecSlice.lt_length; simp at this; omega)).val <
        (parts[px]'hpx).2) :
    py ≤ px ∧ px ≤ py + 4 := by
  have hbl : b < idx.length := by have := hrun.isDecSlice.lt_length; simpa using this
  have hsub := (isKRollercoasterSubseq_iff.mp hrc).1
  have hyx : idx[pos]'(by omega) < idx[pos + 1]'(by omega) :=
    (List.pairwise_iff_getElem.mp (isSubseqIdx_iff.mp hsub)) pos (pos + 1)
      (by omega) (by omega) (by omega)
  have hpy_le_px : py ≤ px := by
    by_contra hnot
    have := hdec.bounds_mono px py hpx hpy (by omega)
    have := Fin.lt_def.mp hyx
    omega
  refine ⟨hpy_le_px, ?_⟩
  by_contra hfar
  -- Pick `i' ∈ {py + 1, py + 2}` with `i' % 2 = 1` so `i', i'+1, i'+2` are `(even, odd, even)`!
  let i' : ℕ := if (py + 1) % 2 = 1 then py + 1 else py + 2
  have hi'_mod : i' % 2 = 1 := by dsimp only [i']; split_ifs <;> omega
  have hi'1_mod : (i' + 1) % 2 = 0 := by omega
  have hi'2_mod : (i' + 2) % 2 = 1 := by omega
  have hi'_gt : py < i' := by dsimp only [i']; split_ifs <;> omega
  have hi'2_lt : i' + 2 < px := by dsimp only [i']; split_ifs <;> omega
  have hi' : i' < parts.length := by omega
  have hi'1 : i' + 1 < parts.length := by omega
  have hi'2 : i' + 2 < parts.length := by omega
  obtain ⟨D₁, hD₁_r, hD₁_dec, hD₁_len⟩ :=
    exists_ldsRange (S := S) (parts[i']'hi').1 (parts[i']'hi').2
  obtain ⟨I₂, hI₂_r, hI₂_inc, hI₂_len⟩ :=
    exists_lisRange (S := S) (parts[i' + 1]'hi'1).1 (parts[i' + 1]'hi'1).2
  obtain ⟨D₃, hD₃_r, hD₃_dec, hD₃_len⟩ :=
    exists_ldsRange (S := S) (parts[i' + 2]'hi'2).1 (parts[i' + 2]'hi'2).2
  have hlD₁ : D₁.length = k := hD₁_len.trans ((hdec.even_cap i' hi' hi'_mod).2.1 (by omega))
  have hlI₂ : I₂.length = k := hI₂_len.trans ((hdec.odd_cap (i' + 1) hi'1 hi'1_mod).2.1 (by omega))
  have hlD₃ : D₃.length = k := hD₃_len.trans ((hdec.even_cap (i' + 2) hi'2 hi'2_mod).2.1 (by omega))
  have hb0 := hdec.bounds_mono py i' hpy hi' hi'_gt
  have hb1 := hdec.bounds_mono i' (i' + 1) hi' hi'1 (by omega)
  have hb2 := hdec.bounds_mono (i' + 1) (i' + 2) hi'1 hi'2 (by omega)
  have hb3 := hdec.bounds_mono (i' + 2) px hi'2 hpx hi'2_lt
  -- Apply `lemma_split_core` to `OrderDual.toDual ∘ S`!
  have hSdual : Function.Injective (OrderDual.toDual ∘ S) := OrderDual.toDual.injective.comp hS
  have hrc_dual : IsKRollercoasterSubseq k (OrderDual.toDual ∘ S) idx := by
    have h1 := isKRollercoasterSubseq_iff.mp hrc
    exact isKRollercoasterSubseq_iff.mpr ⟨h1.1, by
      rw [← List.map_map]; exact isKRollercoaster_map_toDual_iff.mpr h1.2⟩
  have hmax_dual : idx.length = maxKRollercoasterLength k (OrderDual.toDual ∘ S) := by
    rw [hmax]
    apply le_antisymm
    · obtain ⟨jdx, hjrc, hjlen⟩ := exists_maxKRollercoaster k S
      rw [← hjlen]
      have hjrc_d : IsKRollercoasterSubseq k (OrderDual.toDual ∘ S) jdx := by
        have h1 := isKRollercoasterSubseq_iff.mp hjrc
        exact isKRollercoasterSubseq_iff.mpr ⟨h1.1, by
          rw [← List.map_map]; exact isKRollercoaster_map_toDual_iff.mpr h1.2⟩
      exact length_le_maxKRollercoasterLength hjrc_d
    · obtain ⟨jdx, hjrc, hjlen⟩ := exists_maxKRollercoaster k (OrderDual.toDual ∘ S)
      rw [← hjlen]
      have hjrc_p : IsKRollercoasterSubseq k S jdx := by
        have h1 := isKRollercoasterSubseq_iff.mp hjrc
        refine isKRollercoasterSubseq_iff.mpr ⟨h1.1, ?_⟩
        rw [← List.map_map] at h1
        exact isKRollercoaster_map_toDual_iff.mp h1.2
      exact length_le_maxKRollercoasterLength hjrc_p
  have hrun_dual : IsIncRun (idx.map (OrderDual.toDual ∘ S)) a b := by
    rw [← List.map_map]
    exact isIncRun_map_toDual_iff.mpr hrun
  have hI₂_dec_dual : IsDecSubseq (OrderDual.toDual ∘ S) I₂ :=
    isDecSubseq_iff.mpr (isIncSubseq_iff.mp hI₂_inc)
  exact lemma_split_core (S := OrderDual.toDual ∘ S) hk hSdual hrc_dual hmax_dual hrun_dual
    hapos hposb (isDecSubseq_iff_dual.mp hD₁_dec) hI₂_dec_dual
    (isDecSubseq_iff_dual.mp hD₃_dec) hlD₁ hlI₂ hlD₃
    (fun u hu => Fin.lt_def.mpr (by have := inRange_iff.mp hD₁_r u hu; omega))
    (fun u hu v hv => Fin.lt_def.mpr (by
      have := inRange_iff.mp hD₁_r u hu; have := inRange_iff.mp hI₂_r v hv; omega))
    (fun v hv w hw => Fin.lt_def.mpr (by
      have := inRange_iff.mp hI₂_r v hv; have := inRange_iff.mp hD₃_r w hw; omega))
    (fun w hw => Fin.lt_def.mpr (by have := inRange_iff.mp hD₃_r w hw; omega))

end Combinatorics

end Papers.arxiv_1810_07422
