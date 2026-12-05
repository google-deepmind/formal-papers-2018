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

public import Papers.arxiv_1810_07422.UnitMongeCore
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Persistent 2D Dominance Counting for Sub-Permutation Distribution Matrices

This module implements an $O(n \log n)$-preprocessing, $O(\log n)$-query persistent binary
segment-tree dominance counting structure (`DominanceOracle`, matching the Chazelle dominance
counting step in `main.tex:621-623`) for answering `P.dist x y = ∑_{i ≥ x, j < y} P.mat i j`
on any valid `P : SubPerm n n`.

## Main definitions

* `Papers.arxiv_1810_07422.SegTree`: persistent binary sum tree over `[lo, hi)`.
* `Papers.arxiv_1810_07422.DominanceOracle`: array of `n + 1` persistent tree roots.
* `Papers.arxiv_1810_07422.buildDominanceOracle`: $O(n \log n)$ preprocessing from `SubPerm n n`.
* `Papers.arxiv_1810_07422.DominanceOracle.query`: $O(\log n)$ query for `P.dist x y`.

## Main results

* `Papers.arxiv_1810_07422.buildDominanceOracle_spec`: builds a valid oracle in
  `≤ (n + 1) * (Nat.clog 2 n + 5)` ticks such that every `query x y` returns `P.dist x y`
  in `≤ Nat.clog 2 n + 2` ticks.
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib.Algorithms.Lean (TimeM)

section PersistentSegTree

/-- Persistent binary segment tree storing interval point counts. -/
inductive SegTree where
  /-- Leaf covering a singleton interval with count `cnt`. -/
  | leaf (cnt : ℕ)
  /-- Internal node storing total count `cnt` and left/right children. -/
  | node (cnt : ℕ) (left right : SegTree)

/-- Total count stored at the root of a `SegTree`. -/
def SegTree.cnt : SegTree → ℕ
  | .leaf c => c
  | .node c _ _ => c

/-- Sum of `f : Fin n → ℕ` over `[lo, hi)`. -/
private def rangeSum {n : ℕ} (f : Fin n → ℕ) (lo hi : ℕ) : ℕ :=
  ∑ j : Fin n, if lo ≤ j.val ∧ j.val < hi then f j else 0

private theorem rangeSum_zero {n : ℕ} (lo hi : ℕ) :
    rangeSum (fun _ : Fin n => 0) lo hi = 0 := by
  simp [rangeSum]

private theorem rangeSum_empty {n : ℕ} (f : Fin n → ℕ) {lo hi : ℕ} (hle : hi ≤ lo) :
    rangeSum f lo hi = 0 := by
  unfold rangeSum
  apply Finset.sum_eq_zero; intro j _
  have hnot : ¬ (lo ≤ j.val ∧ j.val < hi) := by omega
  simp [hnot]

private theorem rangeSum_split {n : ℕ} (f : Fin n → ℕ) {lo mid hi : ℕ}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    rangeSum f lo mid + rangeSum f mid hi = rangeSum f lo hi := by
  unfold rangeSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  split_ifs <;> omega

private theorem rangeSum_singleton {n : ℕ} (f : Fin n → ℕ) {lo : ℕ} (hlo : lo < n) :
    rangeSum f lo (lo + 1) = f ⟨lo, hlo⟩ := by
  unfold rangeSum
  rw [Finset.sum_eq_single (⟨lo, hlo⟩ : Fin n)]
  · simp
  · intro j _ hne
    have hnot : ¬ (lo ≤ j.val ∧ j.val < lo + 1) := fun h => hne (Fin.ext (by dsimp; omega))
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ (⟨lo, hlo⟩ : Fin n)) h

private theorem rangeSum_add_point {n : ℕ} (f : Fin n → ℕ) (p : Fin n) (lo hi : ℕ) :
    rangeSum (fun j => f j + if j = p then 1 else 0) lo hi =
      rangeSum f lo hi + if lo ≤ p.val ∧ p.val < hi then 1 else 0 := by
  unfold rangeSum
  have hpoint : (∑ j : Fin n, if lo ≤ j.val ∧ j.val < hi then (if j = p then 1 else 0) else 0) =
      if lo ≤ p.val ∧ p.val < hi then 1 else 0 := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ p) h
  rw [← hpoint, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  by_cases h1 : lo ≤ j.val ∧ j.val < hi <;> simp [h1]

/-- Semantic validity of a `SegTree` representing `f : Fin n → ℕ` on `[lo, hi)`. -/
private def SegTree.Valid {n : ℕ} (lo hi : ℕ) (f : Fin n → ℕ) : SegTree → Prop
  | .leaf c => hi ≤ lo + 1 ∧ c = rangeSum f lo hi
  | .node c l r =>
      lo + 1 < hi ∧ c = rangeSum f lo hi ∧
      let mid := lo + (hi - lo) / 2
      SegTree.Valid lo mid f l ∧ SegTree.Valid mid hi f r

private theorem SegTree.valid_cnt {n : ℕ} {lo hi : ℕ} {f : Fin n → ℕ} {t : SegTree}
    (ht : t.Valid lo hi f) : t.cnt = rangeSum f lo hi := by
  cases t with
  | leaf c => exact ht.2
  | node c l r => exact ht.2.1

/-- Build an all-zero `SegTree` over `[lo, hi)` in `≤ 2 * (hi - lo) - 1` ticks. -/
private def buildEmptyTree (lo hi : ℕ) : TimeM ℕ SegTree :=
  if h : lo + 1 < hi then do
    let mid := lo + (hi - lo) / 2
    TimeM.tick 1
    let l ← buildEmptyTree lo mid
    let r ← buildEmptyTree mid hi
    return .node 0 l r
  else do
    TimeM.tick 1
    return .leaf 0
termination_by hi - lo

private theorem buildEmptyTree_spec {n : ℕ} :
    ∀ (d lo hi : ℕ), hi - lo = d → lo < hi →
      let out := buildEmptyTree lo hi
      out.ret.Valid lo hi (fun _ : Fin n => 0) ∧ out.time ≤ 2 * d - 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro lo hi hrem hlt
    by_cases hsplit : lo + 1 < hi
    · let mid := lo + (hi - lo) / 2
      have h1_lt : mid - lo < d := by omega
      have h2_lt : hi - mid < d := by omega
      have hL := ih (mid - lo) h1_lt lo mid rfl (by omega)
      have hR := ih (hi - mid) h2_lt mid hi rfl (by omega)
      set outL := buildEmptyTree lo mid
      set outR := buildEmptyTree mid hi
      have hret : (buildEmptyTree lo hi).ret = .node 0 outL.ret outR.ret := by
        rw [buildEmptyTree]; simp [hsplit, mid, outL, outR]
      have htime : (buildEmptyTree lo hi).time = 1 + (outL.time + outR.time) := by
        rw [buildEmptyTree]; simp [hsplit, mid, outL, outR]
      dsimp only; rw [hret, htime]
      refine ⟨⟨hsplit, (rangeSum_zero lo hi).symm, hL.1, hR.1⟩, ?_⟩
      have ht1 := hL.2
      have ht2 := hR.2
      omega
    · have hret : (buildEmptyTree lo hi).ret = .leaf 0 := by
        rw [buildEmptyTree]; simp [hsplit]
      have htime : (buildEmptyTree lo hi).time = 1 := by
        rw [buildEmptyTree]; simp [hsplit]
      dsimp only; rw [hret, htime]
      exact ⟨⟨by omega, (rangeSum_zero lo hi).symm⟩, by omega⟩

/-- Point-increment persistence update: add `1` at position `p ∈ [lo, hi)` in
`≤ Nat.clog 2 (hi - lo) + 1` ticks. -/
private def addOneTree (lo hi p : ℕ) (t : SegTree) : TimeM ℕ SegTree :=
  if h : lo + 1 < hi then
    match t with
    | .node c l r =>
      let mid := lo + (hi - lo) / 2
      if p < mid then do
        TimeM.tick 1
        let l' ← addOneTree lo mid p l
        return .node (c + 1) l' r
      else do
        TimeM.tick 1
        let r' ← addOneTree mid hi p r
        return .node (c + 1) l r'
    | .leaf c => do
      TimeM.tick 1
      return .leaf (c + 1)
  else do
    TimeM.tick 1
    return .leaf (t.cnt + 1)
termination_by hi - lo

private theorem clog_half_le {d : ℕ} (hd : 2 ≤ d) :
    Nat.clog 2 (d / 2) + 1 ≤ Nat.clog 2 d ∧ Nat.clog 2 (d - d / 2) + 1 ≤ Nat.clog 2 d := by
  have hceil : Nat.clog 2 d = Nat.clog 2 ((d + 1) / 2) + 1 :=
    Nat.clog_of_one_lt (by omega) (by omega)
  have h1 : Nat.clog 2 (d / 2) ≤ Nat.clog 2 ((d + 1) / 2) := Nat.clog_mono_right 2 (by omega)
  have h2 : d - d / 2 = (d + 1) / 2 := by omega
  rw [h2]
  exact ⟨by omega, by omega⟩

private theorem addOneTree_spec {n : ℕ} :
    ∀ (d lo hi : ℕ), hi - lo = d → ∀ (f : Fin n → ℕ) (t : SegTree) (p : Fin n),
      lo ≤ p.val → p.val < hi → t.Valid lo hi f →
      let out := addOneTree lo hi p.val t
      out.ret.Valid lo hi (fun j => f j + if j = p then 1 else 0) ∧
        out.time ≤ Nat.clog 2 d + 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro lo hi hrem f t p hlo hhi ht
    by_cases hsplit : lo + 1 < hi
    · cases t with
      | leaf _ => exact absurd hsplit (by have := ht.1; omega)
      | node c l r =>
        obtain ⟨_, hc, hl, hr⟩ := ht
        let mid := lo + (hi - lo) / 2
        have hclog := clog_half_le (d := d) (by omega)
        have hcnt_new : c + 1 = rangeSum (fun j => f j + if j = p then 1 else 0) lo hi := by
          rw [rangeSum_add_point, hc]
          have hp : lo ≤ p.val ∧ p.val < hi := ⟨hlo, hhi⟩
          simp [hp]
        by_cases hp : p.val < mid
        · have hrec := ih (mid - lo) (by omega) lo mid rfl f l p hlo hp hl
          set outL := addOneTree lo mid p.val l
          have hret : (addOneTree lo hi p.val (.node c l r)).ret = .node (c + 1) outL.ret r := by
            rw [addOneTree]; simp [hsplit, mid, hp, outL]
          have htime : (addOneTree lo hi p.val (.node c l r)).time = 1 + outL.time := by
            rw [addOneTree]; simp [hsplit, mid, hp, outL]
          have hr_new : r.Valid mid hi (fun j => f j + if j = p then 1 else 0) := by
            have hcongr : ∀ {a b : ℕ} (hmid : mid ≤ a) (t' : SegTree),
                t'.Valid a b f → t'.Valid a b (fun j => f j + if j = p then 1 else 0) := by
              intro a b hmid t'
              induction t' generalizing a b with
              | leaf c' =>
                intro ⟨h1', h2'⟩
                refine ⟨h1', ?_⟩
                rw [h2', rangeSum_add_point]
                have hnot : ¬ (a ≤ p.val ∧ p.val < b) := by omega
                simp [hnot]
              | node c' l' r' ihl ihr =>
                intro ⟨h1', h2', h3', h4'⟩
                refine ⟨h1', ?_, ihl hmid h3', ihr (by omega) h4'⟩
                rw [h2', rangeSum_add_point]
                have hnot : ¬ (a ≤ p.val ∧ p.val < b) := by omega
                simp [hnot]
            exact hcongr le_rfl r hr
          dsimp only; rw [hret, htime]
          have hml : mid - lo = d / 2 := by omega
          have htL := hrec.2
          rw [hml] at htL
          exact ⟨⟨hsplit, hcnt_new, hrec.1, hr_new⟩, by omega⟩
        · have hrec := ih (hi - mid) (by omega) mid hi rfl f r p (by omega) hhi hr
          set outR := addOneTree mid hi p.val r
          have hret : (addOneTree lo hi p.val (.node c l r)).ret = .node (c + 1) l outR.ret := by
            rw [addOneTree]; simp [hsplit, mid, hp, outR]
          have htime : (addOneTree lo hi p.val (.node c l r)).time = 1 + outR.time := by
            rw [addOneTree]; simp [hsplit, mid, hp, outR]
          have hl_new : l.Valid lo mid (fun j => f j + if j = p then 1 else 0) := by
            have hcongr : ∀ {a b : ℕ} (hmid : b ≤ mid) (t' : SegTree),
                t'.Valid a b f → t'.Valid a b (fun j => f j + if j = p then 1 else 0) := by
              intro a b hmid t'
              induction t' generalizing a b with
              | leaf c' =>
                intro ⟨h1', h2'⟩
                refine ⟨h1', ?_⟩
                rw [h2', rangeSum_add_point]
                have hnot : ¬ (a ≤ p.val ∧ p.val < b) := by omega
                simp [hnot]
              | node c' l' r' ihl ihr =>
                intro ⟨h1', h2', h3', h4'⟩
                refine ⟨h1', ?_, ihl (by omega) h3', ihr hmid h4'⟩
                rw [h2', rangeSum_add_point]
                have hnot : ¬ (a ≤ p.val ∧ p.val < b) := by omega
                simp [hnot]
            exact hcongr le_rfl l hl
          dsimp only; rw [hret, htime]
          have hhm : hi - mid = d - d / 2 := by omega
          have htR := hrec.2
          rw [hhm] at htR
          exact ⟨⟨hsplit, hcnt_new, hl_new, hrec.1⟩, by omega⟩
    · have hret : (addOneTree lo hi p.val t).ret = .leaf (t.cnt + 1) := by
        rw [addOneTree.eq_def]; simp [hsplit]
      have htime : (addOneTree lo hi p.val t).time = 1 := by
        rw [addOneTree.eq_def]; simp [hsplit]
      dsimp only; rw [hret, htime]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [SegTree.valid_cnt ht, rangeSum_add_point]
      have hp : lo ≤ p.val ∧ p.val < hi := ⟨hlo, hhi⟩
      simp [hp]

/-- Prefix sum query on `[lo, hi)`: returns `∑_{lo ≤ j < min hi q} f j` in
`≤ Nat.clog 2 (hi - lo) + 1` ticks (at most ONE recursive call per tree level!). -/
private def prefixSumTree (lo hi q : ℕ) (t : SegTree) : TimeM ℕ ℕ :=
  if hi ≤ q then do
    TimeM.tick 1
    return t.cnt
  else if q ≤ lo then do
    TimeM.tick 1
    return 0
  else
    match t with
    | .node _ l r =>
      let mid := lo + (hi - lo) / 2
      if q ≤ mid then do
        TimeM.tick 1
        prefixSumTree lo mid q l
      else do
        TimeM.tick 1
        let s ← prefixSumTree mid hi q r
        return l.cnt + s
    | .leaf _ => do
      TimeM.tick 1
      return 0
termination_by hi - lo

private theorem prefixSumTree_spec {n : ℕ} :
    ∀ (d lo hi : ℕ), hi - lo = d → ∀ (f : Fin n → ℕ) (t : SegTree) (q : ℕ),
      t.Valid lo hi f →
      let out := prefixSumTree lo hi q t
      out.ret = rangeSum f lo (min hi q) ∧ out.time ≤ Nat.clog 2 d + 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro lo hi hrem f t q ht
    by_cases hge : hi ≤ q
    · have hret : (prefixSumTree lo hi q t).ret = t.cnt := by
        rw [prefixSumTree.eq_def]; simp [hge]
      have htime : (prefixSumTree lo hi q t).time = 1 := by
        rw [prefixSumTree.eq_def]; simp [hge]
      dsimp only; rw [hret, htime, SegTree.valid_cnt ht, Nat.min_eq_left hge]
      exact ⟨rfl, by omega⟩
    · by_cases hle : q ≤ lo
      · have hret : (prefixSumTree lo hi q t).ret = 0 := by
          rw [prefixSumTree.eq_def]; simp [hge, hle]
        have htime : (prefixSumTree lo hi q t).time = 1 := by
          rw [prefixSumTree.eq_def]; simp [hge, hle]
        dsimp only; rw [hret, htime]
        have hmin : min hi q ≤ lo := by omega
        exact ⟨(rangeSum_empty f hmin).symm, by omega⟩
      · have hsplit : lo + 1 < hi := by omega
        cases t with
        | leaf _ => exact absurd hsplit (by have := ht.1; omega)
        | node c l r =>
          obtain ⟨_, _, hl, hr⟩ := ht
          let mid := lo + (hi - lo) / 2
          have hclog := clog_half_le (d := d) (by omega)
          by_cases hqm : q ≤ mid
          · have hrec := ih (mid - lo) (by omega) lo mid rfl f l q hl
            set outL := prefixSumTree lo mid q l
            have hret : (prefixSumTree lo hi q (.node c l r)).ret = outL.ret := by
              rw [prefixSumTree]; simp [hge, hle, mid, hqm, outL]
            have htime : (prefixSumTree lo hi q (.node c l r)).time = 1 + outL.time := by
              rw [prefixSumTree]; simp [hge, hle, mid, hqm, outL]
            dsimp only; rw [hret, htime]
            have hml : mid - lo = d / 2 := by omega
            have htL := hrec.2
            rw [hml] at htL
            have hmin1 : min mid q = q := Nat.min_eq_right hqm
            have hmin2 : min hi q = q := Nat.min_eq_right (by omega)
            rw [hmin1] at hrec
            rw [hmin2]
            exact ⟨hrec.1, by omega⟩
          · have hrec := ih (hi - mid) (by omega) mid hi rfl f r q hr
            set outR := prefixSumTree mid hi q r
            have hret : (prefixSumTree lo hi q (.node c l r)).ret = l.cnt + outR.ret := by
              rw [prefixSumTree]; simp [hge, hle, mid, hqm, outR]
            have htime : (prefixSumTree lo hi q (.node c l r)).time = 1 + outR.time := by
              rw [prefixSumTree]; simp [hge, hle, mid, hqm, outR]
            dsimp only; rw [hret, htime, SegTree.valid_cnt hl, hrec.1]
            have hhm : hi - mid = d - d / 2 := by omega
            have htR := hrec.2
            rw [hhm] at htR
            have hmin1 : min hi q = q := Nat.min_eq_right (by omega)
            rw [hmin1]
            exact ⟨rangeSum_split f (by omega) (by omega), by omega⟩

end PersistentSegTree

section DominanceStructure

/-- Persistent 2D dominance counting structure for a square `SubPerm n n`, answering
`P.dist x y` in $O(\log n)$ time (`main.tex:621-623`). -/
structure DominanceOracle (n : ℕ) where
  /-- Persistent segment-tree roots `roots[x]` for `0 ≤ x ≤ n`, where `roots[x]` stores
  column counts over rows `i ≥ x`. -/
  roots : Array SegTree

private def buildRevRoots {n : ℕ} (P : SubPerm n n) :
    ℕ → SegTree → Array SegTree → TimeM ℕ (Array SegTree)
  | 0, _, acc => pure acc
  | i + 1, cur, acc => do
    TimeM.tick 1
    let cur' ←
      match P.rowToCol[i]? with
      | some (some j) => addOneTree 0 n j.val cur
      | _ => pure cur
    buildRevRoots P i cur' (acc.push cur')

private def reverseSegArrLoop (src : Array SegTree) :
    ℕ → Array SegTree → TimeM ℕ (Array SegTree)
  | 0, acc => pure acc
  | rem + 1, acc => do
    TimeM.tick 1
    let t := src[rem]?.getD (.leaf 0)
    reverseSegArrLoop src rem (acc.push t)

/-- Construct a `DominanceOracle n` for `P : SubPerm n n` in $O(n \log n)$ time. -/
def buildDominanceOracle {n : ℕ} (P : SubPerm n n) : TimeM ℕ (DominanceOracle n) :=
  if n = 0 then do
    TimeM.tick 1
    return ⟨#[.leaf 0]⟩
  else do
    let empty ← buildEmptyTree 0 n
    let revRoots ← buildRevRoots P n empty #[empty]
    let roots ← reverseSegArrLoop revRoots revRoots.size #[]
    return ⟨roots⟩

/-- Query `P.dist x y` on a `DominanceOracle n` in $O(\log n)$ time. -/
def DominanceOracle.query {n : ℕ} (dom : DominanceOracle n)
    (x y : Fin (n + 1)) : TimeM ℕ ℕ :=
  if n = 0 then do
    TimeM.tick 1
    return 0
  else do
    TimeM.tick 1
    let root := dom.roots[x.val]?.getD (.leaf 0)
    prefixSumTree 0 n y.val root

/-- Column indicator function `suffixColCount P x j = ∑_{i ≥ x} P.mat i j`. -/
private def suffixColCount {n : ℕ} (P : SubPerm n n) (x : ℕ) (j : Fin n) : ℕ :=
  ∑ i : Fin n, if x ≤ i.val then P.mat i j else 0

private theorem suffixColCount_top {n : ℕ} (P : SubPerm n n) :
    suffixColCount P n = fun _ => 0 := by
  funext j; unfold suffixColCount
  apply Finset.sum_eq_zero; intro i _
  have hnot : ¬ n ≤ i.val := by omega
  simp [hnot]

private theorem suffixColCount_step {n : ℕ} {P : SubPerm n n} (hP : P.Valid)
    {i : ℕ} (hi : i < n) :
    suffixColCount P i = fun j =>
      suffixColCount P (i + 1) j +
        match P.rowToCol[i]'(by rw [hP.row_size]; exact hi) with
        | some j0 => if j = j0 then 1 else 0
        | none => 0 := by
  funext j; unfold suffixColCount
  have hpt : (∑ r : Fin n, if r.val = i then P.mat r j else 0) =
      match P.rowToCol[i]'(by rw [hP.row_size]; exact hi) with
      | some j0 => if j = j0 then 1 else 0
      | none => 0 := by
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp only [↓reduceIte, P.mat_eq_row hP]
      cases P.rowToCol[i]'(by rw [hP.row_size]; exact hi) with
      | none => simp
      | some j0 => simp [eq_comm]
    · intro r _ hne
      have hne' : r.val ≠ i := fun h => hne (Fin.ext h)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ (⟨i, hi⟩ : Fin n)) h
  rw [← hpt, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r _
  split_ifs <;> omega

private theorem rangeSum_suffixColCount {n : ℕ} (P : SubPerm n n)
    (x y : Fin (n + 1)) :
    rangeSum (suffixColCount P x.val) 0 y.val = P.dist x y := by
  rw [SubPerm.dist_eq, distributionMatrix_eq]
  unfold rangeSum suffixColCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  by_cases hy : j.val < y.val
  · simp only [Nat.zero_le, hy, and_self, ↓reduceIte]
    apply Finset.sum_congr rfl; intro i _
    simp
  · simp only [Nat.zero_le, hy, and_false, ↓reduceIte]
    symm; apply Finset.sum_eq_zero; intro i _
    simp

private theorem buildRevRoots_size {n : ℕ} (P : SubPerm n n) :
    ∀ (i : ℕ) (cur : SegTree) (acc : Array SegTree),
      (buildRevRoots P i cur acc).ret.size = acc.size + i := by
  intro i
  induction i with
  | zero => intro cur acc; rfl
  | succ i ih =>
    intro cur acc
    rw [buildRevRoots]
    cases P.rowToCol[i]? with
    | none => simp only [TimeM.ret_bind, TimeM.ret_pure, ih, Array.size_push]; omega
    | some o =>
      cases o <;> (simp only [TimeM.ret_bind, TimeM.ret_pure, ih, Array.size_push]; omega)

private theorem buildRevRoots_spec {n : ℕ} {P : SubPerm n n} (hP : P.Valid) (hn : 0 < n) :
    ∀ (i : ℕ) (hi : i ≤ n) (cur : SegTree) (acc : Array SegTree) (hsz : acc.size = n - i + 1),
      cur.Valid 0 n (suffixColCount P i) →
      (∀ (k : ℕ) (hk : k < acc.size),
        (acc[k]'hk).Valid 0 n (suffixColCount P (n - k))) →
      let out := buildRevRoots P i cur acc
      out.ret.size = n + 1 ∧
        (∀ (k : ℕ) (hk : k < n + 1),
          (out.ret[k]'(by rw [buildRevRoots_size]; omega)).Valid 0 n (suffixColCount P (n - k))) ∧
        out.time ≤ i * (Nat.clog 2 n + 2) := by
  intro i
  induction i with
  | zero =>
    intro hi cur acc hsz hcur hacc
    have hret : (buildRevRoots P 0 cur acc).ret = acc := rfl
    have htime : (buildRevRoots P 0 cur acc).time = 0 := rfl
    dsimp only; simp only [hret, htime]
    exact ⟨by omega, fun k hk => hacc k (by omega), Nat.zero_le _⟩
  | succ i ih =>
    intro hi cur acc hsz hcur hacc
    have hilt : i < n := by omega
    have hget : P.rowToCol[i]? = some (P.rowToCol[i]'(by rw [hP.row_size]; exact hilt)) :=
      Array.getElem?_eq_getElem (by rw [hP.row_size]; exact hilt)
    have hstep_eq := suffixColCount_step hP hilt
    cases hrc : P.rowToCol[i]'(by rw [hP.row_size]; exact hilt) with
    | none =>
      have hcur' : cur.Valid 0 n (suffixColCount P i) := by
        rw [hstep_eq, hrc]; simpa using hcur
      have hacc' : ∀ (k : ℕ) (hk : k < (acc.push cur).size),
          ((acc.push cur)[k]'hk).Valid 0 n (suffixColCount P (n - k)) := by
        intro k hk
        by_cases hklt : k < acc.size
        · rw [Array.getElem_push_lt hklt]; exact hacc k hklt
        · have hkeq : k = acc.size := by simp at hk; omega
          subst hkeq
          simp only [Array.getElem_push_eq]
          have hsub : n - acc.size = i := by omega
          rw [hsub]; exact hcur'
      have hrec := ih (by omega) cur (acc.push cur) (by simp [hsz]; omega) hcur' hacc'
      have hret : (buildRevRoots P (i + 1) cur acc).ret =
          (buildRevRoots P i cur (acc.push cur)).ret := by
        rw [buildRevRoots]; simp [hget, hrc]
      have htime : (buildRevRoots P (i + 1) cur acc).time =
          1 + (buildRevRoots P i cur (acc.push cur)).time := by
        rw [buildRevRoots]; simp [hget, hrc]
      dsimp only; simp only [hret, htime]
      have hmul : (i + 1) * (Nat.clog 2 n + 2) = i * (Nat.clog 2 n + 2) + (Nat.clog 2 n + 2) :=
        Nat.succ_mul i _
      exact ⟨hrec.1, hrec.2.1, by have := hrec.2.2; omega⟩
    | some j0 =>
      have hadd := addOneTree_spec n 0 n (by omega) (suffixColCount P (i + 1)) cur j0
        (Nat.zero_le _) j0.isLt hcur
      set addOut := addOneTree 0 n j0.val cur
      have hcur' : addOut.ret.Valid 0 n (suffixColCount P i) := by
        rw [hstep_eq, hrc]; exact hadd.1
      have hacc' : ∀ (k : ℕ) (hk : k < (acc.push addOut.ret).size),
          ((acc.push addOut.ret)[k]'hk).Valid 0 n (suffixColCount P (n - k)) := by
        intro k hk
        by_cases hklt : k < acc.size
        · rw [Array.getElem_push_lt hklt]; exact hacc k hklt
        · have hkeq : k = acc.size := by simp at hk; omega
          subst hkeq
          simp only [Array.getElem_push_eq]
          have hsub : n - acc.size = i := by omega
          rw [hsub]; exact hcur'
      have hrec := ih (by omega) addOut.ret (acc.push addOut.ret)
        (by simp [hsz]; omega) hcur' hacc'
      have hret : (buildRevRoots P (i + 1) cur acc).ret =
          (buildRevRoots P i addOut.ret (acc.push addOut.ret)).ret := by
        rw [buildRevRoots]; simp [hget, hrc, addOut]
      have htime : (buildRevRoots P (i + 1) cur acc).time =
          1 + (addOut.time + (buildRevRoots P i addOut.ret (acc.push addOut.ret)).time) := by
        rw [buildRevRoots]; simp [hget, hrc, addOut]
      dsimp only; simp only [hret, htime]
      have hmul : (i + 1) * (Nat.clog 2 n + 2) = i * (Nat.clog 2 n + 2) + (Nat.clog 2 n + 2) :=
        Nat.succ_mul i _
      have ht1 := hadd.2
      have ht2 := hrec.2.2
      exact ⟨hrec.1, hrec.2.1, by omega⟩

private theorem reverseSegArrLoop_size (src : Array SegTree) :
    ∀ (rem : ℕ) (acc : Array SegTree),
      (reverseSegArrLoop src rem acc).ret.size = acc.size + rem := by
  intro rem
  induction rem with
  | zero => intro acc; rfl
  | succ rem ih =>
    intro acc
    rw [reverseSegArrLoop]
    simp only [TimeM.ret_bind, ih, Array.size_push]
    omega

private theorem reverseSegArrLoop_spec (src : Array SegTree) :
    ∀ (rem : ℕ) (hrem : rem ≤ src.size) (acc : Array SegTree) (hsz : acc.size = src.size - rem),
      (∀ (x : ℕ) (hx : x < acc.size),
        acc[x]'hx = src[src.size - 1 - x]'(by omega)) →
      let out := reverseSegArrLoop src rem acc
      out.ret.size = src.size ∧
        (∀ (x : ℕ) (hx : x < src.size),
          out.ret[x]'(by rw [reverseSegArrLoop_size]; omega) =
            src[src.size - 1 - x]'(by omega)) ∧
        out.time = rem := by
  intro rem
  induction rem with
  | zero =>
    intro hrem acc hsz hprev
    have hret : (reverseSegArrLoop src 0 acc).ret = acc := rfl
    have htime : (reverseSegArrLoop src 0 acc).time = 0 := rfl
    dsimp only; simp only [hret, htime]
    exact ⟨by omega, fun x hx => hprev x (by omega), trivial⟩
  | succ rem ih =>
    intro hrem acc hsz hprev
    have hget : src[rem]?.getD (.leaf 0) = src[rem]'(by omega) := by
      rw [Array.getElem?_eq_getElem (by omega)]; rfl
    have hprev' : ∀ (x : ℕ) (hx : x < (acc.push (src[rem]'(by omega))).size),
        (acc.push (src[rem]'(by omega)))[x]'hx = src[src.size - 1 - x]'(by omega) := by
      intro x hx
      by_cases hxlt : x < acc.size
      · rw [Array.getElem_push_lt hxlt]; exact hprev x hxlt
      · have hxeq : x = acc.size := by simp at hx; omega
        subst hxeq
        simp only [Array.getElem_push_eq]
        congr 1; omega
    have hrec := ih (by omega) (acc.push (src[rem]'(by omega))) (by simp [hsz]; omega) hprev'
    have hret : (reverseSegArrLoop src (rem + 1) acc).ret =
        (reverseSegArrLoop src rem (acc.push (src[rem]'(by omega)))).ret := by
      rw [reverseSegArrLoop]; simp [hget]
    have htime : (reverseSegArrLoop src (rem + 1) acc).time =
        1 + (reverseSegArrLoop src rem (acc.push (src[rem]'(by omega)))).time := by
      rw [reverseSegArrLoop]; simp [hget]
    dsimp only; simp only [hret, htime]
    exact ⟨hrec.1, hrec.2.1, by have := hrec.2.2; omega⟩

/-- **Specification of `buildDominanceOracle` and `DominanceOracle.query`**:
for any valid `P : SubPerm n n`, preprocessing takes `≤ (n + 1) * (Nat.clog 2 n + 5)` ticks
($O(n \log n)$) and every dominance query `dom.query x y` returns `P.dist x y` in
`≤ Nat.clog 2 n + 2` ticks ($O(\log n)$). -/
theorem buildDominanceOracle_spec {n : ℕ} {P : SubPerm n n} (hP : P.Valid) :
    let out := buildDominanceOracle P
    out.time ≤ (n + 1) * (Nat.clog 2 n + 5) ∧
      ∀ (x y : Fin (n + 1)),
        let q := out.ret.query x y
        q.ret = P.dist x y ∧ q.time ≤ Nat.clog 2 n + 2 := by
  by_cases hn : n = 0
  · subst hn
    have hret : (buildDominanceOracle P).ret = ⟨#[.leaf 0]⟩ := by
      simp [buildDominanceOracle]
    have htime : (buildDominanceOracle P).time = 1 := by
      simp [buildDominanceOracle]
    dsimp only; rw [hret, htime]
    refine ⟨by omega, fun x y => ?_⟩
    have hx : x = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hx
    simp only [DominanceOracle.query, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
      TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
    rw [SubPerm.dist_eq, distributionMatrix_last_row]
    exact ⟨rfl, by omega⟩
  · have hn_pos : 0 < n := by omega
    have hemp := buildEmptyTree_spec (n := n) n 0 n (by omega) hn_pos
    set empOut := buildEmptyTree 0 n
    have hemp_v : empOut.ret.Valid 0 n (suffixColCount P n) := by
      rw [suffixColCount_top]; exact hemp.1
    have hrev := buildRevRoots_spec hP hn_pos n le_rfl empOut.ret #[empOut.ret]
      (by simp) hemp_v (fun k hk => by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; simpa using hemp_v)
    set revOut := buildRevRoots P n empOut.ret #[empOut.ret]
    have hflip := reverseSegArrLoop_spec revOut.ret revOut.ret.size le_rfl #[]
      (by simp) (fun _ h => by simp at h)
    set flipOut := reverseSegArrLoop revOut.ret revOut.ret.size #[]
    have hret : (buildDominanceOracle P).ret = ⟨flipOut.ret⟩ := by
      simp [buildDominanceOracle, hn, empOut, revOut, flipOut]
    have htime : (buildDominanceOracle P).time = empOut.time + (revOut.time + flipOut.time) := by
      simp [buildDominanceOracle, hn, empOut, revOut, flipOut]
    dsimp only; rw [hret, htime]
    refine ⟨?_, fun x y => ?_⟩
    · have ht1 : empOut.time ≤ 2 * n - 1 := hemp.2
      have ht2 : revOut.time ≤ n * (Nat.clog 2 n + 2) := hrev.2.2
      have ht3 : flipOut.time = n + 1 := by rw [hflip.2.2, hrev.1]
      have hmul : (n + 1) * (Nat.clog 2 n + 5) =
          n * (Nat.clog 2 n + 2) + 3 * n + Nat.clog 2 n + 5 := by ring
      omega
    · have hrev_sz : revOut.ret.size = n + 1 := hrev.1
      have hflip_sz : flipOut.ret.size = revOut.ret.size := hflip.1
      have hx_lt : x.val < flipOut.ret.size := by rw [hflip_sz, hrev_sz]; exact x.isLt
      have hget : flipOut.ret[x.val]?.getD (.leaf 0) = flipOut.ret[x.val]'hx_lt := by
        rw [Array.getElem?_eq_getElem hx_lt]; rfl
      have hroot_eq :
          flipOut.ret[x.val]'hx_lt = revOut.ret[n - x.val]'(by rw [hrev_sz]; omega) := by
        have h1' := hflip.2.1 x.val (by rw [hrev_sz]; exact x.isLt)
        rw [h1']; congr 1; rw [hrev_sz]; omega
      have hroot_v : (flipOut.ret[x.val]'hx_lt).Valid 0 n (suffixColCount P x.val) := by
        rw [hroot_eq]
        have h1' := hrev.2.1 (n - x.val) (by omega)
        have hsub : n - (n - x.val) = x.val := by omega
        rw [hsub] at h1'
        exact h1'
      have hq := prefixSumTree_spec n 0 n (by omega) (suffixColCount P x.val)
        (flipOut.ret[x.val]'hx_lt) y.val hroot_v
      have hmin : min n y.val = y.val := Nat.min_eq_right (by omega)
      have hqret : ((DominanceOracle.mk flipOut.ret).query x y).ret =
          (prefixSumTree 0 n y.val (flipOut.ret[x.val]'hx_lt)).ret := by
        simp [DominanceOracle.query, hn, hget]
      have hqtime : ((DominanceOracle.mk flipOut.ret).query x y).time =
          1 + (prefixSumTree 0 n y.val (flipOut.ret[x.val]'hx_lt)).time := by
        simp [DominanceOracle.query, hn, hget]
      rw [hqret, hqtime, hq.1, hmin, rangeSum_suffixColCount]
      exact ⟨rfl, by have := hq.2; omega⟩

end DominanceStructure

end Papers.arxiv_1810_07422
