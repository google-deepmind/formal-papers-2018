module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Making Change in 2048",
   arXiv:1804.07396, https://arxiv.org/abs/1804.07396. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_07396.OptimalStrategy
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum.Prime

/-!
# Greedy Change-Making, Equality with Abstract 2048, and Recursive Strategy

This module formalizes Section 4 and the recursive-strategy Corollary of Section 3 of David
Eppstein, *"Making Change in 2048"* (`arXiv:1804.07396`):

* Greedy change-making (`largestCoin`, `greedyCoinList`, `greedyCount`) and Definition
  (`main.tex:308-310`, hard-to-change inputs to the greedy algorithm: `greedyCoins`).
* Lemma `lem:ggg-recur` (`main.tex:314-321`): recurrence for `GreedyCoins(n, A)`
  (`greedyCoins_zero`, `greedyCoins_recurrence`).
* Theorem (`main.tex:329-333`): equality of 2048 and greedy change-making
  (`total_eq_greedyCoins`).
* Optimal change-making (`optimalCount`, `optimalCoins`, `IsGreedyOptimal`, `IsTotallyGreedy`)
  and the strengthening for greedy-optimal and totally greedy coin systems (`main.tex:302-305`,
  `358`), plus the US nickel-less coinage example (`main.tex:297`).
* Greedy position reachability (`greedyPosition`, `greedyPosition_totalValue`,
  `greedyPosition_reachable`), a compiling counterexample
  (`counterexample_two_cell_single_tile_strategy`) to the literal two-cell clause of Corollary
  (`main.tex:249-256`), and the sharp repaired recursive strategy (`recursive_strategy_multi_tile`,
  `recursive_strategy_single_tile`, `recursiveStrategyPlay`).
-/

public section

namespace Papers.arxiv_1804_07396

/-! ### Greedy change-making (`main.tex:296-297`) -/

/-- The largest coin in `A` with value at most `x` (or `0` if no element of `A` is `≤ x`). -/
noncomputable def largestCoin (A : Set ℕ) (x : ℕ) : ℕ := by
  classical
  exact ((Finset.range (x + 1)).filter (· ∈ A)).sup id

theorem largestCoin_le (A : Set ℕ) (x : ℕ) : largestCoin A x ≤ x := by
  classical
  unfold largestCoin
  refine Finset.sup_le fun c hc ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hc
  change c ≤ x
  omega

theorem le_largestCoin {A : Set ℕ} {x c : ℕ} (hc : c ∈ A) (hcx : c ≤ x) :
    c ≤ largestCoin A x := by
  classical
  unfold largestCoin
  have hmem : c ∈ (Finset.range (x + 1)).filter (· ∈ A) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hcx, hc⟩
  exact Finset.le_sup (f := id) hmem

theorem largestCoin_mem {A : Set ℕ} {x : ℕ} (hne : ∃ c ∈ A, c ≤ x) :
    largestCoin A x ∈ A := by
  classical
  rcases hne with ⟨c₀, hc₀A, hc₀x⟩
  have hs : ((Finset.range (x + 1)).filter (· ∈ A)).Nonempty :=
    ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hc₀x), hc₀A⟩⟩
  rcases Finset.exists_mem_eq_sup _ hs id with ⟨c, hc, hsup⟩
  have hEq : largestCoin A x = c := by
    unfold largestCoin
    exact hsup
  rw [hEq]
  exact (Finset.mem_filter.mp hc).2

theorem largestCoin_pos {A : Set ℕ} {x : ℕ} (h1 : 1 ∈ A) (hx : 0 < x) :
    0 < largestCoin A x :=
  lt_of_lt_of_le Nat.zero_lt_one (le_largestCoin h1 hx)

theorem largestCoin_isGreatest {A : Set ℕ} {x : ℕ} (h1 : 1 ∈ A) (hx : 0 < x) :
    IsGreatest {c ∈ A | c ≤ x} (largestCoin A x) :=
  ⟨⟨largestCoin_mem ⟨1, h1, hx⟩, largestCoin_le A x⟩, fun _ hc ↦ le_largestCoin hc.1 hc.2⟩

theorem largestCoin_eq_self {A : Set ℕ} {x : ℕ} (hx : x ∈ A) :
    largestCoin A x = x :=
  le_antisymm (largestCoin_le A x) (le_largestCoin hx le_rfl)

theorem largestCoin_eq_of_isGreatest {A : Set ℕ} {x y : ℕ}
    (hy : IsGreatest {c ∈ A | c ≤ x} y) :
    largestCoin A x = y :=
  le_antisymm
    (by
      classical
      unfold largestCoin
      refine Finset.sup_le fun c hc ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hc
      change c ≤ y
      exact hy.2 ⟨hc.2, by omega⟩)
    (le_largestCoin hy.1.1 hy.1.2)

/-- Characterization of the greedy first coin via gaps in `A`: for `1 ∈ A` and `0 < s`,
`largestCoin A s = t` iff `t ∈ A`, `t ≤ s`, and `s - t < gap A t`. -/
theorem largestCoin_eq_iff_lt_gap {A : Set ℕ} (h1 : 1 ∈ A) {s t : ℕ} (hs : 0 < s) :
    largestCoin A s = t ↔ t ∈ A ∧ t ≤ s ∧ ((s - t : ℕ) : ℕ∞) < gap A t := by
  constructor
  · rintro rfl
    have htA : largestCoin A s ∈ A := largestCoin_mem ⟨1, h1, hs⟩
    have hts : largestCoin A s ≤ s := largestCoin_le A s
    refine ⟨htA, hts, ?_⟩
    rw [← add_lt_nextElem_iff_lt_gap, Nat.add_sub_of_le hts, lt_nextElem_iff]
    intro z hz htz
    by_contra hle
    have hzs : z ≤ s := Nat.le_of_not_lt hle
    exact absurd (le_largestCoin hz hzs) (not_le_of_gt htz)
  · rintro ⟨htA, hts, hgap⟩
    rw [← add_lt_nextElem_iff_lt_gap, Nat.add_sub_of_le hts, lt_nextElem_iff] at hgap
    apply le_antisymm
    · by_contra hgt
      have hlt : t < largestCoin A s := Nat.lt_of_not_ge hgt
      have hmem : largestCoin A s ∈ A := largestCoin_mem ⟨1, h1, hs⟩
      have hle : largestCoin A s ≤ s := largestCoin_le A s
      exact absurd (hgap (largestCoin A s) hmem hlt) (not_lt_of_ge hle)
    · exact le_largestCoin htA hts

/-- The list of coins chosen by the greedy change-making algorithm on coin set `A` for target
amount `x`, in non-increasing order. -/
noncomputable def greedyCoinList (A : Set ℕ) (x : ℕ) : List ℕ :=
  if 0 < largestCoin A x then
    largestCoin A x :: greedyCoinList A (x - largestCoin A x)
  else []
termination_by x
decreasing_by
  have hle : largestCoin A x ≤ x := largestCoin_le A x
  omega

@[simp]
theorem greedyCoinList_zero (A : Set ℕ) : greedyCoinList A 0 = [] := by
  rw [greedyCoinList]
  have h0 : largestCoin A 0 = 0 := Nat.eq_zero_of_le_zero (largestCoin_le A 0)
  simp [h0]

theorem greedyCoinList_of_pos {A : Set ℕ} (h1 : 1 ∈ A) {x : ℕ} (hx : 0 < x) :
    greedyCoinList A x = largestCoin A x :: greedyCoinList A (x - largestCoin A x) := by
  rw [greedyCoinList]
  have hpos : 0 < largestCoin A x := largestCoin_pos h1 hx
  simp [hpos]

theorem greedyCoinList_mem {A : Set ℕ} {x c : ℕ} (hc : c ∈ greedyCoinList A x) : c ∈ A := by
  induction x using Nat.strong_induction_on generalizing c with
  | ind x ih =>
    rw [greedyCoinList] at hc
    split_ifs at hc with hpos
    · rcases List.mem_cons.mp hc with rfl | hc'
      · have hne : ∃ d ∈ A, d ≤ x := by
          classical
          by_contra hnone
          push Not at hnone
          have hemp : (Finset.range (x + 1)).filter (· ∈ A) = ∅ := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
              not_and]
            intro hd hA
            exact absurd (hnone d hA) (by omega)
          have hzero : largestCoin A x = 0 := by
            unfold largestCoin
            rw [hemp]
            rfl
          omega
        exact largestCoin_mem hne
      · have hle : largestCoin A x ≤ x := largestCoin_le A x
        exact ih (x - largestCoin A x) (by omega) hc'
    · cases hc

theorem greedyCoinList_sum {A : Set ℕ} (h1 : 1 ∈ A) (x : ℕ) :
    (greedyCoinList A x).sum = x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · rw [greedyCoinList_of_pos h1 hx, List.sum_cons]
      have hpos : 0 < largestCoin A x := largestCoin_pos h1 hx
      have hle : largestCoin A x ≤ x := largestCoin_le A x
      rw [ih (x - largestCoin A x) (by omega)]
      omega

theorem greedyCoinList_of_mem {A : Set ℕ} (h1 : 1 ∈ A) {x : ℕ} (hxA : x ∈ A) (hx : 0 < x) :
    greedyCoinList A x = [x] := by
  rw [greedyCoinList_of_pos h1 hx, largestCoin_eq_self hxA, Nat.sub_self, greedyCoinList_zero]

/-- The number of coins used by the greedy change-making algorithm on coin set `A` for amount
`x`. -/
noncomputable def greedyCount (A : Set ℕ) (x : ℕ) : ℕ :=
  (greedyCoinList A x).length

theorem greedyCount_eq_length (A : Set ℕ) (x : ℕ) :
    greedyCount A x = (greedyCoinList A x).length := by rfl

@[simp]
theorem greedyCount_zero (A : Set ℕ) : greedyCount A 0 = 0 := by
  simp [greedyCount]

theorem greedyCount_of_pos {A : Set ℕ} (h1 : 1 ∈ A) {x : ℕ} (hx : 0 < x) :
    greedyCount A x = 1 + greedyCount A (x - largestCoin A x) := by
  unfold greedyCount
  rw [greedyCoinList_of_pos h1 hx, List.length_cons, Nat.add_comm]

theorem greedyCount_of_mem {A : Set ℕ} (h1 : 1 ∈ A) {x : ℕ} (hxA : x ∈ A) (hx : 0 < x) :
    greedyCount A x = 1 := by
  unfold greedyCount
  rw [greedyCoinList_of_mem h1 hxA hx]
  rfl

/-- Decomposition characterization from the proof of Lemma `lem:ggg-recur` (`main.tex:324`):
the greedy algorithm uses at least `n + 1` coins on `s` iff `s = t + u` with `t ∈ A`,
`u < gap A t`, and `greedyCount A u ≥ n`. -/
theorem succ_le_greedyCount_iff {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w)
    {n s : ℕ} :
    n + 1 ≤ greedyCount A s ↔
      ∃ t u : ℕ, s = t + u ∧ t ∈ A ∧ (u : ℕ∞) < gap A t ∧ n ≤ greedyCount A u := by
  constructor
  · intro hge
    have hs : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      subst hs0
      simp at hge
    set t := largestCoin A s
    have ht_spec := (largestCoin_eq_iff_lt_gap h1 hs).mp (rfl : largestCoin A s = t)
    refine ⟨t, s - t, (Nat.add_sub_of_le ht_spec.2.1).symm, ht_spec.1, ht_spec.2.2, ?_⟩
    rw [greedyCount_of_pos h1 hs] at hge
    change n ≤ greedyCount A (s - largestCoin A s)
    omega
  · rintro ⟨t, u, rfl, htA, hgap, hu⟩
    have htpos : 0 < t := hpos t htA
    have hs : 0 < t + u := by omega
    have hlc : largestCoin A (t + u) = t := by
      rw [largestCoin_eq_iff_lt_gap h1 hs]
      refine ⟨htA, Nat.le_add_right t u, ?_⟩
      simpa [Nat.add_sub_cancel_left] using hgap
    rw [greedyCount_of_pos h1 hs, hlc, Nat.add_sub_cancel_left]
    omega

/-! ### Definition (`main.tex:308-310`) and Lemma `lem:ggg-recur` (`main.tex:314-321`) -/

/-- Definition (`main.tex:308-310`, hard-to-change inputs to the greedy algorithm):
`GreedyCoins(n, A)` is the smallest nonnegative integer `x` causing the greedy change-making
algorithm on coin set `A` to use at least `n` coins (or `⊤` if no such integer exists). -/
noncomputable def greedyCoins (n : ℕ) (A : Set ℕ) : ℕ∞ :=
  ⨅ x ∈ {x : ℕ | n ≤ greedyCount A x}, (x : ℕ∞)

@[simp]
theorem greedyCoins_zero (A : Set ℕ) : greedyCoins 0 A = 0 := by
  unfold greedyCoins
  apply le_antisymm
  · exact iInf₂_le (f := fun (x : ℕ) (_ : x ∈ {x : ℕ | 0 ≤ greedyCount A x}) ↦ (x : ℕ∞))
      0 (Nat.zero_le _)
  · exact bot_le

theorem le_greedyCoins_iff {n : ℕ} {A : Set ℕ} {b : ℕ∞} :
    b ≤ greedyCoins n A ↔ ∀ x : ℕ, n ≤ greedyCount A x → b ≤ (x : ℕ∞) := by
  unfold greedyCoins
  simp only [le_iInf_iff, Set.mem_ofPred_eq]

theorem greedyCoins_le_of_ge {n : ℕ} {A : Set ℕ} {x : ℕ} (hx : n ≤ greedyCount A x) :
    greedyCoins n A ≤ (x : ℕ∞) :=
  iInf₂_le (f := fun (y : ℕ) (_ : y ∈ {y : ℕ | n ≤ greedyCount A y}) ↦ (y : ℕ∞)) x hx

theorem greedyCoins_eq_top_iff {n : ℕ} {A : Set ℕ} :
    greedyCoins n A = ⊤ ↔ ∀ x : ℕ, greedyCount A x < n := by
  constructor
  · intro h x
    by_contra hge
    have hle := greedyCoins_le_of_ge (Nat.le_of_not_lt hge)
    rw [h] at hle
    exact (ENat.natCast_lt_top x).not_ge hle
  · intro h
    rw [eq_top_iff, le_greedyCoins_iff]
    intro x hx
    exact absurd hx (not_le_of_gt (h x))

theorem greedyCoins_attained {n : ℕ} {A : Set ℕ} {g : ℕ} (hg : greedyCoins n A = (g : ℕ∞)) :
    n ≤ greedyCount A g := by
  have hne : ({x : ℕ | n ≤ greedyCount A x} : Set ℕ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have htop : greedyCoins n A = ⊤ := by
      rw [greedyCoins_eq_top_iff]
      intro x
      by_contra hge
      have hmem : x ∈ ({y : ℕ | n ≤ greedyCount A y} : Set ℕ) := Nat.le_of_not_lt hge
      rw [hemp] at hmem
      exact hmem
    rw [htop] at hg
    exact absurd hg WithTop.top_ne_coe
  classical
  let m := Nat.find hne
  have hm : n ≤ greedyCount A m := Nat.find_spec hne
  have hEq : greedyCoins n A = (m : ℕ∞) := by
    apply le_antisymm
    · exact greedyCoins_le_of_ge hm
    · rw [le_greedyCoins_iff]
      intro x hx
      exact_mod_cast Nat.find_min' hne hx
  rw [hEq] at hg
  have hmg : m = g := Nat.cast_injective hg
  exact hmg ▸ hm

/-- Lemma `lem:ggg-recur` (`main.tex:314-321`, recurrence for hard-to-change inputs):
`GreedyCoins(n + 1, A) = minGapExceeding A (GreedyCoins(n, A)) + GreedyCoins(n, A)`,
with base case `GreedyCoins(0, A) = 0`. -/
theorem greedyCoins_recurrence (n : ℕ) {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w) :
    greedyCoins (n + 1) A = minGapExceeding A (greedyCoins n A) + greedyCoins n A := by
  cases hg : greedyCoins n A with
  | top =>
    rw [minGapExceeding_top, top_add, greedyCoins_eq_top_iff]
    intro s
    by_contra hge
    rcases (succ_le_greedyCount_iff h1 hpos).mp (Nat.le_of_not_lt hge) with
      ⟨t, u, _, _, _, hu⟩
    have hle := greedyCoins_le_of_ge hu
    rw [hg] at hle
    exact (ENat.natCast_lt_top u).not_ge hle
  | coe g =>
    have hg_att : n ≤ greedyCount A g := greedyCoins_attained hg
    have hg_min : ∀ u : ℕ, n ≤ greedyCount A u → g ≤ u := by
      intro u hu
      have hle := greedyCoins_le_of_ge hu
      rw [hg] at hle
      exact_mod_cast hle
    cases hx : minGapExceeding A (g : ℕ∞) with
    | top =>
      rw [top_add, greedyCoins_eq_top_iff]
      intro s
      by_contra hge
      rcases (succ_le_greedyCount_iff h1 hpos).mp (Nat.le_of_not_lt hge) with
        ⟨t, u, _, htA, hgap, hu⟩
      have hgu : g ≤ u := hg_min u hu
      have hle := minGapExceeding_eq_top_iff.mp hx t htA
      exact not_lt_of_ge hle (lt_of_le_of_lt (by exact_mod_cast hgu) hgap)
    | coe x =>
      have hx_ne : ({z ∈ A | (g : ℕ∞) < gap A z} : Set ℕ).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have htop : minGapExceeding A (g : ℕ∞) = ⊤ := by
          rw [minGapExceeding_eq_top_iff]
          intro z hz
          by_contra hlt
          have hmem : z ∈ ({w ∈ A | (g : ℕ∞) < gap A w} : Set ℕ) := ⟨hz, lt_of_not_ge hlt⟩
          rw [hemp] at hmem
          exact hmem
        rw [htop] at hx
        exact absurd hx WithTop.top_ne_coe
      classical
      let m := Nat.find hx_ne
      have hm_spec : m ∈ A ∧ (g : ℕ∞) < gap A m := Nat.find_spec hx_ne
      have hm_eq : minGapExceeding A (g : ℕ∞) = (m : ℕ∞) :=
        minGapExceeding_eq_of_isLeast ⟨hm_spec, fun z hz ↦ Nat.find_min' hx_ne hz⟩
      rw [hm_eq] at hx
      have hmx : m = x := Nat.cast_injective hx
      subst hmx
      apply le_antisymm
      · have hcount : n + 1 ≤ greedyCount A (m + g) :=
          (succ_le_greedyCount_iff h1 hpos).mpr ⟨m, g, rfl, hm_spec.1, hm_spec.2, hg_att⟩
        simpa [Nat.cast_add] using greedyCoins_le_of_ge hcount
      · rw [le_greedyCoins_iff]
        intro s hs
        rcases (succ_le_greedyCount_iff h1 hpos).mp hs with ⟨t, u, rfl, htA, hgap, hu⟩
        have hgu : g ≤ u := hg_min u hu
        have hgap' : (g : ℕ∞) < gap A t := lt_of_le_of_lt (by exact_mod_cast hgu) hgap
        have hmt : m ≤ t := Nat.find_min' hx_ne ⟨htA, hgap'⟩
        rw [← Nat.cast_add]
        exact_mod_cast Nat.add_le_add hmt hgu

/-! ### Theorem (`main.tex:329-333`): Equality of 2048 and greedy change-making -/

/-- Theorem (`main.tex:329-333`, equality of 2048 and greedy change-making): for every `n : ℕ`
and allowable tile/coin set `A` of positive integers containing `1`, the maximum achievable
total tile value `Total(n, A)` in `AGG(n, A)` equals `GreedyCoins(n, A)`, the smallest value
causing the greedy change-making algorithm to use at least `n` coins. -/
theorem total_eq_greedyCoins (n : ℕ) {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w) :
    total n A = greedyCoins n A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [total_recurrence n h1 hpos, single_recurrence n h1 hpos,
        greedyCoins_recurrence n h1 hpos, ih]

/-! ### Optimal change-making, greedy-optimal and totally greedy systems (`main.tex:296-305`) -/

/-- The minimum number of coins from `A` needed to sum to `x` (or `⊤` if no representation
exists). -/
noncomputable def optimalCount (A : Set ℕ) (x : ℕ) : ℕ∞ :=
  ⨅ l ∈ {l : List ℕ | (∀ c ∈ l, c ∈ A) ∧ l.sum = x}, (l.length : ℕ∞)

theorem optimalCount_le_of_rep {A : Set ℕ} {x : ℕ} {l : List ℕ}
    (hmem : ∀ c ∈ l, c ∈ A) (hsum : l.sum = x) :
    optimalCount A x ≤ (l.length : ℕ∞) :=
  iInf₂_le (f := fun (r : List ℕ) (_ : r ∈ {r : List ℕ | (∀ c ∈ r, c ∈ A) ∧ r.sum = x}) ↦
    (r.length : ℕ∞)) l ⟨hmem, hsum⟩

theorem le_optimalCount_iff {A : Set ℕ} {x : ℕ} {b : ℕ∞} :
    b ≤ optimalCount A x ↔ ∀ l : List ℕ, (∀ c ∈ l, c ∈ A) → l.sum = x → b ≤ (l.length : ℕ∞) := by
  unfold optimalCount
  simp only [le_iInf_iff, Set.mem_ofPred_eq, and_imp]

theorem optimalCount_le_greedyCount {A : Set ℕ} (h1 : 1 ∈ A) (x : ℕ) :
    optimalCount A x ≤ (greedyCount A x : ℕ∞) :=
  optimalCount_le_of_rep (fun _ hc ↦ greedyCoinList_mem hc) (greedyCoinList_sum h1 x)

/-- A coinage system `A` is *greedy-optimal* if the greedy algorithm uses the minimum possible
number of coins for every nonnegative integer amount `x`. -/
def IsGreedyOptimal (A : Set ℕ) : Prop :=
  ∀ x : ℕ, optimalCount A x = (greedyCount A x : ℕ∞)

theorem isGreedyOptimal_iff {A : Set ℕ} :
    IsGreedyOptimal A ↔ ∀ x : ℕ, optimalCount A x = (greedyCount A x : ℕ∞) := by rfl

/-- A coinage system `A` is *totally greedy* (`main.tex:302-304`) if every finite prefix
`{c ∈ A | c ≤ N}` containing `1` is greedy-optimal. -/
def IsTotallyGreedy (A : Set ℕ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → IsGreedyOptimal {c ∈ A | c ≤ N}

theorem isTotallyGreedy_iff {A : Set ℕ} :
    IsTotallyGreedy A ↔ ∀ N : ℕ, 1 ≤ N → IsGreedyOptimal {c ∈ A | c ≤ N} := by rfl

private theorem largestCoin_prefix_eq {A : Set ℕ} {x N : ℕ} (hxN : x ≤ N) :
    largestCoin {c ∈ A | c ≤ N} x = largestCoin A x := by
  classical
  unfold largestCoin
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hc, hcA, _⟩; exact ⟨hc, hcA⟩
  · rintro ⟨hc, hcA⟩; exact ⟨hc, hcA, by omega⟩

private theorem greedyCoinList_prefix_eq {A : Set ℕ} {x N : ℕ} (hxN : x ≤ N) :
    greedyCoinList {c ∈ A | c ≤ N} x = greedyCoinList A x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    conv_lhs => rw [greedyCoinList]
    conv_rhs => rw [greedyCoinList]
    rw [largestCoin_prefix_eq hxN]
    split_ifs with hpos
    · congr 1
      have hle : largestCoin A x ≤ x := largestCoin_le A x
      exact ih (x - largestCoin A x) (by omega) (by omega)
    · rfl

private theorem optimalCount_prefix_eq {A : Set ℕ} {x N : ℕ} (hxN : x ≤ N) :
    optimalCount {c ∈ A | c ≤ N} x = optimalCount A x := by
  apply le_antisymm
  · rw [le_optimalCount_iff]
    intro l hl hsum
    refine optimalCount_le_of_rep (fun c hc ↦ ⟨hl c hc, ?_⟩) hsum
    have hcx : c ≤ l.sum := List.le_sum_of_mem hc
    omega
  · rw [le_optimalCount_iff]
    intro l hl hsum
    exact optimalCount_le_of_rep (fun c hc ↦ (hl c hc).1) hsum

/-- Every totally greedy coinage system is greedy-optimal (`main.tex:303-304`). -/
theorem isGreedyOptimal_of_isTotallyGreedy {A : Set ℕ}
    (htg : IsTotallyGreedy A) : IsGreedyOptimal A := by
  intro x
  have h1max : 1 ≤ max x 1 := le_max_right x 1
  have hxmax : x ≤ max x 1 := le_max_left x 1
  have hopt := htg (max x 1) h1max x
  rw [optimalCount_prefix_eq hxmax] at hopt
  have hgc : greedyCount {c ∈ A | c ≤ max x 1} x = greedyCount A x := by
    unfold greedyCount
    rw [greedyCoinList_prefix_eq hxmax]
  rw [hgc] at hopt
  exact hopt

/-- The smallest nonnegative integer requiring at least `n` coins in any representation using
coin denominations from `A` (`main.tex:358`). -/
noncomputable def optimalCoins (n : ℕ) (A : Set ℕ) : ℕ∞ :=
  ⨅ x ∈ {x : ℕ | (n : ℕ∞) ≤ optimalCount A x}, (x : ℕ∞)

theorem le_optimalCoins_iff {n : ℕ} {A : Set ℕ} {b : ℕ∞} :
    b ≤ optimalCoins n A ↔ ∀ x : ℕ, (n : ℕ∞) ≤ optimalCount A x → b ≤ (x : ℕ∞) := by
  simp [optimalCoins]

theorem optimalCoins_eq_top_iff {n : ℕ} {A : Set ℕ} :
    optimalCoins n A = ⊤ ↔ ∀ x : ℕ, optimalCount A x < (n : ℕ∞) := by
  rw [eq_top_iff, le_optimalCoins_iff]
  constructor
  · intro h x
    by_contra hge
    have htop : (⊤ : ℕ∞) ≤ (x : ℕ∞) := h x (le_of_not_gt hge)
    exact ENat.natCast_ne_top x (top_unique htop)
  · intro h x hx
    exact absurd hx (not_le_of_gt (h x))

/-- For any greedy-optimal coinage system `A`, `Total(n, A)` equals the smallest integer requiring
at least `n` terms in any representation as a sum of elements of `A` (`main.tex:358`). -/
theorem total_eq_optimalCoins_of_isGreedyOptimal (n : ℕ) {A : Set ℕ} (h1 : 1 ∈ A)
    (hpos : ∀ w ∈ A, 0 < w) (hgo : IsGreedyOptimal A) :
    total n A = optimalCoins n A := by
  rw [total_eq_greedyCoins n h1 hpos]
  unfold greedyCoins optimalCoins
  have hset : {x : ℕ | n ≤ greedyCount A x} = {x : ℕ | (n : ℕ∞) ≤ optimalCount A x} := by
    ext x
    simp only [Set.mem_ofPred_eq, hgo x]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  rw [hset]

/-- Corollary (`main.tex:358`): for any totally greedy coinage system `A`, `Total(n, A)` equals
`optimalCoins n A`. -/
theorem total_eq_optimalCoins_of_isTotallyGreedy (n : ℕ) {A : Set ℕ} (h1 : 1 ∈ A)
    (hpos : ∀ w ∈ A, 0 < w) (htg : IsTotallyGreedy A) :
    total n A = optimalCoins n A :=
  total_eq_optimalCoins_of_isGreedyOptimal n h1 hpos (isGreedyOptimal_of_isTotallyGreedy htg)

/-- US nickel-less coinage example (`main.tex:297`): for `{1, 10, 25}` and target `30`, greedy
change-making uses 6 coins (`[25, 1, 1, 1, 1, 1]`), whereas `[10, 10, 10]` uses 3 coins, so
`{1, 10, 25}` is not greedy-optimal. -/
theorem us_no_nickel_not_greedyOptimal :
    let A : Set ℕ := {1, 10, 25}
    greedyCoinList A 30 = [25, 1, 1, 1, 1, 1] ∧
    greedyCount A 30 = 6 ∧
    optimalCount A 30 ≤ 3 ∧
    ¬ IsGreedyOptimal A := by
  intro A
  have h1 : 1 ∈ A := by simp [A]
  have hlc25 : largestCoin A 30 = 25 := largestCoin_eq_of_isGreatest
    ⟨⟨by simp [A], by omega⟩, fun z hz ↦ by
      simp only [Set.mem_ofPred_eq, A, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      omega⟩
  have hlc_small : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → largestCoin A k = 1 := fun k hk1 hk5 ↦
    largestCoin_eq_of_isGreatest
      ⟨⟨h1, hk1⟩, fun z hz ↦ by
        simp only [Set.mem_ofPred_eq, A, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        omega⟩
  have hlist : greedyCoinList A 30 = [25, 1, 1, 1, 1, 1] := by
    rw [greedyCoinList_of_pos h1 (by omega), hlc25]
    rw [show 30 - 25 = 5 from rfl, greedyCoinList_of_pos h1 (by omega),
        hlc_small 5 (by omega) (by omega)]
    rw [show 5 - 1 = 4 from rfl, greedyCoinList_of_pos h1 (by omega),
        hlc_small 4 (by omega) (by omega)]
    rw [show 4 - 1 = 3 from rfl, greedyCoinList_of_pos h1 (by omega),
        hlc_small 3 (by omega) (by omega)]
    rw [show 3 - 1 = 2 from rfl, greedyCoinList_of_pos h1 (by omega),
        hlc_small 2 (by omega) (by omega)]
    rw [show 2 - 1 = 1 from rfl, greedyCoinList_of_pos h1 (by omega),
        hlc_small 1 (by omega) (by omega)]
    simp
  have hgc : greedyCount A 30 = 6 := by simp [greedyCount, hlist]
  have hopt : optimalCount A 30 ≤ 3 :=
    optimalCount_le_of_rep (l := [10, 10, 10]) (by intro c hc; simp [A] at hc ⊢; omega) (by decide)
  refine ⟨hlist, hgc, hopt, fun hgo ↦ ?_⟩
  have h30 := hgo 30
  rw [hgc] at h30
  rw [h30] at hopt
  have hle : (6 : ℕ) ≤ 3 := by exact_mod_cast hopt
  omega

/-! ### Greedy position reachability and repaired Corollary (`main.tex:249-256`) -/

/-- The `n`-cell position holding the first `n` coins of `greedyCoinList A x` in cells
`0, 1, ..., k - 1` (with remaining cells empty). -/
noncomputable def greedyPosition (n : ℕ) (A : Set ℕ) (x : ℕ) : Position n A where
  cells := fun i ↦ (greedyCoinList A x)[i.1]?
  valid := fun _ _ hv ↦ greedyCoinList_mem (List.mem_of_getElem? hv)

theorem greedyPosition_cells (n : ℕ) (A : Set ℕ) (x : ℕ) (i : Fin n) :
    (greedyPosition n A x).cells i = (greedyCoinList A x)[i.1]? := by rfl

/-- Key greedy-threshold induction: for every `x` with `(x : ℕ∞) ≤ Total(n, A)`, the greedy coin
list of `x` has length at most `n`, and its `j`-th coin is at most `Single(n - j, A)`. -/
theorem greedyCoinList_le_single {n : ℕ} {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w) :
    ∀ {x : ℕ}, (x : ℕ∞) ≤ total n A →
      (greedyCoinList A x).length ≤ n ∧
      ∀ (j : ℕ) (hj : j < (greedyCoinList A x).length),
        (((greedyCoinList A x)[j]) : ℕ∞) ≤ single (n - j) A := by
  induction n with
  | zero =>
    intro x hx
    rw [total_zero] at hx
    have hx0 : x = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hx)
    subst hx0
    simp
  | succ n ih =>
    intro x hx
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · simp
    · set c := largestCoin A x
      have hc_spec := (largestCoin_eq_iff_lt_gap h1 hxpos).mp (rfl : largestCoin A x = c)
      have hcA : c ∈ A := hc_spec.1
      have hcx : c ≤ x := hc_spec.2.1
      have hcgap : ((x - c : ℕ) : ℕ∞) < gap A c := hc_spec.2.2
      have htot_rec := total_recurrence n h1 hpos
      have hsing_rec := single_recurrence n h1 hpos
      have hc_le_sing : (c : ℕ∞) ≤ single (n + 1) A := by
        cases hs : single (n + 1) A with
        | top => exact le_top
        | coe s =>
          rw [hs] at hsing_rec
          have hne : ({z ∈ A | total n A < gap A z} : Set ℕ).Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            have htop : minGapExceeding A (total n A) = ⊤ := by
              rw [minGapExceeding_eq_top_iff]
              intro z hz
              by_contra hlt
              have hmem : z ∈ ({w ∈ A | total n A < gap A w} : Set ℕ) := ⟨hz, lt_of_not_ge hlt⟩
              rw [hemp] at hmem
              exact hmem
            rw [htop] at hsing_rec
            exact absurd hsing_rec WithTop.coe_ne_top
          classical
          let m := Nat.find hne
          have hm_spec : m ∈ A ∧ total n A < gap A m := Nat.find_spec hne
          have hm_eq : minGapExceeding A (total n A) = (m : ℕ∞) :=
            minGapExceeding_eq_of_isLeast ⟨hm_spec, fun z hz ↦ Nat.find_min' hne hz⟩
          rw [hm_eq] at hsing_rec
          have hsm : s = m := Nat.cast_injective hsing_rec
          subst hsm
          by_contra hgt
          have hsc : m < c := Nat.lt_of_not_ge (fun hle ↦ hgt (by exact_mod_cast hle))
          cases ht : total n A with
          | top =>
            rw [ht] at hm_spec
            exact not_lt_of_ge le_top hm_spec.2
          | coe T =>
            rw [ht] at hm_spec htot_rec
            rw [hs] at htot_rec
            have hT_lt_next : ((m + T : ℕ) : ℕ∞) < nextElem A m :=
              add_lt_nextElem_iff_lt_gap.mpr hm_spec.2
            have hsTc : m + T < c := (lt_nextElem_iff.mp hT_lt_next) c hcA hsc
            rw [htot_rec, ← Nat.cast_add] at hx
            have hxle : x ≤ m + T := by exact_mod_cast hx
            omega
      have hrem_le_tot : ((x - c : ℕ) : ℕ∞) ≤ total n A := by
        cases hs : single (n + 1) A with
        | top =>
          rw [hs] at hsing_rec
          have hall := minGapExceeding_eq_top_iff.mp hsing_rec.symm c hcA
          exact le_trans (le_of_lt hcgap) hall
        | coe s =>
          have hcs : c ≤ s := by
            rw [hs] at hc_le_sing
            exact_mod_cast hc_le_sing
          rcases lt_or_eq_of_le hcs with hlt | rfl
          · have hgap_le : gap A c ≤ total n A := by
              by_contra hgt
              have hmin := minGapExceeding_le_of_mem hcA (lt_of_not_ge hgt)
              rw [← hsing_rec, hs] at hmin
              have hsc : s ≤ c := by exact_mod_cast hmin
              omega
            exact le_trans (le_of_lt hcgap) hgap_le
          · cases ht : total n A with
            | top => exact le_top
            | coe T =>
              rw [ht, hs, ← Nat.cast_add] at htot_rec
              rw [htot_rec] at hx
              have hxle : x ≤ c + T := by exact_mod_cast hx
              exact_mod_cast (show x - c ≤ T by omega)
      rcases ih hrem_le_tot with ⟨hlen_rem, hbound_rem⟩
      rw [greedyCoinList_of_pos h1 hxpos]
      refine ⟨by simpa [List.length_cons] using Nat.add_le_add_right hlen_rem 1, ?_⟩
      intro j hj
      cases j with
      | zero =>
        simpa [c] using hc_le_sing
      | succ j =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
        simpa [Nat.succ_sub_succ] using hbound_rem j hj

theorem greedyPosition_totalValue {n : ℕ} {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w)
    {x : ℕ} (hx : (x : ℕ∞) ≤ total n A) :
    (greedyPosition n A x).totalValue = x := by
  have hlen : (greedyCoinList A x).length ≤ n := (greedyCoinList_le_single h1 hpos hx).1
  have haux : ∀ (m : ℕ) (l : List ℕ), l.length ≤ m →
      (∑ i : Fin m, (l[i.1]?).getD 0) = l.sum := by
    intro m l hlm
    induction m generalizing l with
    | zero =>
      cases l with
      | nil => simp
      | cons _ _ => simp at hlm
    | succ m ih =>
      rw [Fin.sum_univ_succ]
      cases l with
      | nil => simp
      | cons a t =>
        simp only [Fin.val_zero, List.getElem?_cons_zero, Option.getD_some,
          Fin.val_succ, List.getElem?_cons_succ, List.sum_cons]
        rw [ih t (by simp at hlm; omega)]
  have htv : (greedyPosition n A x).totalValue =
      ∑ i : Fin n, ((greedyCoinList A x)[i.1]?).getD 0 := by
    rw [Position.totalValue_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Position.tileVal_eq_getD, greedyPosition_cells]
  rw [htv, haux n (greedyCoinList A x) hlen, greedyCoinList_sum h1 x]

theorem greedyPosition_reachable {n : ℕ} {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w)
    {x : ℕ} (hx : (x : ℕ∞) ≤ total n A) :
    Reachable n A 1 (greedyPosition n A x) := by
  rw [reachable_iff_sortedValues_le_single hpos]
  rcases greedyCoinList_le_single h1 hpos hx with ⟨_, hbound⟩
  let u : Fin n → ℕ := fun i ↦ (greedyPosition n A x).tileVal (Fin.rev i)
  have hu_le : ∀ i : Fin n, (u i : ℕ∞) ≤ single (i.1 + 1) A := by
    intro i
    dsimp only [u]
    rw [Position.tileVal_eq_getD, greedyPosition_cells, Fin.val_rev]
    by_cases hlt : n - (i.1 + 1) < (greedyCoinList A x).length
    · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
      have hidx : n - (n - (i.1 + 1)) = i.1 + 1 := by omega
      simpa [hidx] using hbound (n - (i.1 + 1)) hlt
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
      exact bot_le
  have hrearr := Position.rearrange_le_of_monotone u (fun i ↦ single (i.1 + 1) A)
    (fun i j hij ↦ single_mono A (Nat.add_le_add_right hij 1)) hu_le
  have hsort_eq : (greedyPosition n A x).sortedValues = fun i ↦ u (Tuple.sort u i) := by
    have hcomp : u = (greedyPosition n A x).tileVal ∘ Fin.revPerm := rfl
    funext i
    rw [Position.sortedValues_apply]
    have h1 := congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort
      (f := (greedyPosition n A x).tileVal) (σ := Fin.revPerm)) i
    simpa [hcomp] using h1.symm
  intro i
  rw [hsort_eq]
  exact hrearr i

/-- Whenever `x ∈ A` and `0 < n`, `greedyPosition n A x` consists of a single tile of value `x`
at cell `0`. -/
theorem greedyPosition_eq_singleTile_of_mem {n : ℕ} {A : Set ℕ} (h1 : 1 ∈ A)
    (hn : 0 < n) {x : ℕ} (hxA : x ∈ A) (hxpos : 0 < x) :
    greedyPosition n A x = Position.singleTile ⟨0, hn⟩ x hxA := by
  ext i : 2
  rw [greedyPosition_cells, greedyCoinList_of_mem h1 hxA hxpos]
  by_cases hi : i = ⟨0, hn⟩
  · subst hi; simp
  · have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    rw [Position.singleTile_cells_ne hi]
    cases hval : i.1 with
    | zero => exact absurd hval hi0
    | succ k => simp

/-- Helper: combining a play reaching a single tile `(c, v)` in `AGG(n + 1, A)` with a play
reaching `R` in `AGG(n, A)` to reach `R.insertCell c (some v)` in `AGG(n + 1, A)`. -/
def playFromSingleThenRest {n : ℕ} {A : Set ℕ} {a : ℕ} (c : Fin (n + 1)) (v : ℕ) (hv : v ∈ A)
    {R : Position n A}
    (p₁ : Play (n + 1) A a (Position.empty (n + 1) A) (Position.singleTile c v hv))
    (p₂ : Play n A a (Position.empty n A) R) :
    Play (n + 1) A a (Position.empty (n + 1) A)
      (R.insertCell c (some v) (fun _ hw ↦ Option.some.inj hw ▸ hv)) :=
  p₁.append (Position.insertCell_empty_some c v hv ▸
    p₂.embed c (some v) (fun _ hw ↦ Option.some.inj hw ▸ hv))

/-- Multi-tile clause of the recursive strategy (Corollary, `main.tex:249-256`, Bullet 1):
for any reachable position `P` in `AGG(n + 1, A)` and any cell `c` attaining the maximum tile
value `v` of `P`, both `Position.singleTile c v hv` in `AGG(n + 1, A)` and `P.removeCell c` in
`AGG(n, A)` are reachable, and concatenating any play for the first with any play for the second
reaches `P`. -/
theorem recursive_strategy_multi_tile {n : ℕ} {A : Set ℕ} (hpos : ∀ w ∈ A, 0 < w)
    {P : Position (n + 1) A} (hP : Reachable (n + 1) A 1 P)
    {c : Fin (n + 1)} {v : ℕ} (hPc : P.cells c = some v)
    (hmax : ∀ i : Fin (n + 1), P.tileVal i ≤ v) :
    let hv : v ∈ A := P.valid c v hPc
    Reachable (n + 1) A 1 (Position.singleTile c v hv) ∧
    Reachable n A 1 (P.removeCell c) ∧
    (Play (n + 1) A 1 (Position.empty (n + 1) A) (Position.singleTile c v hv) →
      Play n A 1 (Position.empty n A) (P.removeCell c) →
      Nonempty (Play (n + 1) A 1 (Position.empty (n + 1) A) P)) := by
  intro hv
  have hsorted := (reachable_iff_sortedValues_le_single hpos P).mp hP
  set c₀ : Fin (n + 1) := Tuple.sort P.tileVal (Fin.last n)
  have hvc₀ : P.tileVal c₀ = v := by
    apply le_antisymm
    · exact hmax c₀
    · have hle : P.tileVal c ≤ P.tileVal c₀ := by
        have h1 := P.sortedValues_monotone (Fin.le_last ((Tuple.sort P.tileVal).symm c))
        simpa [Position.sortedValues_apply, c₀] using h1
      rwa [Position.tileVal_of_some hPc] at hle
  have hR_single : Reachable (n + 1) A 1 (Position.singleTile c v hv) := by
    rw [← reachableSingle_iff_forall_cell hv c, reachableSingle_iff_le_single hpos hv]
    have hlast := hsorted (Fin.last n)
    rw [Position.sortedValues_apply] at hlast
    simpa [c₀, hvc₀] using hlast
  have hR_rem : Reachable n A 1 (P.removeCell c) := by
    -- `(P.removeCell c)` and `(P.removeCell c₀)` have the exact same sorted values.
    have hrem_c0 : Reachable n A 1 (P.removeCell c₀) := by
      rw [reachable_iff_sortedValues_le_single hpos]
      intro i
      rw [Position.sortedValues_removeCell_max P]
      exact hsorted i.castSucc
    have hms_eq : (P.removeCell c).tileMultiset = (P.removeCell c₀).tileMultiset := by
      have hadd : ∀ (d : Fin (n + 1)), P.cells d = some v →
          v ::ₘ (P.removeCell d).tileMultiset = P.tileMultiset := by
        intro d hPd
        have hdecomp : P.tileMultiset =
            ((Finset.univ.erase d).val.map P.cells).filterMap id +
              ((({d} : Finset (Fin (n + 1))).val.map P.cells).filterMap id) := by
          rw [Position.tileMultiset_eq]
          have hu : (Finset.univ : Finset (Fin (n + 1))).val =
              (Finset.univ.erase d).val + ({d} : Finset (Fin (n + 1))).val := by
            classical
            ext x
            by_cases hxd : x = d
            · subst hxd
              have hnot : x ∉ (Finset.univ.erase x : Finset (Fin (n + 1))).val := by
                rw [Finset.mem_val]; exact Finset.notMem_erase x Finset.univ
              rw [Multiset.count_add,
                  Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_univ _),
                  Multiset.count_eq_zero_of_notMem hnot,
                  Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_singleton_self _)]
            · have hmem : x ∈ (Finset.univ.erase d : Finset (Fin (n + 1))).val := by
                rw [Finset.mem_val]; exact Finset.mem_erase.mpr ⟨hxd, Finset.mem_univ x⟩
              have hnot : x ∉ ({d} : Finset (Fin (n + 1))).val := by
                rw [Finset.mem_val]; exact Finset.notMem_singleton.mpr hxd
              rw [Multiset.count_add,
                  Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_univ _),
                  Multiset.count_eq_one_of_mem (Finset.nodup _) hmem,
                  Multiset.count_eq_zero_of_notMem hnot]
          rw [hu, Multiset.map_add, Multiset.filterMap_add]
        have hrem_val : (Finset.univ.erase d).val =
            (Finset.univ : Finset (Fin n)).val.map d.succAbove := by
          classical
          ext x
          by_cases hxd : x = d
          · subst hxd
            have hnot1 : x ∉ (Finset.univ.erase x : Finset (Fin (n + 1))).val := by
              rw [Finset.mem_val]; exact Finset.notMem_erase x Finset.univ
            have hnot2 : x ∉ (Finset.univ : Finset (Fin n)).val.map x.succAbove := by
              simp [Fin.succAbove_ne]
            rw [Multiset.count_eq_zero_of_notMem hnot1, Multiset.count_eq_zero_of_notMem hnot2]
          · rcases Fin.exists_succAbove_eq hxd with ⟨j, rfl⟩
            have hnd : ((Finset.univ : Finset (Fin n)).val.map d.succAbove).Nodup :=
              (Finset.nodup _).map (Fin.succAbove_right_injective)
            have hmem1 : d.succAbove j ∈ (Finset.univ.erase d : Finset (Fin (n + 1))).val := by
              rw [Finset.mem_val]
              exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne d j, Finset.mem_univ _⟩
            rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hmem1,
                Multiset.count_eq_one_of_mem hnd
                  (Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)]
        rw [hdecomp, hrem_val, Multiset.map_map]
        have hsing : ((({d} : Finset (Fin (n + 1))).val.map P.cells).filterMap id) = {v} := by
          rw [Finset.singleton_val, Multiset.map_singleton, hPd]
          change Multiset.filterMap id (some v ::ₘ 0) = v ::ₘ 0
          rw [Multiset.filterMap_cons]
          simp
        rw [hsing, add_comm, Multiset.singleton_add]
        congr 1
        rw [Position.tileMultiset_eq]
        congr 2
        funext j
        exact Position.removeCell_cells P d j
      have hPc₀ : P.cells c₀ = some v := by
        have hne : P.cells c₀ ≠ none := by
          intro hnone
          rw [Position.tileVal_of_none hnone] at hvc₀
          have := hpos v hv; omega
        rw [P.cells_eq_some_tileVal hne, hvc₀]
      exact (Multiset.cons_inj_right v).mp ((hadd c hPc).trans (hadd c₀ hPc₀).symm)
    have hsort_eq := (Position.tileMultiset_eq_iff_sortedValues_eq hpos _ _).mp hms_eq
    rcases Position.exists_perm_of_sortedValues_eq hpos hsort_eq.symm with ⟨σ, hσ⟩
    exact hσ ▸ reachable_perm hrem_c0 σ
  refine ⟨hR_single, hR_rem, fun p₁ p₂ ↦ ?_⟩
  have hins : (P.removeCell c).insertCell c (some v) (fun _ hw ↦ Option.some.inj hw ▸ hv) = P := by
    ext i : 2
    by_cases hic : i = c
    · subst hic; simp [hPc]
    · rcases Fin.exists_succAbove_eq hic with ⟨j, rfl⟩; simp
  exact ⟨hins ▸ playFromSingleThenRest c v hv p₁ p₂⟩

/-- Repaired single-tile clause of the recursive strategy (Corollary, `main.tex:249-256`, Bullet 2):
for any reachable single-tile position `P_x` in `AGG(n + 1, A)` with `1 < x` and `y` the largest
element of `A` strictly less than `x`, both `P_y` in `AGG(n + 1, A)` and
`Q = greedyPosition n A (x - y)` in `AGG(n, A)` (which has total value `x - y`, and reduces to a
single tile `x - y` whenever `x - y ∈ A`) are reachable, and combining any play for `P_y` with any
play for `Q` followed by merging all tiles into cell `c` on the final step yields a play reaching
`P_x`. -/
theorem recursive_strategy_single_tile {n : ℕ} {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w)
    (c : Fin (n + 1)) {x y : ℕ} (hx : x ∈ A) (hx1 : 1 < x)
    (hRx : ReachableSingle (n + 1) A x) (hy : IsGreatest {z ∈ A | z < x} y) :
    let Q := greedyPosition n A (x - y)
    Reachable (n + 1) A 1 (Position.singleTile c y hy.1.1) ∧
    Reachable n A 1 Q ∧
    Q.totalValue = x - y ∧
    (Play (n + 1) A 1 (Position.empty (n + 1) A) (Position.singleTile c y hy.1.1) →
      Play n A 1 (Position.empty n A) Q →
      Nonempty (Play (n + 1) A 1 (Position.empty (n + 1) A) (Position.singleTile c x hx))) := by
  intro Q
  have hstep := (step_by_step_reachability h1 hpos (Nat.succ_pos n) hx hx1 hy).mp hRx
  have hRy : Reachable (n + 1) A 1 (Position.singleTile c y hy.1.1) :=
    (reachableSingle_iff_forall_cell hy.1.1 c).mp hstep.1
  rcases hstep.2 with ⟨Q₀, hRQ₀, hQ₀tv⟩
  have hxy_le : ((x - y : ℕ) : ℕ∞) ≤ total n A := by
    rw [← hQ₀tv]
    exact le_total_of_reachable hRQ₀
  have hRQ : Reachable n A 1 Q := greedyPosition_reachable h1 hpos hxy_le
  have hQtv : Q.totalValue = x - y := greedyPosition_totalValue h1 hpos hxy_le
  refine ⟨hRy, hRQ, hQtv, fun p₁ p₂ ↦ ?_⟩
  let Pmid := Q.insertCell c (some y) (fun _ hw ↦ Option.some.inj hw ▸ hy.1.1)
  let pMid : Play (n + 1) A 1 (Position.empty (n + 1) A) Pmid :=
    playFromSingleThenRest c y hy.1.1 p₁ p₂
  have hPmid_tv : Pmid.totalValue = x := by
    rw [Position.totalValue_eq_add_removeCell Pmid c, Position.removeCell_insertCell,
        Position.tileVal_eq_getD, Position.insertCell_cells_same, Option.getD_some, hQtv]
    have hyx : y < x := hy.1.2
    omega
  have hlen : 0 < pMid.length := by
    have htv := pMid.totalValue_eq
    rw [Position.empty_totalValue, zero_add, one_mul, hPmid_tv] at htv
    omega
  have hc_occ : Pmid.cells c ≠ none := by simp [Pmid]
  have htvA : Pmid.totalValue ∈ A := hPmid_tv ▸ hx
  have hEq : Position.singleTile c Pmid.totalValue htvA = Position.singleTile c x hx := by
    ext i : 2
    by_cases hic : i = c
    · subst hic; simp [hPmid_tv]
    · simp [hic]
  exact ⟨hEq ▸ pMid.compLastMerge hlen (MergeOp.allToCell Pmid c hc_occ htvA)⟩

/-- Constructive recursive strategy (repaired Corollary, `main.tex:249-256`): given any reachable
position `P` in `AGG(n, A)`, explicitly constructs a play from `Position.empty n A` to `P` by
recursing on the largest tile and the remaining `n - 1` cells when `P` has at least two tiles,
and on `y = largestCoin A (x - 1)` plus `greedyPosition (n - 1) A (x - y)` followed by a final
all-tiles merge when `P` is a single tile of value `x > 1`. -/
noncomputable def recursiveStrategyPlay {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w) :
    ∀ {n : ℕ} (P : Position n A), Reachable n A 1 P → Play n A 1 (Position.empty n A) P
  | 0, P, _ =>
    have hE : Position.empty 0 A = P := by ext i; exact Fin.elim0 i
    hE ▸ Play.nil _
  | m + 1, P, hP => by
    classical
    by_cases htv0 : P.totalValue = 0
    · have hE : Position.empty (m + 1) A = P :=
        ((Position.totalValue_eq_zero_iff hpos P).mp htv0).symm
      exact hE ▸ Play.nil _
    · set occ := Finset.univ.filter (fun i : Fin (m + 1) ↦ P.cells i ≠ none)
      have hocc_ne : occ.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hE : P = Position.empty (m + 1) A := by
          ext i : 2
          rw [Position.empty_cells]
          by_contra hne
          have hmem : i ∈ occ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty i hmem
        exact htv0 ((Position.totalValue_eq_zero_iff hpos P).mpr hE)
      by_cases hcard : occ.card = 1
      · -- Single-tile case: `P = Position.singleTile c x hx`.
        let c := Classical.choose (Finset.card_eq_one.mp hcard)
        have hocc_eq : occ = {c} := Classical.choose_spec (Finset.card_eq_one.mp hcard)
        have hc_occ : P.cells c ≠ none := by
          have : c ∈ occ := by rw [hocc_eq]; exact Finset.mem_singleton_self c
          exact (Finset.mem_filter.mp this).2
        let x := P.tileVal c
        have hx : x ∈ A := P.tileVal_mem_of_ne_none hc_occ
        have hP_eq : Position.singleTile c x hx = P := by
          ext i : 2
          by_cases hic : i = c
          · subst hic
            rw [Position.singleTile_cells_self]
            exact (P.cells_eq_some_tileVal hc_occ).symm
          · rw [Position.singleTile_cells_ne hic]
            by_contra hne
            have hmem : i ∈ occ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Ne.symm hne⟩
            rw [hocc_eq, Finset.mem_singleton] at hmem
            exact hic hmem
        have hPtv : P.totalValue = x := by
          rw [← hP_eq, Position.singleTile_totalValue]
        by_cases hx1 : x = 1
        · -- Base case `x = 1`: single placement step at `c`.
          have hstep_eq : (Position.empty (m + 1) A).placeTile c 1 h1 = P := by
            rw [← hP_eq]
            ext i : 2
            by_cases hic : i = c
            · subst hic; simp [hx1]
            · simp [hic]
          exact Play.cons
            (hstep_eq ▸ Step.placeOnly (Position.empty (m + 1) A) c (Position.empty_cells c) 1 h1)
            (Play.nil P)
        · -- Inductive single-tile case `x > 1`.
          have hx_gt1 : 1 < x := by
            have := hpos x hx
            omega
          let y := largestCoin A (x - 1)
          have hy_gr : IsGreatest {z ∈ A | z < x} y := by
            have hgr := largestCoin_isGreatest h1 (show 0 < x - 1 by omega)
            refine ⟨⟨hgr.1.1, by have := hgr.1.2; omega⟩, fun z hz ↦ ?_⟩
            have hzlt : z < x := hz.2
            exact hgr.2 ⟨hz.1, by omega⟩
          have hRx : ReachableSingle (m + 1) A x :=
            (reachableSingle_iff_forall_cell hx c).mpr (hP_eq ▸ hP)
          have hstrat := recursive_strategy_single_tile h1 hpos c hx hx_gt1 hRx hy_gr
          have hlt1 : (Position.singleTile c y hy_gr.1.1).totalValue < P.totalValue := by
            rw [Position.singleTile_totalValue, hPtv]
            exact hy_gr.1.2
          have hlt2 : (greedyPosition m A (x - y)).totalValue < P.totalValue := by
            rw [hstrat.2.2.1, hPtv]
            have hypos := hpos y hy_gr.1.1
            omega
          let p₁ := recursiveStrategyPlay h1 hpos (Position.singleTile c y hy_gr.1.1) hstrat.1
          let p₂ := recursiveStrategyPlay h1 hpos (greedyPosition m A (x - y)) hstrat.2.1
          let Pmid := (greedyPosition m A (x - y)).insertCell c (some y)
            (fun _ hw ↦ Option.some.inj hw ▸ hy_gr.1.1)
          let pMid := playFromSingleThenRest c y hy_gr.1.1 p₁ p₂
          have hPmid_tv : Pmid.totalValue = x := by
            rw [Position.totalValue_eq_add_removeCell Pmid c, Position.removeCell_insertCell,
                Position.tileVal_eq_getD, Position.insertCell_cells_same, Option.getD_some,
                hstrat.2.2.1]
            have hyx : y < x := hy_gr.1.2
            omega
          have hlen : 0 < pMid.length := by
            have htv := pMid.totalValue_eq
            rw [Position.empty_totalValue, zero_add, one_mul, hPmid_tv] at htv
            omega
          have hPmid_c : Pmid.cells c ≠ none := by simp [Pmid]
          have htvA : Pmid.totalValue ∈ A := hPmid_tv ▸ hx
          have hfinal : Position.singleTile c Pmid.totalValue htvA = P := by
            rw [← hP_eq]
            ext i : 2
            by_cases hic : i = c
            · subst hic; simp [hPmid_tv]
            · simp [hic]
          exact hfinal ▸ pMid.compLastMerge hlen (MergeOp.allToCell Pmid c hPmid_c htvA)
      · -- Multi-tile case (`occ.card ≥ 2`): recurse on max cell `c` and remaining `m` cells.
        let c := Tuple.sort P.tileVal (Fin.last m)
        have hmax : ∀ i : Fin (m + 1), P.tileVal i ≤ P.tileVal c := by
          intro i
          have h1 := P.sortedValues_monotone (Fin.le_last ((Tuple.sort P.tileVal).symm i))
          simpa [Position.sortedValues_apply, c] using h1
        have hc_occ : P.cells c ≠ none := by
          rcases hocc_ne with ⟨i₀, hi₀⟩
          have hi₀_occ := (Finset.mem_filter.mp hi₀).2
          have hi₀_pos : 0 < P.tileVal i₀ := hpos _ (P.tileVal_mem_of_ne_none hi₀_occ)
          have hc_pos : 0 < P.tileVal c := lt_of_lt_of_le hi₀_pos (hmax i₀)
          intro hnone
          rw [Position.tileVal_of_none hnone] at hc_pos
          omega
        let v := P.tileVal c
        have hPc : P.cells c = some v := P.cells_eq_some_tileVal hc_occ
        have hv : v ∈ A := P.valid c v hPc
        have hstrat := recursive_strategy_multi_tile hpos hP hPc hmax
        have hsum_split : P.totalValue = v + (P.removeCell c).totalValue :=
          Position.totalValue_eq_add_removeCell P c
        have hrem_pos : 0 < (P.removeCell c).totalValue := by
          have hge2 : 2 ≤ occ.card := by
            have := Finset.card_pos.mpr hocc_ne
            omega
          have hex_other : ∃ c' ∈ occ, c' ≠ c := by
            rcases Finset.one_lt_card.mp (by omega : 1 < occ.card) with ⟨a, ha, b, hb, hab⟩
            by_cases hac : a = c
            · exact ⟨b, hb, fun hbc ↦ hab (hac.trans hbc.symm)⟩
            · exact ⟨a, ha, hac⟩
          rcases hex_other with ⟨c', hc'occ, hc'ne⟩
          have hc'_pos : 0 < P.tileVal c' :=
            hpos _ (P.tileVal_mem_of_ne_none (Finset.mem_filter.mp hc'occ).2)
          rcases Fin.exists_succAbove_eq hc'ne with ⟨j, rfl⟩
          have hle : (P.removeCell c).tileVal j ≤ (P.removeCell c).totalValue := by
            rw [Position.totalValue_eq_sum]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          rw [Position.removeCell_tileVal] at hle
          omega
        have hv_pos : 0 < v := hpos v hv
        have hlt1 : (Position.singleTile c v hv).totalValue < P.totalValue := by
          rw [Position.singleTile_totalValue]
          omega
        have hlt2 : (P.removeCell c).totalValue < P.totalValue := by omega
        let p₁ := recursiveStrategyPlay h1 hpos (Position.singleTile c v hv) hstrat.1
        let p₂ := recursiveStrategyPlay h1 hpos (P.removeCell c) hstrat.2.1
        have hins : (P.removeCell c).insertCell c (some v)
            (fun _ hw ↦ Option.some.inj hw ▸ hv) = P := by
          ext i : 2
          by_cases hic : i = c
          · subst hic; simp [hPc]
          · rcases Fin.exists_succAbove_eq hic with ⟨j, rfl⟩; simp
        exact hins ▸ playFromSingleThenRest c v hv p₁ p₂
termination_by _ P _ => P.totalValue
decreasing_by
  all_goals first
    | exact hlt1
    | exact hlt2

/-! ### Counterexample to the literal two-cell clause of Corollary (`main.tex:249-256`) -/

/-- The prime-numbers-plus-one tile set (`A000040`, `{1} ∪ {p | Nat.Prime p}`) used in Section 5
and as a counterexample to the literal two-cell single-tile strategy clause of Corollary
(`main.tex:249-256`). -/
def primesWithOne : Set ℕ :=
  {n : ℕ | n = 1 ∨ Nat.Prime n}

theorem mem_primesWithOne {n : ℕ} : n ∈ primesWithOne ↔ n = 1 ∨ Nat.Prime n := by rfl

theorem one_mem_primesWithOne : 1 ∈ primesWithOne :=
  Or.inl rfl

theorem primesWithOne_pos : ∀ w ∈ primesWithOne, 0 < w := by
  intro w hw
  rcases hw with rfl | hp
  · omega
  · exact hp.pos

/-- Counterexample to the literal two-cell single-tile clause of Corollary (`main.tex:249-256`):
for `A = primesWithOne` (`{1} ∪ {p | Nat.Prime p}`, OEIS `A000040`), `n = 3`, and `x = 11`:
1. `1 ∈ A` and every element of `A` is positive;
2. `P_11` is reachable in `AGG(3, A)` (`ReachableSingle 3 A 11`);
3. `y = 7` is the largest element of `A` strictly less than `11`;
4. yet `11 - 7 = 4 ∉ A`, so no valid position in `AGG(3, A)` can have two nonempty cells with
   tile values `7` and `11 - 7`. -/
theorem counterexample_two_cell_single_tile_strategy :
    1 ∈ primesWithOne ∧
    (∀ w ∈ primesWithOne, 0 < w) ∧
    ReachableSingle 3 primesWithOne 11 ∧
    IsGreatest {z ∈ primesWithOne | z < 11} 7 ∧
    11 - 7 ∉ primesWithOne ∧
    ¬ ∃ (P : Position 3 primesWithOne) (c₁ c₂ : Fin 3),
        c₁ ≠ c₂ ∧ P.cells c₁ = some 7 ∧ P.cells c₂ = some (11 - 7) := by
  have h1 : 1 ∈ primesWithOne := one_mem_primesWithOne
  have hpos : ∀ w ∈ primesWithOne, 0 < w := primesWithOne_pos
  have h2 : 2 ∈ primesWithOne := Or.inr (by norm_num)
  have h3 : 3 ∈ primesWithOne := Or.inr (by norm_num)
  have h5 : 5 ∈ primesWithOne := Or.inr (by norm_num)
  have h7 : 7 ∈ primesWithOne := Or.inr (by norm_num)
  have h11 : 11 ∈ primesWithOne := Or.inr (by norm_num)
  have h4 : 4 ∉ primesWithOne := by
    rintro (h | hp)
    · omega
    · exact absurd hp (by norm_num)
  have h6 : 6 ∉ primesWithOne := by
    rintro (h | hp)
    · omega
    · exact absurd hp (by norm_num)
  have h8 : 8 ∉ primesWithOne := by
    rintro (h | hp)
    · omega
    · exact absurd hp (by norm_num)
  have h9 : 9 ∉ primesWithOne := by
    rintro (h | hp)
    · omega
    · exact absurd hp (by norm_num)
  have h10 : 10 ∉ primesWithOne := by
    rintro (h | hp)
    · omega
    · exact absurd hp (by norm_num)
  -- Show `4 ≤ total 2 primesWithOne` by exhibiting the reachable 2-cell position `[1, 3]`.
  have hR2_1 : ReachableSingle 2 primesWithOne 1 := reachableSingle_one (by omega) h1
  have hR1_1 : Reachable 1 primesWithOne 1 (Position.singleTile 0 1 h1) :=
    (reachableSingle_iff_forall_cell h1 0).mp (reachableSingle_one (by omega) h1)
  have hR2_2 : ReachableSingle 2 primesWithOne 2 := by
    refine (step_by_step_reachability h1 hpos (by omega) h2 (by omega)
      ⟨⟨h1, by omega⟩, fun z hz ↦ by have := hpos z hz.1; have := hz.2; omega⟩).mpr ?_
    exact ⟨hR2_1, Position.singleTile 0 1 h1, hR1_1, by simp⟩
  have hR2_3 : ReachableSingle 2 primesWithOne 3 := by
    refine (step_by_step_reachability h1 hpos (by omega) h3 (by omega)
      ⟨⟨h2, by omega⟩, fun z hz ↦ by have := hpos z hz.1; have := hz.2; omega⟩).mpr ?_
    exact ⟨hR2_2, Position.singleTile 0 1 h1, hR1_1, by simp⟩
  have htot2 : (4 : ℕ∞) ≤ total 2 primesWithOne := by
    rw [total_recurrence 1 h1 hpos, total_recurrence 0 h1 hpos, total_zero, add_zero]
    have hs1 : (1 : ℕ∞) ≤ single 1 primesWithOne :=
      le_single_of_reachableSingle (reachableSingle_one (by omega) h1)
    have hs2 : (3 : ℕ∞) ≤ single 2 primesWithOne := le_single_of_reachableSingle hR2_3
    simpa [show (3 : ℕ∞) + 1 = 4 from rfl] using add_le_add hs2 hs1
  -- Helper: any `v ≤ 4` is achieved as total value in `AGG(2, primesWithOne)`.
  have hreach2_val : ∀ v ≤ 4, ∃ Q : Position 2 primesWithOne,
      Reachable 2 primesWithOne 1 Q ∧ Q.totalValue = v := by
    intro v hv
    have hv_le : (v : ℕ∞) ≤ total 2 primesWithOne := le_trans (by exact_mod_cast hv) htot2
    exact ⟨greedyPosition 2 primesWithOne v, greedyPosition_reachable h1 hpos hv_le,
      greedyPosition_totalValue h1 hpos hv_le⟩
  -- Climb step by step from `1` to `11` in `AGG(3, primesWithOne)`.
  have hR3_1 : ReachableSingle 3 primesWithOne 1 := reachableSingle_one (by omega) h1
  have hR3_2 : ReachableSingle 3 primesWithOne 2 :=
    (step_by_step_reachability h1 hpos (by omega) h2 (by omega)
      ⟨⟨h1, by omega⟩, fun z hz ↦ by have := hpos z hz.1; have := hz.2; omega⟩).mpr
      ⟨hR3_1, hreach2_val 1 (by omega)⟩
  have hR3_3 : ReachableSingle 3 primesWithOne 3 :=
    (step_by_step_reachability h1 hpos (by omega) h3 (by omega)
      ⟨⟨h2, by omega⟩, fun z hz ↦ by have := hpos z hz.1; have := hz.2; omega⟩).mpr
      ⟨hR3_2, hreach2_val 1 (by omega)⟩
  have hR3_5 : ReachableSingle 3 primesWithOne 5 :=
    (step_by_step_reachability h1 hpos (by omega) h5 (by omega)
      ⟨⟨h3, by omega⟩, fun z hz ↦ by
        rcases hz with ⟨hzA, hz5⟩
        by_contra hgt
        have hz4 : z = 4 := by omega
        exact h4 (hz4 ▸ hzA)⟩).mpr
      ⟨hR3_3, hreach2_val 2 (by omega)⟩
  have hR3_7 : ReachableSingle 3 primesWithOne 7 :=
    (step_by_step_reachability h1 hpos (by omega) h7 (by omega)
      ⟨⟨h5, by omega⟩, fun z hz ↦ by
        rcases hz with ⟨hzA, hz7⟩
        by_contra hgt
        have hz6 : z = 6 := by omega
        exact h6 (hz6 ▸ hzA)⟩).mpr
      ⟨hR3_5, hreach2_val 2 (by omega)⟩
  have h7_gr : IsGreatest {z ∈ primesWithOne | z < 11} 7 := by
    refine ⟨⟨h7, by omega⟩, fun z hz ↦ ?_⟩
    rcases hz with ⟨hzA, hz11⟩
    by_contra hgt
    have : z = 8 ∨ z = 9 ∨ z = 10 := by omega
    rcases this with rfl | rfl | rfl
    · exact h8 hzA
    · exact h9 hzA
    · exact h10 hzA
  have hR3_11 : ReachableSingle 3 primesWithOne 11 :=
    (step_by_step_reachability h1 hpos (by omega) h11 (by omega) h7_gr).mpr
      ⟨hR3_7, hreach2_val 4 (by omega)⟩
  refine ⟨h1, hpos, hR3_11, h7_gr, h4, ?_⟩
  rintro ⟨P, c₁, c₂, _, _, hc₂⟩
  exact h4 (P.valid c₂ (11 - 7) hc₂)

end Papers.arxiv_1804_07396
