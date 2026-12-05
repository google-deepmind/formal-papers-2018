module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Making Change in 2048",
   arXiv:1804.07396, https://arxiv.org/abs/1804.07396. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_07396.StreamingAndClosedForms

import Mathlib.Data.ENat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# OEIS `A126684` (Even/Odd Binary Bits) and `A302757`

This module formalizes the `A126684` example from Section 5 (`main.tex:398-403`) of David
Eppstein, *"Making Change in 2048"* (`arXiv:1804.07396`):

* `evenOddBitsSet` (`A126684`): positive integers whose binary representation has either all odd
  bit positions zero or all even bit positions zero (`1, 2, 4, 5, 8, 10, 16, 17, 20, 21, ...`).
* Two-coin optimality bound (`optimalCount_evenOddBitsSet_le_two`, `main.tex:402`): every
  nonnegative integer is a sum of at most two elements of `evenOddBitsSet`.
* Greedy suboptimality at `13` (`evenOddBitsSet_thirteen_nonGreedy`, `main.tex:403`):
  `13 = 8 + 5` (2 coins) vs. greedy `[10, 2, 1]` (3 coins).
* Exact recurrence `a302757` (`a_n = 4 a_{n-1} + 2n - 5`, OEIS `A302757`) and exact formulas
  `total_evenOddBitsSet` and `single_evenOddBitsSet` for all `n`.
-/

public section

namespace Papers.arxiv_1804_07396

/-- Predicate holding when all odd bit positions of `x` are zero. -/
def AllOddBitsZero (x : ℕ) : Prop :=
  ∀ k : ℕ, x.testBit (2 * k + 1) = false

/-- Predicate holding when all even bit positions of `x` are zero. -/
def AllEvenBitsZero (x : ℕ) : Prop :=
  ∀ k : ℕ, x.testBit (2 * k) = false

/-- OEIS `A126684` (`main.tex:398-403`): positive integers whose binary representations have either
all odd bit positions zero or all even bit positions zero (`1, 2, 4, 5, 8, 10, 16, 17, 20, ...`). -/
def evenOddBitsSet : Set ℕ :=
  {x : ℕ | 0 < x ∧ (AllOddBitsZero x ∨ AllEvenBitsZero x)}

theorem mem_evenOddBitsSet {x : ℕ} :
    x ∈ evenOddBitsSet ↔ 0 < x ∧ (AllOddBitsZero x ∨ AllEvenBitsZero x) := by rfl

private theorem testBit_eq_false_of_lt {x k : ℕ} (h : x < 2 ^ k) : x.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
  decide

private theorem testBit_div_four (x k : ℕ) : (x / 4).testBit k = x.testBit (k + 2) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul]
  have h : 4 * 2 ^ k = 2 ^ (k + 2) := by ring
  rw [h]

private theorem testBit_div_two (x k : ℕ) : (x / 2).testBit k = x.testBit (k + 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul]
  have h : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
  rw [h]

theorem one_mem_evenOddBitsSet : 1 ∈ evenOddBitsSet := by
  refine ⟨Nat.zero_lt_one, Or.inl fun k ↦ testBit_eq_false_of_lt ?_⟩
  have : 2 ≤ 2 ^ (2 * k + 1) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem evenOddBitsSet_pos : ∀ w ∈ evenOddBitsSet, 0 < w := fun _ hw ↦ hw.1

/-- Extracting the even-bit-position part of a natural number `n`. -/
def evenBitPart : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + 4 * evenBitPart ((n + 1) / 4)
termination_by n => n
decreasing_by omega

/-- Extracting the odd-bit-position part of a natural number `n`. -/
def oddBitPart : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * (((n + 1) / 2) % 2) + 4 * oddBitPart ((n + 1) / 4)
termination_by n => n
decreasing_by omega

private theorem evenBitPart_add_oddBitPart (n : ℕ) :
    evenBitPart n + oddBitPart n = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [evenBitPart, oddBitPart]
    | succ m =>
      rw [evenBitPart, oddBitPart]
      have hsub := ih ((m + 1) / 4) (by omega)
      omega

private theorem evenBitPart_allOddZero (n : ℕ) : AllOddBitsZero (evenBitPart n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k
    cases n with
    | zero => simp [evenBitPart]
    | succ m =>
      rw [evenBitPart]
      cases k with
      | zero =>
        simp only [mul_zero, zero_add, Nat.testBit_eq_decide_div_mod_eq, pow_one]
        have ha : (m + 1) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hdiv : ((m + 1) % 2 + 4 * evenBitPart ((m + 1) / 4)) / 2 =
            2 * evenBitPart ((m + 1) / 4) := by omega
        rw [hdiv]
        simp
      | succ k' =>
        rw [show 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 by omega, ← testBit_div_four]
        have ha : (m + 1) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hdiv : ((m + 1) % 2 + 4 * evenBitPart ((m + 1) / 4)) / 4 =
            evenBitPart ((m + 1) / 4) := by omega
        rw [hdiv]
        exact ih ((m + 1) / 4) (by omega) k'

private theorem oddBitPart_allEvenZero (n : ℕ) : AllEvenBitsZero (oddBitPart n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k
    cases n with
    | zero => simp [oddBitPart]
    | succ m =>
      rw [oddBitPart]
      cases k with
      | zero =>
        simp only [mul_zero, Nat.testBit_zero, decide_eq_false_iff_not]
        omega
      | succ k' =>
        rw [show 2 * (k' + 1) = 2 * k' + 2 by omega, ← testBit_div_four]
        have ha : ((m + 1) / 2) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hdiv : (2 * (((m + 1) / 2) % 2) + 4 * oddBitPart ((m + 1) / 4)) / 4 =
            oddBitPart ((m + 1) / 4) := by omega
        rw [hdiv]
        exact ih ((m + 1) / 4) (by omega) k'

/-- Two-coin property of `A126684` (`main.tex:402`): every nonnegative integer `m` can be
represented as a sum of at most two elements of `evenOddBitsSet`. -/
theorem optimalCount_evenOddBitsSet_le_two (m : ℕ) :
    optimalCount evenOddBitsSet m ≤ 2 := by
  by_cases he : evenBitPart m = 0
  · by_cases ho : oddBitPart m = 0
    · have hm0 : m = 0 := by have := evenBitPart_add_oddBitPart m; omega
      subst hm0
      exact le_trans (optimalCount_le_of_rep (l := []) (by simp) rfl) (by simp)
    · have hm_eq : oddBitPart m = m := by have := evenBitPart_add_oddBitPart m; omega
      have hmem : oddBitPart m ∈ evenOddBitsSet :=
        ⟨Nat.pos_of_ne_zero ho, Or.inr (oddBitPart_allEvenZero m)⟩
      refine le_trans (optimalCount_le_of_rep (l := [oddBitPart m]) (by simp [hmem])
        (by simp [hm_eq])) ?_
      exact_mod_cast (show 1 ≤ 2 by omega)
  · by_cases ho : oddBitPart m = 0
    · have hm_eq : evenBitPart m = m := by have := evenBitPart_add_oddBitPart m; omega
      have hmem : evenBitPart m ∈ evenOddBitsSet :=
        ⟨Nat.pos_of_ne_zero he, Or.inl (evenBitPart_allOddZero m)⟩
      refine le_trans (optimalCount_le_of_rep (l := [evenBitPart m]) (by simp [hmem])
        (by simp [hm_eq])) ?_
      exact_mod_cast (show 1 ≤ 2 by omega)
    · have hmem_e : evenBitPart m ∈ evenOddBitsSet :=
        ⟨Nat.pos_of_ne_zero he, Or.inl (evenBitPart_allOddZero m)⟩
      have hmem_o : oddBitPart m ∈ evenOddBitsSet :=
        ⟨Nat.pos_of_ne_zero ho, Or.inr (oddBitPart_allEvenZero m)⟩
      exact optimalCount_le_of_rep (l := [evenBitPart m, oddBitPart m])
        (fun c hc ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> assumption)
        (by simp [evenBitPart_add_oddBitPart m])

/-- Example from Section 5 (`main.tex:403`): `13 = 8 + 5` uses two coins from `A126684`, whereas
the greedy algorithm uses three coins `[10, 2, 1]`, so `A126684` is not greedy-optimal. -/
theorem evenOddBitsSet_thirteen_nonGreedy :
    8 ∈ evenOddBitsSet ∧ 5 ∈ evenOddBitsSet ∧
    greedyCoinList evenOddBitsSet 13 = [10, 2, 1] ∧
    greedyCount evenOddBitsSet 13 = 3 ∧
    optimalCount evenOddBitsSet 13 ≤ 2 ∧
    ¬ IsGreedyOptimal evenOddBitsSet := by
  have htest_small : ∀ x ≤ 13, x ∈ evenOddBitsSet ↔
      x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 8 ∨ x = 10 := by
    intro x hx
    constructor
    · rintro ⟨hxpos, hodd | heven⟩
      · interval_cases x
        all_goals first
          | decide
          | exact absurd (hodd 0) (by decide)
          | exact absurd (hodd 1) (by decide)
      · interval_cases x
        all_goals first
          | decide
          | exact absurd (heven 0) (by decide)
          | exact absurd (heven 1) (by decide)
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact one_mem_evenOddBitsSet
      · refine ⟨by omega, Or.inr fun k ↦ ?_⟩
        cases k with
        | zero => decide
        | succ k =>
          refine testBit_eq_false_of_lt ?_
          calc 2 < 2 ^ 2 := by decide
            _ ≤ 2 ^ (2 * (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      · refine ⟨by omega, Or.inl fun k ↦ ?_⟩
        cases k with
        | zero => decide
        | succ k =>
          refine testBit_eq_false_of_lt ?_
          calc 4 < 2 ^ 3 := by decide
            _ ≤ 2 ^ (2 * (k + 1) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      · refine ⟨by omega, Or.inl fun k ↦ ?_⟩
        cases k with
        | zero => decide
        | succ k =>
          refine testBit_eq_false_of_lt ?_
          calc 5 < 2 ^ 3 := by decide
            _ ≤ 2 ^ (2 * (k + 1) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      · refine ⟨by omega, Or.inr fun k ↦ ?_⟩
        match k with
        | 0 => decide
        | 1 => decide
        | k + 2 =>
          refine testBit_eq_false_of_lt ?_
          calc 8 < 2 ^ 4 := by decide
            _ ≤ 2 ^ (2 * (k + 2)) := Nat.pow_le_pow_right (by omega) (by omega)
      · refine ⟨by omega, Or.inr fun k ↦ ?_⟩
        match k with
        | 0 => decide
        | 1 => decide
        | k + 2 =>
          refine testBit_eq_false_of_lt ?_
          calc 10 < 2 ^ 4 := by decide
            _ ≤ 2 ^ (2 * (k + 2)) := Nat.pow_le_pow_right (by omega) (by omega)
  have h8 : 8 ∈ evenOddBitsSet := (htest_small 8 (by omega)).mpr (by omega)
  have h5 : 5 ∈ evenOddBitsSet := (htest_small 5 (by omega)).mpr (by omega)
  have h10 : 10 ∈ evenOddBitsSet := (htest_small 10 (by omega)).mpr (by omega)
  have h2 : 2 ∈ evenOddBitsSet := (htest_small 2 (by omega)).mpr (by omega)
  have hlc13 : largestCoin evenOddBitsSet 13 = 10 := largestCoin_eq_of_isGreatest
    ⟨⟨h10, by omega⟩, fun z hz ↦ by
      have := (htest_small z hz.2).mp hz.1; omega⟩
  have hlc3 : largestCoin evenOddBitsSet 3 = 2 := largestCoin_eq_of_isGreatest
    ⟨⟨h2, by omega⟩, fun z hz ↦ by
      have := (htest_small z (by have := hz.2; omega)).mp hz.1; have := hz.2; omega⟩
  have hlc1 : largestCoin evenOddBitsSet 1 = 1 := largestCoin_eq_self one_mem_evenOddBitsSet
  have hlist : greedyCoinList evenOddBitsSet 13 = [10, 2, 1] := by
    rw [greedyCoinList_of_pos one_mem_evenOddBitsSet (by omega), hlc13,
        show 13 - 10 = 3 from rfl, greedyCoinList_of_pos one_mem_evenOddBitsSet (by omega), hlc3,
        show 3 - 2 = 1 from rfl, greedyCoinList_of_pos one_mem_evenOddBitsSet (by omega), hlc1,
        Nat.sub_self, greedyCoinList_zero]
  have hgc : greedyCount evenOddBitsSet 13 = 3 := by simp [greedyCount_eq_length, hlist]
  have hopt : optimalCount evenOddBitsSet 13 ≤ 2 := optimalCount_evenOddBitsSet_le_two 13
  refine ⟨h8, h5, hlist, hgc, hopt, fun hgo ↦ ?_⟩
  rw [isGreedyOptimal_iff] at hgo
  have h13 := hgo 13
  rw [hgc] at h13
  rw [h13] at hopt
  have : 3 ≤ 2 := by exact_mod_cast hopt
  omega

/-- The OEIS sequence `A302757` (`main.tex:403`): `a 0 = 0`, `a 1 = 1`,
`a (n + 1) = 4 * a n + 2 * (n + 1) - 5` for `n ≥ 1` (`1, 3, 13, 55, 225, 907, 3637, ...`). -/
def a302757 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 4 * a302757 (n + 1) + 2 * (n + 2) - 5

@[simp]
theorem a302757_zero : a302757 0 = 0 := by rfl

@[simp]
theorem a302757_one : a302757 1 = 1 := by rfl

theorem a302757_recurrence (n : ℕ) :
    a302757 (n + 2) = 4 * a302757 (n + 1) + 2 * (n + 2) - 5 := by rfl

private theorem three_dvd_four_pow_sub_one' (k : ℕ) : 3 ∣ 4 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    have h2 : 4 ^ (k + 1) - 1 = 4 * (4 ^ k - 1) + 3 := by
      have : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
      omega
    rw [h2]
    rcases ih with ⟨q, hq⟩
    exact ⟨4 * q + 1, by omega⟩

private theorem three_dvd_two_mul_four_pow_add_one (k : ℕ) : 3 ∣ 2 * 4 ^ k + 1 := by
  rcases three_dvd_four_pow_sub_one' k with ⟨q, hq⟩
  have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
  exact ⟨2 * q + 1, by omega⟩

/-- Closed-form identity `9 * a302757 (n + 1) + 6 * (n + 1) = 8 * 4 ^ n + 7`. -/
theorem nine_mul_a302757 (n : ℕ) :
    9 * a302757 (n + 1) + 6 * (n + 1) = 8 * 4 ^ n + 7 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [a302757]
    have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
    have hlin : 6 * (n + 1) ≤ 8 * 4 ^ n := by
      clear ih h4
      induction n with
      | zero => omega
      | succ k ihk =>
        have : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
        have : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
        omega
    have ha1 : 1 ≤ a302757 (n + 1) := by omega
    omega

/-- Additive step of `A302757`:
`a302757 (n + 2) = 2 * ((4 ^ (n + 1) - 1) / 3) + a302757 (n + 1)`. -/
theorem a302757_add_step (n : ℕ) :
    a302757 (n + 2) = 2 * ((4 ^ (n + 1) - 1) / 3) + a302757 (n + 1) := by
  have h1 := nine_mul_a302757 n
  have h2 : 9 * a302757 (n + 2) + 6 * (n + 2) = 8 * 4 ^ (n + 1) + 7 :=
    nine_mul_a302757 (n + 1)
  rcases three_dvd_four_pow_sub_one' (n + 1) with ⟨q, hq⟩
  have hq_div : (4 ^ (n + 1) - 1) / 3 = q := by omega
  have hpow : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
  have h1' : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
  rw [hq_div]
  omega

private def oddOnes (k : ℕ) : ℕ := 2 * ((4 ^ k - 1) / 3)

private theorem oddOnes_succ (k : ℕ) : oddOnes (k + 1) = 2 + 4 * oddOnes k := by
  simp only [oddOnes]
  rcases three_dvd_four_pow_sub_one' k with ⟨q, hq⟩
  have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
  have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
  have hdiv1 : (4 ^ k - 1) / 3 = q := by omega
  have hdiv2 : (4 ^ (k + 1) - 1) / 3 = 4 * q + 1 := by omega
  rw [hdiv1, hdiv2]
  omega

private theorem oddOnes_mem {k : ℕ} (hk : 1 ≤ k) : oddOnes k ∈ evenOddBitsSet := by
  have hall : ∀ m : ℕ, AllEvenBitsZero (oddOnes m) := by
    intro m
    induction m with
    | zero => intro j; simp [oddOnes]
    | succ m ih =>
      intro j
      rw [oddOnes_succ]
      cases j with
      | zero =>
        simp only [mul_zero, Nat.testBit_zero, decide_eq_false_iff_not]
        omega
      | succ j' =>
        rw [show 2 * (j' + 1) = 2 * j' + 2 by omega, ← testBit_div_four]
        have hdiv : (2 + 4 * oddOnes m) / 4 = oddOnes m := by omega
        rw [hdiv]
        exact ih j'
  refine ⟨?_, Or.inr (hall k)⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [oddOnes_succ]; omega

private theorem pow_two_mem_evenOddBitsSet (m : ℕ) : 2 ^ m ∈ evenOddBitsSet := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · left
    intro j
    rw [Nat.testBit_two_pow]
    simp only [decide_eq_false_iff_not]
    omega
  · right
    intro j
    rw [Nat.testBit_two_pow]
    simp only [decide_eq_false_iff_not]
    omega

private theorem le_evenOnes_of_allOddZero :
    ∀ (k x : ℕ), AllOddBitsZero x → x < 4 ^ k → x ≤ (4 ^ k - 1) / 3
  | 0, x, _, hx => by simp at hx; omega
  | k + 1, x, hodd, hx => by
    have hx4 : x / 4 < 4 ^ k := by
      have : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
      omega
    have hodd4 : AllOddBitsZero (x / 4) := fun j ↦ by
      rw [testBit_div_four, show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega]
      exact hodd (j + 1)
    have hbit1 : (x / 2) % 2 = 0 := by
      have h := hodd 0
      simp only [mul_zero, zero_add, Nat.testBit_eq_decide_div_mod_eq, pow_one,
        decide_eq_false_iff_not] at h
      omega
    have hle := le_evenOnes_of_allOddZero k (x / 4) hodd4 hx4
    rcases three_dvd_four_pow_sub_one' k with ⟨q, hq⟩
    have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    omega

private theorem le_oddOnes_of_allEvenZero :
    ∀ (k x : ℕ), AllEvenBitsZero x → x < 4 ^ k → x ≤ oddOnes k
  | 0, x, _, hx => by simp at hx; omega
  | k + 1, x, heven, hx => by
    have hx4 : x / 4 < 4 ^ k := by
      have : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
      omega
    have heven4 : AllEvenBitsZero (x / 4) := fun j ↦ by
      rw [testBit_div_four, show 2 * j + 2 = 2 * (j + 1) by omega]
      exact heven (j + 1)
    have hbit0 : x % 2 = 0 := by
      have h := heven 0
      simp only [mul_zero, Nat.testBit_zero, decide_eq_false_iff_not] at h
      omega
    have hle := le_oddOnes_of_allEvenZero k (x / 4) heven4 hx4
    rw [oddOnes_succ]
    omega

private theorem gap_oddOnes {k : ℕ} (hk : 1 ≤ k) :
    gap evenOddBitsSet (oddOnes k) = ((4 ^ k - oddOnes k : ℕ) : ℕ∞) := by
  refine gap_eq_of_isLeast ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [pow_mul] using pow_two_mem_evenOddBitsSet (2 * k)
  · simp only [oddOnes]
    have h1 : 4 ≤ 4 ^ k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
      have : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
      omega
    omega
  · rintro z ⟨⟨_, hzodd | hzeven⟩, hgt⟩
    · by_contra hlt
      have hle := le_evenOnes_of_allOddZero k z hzodd (Nat.lt_of_not_ge hlt)
      simp only [oddOnes] at hgt
      omega
    · by_contra hlt
      have hle := le_oddOnes_of_allEvenZero k z hzeven (Nat.lt_of_not_ge hlt)
      omega

/-- Any `r < (4 ^ m - 1) / 3` with all odd bits zero admits a strictly larger even-bit-only
number `y < 4 ^ m` within distance `(2 * 4 ^ (m - 1) + 1) / 3`. -/
private theorem evenBitStep :
    ∀ (m r : ℕ), AllOddBitsZero r → r < (4 ^ m - 1) / 3 →
      ∃ y : ℕ, AllOddBitsZero y ∧ r < y ∧ y < 4 ^ m ∧
        y - r ≤ (2 * 4 ^ (m - 1) + 1) / 3
  | 0, _, _, hr => by simp at hr
  | m + 1, r, hrodd, hrlt => by
    by_cases hr0 : r % 2 = 0
    · refine ⟨r + 1, ?_, by omega, ?_, ?_⟩
      · intro j
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
        have hj := hrodd j
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hj
        have hdiv_eq : (r + 1) / 2 ^ (2 * j + 1) = r / 2 ^ (2 * j + 1) := by
          have h2 : 2 ∣ 2 ^ (2 * j + 1) := dvd_pow_self 2 (by omega)
          rcases h2 with ⟨d, hd⟩
          rw [hd, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
              show (r + 1) / 2 = r / 2 by omega]
        rwa [hdiv_eq]
      · have h4 : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
        have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
        omega
      · simp only [Nat.add_sub_cancel]
        have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
        omega
    · have hr1 : (r / 2) % 2 = 0 := by
        have h := hrodd 0
        simp only [mul_zero, zero_add, Nat.testBit_eq_decide_div_mod_eq, pow_one,
          decide_eq_false_iff_not] at h
        omega
      have hr4_odd : AllOddBitsZero (r / 4) := fun j ↦ by
        rw [testBit_div_four, show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega]
        exact hrodd (j + 1)
      rcases three_dvd_four_pow_sub_one' m with ⟨q, hq⟩
      have h4 : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
      have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
      have hr4_lt : r / 4 < (4 ^ m - 1) / 3 := by omega
      rcases evenBitStep m (r / 4) hr4_odd hr4_lt with ⟨y4, hy4_odd, hy4_gt, hy4_lt, hy4_diff⟩
      refine ⟨4 * y4, ?_, by omega, by omega, ?_⟩
      · intro j
        cases j with
        | zero =>
          simp only [mul_zero, zero_add, Nat.testBit_eq_decide_div_mod_eq, pow_one]
          have : 4 * y4 / 2 = 2 * y4 := by omega
          simp [this]
        | succ j' =>
          rw [show 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 by omega, ← testBit_div_four,
              Nat.mul_div_right _ (by omega)]
          exact hy4_odd j'
      · have hm_pos : 1 ≤ m := by
          by_contra h0
          have hm0 : m = 0 := by omega
          rw [hm0] at hr4_lt
          simp at hr4_lt
        have h4m : 4 ^ m = 4 * 4 ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
        rcases three_dvd_two_mul_four_pow_add_one (m - 1) with ⟨u, hu⟩
        have hdiv1 : (2 * 4 ^ (m - 1) + 1) / 3 = u := by omega
        have hdiv2 : (2 * 4 ^ m + 1) / 3 = 4 * u - 1 := by
          have : 1 ≤ u := by omega
          omega
        rw [hdiv1] at hy4_diff
        simp only [Nat.add_sub_cancel]
        rw [hdiv2]
        omega

/-- Subtracting `4 ^ k` from `x ∈ [4 ^ k, 2 * 4 ^ k)` preserves `AllOddBitsZero`, and adding
`4 ^ k` to `y₀ < 4 ^ k` preserves `AllOddBitsZero`. -/
private theorem allOddBitsZero_sub_four_pow {k x : ℕ} (hodd : AllOddBitsZero x)
    (hlo : 4 ^ k ≤ x) (hhi : x < 2 * 4 ^ k) : AllOddBitsZero (x - 4 ^ k) := by
  intro j
  have hj := hodd j
  have h4eq : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; rfl
  have hlt_pow : x - 4 ^ k < 2 ^ (2 * k) := by omega
  by_cases hjk : 2 * j + 1 < 2 * k
  · rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hj
    have hdiv_pow : 2 ^ (2 * j + 1) ∣ 2 ^ (2 * k) := Nat.pow_dvd_pow 2 (by omega)
    rcases hdiv_pow with ⟨d, hd⟩
    have hd_even : 2 ∣ d := by
      have h2 : 2 ^ (2 * j + 2) ∣ 2 ^ (2 * k) := Nat.pow_dvd_pow 2 (by omega)
      rcases h2 with ⟨e, he⟩
      have : 2 ^ (2 * j + 1) * d = 2 ^ (2 * j + 1) * (2 * e) := by
        rw [← hd, he, pow_succ]; ring
      exact ⟨e, Nat.eq_of_mul_eq_mul_left (by positivity) this⟩
    have hx_split : x = (x - 4 ^ k) + 2 ^ (2 * j + 1) * d := by rw [← hd, ← h4eq]; omega
    have hdiv_x : x / 2 ^ (2 * j + 1) = (x - 4 ^ k) / 2 ^ (2 * j + 1) + d := by
      conv_lhs => rw [hx_split]
      rw [Nat.add_mul_div_left _ _ (by positivity)]
    rw [hdiv_x] at hj
    rcases hd_even with ⟨e, rfl⟩
    omega
  · refine testBit_eq_false_of_lt (lt_of_lt_of_le hlt_pow ?_)
    exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem allOddBitsZero_add_four_pow {k y₀ : ℕ} (hodd : AllOddBitsZero y₀)
    (hlt : y₀ < 4 ^ k) : AllOddBitsZero (4 ^ k + y₀) := by
  intro j
  have h4eq : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; rfl
  have hj := hodd j
  by_cases hjk : 2 * j + 1 < 2 * k
  · rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hj
    have hdiv_pow : 2 ^ (2 * j + 1) ∣ 2 ^ (2 * k) := Nat.pow_dvd_pow 2 (by omega)
    rcases hdiv_pow with ⟨d, hd⟩
    have hd_even : 2 ∣ d := by
      have h2 : 2 ^ (2 * j + 2) ∣ 2 ^ (2 * k) := Nat.pow_dvd_pow 2 (by omega)
      rcases h2 with ⟨e, he⟩
      have : 2 ^ (2 * j + 1) * d = 2 ^ (2 * j + 1) * (2 * e) := by
        rw [← hd, he, pow_succ]; ring
      exact ⟨e, Nat.eq_of_mul_eq_mul_left (by positivity) this⟩
    rw [h4eq, hd, Nat.mul_add_div (by positivity)]
    rcases hd_even with ⟨e, rfl⟩
    omega
  · have hpow_le : 2 ^ (2 * k + 1) ≤ 2 ^ (2 * j + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hsum_lt : 4 ^ k + y₀ < 2 ^ (2 * k + 1) := by
      have : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ, ← h4eq]; ring
      omega
    exact testBit_eq_false_of_lt (lt_of_lt_of_le hsum_lt hpow_le)

/-- Any `x < 4 ^ (k + 1)` with `AllOddBitsZero x` has a next element in `evenOddBitsSet` within
distance `(2 * 4 ^ k + 1) / 3`. -/
private theorem evenOddBits_step_of_allOddZero :
    ∀ (k x : ℕ), AllOddBitsZero x → x < 4 ^ (k + 1) →
      ∃ y ∈ evenOddBitsSet, x < y ∧ y - x ≤ (2 * 4 ^ k + 1) / 3
  | 0, x, hodd, hx => by
    have hle : x ≤ 1 := by simpa using le_evenOnes_of_allOddZero 1 x hodd hx
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · exact ⟨1, one_mem_evenOddBitsSet, by decide, by decide⟩
    · exact ⟨2, by simpa using pow_two_mem_evenOddBitsSet 1, by omega, by omega⟩
  | k + 1, x, hodd, hx => by
    have hle_max := le_evenOnes_of_allOddZero (k + 2) x hodd hx
    by_cases hlt_mid : x < 4 ^ (k + 1)
    · rcases evenOddBits_step_of_allOddZero k x hodd hlt_mid with ⟨y, hy, hxy, hdiff⟩
      refine ⟨y, hy, hxy, le_trans hdiff ?_⟩
      have : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
      omega
    · have hhi : x < 2 * 4 ^ (k + 1) := by
        have : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
        omega
      by_cases htop : x - 4 ^ (k + 1) = (4 ^ (k + 1) - 1) / 3
      · refine ⟨2 * 4 ^ (k + 1), ?_, ?_, ?_⟩
        · have : 2 * 4 ^ (k + 1) = 2 ^ (2 * (k + 1) + 1) := by
            conv_rhs => rw [pow_succ, pow_mul]
            change 2 * 4 ^ (k + 1) = 4 ^ (k + 1) * 2
            ring
          rw [this]
          exact pow_two_mem_evenOddBitsSet _
        · have h1 : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ 4 (by omega)
          omega
        · rcases three_dvd_four_pow_sub_one' (k + 1) with ⟨q, hq⟩
          have h1 : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ 4 (by omega)
          omega
      · have hrem_odd := allOddBitsZero_sub_four_pow hodd (by omega) hhi
        have hrem_strict : x - 4 ^ (k + 1) < (4 ^ (k + 1) - 1) / 3 := by
          have hle := le_evenOnes_of_allOddZero (k + 1) (x - 4 ^ (k + 1)) hrem_odd (by omega)
          omega
        rcases evenBitStep (k + 1) (x - 4 ^ (k + 1)) hrem_odd hrem_strict with
          ⟨y₀, hy₀_odd, hy₀_gt, hy₀_lt, hy₀_diff⟩
        refine ⟨4 ^ (k + 1) + y₀,
          ⟨by positivity, Or.inl (allOddBitsZero_add_four_pow hy₀_odd hy₀_lt)⟩, by omega, ?_⟩
        have : 4 ^ (k + 1) + y₀ - x = y₀ - (x - 4 ^ (k + 1)) := by omega
        rw [this]
        have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
        simp only [Nat.add_sub_cancel] at hy₀_diff
        omega

private theorem gap_le_a302757_of_lt_oddOnes (n : ℕ) :
    ∀ x ∈ evenOddBitsSet, x < oddOnes (n + 1) →
      gap evenOddBitsSet x ≤ (a302757 (n + 1) : ℕ∞) := by
  intro x hxA hxlt
  have h1 := nine_mul_a302757 n
  have hgap_bound_even : (2 * 4 ^ n + 1) / 3 ≤ a302757 (n + 1) := by
    have hlin : 3 * (n + 1) ≤ 4 ^ n + 2 := by
      clear hxlt hxA x h1
      induction n with
      | zero => omega
      | succ k ihk =>
        have : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
        have : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
        omega
    omega
  rcases hxA with ⟨hxpos, hodd | heven⟩
  · have hx_lt4 : x < 4 ^ (n + 1) := by
      simp only [oddOnes] at hxlt
      have : 1 ≤ 4 ^ (n + 1) := Nat.one_le_pow _ 4 (by omega)
      omega
    rcases evenOddBits_step_of_allOddZero n x hodd hx_lt4 with ⟨y, hyA, hxy, hdiff⟩
    exact le_trans (gap_le_of_lt_mem hyA hxy) (by exact_mod_cast le_trans hdiff hgap_bound_even)
  · have hx_even : x % 2 = 0 := by
      have h := heven 0
      simp only [mul_zero, Nat.testBit_zero, decide_eq_false_iff_not] at h
      omega
    set z := x / 2
    have hxz : x = 2 * z := by omega
    have hz_odd : AllOddBitsZero z := fun k ↦ by
      rw [testBit_div_two, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      exact heven (k + 1)
    have hz_lt : z < (4 ^ (n + 1) - 1) / 3 := by
      simp only [oddOnes] at hxlt
      omega
    cases n with
    | zero =>
      simp [oddOnes] at hxlt
      omega
    | succ m =>
      have hdouble_mem : ∀ w ∈ evenOddBitsSet, 2 * w ∈ evenOddBitsSet := by
        rintro w ⟨hwpos, hwodd | hweven⟩
        · refine ⟨by omega, Or.inr fun j ↦ ?_⟩
          cases j with
          | zero => simp [Nat.testBit_zero]
          | succ j' =>
            rw [show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega, ← testBit_div_two,
                Nat.mul_div_right _ (by omega)]
            exact hwodd j'
        · refine ⟨by omega, Or.inl fun j ↦ ?_⟩
          rw [← testBit_div_two, Nat.mul_div_right _ (by omega)]
          exact hweven j
      have hz_step : ∃ y ∈ evenOddBitsSet, z < y ∧ y - z ≤ (2 * 4 ^ m + 1) / 3 := by
        by_cases hzm : z < 4 ^ (m + 1)
        · exact evenOddBits_step_of_allOddZero m z hz_odd hzm
        · have hhi : z < 2 * 4 ^ (m + 1) := by
            have : 4 ^ (m + 2) = 4 * 4 ^ (m + 1) := by ring
            omega
          have hz_sub_odd := allOddBitsZero_sub_four_pow hz_odd (by omega) hhi
          have hz_sub_lt : z - 4 ^ (m + 1) < (4 ^ (m + 1) - 1) / 3 := by
            have h4 : 4 ^ (m + 2) = 4 * 4 ^ (m + 1) := by ring
            have h1' : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ 4 (by omega)
            rcases three_dvd_four_pow_sub_one' (m + 1) with ⟨q, hq⟩
            omega
          rcases evenBitStep (m + 1) (z - 4 ^ (m + 1)) hz_sub_odd hz_sub_lt with
            ⟨y₀, hy₀_odd, hy₀_gt, hy₀_lt, hy₀_diff⟩
          refine ⟨4 ^ (m + 1) + y₀,
            ⟨by positivity, Or.inl (allOddBitsZero_add_four_pow hy₀_odd hy₀_lt)⟩, by omega, ?_⟩
          have : 4 ^ (m + 1) + y₀ - z = y₀ - (z - 4 ^ (m + 1)) := by omega
          rw [this]
          simpa using hy₀_diff
      rcases hz_step with ⟨y, hyA, hzy, hdiff⟩
      have h2diff : 2 * y - x ≤ a302757 (m + 2) := by
        have hgb : (2 * 4 ^ (m + 1) + 1) / 3 ≤ a302757 (m + 2) := hgap_bound_even
        have h4m : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
        have h1' : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
        have hcmp : 2 * ((2 * 4 ^ m + 1) / 3) ≤ (2 * 4 ^ (m + 1) + 1) / 3 := by omega
        have : 2 * y - x = 2 * (y - z) := by omega
        omega
      exact le_trans (gap_le_of_lt_mem (hdouble_mem y hyA) (by omega)) (by exact_mod_cast h2diff)

/-- Total-value formula for `A126684` (`main.tex:403`): `Total(n, evenOddBitsSet) = a302757 n`
(`1, 3, 13, 55, 225, 907, 3637, ...`, OEIS `A302757`). -/
theorem total_evenOddBitsSet (n : ℕ) :
    total n evenOddBitsSet = (a302757 n : ℕ∞) := by
  cases n with
  | zero => simp [a302757]
  | succ n =>
    induction n with
    | zero =>
      rw [total_recurrence 0 one_mem_evenOddBitsSet evenOddBitsSet_pos,
          single_recurrence 0 one_mem_evenOddBitsSet evenOddBitsSet_pos, total_zero, add_zero]
      have hgap1 : gap evenOddBitsSet 1 = (1 : ℕ∞) := by
        refine gap_eq_of_isLeast (y := 2) ⟨⟨by simpa using pow_two_mem_evenOddBitsSet 1, by omega⟩,
          ?_⟩
        rintro z ⟨_, hz⟩
        have hzgt : 1 < z := hz
        omega
      have hmin : minGapExceeding evenOddBitsSet (0 : ℕ∞) = (1 : ℕ∞) := by
        refine minGapExceeding_eq_of_isLeast ⟨⟨one_mem_evenOddBitsSet, by rw [hgap1]; decide⟩, ?_⟩
        rintro z ⟨hzA, _⟩
        exact evenOddBitsSet_pos z hzA
      simpa [a302757] using hmin
    | succ n ih =>
      rw [total_recurrence (n + 1) one_mem_evenOddBitsSet evenOddBitsSet_pos,
          single_recurrence (n + 1) one_mem_evenOddBitsSet evenOddBitsSet_pos, ih]
      have hgap_o := gap_oddOnes (k := n + 1) (by omega)
      have hgt : a302757 (n + 1) < 4 ^ (n + 1) - oddOnes (n + 1) := by
        have h9 := nine_mul_a302757 n
        have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
        have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
        simp only [oddOnes]
        omega
      have hmin : minGapExceeding evenOddBitsSet (a302757 (n + 1) : ℕ∞) =
          (oddOnes (n + 1) : ℕ∞) := by
        refine minGapExceeding_eq_of_isLeast
          ⟨⟨oddOnes_mem (by omega), by rw [hgap_o]; exact_mod_cast hgt⟩, ?_⟩
        rintro z ⟨hzA, hgapz⟩
        by_contra hlt
        exact absurd hgapz
          (not_lt_of_ge (gap_le_a302757_of_lt_oddOnes n z hzA (Nat.lt_of_not_ge hlt)))
      rw [hmin, ← Nat.cast_add, a302757_add_step n]
      rfl

theorem single_evenOddBitsSet_one : single 1 evenOddBitsSet = 1 := by
  have htot := total_recurrence 0 one_mem_evenOddBitsSet evenOddBitsSet_pos
  rw [total_evenOddBitsSet 1, total_zero, add_zero] at htot
  simpa [a302757] using htot.symm

theorem single_evenOddBitsSet (n : ℕ) :
    single (n + 2) evenOddBitsSet = ((2 * ((4 ^ (n + 1) - 1) / 3) : ℕ) : ℕ∞) := by
  have htot := total_recurrence (n + 1) one_mem_evenOddBitsSet evenOddBitsSet_pos
  rw [total_evenOddBitsSet (n + 2), total_evenOddBitsSet (n + 1)] at htot
  cases hs : single (n + 2) evenOddBitsSet with
  | top =>
    rw [hs, top_add] at htot
    exact absurd htot.symm WithTop.top_ne_coe
  | coe s =>
    rw [hs, ← Nat.cast_add] at htot
    have heq : a302757 (n + 2) = s + a302757 (n + 1) := Nat.cast_injective htot
    have hstep := a302757_add_step n
    exact_mod_cast (show s = 2 * ((4 ^ (n + 1) - 1) / 3) by omega)

end Papers.arxiv_1804_07396
