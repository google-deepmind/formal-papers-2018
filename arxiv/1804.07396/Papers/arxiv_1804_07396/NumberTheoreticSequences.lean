module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Making Change in 2048",
   arXiv:1804.07396, https://arxiv.org/abs/1804.07396. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_07396.EvenOddBits
public import Mathlib.NumberTheory.SmoothNumbers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Number-Theoretic Tile Sequences (`A000040`, `A003586`, `A005153`) and Witnesses

This module formalizes the three number-theoretic sequences from Section 5 of David Eppstein,
*"Making Change in 2048"* (`arXiv:1804.07396`), together with concrete joint non-vacuity
witnesses for the main theorems:

* `A000040` (`primesWithOne`, `main.tex:362-366`): Pillai's sequence `A066352` initial terms
  `1, 4, 27, 1354` (`total_primesWithOne_values`), failure of greedy optimality and total
  greediness (`primesWithOne_not_greedyOptimal`, `primesWithOne_not_totallyGreedy`), and
  unconditional game termination for all `n` (`primesWithOne_terminates`).
* `A003586` (`smooth3Set := Nat.smoothNumbers 4`, `main.tex:390-391`): `A296840` initial terms
  `1, 5, 23, 185, 1721, 15545, 277689` (`total_smooth3Set_values`), failure of greedy optimality
  and total greediness (`smooth3Set_not_greedyOptimal`, `smooth3Set_not_totallyGreedy`), and
  unconditional game termination for all `n` (`smooth3Set_terminates`, via Mathlib's
  `Nat.smoothNumbersUpTo_card_le`).
* `A005153` (`IsPractical` / `practicalSet`, `main.tex:99, 383-387`): exact decidable divisor-gap
  characterization (`isPractical_iff_bool`), initial terms `1, 3, 11, 191`
  (`total_practicalSet_values`), failure of greedy optimality and total greediness
  (`practicalSet_not_greedyOptimal`, `practicalSet_not_totallyGreedy`), and unconditional game
  termination for all `n` (`practicalSet_terminates`).
* Concrete joint non-vacuity witness on `recursiveStrategyPlay`
  (`nonvacuity_recursiveStrategy_2048`).
-/

public section

namespace Papers.arxiv_1804_07396

/-! ### Stepping-stone gap bound and pigeonhole unbounded-gap lemma -/

/-- Stepping-stone upper bound on gaps: if `stones` is a list of elements of `A` starting with `a`
and ending with `M` whose consecutive differences are positive and at most `B`, then every
`x` with `a ≤ x < M` satisfies `gap A x ≤ B`. -/
theorem gap_le_of_steppingStones {A : Set ℕ} {B : ℕ} :
    ∀ (stones : List ℕ),
      (∀ s ∈ stones, s ∈ A) →
      stones.IsChain (fun u v ↦ u < v ∧ v - u ≤ B) →
      ∀ {a M : ℕ}, stones.head? = some a → stones.getLast? = some M →
      ∀ x : ℕ, a ≤ x → x < M → gap A x ≤ (B : ℕ∞)
  | [], _, _, _, _, hhead, _, _, _, _ => by simp at hhead
  | [u], _, _, a, M, hhead, hlast, x, hax, hxM => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    omega
  | u :: v :: rest, hmem, hchain, a, M, hhead, hlast, x, hax, hxM => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rw [List.isChain_cons_cons] at hchain
    rcases hchain with ⟨⟨huv, hdiff⟩, hchain'⟩
    by_cases hxv : x < v
    · have hvA : v ∈ A := hmem v (by simp)
      exact le_trans (gap_le_of_lt_mem hvA hxv) (by exact_mod_cast (show v - x ≤ B by omega))
    · have hvx : v ≤ x := Nat.le_of_not_lt hxv
      have hlast' : (v :: rest).getLast? = some M := by
        simpa [List.getLast?_cons_cons] using hlast
      exact gap_le_of_steppingStones (v :: rest) (fun s hs ↦ hmem s (List.mem_cons_of_mem u hs))
        hchain' rfl hlast' x hvx hxM

/-- Helper computing `minGapExceeding A t = s` from a stepping-stone upper bound below `s` and a
lower bound on `gap A s`. -/
private theorem minGapExceeding_of_stones {A : Set ℕ} (hpos : ∀ w ∈ A, 0 < w)
    {t s : ℕ} (hsA : s ∈ A) (hgap : (t : ℕ∞) < gap A s)
    (stones : List ℕ) (hmem : ∀ u ∈ stones, u ∈ A)
    (hchain : stones.IsChain (fun u v ↦ u < v ∧ v - u ≤ t))
    (hhead : stones.head? = some 1) (hlast : stones.getLast? = some s) :
    minGapExceeding A (t : ℕ∞) = (s : ℕ∞) := by
  refine minGapExceeding_eq_of_isLeast ⟨⟨hsA, hgap⟩, fun z hz ↦ ?_⟩
  by_contra hlt
  have hzs : z < s := Nat.lt_of_not_ge hlt
  have h1z : 1 ≤ z := hpos z hz.1
  exact absurd hz.2
    (not_lt_of_ge (gap_le_of_steppingStones stones hmem hchain hhead hlast z h1z hzs))

/-- Pigeonhole unbounded-gap criterion: if `1 ∈ A` and `S` is a finset containing all elements of
`A` in `[1, N]` with `S.card * B < N`, then some `x ∈ A` has `gap A x > B`. -/
theorem exists_gap_gt_of_card_mul_lt {A : Set ℕ} (h1 : 1 ∈ A) {B N : ℕ} (S : Finset ℕ)
    (hS : ∀ x, 1 ≤ x → x ≤ N → x ∈ A → x ∈ S) (hcard : S.card * B < N) :
    ∃ x ∈ A, (B : ℕ∞) < gap A x := by
  by_contra hnone
  push Not at hnone
  have hsub : Finset.Icc 1 N ⊆ S.biUnion (fun x ↦ Finset.Ico x (x + B)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hkpos : 0 < k := by omega
    let x := largestCoin A k
    have hx_spec := (largestCoin_eq_iff_lt_gap h1 hkpos).mp (rfl : largestCoin A k = x)
    have hx1 : 1 ≤ x := le_largestCoin h1 hk.1
    have hxS : x ∈ S := hS x hx1 (le_trans hx_spec.2.1 hk.2) hx_spec.1
    have hgapx : gap A x ≤ (B : ℕ∞) := hnone x hx_spec.1
    have hdiff : ((k - x : ℕ) : ℕ∞) < (B : ℕ∞) := lt_of_lt_of_le hx_spec.2.2 hgapx
    have hdiff' : k - x < B := by exact_mod_cast hdiff
    refine Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_Ico.mpr ⟨hx_spec.2.1, ?_⟩⟩
    omega
  have hle := Finset.card_le_card hsub
  have hbi : (S.biUnion (fun x ↦ Finset.Ico x (x + B))).card ≤
      ∑ x ∈ S, (Finset.Ico x (x + B)).card := Finset.card_biUnion_le
  have hsum : ∑ x ∈ S, (Finset.Ico x (x + B)).card = S.card * B := by
    simp only [Nat.card_Ico, Nat.add_sub_cancel_left, Finset.sum_const, smul_eq_mul]
  have hIcc : (Finset.Icc 1 N).card = N := by simp
  omega

/-! ### `A000040`: Primes plus `1` (`main.tex:362-366`, Pillai's sequence `A066352`) -/

private def smallPrimes31 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isPrimeOrOneSmall (n : ℕ) : Bool :=
  n == 1 || (decide (2 ≤ n) && smallPrimes31.all (fun p ↦ decide (n ≤ p) || decide (n % p ≠ 0)))

private theorem mem_primesWithOne_of_isPrimeOrOneSmall {n : ℕ} (hn : n ≤ 1368)
    (h : isPrimeOrOneSmall n = true) : n ∈ primesWithOne := by
  rw [mem_primesWithOne]
  simp only [isPrimeOrOneSmall, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at h
  rcases h with rfl | ⟨hn2, hall⟩
  · exact Or.inl rfl
  · right
    rw [Nat.prime_def_minFac]
    refine ⟨hn2, ?_⟩
    by_contra hne
    have hfac_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) hne
    have hfac_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) (by
      intro hp; exact hne hp.minFac_eq)
    have hfac_le : n.minFac ≤ 36 := by nlinarith
    have hfac_p : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmem : n.minFac ∈ smallPrimes31 := by
      set q := n.minFac
      have hq2 : 2 ≤ q := hfac_p.two_le
      interval_cases q
      all_goals first
        | (simp [smallPrimes31]; done)
        | exact absurd hfac_p (by norm_num)
    have hcheck := hall n.minFac hmem
    rcases hcheck with hle | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

/-- Verified stepping stones from `1` to `1327` in `primesWithOne` with gaps `≤ 27`. -/
private def primeStones1327 : List ℕ :=
  [1, 23, 47, 73, 97, 113, 139, 163, 181, 199, 223, 241, 263, 283, 307, 331, 353, 379, 401, 421,
   443, 467, 491, 509, 523, 547, 571, 593, 619, 643, 661, 683, 709, 733, 757, 773, 797, 823, 839,
   863, 887, 911, 937, 953, 977, 997, 1021, 1039, 1063, 1087, 1109, 1129, 1153, 1171, 1193, 1217,
   1237, 1259, 1283, 1307, 1327]

private def checkChainBool (B : ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b ∧ b - a ≤ B) && checkChainBool B (b :: rest)

private theorem isChain_of_checkChainBool {B : ℕ} :
    ∀ {l : List ℕ}, checkChainBool B l = true → l.IsChain (fun u v ↦ u < v ∧ v - u ≤ B)
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: rest, h => by
    simp only [checkChainBool, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.isChain_cons_cons]
    exact ⟨h.1, isChain_of_checkChainBool h.2⟩

/-- Initial terms of Pillai's sequence `A066352` (`main.tex:364`): for `A = primesWithOne`
(`A000040` with `1`), `Total(n, A)` for `n = 1, 2, 3, 4` equals `1, 4, 27, 1354` (with
`Single(n, A) = 1, 3, 23, 1327`). -/
theorem total_primesWithOne_values :
    total 1 primesWithOne = 1 ∧
    total 2 primesWithOne = 4 ∧
    total 3 primesWithOne = 27 ∧
    total 4 primesWithOne = 1354 := by
  have h1 := one_mem_primesWithOne
  have hpos := primesWithOne_pos
  have hmem_small : ∀ n ≤ 1368, isPrimeOrOneSmall n = true → n ∈ primesWithOne :=
    fun _ hn h ↦ mem_primesWithOne_of_isPrimeOrOneSmall hn h
  have hnot_prime_of_dvd : ∀ n p : ℕ, 1 < p → p < n → p ∣ n → n ∉ primesWithOne := by
    intro n p hp1 hpn hdvd hmem
    rcases mem_primesWithOne.mp hmem with rfl | hp
    · omega
    · rcases hp.eq_one_or_self_of_dvd p hdvd with h1' | hEq <;> omega
  -- `n = 1`: `single 1 = 1`, `total 1 = 1`.
  have htot1 : total 1 primesWithOne = 1 := by
    rw [total_recurrence 0 h1 hpos, single_recurrence 0 h1 hpos, total_zero, add_zero]
    have hgap1 : gap primesWithOne 1 = 1 := by
      refine gap_eq_of_isLeast (y := 2) ⟨⟨hmem_small 2 (by omega) (by decide), by omega⟩,
        fun z hz ↦ by have := hz.2; omega⟩
    exact minGapExceeding_of_stones hpos h1 (by rw [hgap1]; decide) [1]
      (fun u hu ↦ by simp only [List.mem_singleton] at hu; exact hu ▸ h1) (by simp) rfl rfl
  -- `n = 2`: `single 2 = 3`, `total 2 = 4`.
  have htot2 : total 2 primesWithOne = 4 := by
    rw [total_recurrence 1 h1 hpos, single_recurrence 1 h1 hpos, htot1]
    have hgap3 : gap primesWithOne 3 = 2 := by
      refine gap_eq_of_isLeast (y := 5) ⟨⟨hmem_small 5 (by omega) (by decide), by omega⟩, ?_⟩
      rintro z ⟨hzA, hz3⟩
      by_contra hlt
      have hz4 : z = 4 := by omega
      exact hnot_prime_of_dvd 4 2 (by omega) (by omega) (by decide) (hz4 ▸ hzA)
    have hmin2 : minGapExceeding primesWithOne (1 : ℕ∞) = 3 :=
      minGapExceeding_of_stones hpos (hmem_small 3 (by omega) (by decide))
        (by rw [hgap3]; decide) [1, 2, 3]
        (fun u hu ↦ by
          have hall : ([1, 2, 3] : List ℕ).all (fun k ↦ decide (k ≤ 1368) && isPrimeOrOneSmall k) =
              true := by decide
          have hk := List.all_eq_true.mp hall u hu
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          exact hmem_small u hk.1 hk.2)
        (isChain_of_checkChainBool (by decide)) rfl rfl
    rw [hmin2]
    rfl
  -- `n = 3`: `single 3 = 23`, `total 3 = 27`.
  have htot3 : total 3 primesWithOne = 27 := by
    rw [total_recurrence 2 h1 hpos, single_recurrence 2 h1 hpos, htot2]
    have hgap23 : gap primesWithOne 23 = 6 := by
      refine gap_eq_of_isLeast (y := 29) ⟨⟨hmem_small 29 (by omega) (by decide), by omega⟩, ?_⟩
      rintro z ⟨hzA, hz23⟩
      by_contra hlt
      have hlt29 : z < 29 := Nat.lt_of_not_ge hlt
      interval_cases z
      · exact hnot_prime_of_dvd 24 2 (by omega) (by omega) (by decide) hzA
      · exact hnot_prime_of_dvd 25 5 (by omega) (by omega) (by decide) hzA
      · exact hnot_prime_of_dvd 26 2 (by omega) (by omega) (by decide) hzA
      · exact hnot_prime_of_dvd 27 3 (by omega) (by omega) (by decide) hzA
      · exact hnot_prime_of_dvd 28 2 (by omega) (by omega) (by decide) hzA
    have hmin3 : minGapExceeding primesWithOne (4 : ℕ∞) = 23 :=
      minGapExceeding_of_stones hpos (hmem_small 23 (by omega) (by decide))
        (by rw [hgap23]; decide) [1, 5, 7, 11, 13, 17, 19, 23]
        (fun u hu ↦ by
          have hall : ([1, 5, 7, 11, 13, 17, 19, 23] : List ℕ).all
              (fun k ↦ decide (k ≤ 1368) && isPrimeOrOneSmall k) = true := by decide
          have hk := List.all_eq_true.mp hall u hu
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          exact hmem_small u hk.1 hk.2)
        (isChain_of_checkChainBool (by decide)) rfl rfl
    rw [hmin3]
    rfl
  -- `n = 4`: `single 4 = 1327`, `total 4 = 1354`.
  have htot4 : total 4 primesWithOne = 1354 := by
    rw [total_recurrence 3 h1 hpos, single_recurrence 3 h1 hpos, htot3]
    have hgap1327 : gap primesWithOne 1327 = 34 := by
      refine gap_eq_of_isLeast (y := 1361) ⟨⟨hmem_small 1361 (by omega) (by decide), by omega⟩, ?_⟩
      rintro z ⟨hzA, hzgt⟩
      by_contra hlt
      have hzlt : z < 1361 := Nat.lt_of_not_ge hlt
      have hcomp_all : (List.range 33).all
          (fun i ↦ smallPrimes31.any (fun p ↦ decide ((1328 + i) % p = 0))) = true := by decide
      have hidx : z - 1328 ∈ List.range 33 := List.mem_range.mpr (by omega)
      have hsome := List.any_eq_true.mp (List.all_eq_true.mp hcomp_all (z - 1328) hidx)
      rcases hsome with ⟨p, hp_mem, hdiv⟩
      rw [decide_eq_true_eq, show 1328 + (z - 1328) = z by omega] at hdiv
      have hp_range : (smallPrimes31.all (fun q ↦ decide (1 < q ∧ q < 1328))) = true := by decide
      have hp_b := decide_eq_true_eq.mp (List.all_eq_true.mp hp_range p hp_mem)
      exact hnot_prime_of_dvd z p hp_b.1 (by omega) (Nat.dvd_of_mod_eq_zero hdiv) hzA
    have hmin4 : minGapExceeding primesWithOne (27 : ℕ∞) = 1327 :=
      minGapExceeding_of_stones hpos (hmem_small 1327 (by omega) (by decide))
        (by rw [hgap1327]; decide) primeStones1327
        (fun u hu ↦ by
          have hall : primeStones1327.all
              (fun k ↦ decide (k ≤ 1368) && isPrimeOrOneSmall k) = true := by decide
          have hk := List.all_eq_true.mp hall u hu
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          exact hmem_small u hk.1 hk.2)
        (isChain_of_checkChainBool (by decide)) rfl rfl
    rw [hmin4]
    rfl
  exact ⟨htot1, htot2, htot3, htot4⟩

/-- `A000040` (`primesWithOne`) is not totally greedy (`main.tex:363`): on the prefix up to `13`,
greedy change-making for `22` uses three coins `[13, 7, 2]`, while `[11, 11]` uses two coins. -/
theorem primesWithOne_not_totallyGreedy : ¬ IsTotallyGreedy primesWithOne := by
  intro htg
  rw [isTotallyGreedy_iff] at htg
  have hgo := htg 13 (by omega)
  rw [isGreedyOptimal_iff] at hgo
  set P : Set ℕ := {c ∈ primesWithOne | c ≤ 13}
  have h1P : 1 ∈ P := ⟨one_mem_primesWithOne, by omega⟩
  have h2P : 2 ∈ P := ⟨mem_primesWithOne.mpr (Or.inr (by norm_num)), by omega⟩
  have h7P : 7 ∈ P := ⟨mem_primesWithOne.mpr (Or.inr (by norm_num)), by omega⟩
  have h11P : 11 ∈ P := ⟨mem_primesWithOne.mpr (Or.inr (by norm_num)), by omega⟩
  have h13P : 13 ∈ P := ⟨mem_primesWithOne.mpr (Or.inr (by norm_num)), by omega⟩
  have hlc22 : largestCoin P 22 = 13 := largestCoin_eq_of_isGreatest
    ⟨⟨h13P, by omega⟩, fun z hz ↦ hz.1.2⟩
  have hlc9 : largestCoin P 9 = 7 := largestCoin_eq_of_isGreatest
    ⟨⟨h7P, by omega⟩, fun z hz ↦ by
      by_contra hgt
      have : z = 8 ∨ z = 9 := by have := hz.2; omega
      rcases this with rfl | rfl
      · rcases mem_primesWithOne.mp hz.1.1 with h | hp
        · omega
        · norm_num at hp
      · rcases mem_primesWithOne.mp hz.1.1 with h | hp
        · omega
        · norm_num at hp⟩
  have hlc2 : largestCoin P 2 = 2 := largestCoin_eq_self h2P
  have hlist : greedyCoinList P 22 = [13, 7, 2] := by
    rw [greedyCoinList_of_pos h1P (by omega), hlc22,
        show 22 - 13 = 9 from rfl, greedyCoinList_of_pos h1P (by omega), hlc9,
        show 9 - 7 = 2 from rfl, greedyCoinList_of_pos h1P (by omega), hlc2,
        Nat.sub_self, greedyCoinList_zero]
  have hopt : optimalCount P 22 ≤ 2 :=
    optimalCount_le_of_rep (l := [11, 11])
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> exact h11P)
      (by decide)
  have h22 := hgo 22
  rw [greedyCount_eq_length, hlist] at h22
  rw [h22] at hopt
  have : 3 ≤ 2 := by exact_mod_cast hopt
  omega

/-- Greedy change-making is not optimal on the full set `primesWithOne` (`A000040`): for `122`,
greedy uses `[113, 7, 2]` (3 coins) while `[109, 13]` uses 2 coins. -/
theorem primesWithOne_not_greedyOptimal : ¬ IsGreedyOptimal primesWithOne := by
  intro hgo
  rw [isGreedyOptimal_iff] at hgo
  have h2 : 2 ∈ primesWithOne := mem_primesWithOne.mpr (Or.inr (by norm_num))
  have h7 : 7 ∈ primesWithOne := mem_primesWithOne.mpr (Or.inr (by norm_num))
  have h13 : 13 ∈ primesWithOne := mem_primesWithOne.mpr (Or.inr (by norm_num))
  have h109 : 109 ∈ primesWithOne := mem_primesWithOne.mpr (Or.inr (by norm_num))
  have h113 : 113 ∈ primesWithOne := mem_primesWithOne.mpr (Or.inr (by norm_num))
  have hlc122 : largestCoin primesWithOne 122 = 113 := largestCoin_eq_of_isGreatest
    ⟨⟨h113, by omega⟩, fun z hz ↦ by
      by_contra hgt
      have hlo : 114 ≤ z := by omega
      have hhi : z ≤ 122 := hz.2
      interval_cases z <;>
        (rcases mem_primesWithOne.mp hz.1 with h | hp <;> first | omega | norm_num at hp)⟩
  have hlc9 : largestCoin primesWithOne 9 = 7 := largestCoin_eq_of_isGreatest
    ⟨⟨h7, by omega⟩, fun z hz ↦ by
      by_contra hgt
      have hlo : 8 ≤ z := by omega
      have hhi : z ≤ 9 := hz.2
      interval_cases z <;>
        (rcases mem_primesWithOne.mp hz.1 with h | hp <;> first | omega | norm_num at hp)⟩
  have hlc2 : largestCoin primesWithOne 2 = 2 := largestCoin_eq_self h2
  have hlist : greedyCoinList primesWithOne 122 = [113, 7, 2] := by
    rw [greedyCoinList_of_pos one_mem_primesWithOne (by omega), hlc122,
        show 122 - 113 = 9 from rfl, greedyCoinList_of_pos one_mem_primesWithOne (by omega), hlc9,
        show 9 - 7 = 2 from rfl, greedyCoinList_of_pos one_mem_primesWithOne (by omega), hlc2,
        Nat.sub_self, greedyCoinList_zero]
  have hopt : optimalCount primesWithOne 122 ≤ 2 :=
    optimalCount_le_of_rep (l := [109, 13])
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact h109
        · exact h13)
      (by decide)
  have h122 := hgo 122
  rw [greedyCount_eq_length, hlist] at h122
  rw [h122] at hopt
  have : 3 ≤ 2 := by exact_mod_cast hopt
  omega

/-- Unconditional termination for `primesWithOne` (`A000040`): prime gaps are unbounded via
`(B + 2)! + 2, ..., (B + 2)! + (B + 2)`, so `Single(n, primesWithOne)` and
`Total(n, primesWithOne)` are finite for every `n`. -/
theorem primesWithOne_terminates :
    ∀ n : ℕ, single n primesWithOne < ⊤ ∧ total n primesWithOne < ⊤ := by
  rw [finite_iff_unbounded_gaps one_mem_primesWithOne primesWithOne_pos]
  intro B
  let M := (B + 2).factorial
  have hM_ge : 2 ≤ M := by
    have : 2 = (2 : ℕ).factorial := by decide
    rw [this]
    exact Nat.factorial_le (by omega)
  let x := largestCoin primesWithOne (M + 1)
  have hx_gr := largestCoin_isGreatest one_mem_primesWithOne (show 0 < M + 1 by omega)
  have hxA : x ∈ primesWithOne := hx_gr.1.1
  have hx_le : x ≤ M + 1 := hx_gr.1.2
  refine ⟨x, hxA, ?_⟩
  rw [← add_lt_nextElem_iff_lt_gap, lt_nextElem_iff]
  intro z hzA hxz
  have hz_gt : M + 1 < z := by
    by_contra hle
    exact absurd (hx_gr.2 ⟨hzA, Nat.le_of_not_lt hle⟩) (not_le_of_gt hxz)
  by_contra hle
  have hz_le : z ≤ x + B := Nat.le_of_not_lt hle
  have hge2 : 2 ≤ z - M := by omega
  have hleB2 : z - M ≤ B + 2 := by omega
  have hdvd_fac : z - M ∣ M := Nat.dvd_factorial (by omega) hleB2
  have hdvd_z : z - M ∣ z := by
    have hsum : M + (z - M) = z := by omega
    have hdiv := dvd_add hdvd_fac (dvd_refl (z - M))
    rwa [hsum] at hdiv
  rcases mem_primesWithOne.mp hzA with rfl | hz_prime
  · omega
  · rcases hz_prime.eq_one_or_self_of_dvd (z - M) hdvd_z with h1' | hEq <;> omega

/-! ### `A003586`: `3`-smooth numbers (`main.tex:390-391`, OEIS `A296840`) -/

/-- The set of `3`-smooth numbers (`1, 2, 3, 4, 6, 8, 9, ...`, OEIS `A003586`), defined directly
via Mathlib's `Nat.smoothNumbers 4`. -/
abbrev smooth3Set : Set ℕ := Nat.smoothNumbers 4

theorem mem_smooth3Set_iff {n : ℕ} :
    n ∈ smooth3Set ↔ ∃ a b : ℕ, n = 2 ^ a * 3 ^ b := by
  constructor
  · intro hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hne0 : n ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers hn
      by_cases hn1 : n = 1
      · exact ⟨0, 0, by simp [hn1]⟩
      · have hmin_p : n.minFac.Prime := Nat.minFac_prime hn1
        have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
        have hmin_lt : n.minFac < 4 := (Nat.mem_smoothNumbers'.mp hn) n.minFac hmin_p hmin_dvd
        have hmin_ge : 2 ≤ n.minFac := hmin_p.two_le
        have hcases : n.minFac = 2 ∨ n.minFac = 3 := by omega
        rcases hmin_dvd with ⟨k, hk⟩
        have hk_lt : k < n := by
          have hkpos : 0 < k := by
            by_contra h0
            have hk0 : k = 0 := by omega
            rw [hk0, mul_zero] at hk
            exact hne0 hk
          nlinarith
        have hk_mem : k ∈ smooth3Set := Nat.mem_smoothNumbers_of_dvd hn ⟨n.minFac, by linarith⟩
        rcases ih k hk_lt hk_mem with ⟨a, b, rfl⟩
        rcases hcases with h2 | h3
        · refine ⟨a + 1, b, ?_⟩
          rw [hk, h2]; ring
        · refine ⟨a, b + 1, ?_⟩
          rw [hk, h3]; ring
  · rintro ⟨a, b, rfl⟩
    rw [Nat.mem_smoothNumbers']
    intro p hp hdvd
    rcases hp.dvd_mul.mp hdvd with h2 | h3
    · have h2' : p ∣ 2 := hp.dvd_of_dvd_pow h2
      have : p ≤ 2 := Nat.le_of_dvd (by omega) h2'
      omega
    · have h3' : p ∣ 3 := hp.dvd_of_dvd_pow h3
      have : p ≤ 3 := Nat.le_of_dvd (by omega) h3'
      omega

theorem one_mem_smooth3Set : 1 ∈ smooth3Set :=
  mem_smooth3Set_iff.mpr ⟨0, 0, by simp⟩

theorem smooth3Set_pos : ∀ w ∈ smooth3Set, 0 < w := fun _ hw ↦
  Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hw)

/-- Helper verifying that no `3`-smooth number lies strictly between `lo` and `hi`
(for `hi ≤ 280000`). -/
private theorem no_smooth3_between {lo hi : ℕ} (hhi : hi ≤ 280000)
    (hcheck : (List.range 19).all (fun a ↦ (List.range 12).all
      (fun b ↦ decide (¬ (lo < 2 ^ a * 3 ^ b ∧ 2 ^ a * 3 ^ b < hi)))) = true) :
    ∀ z ∈ smooth3Set, lo < z → hi ≤ z := by
  intro z hz hlo
  by_contra hlt
  have hzlt : z < hi := Nat.lt_of_not_ge hlt
  rcases mem_smooth3Set_iff.mp hz with ⟨a, b, rfl⟩
  have ha : a < 19 := by
    by_contra hge
    have hpow : 2 ^ 19 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
    have h3 : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by omega)
    have : 2 ^ 19 = 524288 := by decide
    nlinarith
  have hb : b < 12 := by
    by_contra hge
    have hpow : 3 ^ 12 ≤ 3 ^ b := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
    have : 3 ^ 12 = 531441 := by decide
    nlinarith
  have hc1 := List.all_eq_true.mp hcheck a (List.mem_range.mpr ha)
  have hc2 := decide_eq_true_eq.mp (List.all_eq_true.mp hc1 b (List.mem_range.mpr hb))
  exact hc2 ⟨hlo, hzlt⟩

private theorem smooth3_gap_step {t s nxt a b a' b' : ℕ}
    (hs : s = 2 ^ a * 3 ^ b) (hnxt : nxt = 2 ^ a' * 3 ^ b') (hhi : nxt ≤ 280000)
    (hslt : s < nxt) (hgt : t < nxt - s)
    (hno : (List.range 19).all (fun i ↦ (List.range 12).all
      (fun j ↦ decide (¬ (s < 2 ^ i * 3 ^ j ∧ 2 ^ i * 3 ^ j < nxt)))) = true)
    (pairs : List (ℕ × ℕ))
    (hchain : checkChainBool t (pairs.map fun p ↦ 2 ^ p.1 * 3 ^ p.2) = true)
    (hhead : (pairs.map fun p ↦ 2 ^ p.1 * 3 ^ p.2).head? = some 1)
    (hlast : (pairs.map fun p ↦ 2 ^ p.1 * 3 ^ p.2).getLast? = some s) :
    minGapExceeding smooth3Set (t : ℕ∞) = (s : ℕ∞) := by
  have hsA : s ∈ smooth3Set := mem_smooth3Set_iff.mpr ⟨a, b, hs⟩
  have hnxtA : nxt ∈ smooth3Set := mem_smooth3Set_iff.mpr ⟨a', b', hnxt⟩
  have hgap : gap smooth3Set s = ((nxt - s : ℕ) : ℕ∞) :=
    gap_eq_of_isLeast ⟨⟨hnxtA, hslt⟩, fun z hz ↦ no_smooth3_between hhi hno z hz.1 hz.2⟩
  refine minGapExceeding_of_stones smooth3Set_pos hsA (by rw [hgap]; exact_mod_cast hgt)
    (pairs.map fun p ↦ 2 ^ p.1 * 3 ^ p.2) ?_ (isChain_of_checkChainBool hchain) hhead hlast
  intro u hu
  rcases List.mem_map.mp hu with ⟨⟨i, j⟩, _, rfl⟩
  exact mem_smooth3Set_iff.mpr ⟨i, j, rfl⟩

/-- Initial 7 terms of OEIS `A296840` (`main.tex:391`): for `A = smooth3Set` (`A003586`),
`Total(n, A)` for `n = 1, ..., 7` equals `1, 5, 23, 185, 1721, 15545, 277689`. -/
theorem total_smooth3Set_values :
    total 1 smooth3Set = 1 ∧
    total 2 smooth3Set = 5 ∧
    total 3 smooth3Set = 23 ∧
    total 4 smooth3Set = 185 ∧
    total 5 smooth3Set = 1721 ∧
    total 6 smooth3Set = 15545 ∧
    total 7 smooth3Set = 277689 := by
  have h1 := one_mem_smooth3Set
  have hpos := smooth3Set_pos
  have htot1 : total 1 smooth3Set = 1 := by
    rw [total_recurrence 0 h1 hpos, single_recurrence 0 h1 hpos, total_zero, add_zero]
    exact smooth3_gap_step (a := 0) (b := 0) (a' := 1) (b' := 0) (s := 1) (nxt := 2)
      rfl rfl (by omega) (by omega) (by omega) (by decide) [(0, 0)] (by decide) rfl rfl
  have htot2 : total 2 smooth3Set = 5 := by
    rw [total_recurrence 1 h1 hpos, single_recurrence 1 h1 hpos, htot1]
    have hm := smooth3_gap_step (t := 1) (a := 2) (b := 0) (a' := 1) (b' := 1) (s := 4) (nxt := 6)
      rfl rfl (by omega) (by omega) (by omega) (by decide) [(0, 0), (1, 0), (0, 1), (2, 0)]
      (by decide) rfl rfl
    simp only [Nat.cast_one, Nat.cast_ofNat] at hm
    rw [hm]; rfl
  have htot3 : total 3 smooth3Set = 23 := by
    rw [total_recurrence 2 h1 hpos, single_recurrence 2 h1 hpos, htot2]
    have hm := smooth3_gap_step (t := 5) (a := 1) (b := 2) (a' := 3) (b' := 1)
      (s := 18) (nxt := 24) rfl rfl (by omega) (by omega) (by omega) (by decide)
      [(0, 0), (1, 1), (0, 2), (2, 1), (4, 0), (1, 2)] (by decide) rfl rfl
    simp only [Nat.cast_ofNat] at hm
    rw [hm]; rfl
  have htot4 : total 4 smooth3Set = 185 := by
    rw [total_recurrence 3 h1 hpos, single_recurrence 3 h1 hpos, htot3]
    have hm := smooth3_gap_step (t := 23) (a := 1) (b := 4) (a' := 6) (b' := 1)
      (s := 162) (nxt := 192) rfl rfl (by omega) (by omega) (by omega) (by decide)
      [(0, 0), (3, 1), (2, 2), (1, 3), (3, 2), (0, 4), (5, 1), (2, 3), (7, 0), (4, 2), (1, 4)]
      (by decide) rfl rfl
    simp only [Nat.cast_ofNat] at hm
    rw [hm]; rfl
  have htot5 : total 5 smooth3Set = 1721 := by
    rw [total_recurrence 4 h1 hpos, single_recurrence 4 h1 hpos, htot4]
    have hm := smooth3_gap_step (t := 185) (a := 9) (b := 1) (a' := 6) (b' := 3)
      (s := 1536) (nxt := 1728) rfl rfl (by omega) (by omega) (by omega) (by decide)
      [(0, 0), (1, 4), (2, 4), (1, 5), (3, 4), (8, 1), (5, 3), (10, 0), (7, 2), (4, 4), (1, 6),
       (9, 1)]
      (by decide) rfl rfl
    simp only [Nat.cast_ofNat] at hm
    rw [hm]; rfl
  have htot6 : total 6 smooth3Set = 15545 := by
    rw [total_recurrence 5 h1 hpos, single_recurrence 5 h1 hpos, htot5]
    have hm := smooth3_gap_step (t := 1721) (a := 9) (b := 3) (a' := 6) (b' := 5)
      (s := 13824) (nxt := 15552) rfl rfl (by omega) (by omega) (by omega) (by decide)
      [(0, 0), (9, 1), (10, 1), (9, 2), (11, 1), (5, 5), (10, 2), (7, 4), (4, 6), (1, 8), (9, 3)]
      (by decide) rfl rfl
    simp only [Nat.cast_ofNat] at hm
    rw [hm]; rfl
  have htot7 : total 7 smooth3Set = 277689 := by
    rw [total_recurrence 6 h1 hpos, single_recurrence 6 h1 hpos, htot6]
    have hm := smooth3_gap_step (t := 15545) (a := 18) (b := 0) (a' := 7) (b' := 7)
      (s := 262144) (nxt := 279936) rfl rfl (by omega) (by omega) (by omega) (by decide)
      [(0, 0), (9, 3), (10, 3), (9, 4), (11, 3), (5, 7), (10, 4), (15, 1), (12, 3), (9, 5),
       (17, 0), (6, 7), (14, 2), (3, 9), (11, 4), (0, 11), (8, 6), (16, 1), (5, 8), (13, 3),
       (2, 10), (10, 5), (18, 0)]
      (by decide) rfl rfl
    simp only [Nat.cast_ofNat] at hm
    rw [hm]; rfl
  exact ⟨htot1, htot2, htot3, htot4, htot5, htot6, htot7⟩

/-- `A003586` (`3`-smooth numbers) is not totally greedy (`main.tex:391`): on the prefix up to
`9`, greedy change-making for `14` uses three coins `[9, 4, 1]`, while `[8, 6]` uses two coins. -/
theorem smooth3Set_not_totallyGreedy : ¬ IsTotallyGreedy smooth3Set := by
  intro htg
  rw [isTotallyGreedy_iff] at htg
  have hgo := htg 9 (by omega)
  rw [isGreedyOptimal_iff] at hgo
  set P : Set ℕ := {c ∈ smooth3Set | c ≤ 9}
  have h1P : 1 ∈ P := ⟨one_mem_smooth3Set, by omega⟩
  have h4P : 4 ∈ P := ⟨mem_smooth3Set_iff.mpr ⟨2, 0, by decide⟩, by omega⟩
  have h6P : 6 ∈ P := ⟨mem_smooth3Set_iff.mpr ⟨1, 1, by decide⟩, by omega⟩
  have h8P : 8 ∈ P := ⟨mem_smooth3Set_iff.mpr ⟨3, 0, by decide⟩, by omega⟩
  have h9P : 9 ∈ P := ⟨mem_smooth3Set_iff.mpr ⟨0, 2, by decide⟩, by omega⟩
  have hlc14 : largestCoin P 14 = 9 := largestCoin_eq_of_isGreatest
    ⟨⟨h9P, by omega⟩, fun z hz ↦ hz.1.2⟩
  have hlc5 : largestCoin P 5 = 4 := largestCoin_eq_of_isGreatest
    ⟨⟨h4P, by omega⟩, fun z hz ↦ by
      by_contra hgt
      have hz5 : z = 5 := by have := hz.2; omega
      have h5 : 5 ∈ smooth3Set := hz5 ▸ hz.1.1
      have hlt4 := (Nat.mem_smoothNumbers'.mp h5) 5 (by norm_num) (dvd_refl 5)
      omega⟩
  have hlc1 : largestCoin P 1 = 1 := largestCoin_eq_self h1P
  have hlist : greedyCoinList P 14 = [9, 4, 1] := by
    rw [greedyCoinList_of_pos h1P (by omega), hlc14,
        show 14 - 9 = 5 from rfl, greedyCoinList_of_pos h1P (by omega), hlc5,
        show 5 - 4 = 1 from rfl, greedyCoinList_of_pos h1P (by omega), hlc1,
        Nat.sub_self, greedyCoinList_zero]
  have hopt : optimalCount P 14 ≤ 2 :=
    optimalCount_le_of_rep (l := [8, 6])
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact h8P
        · exact h6P)
      (by decide)
  have h14 := hgo 14
  rw [greedyCount_eq_length, hlist] at h14
  rw [h14] at hopt
  have : 3 ≤ 2 := by exact_mod_cast hopt
  omega

/-- Greedy change-making is not optimal on the full set `smooth3Set` (`main.tex:96`): for `41`,
greedy uses `[36, 4, 1]` (3 coins) while `[32, 9]` uses 2 coins. -/
theorem smooth3Set_not_greedyOptimal : ¬ IsGreedyOptimal smooth3Set := by
  intro hgo
  rw [isGreedyOptimal_iff] at hgo
  have h4 : 4 ∈ smooth3Set := mem_smooth3Set_iff.mpr ⟨2, 0, by decide⟩
  have h9 : 9 ∈ smooth3Set := mem_smooth3Set_iff.mpr ⟨0, 2, by decide⟩
  have h32 : 32 ∈ smooth3Set := mem_smooth3Set_iff.mpr ⟨5, 0, by decide⟩
  have h36 : 36 ∈ smooth3Set := mem_smooth3Set_iff.mpr ⟨2, 2, by decide⟩
  have hlc41 : largestCoin smooth3Set 41 = 36 := largestCoin_eq_of_isGreatest
    ⟨⟨h36, by omega⟩, fun z hz ↦ by
      by_contra hgt
      have hlo : 37 ≤ z := by omega
      have hhi : z ≤ 41 := hz.2
      interval_cases z
      · have := (Nat.mem_smoothNumbers'.mp hz.1) 37 (by norm_num) (by decide); omega
      · have := (Nat.mem_smoothNumbers'.mp hz.1) 19 (by norm_num) (by decide); omega
      · have := (Nat.mem_smoothNumbers'.mp hz.1) 13 (by norm_num) (by decide); omega
      · have := (Nat.mem_smoothNumbers'.mp hz.1) 5 (by norm_num) (by decide); omega
      · have := (Nat.mem_smoothNumbers'.mp hz.1) 41 (by norm_num) (by decide); omega⟩
  have hlc5 : largestCoin smooth3Set 5 = 4 := largestCoin_eq_of_isGreatest
    ⟨⟨h4, by omega⟩, fun z hz ↦ by
      by_contra hgt
      have hz5 : z = 5 := by have := hz.2; omega
      have h5 : 5 ∈ smooth3Set := hz5 ▸ hz.1
      have := (Nat.mem_smoothNumbers'.mp h5) 5 (by norm_num) (dvd_refl 5)
      omega⟩
  have hlc1 : largestCoin smooth3Set 1 = 1 := largestCoin_eq_self one_mem_smooth3Set
  have hlist : greedyCoinList smooth3Set 41 = [36, 4, 1] := by
    rw [greedyCoinList_of_pos one_mem_smooth3Set (by omega), hlc41,
        show 41 - 36 = 5 from rfl, greedyCoinList_of_pos one_mem_smooth3Set (by omega), hlc5,
        show 5 - 4 = 1 from rfl, greedyCoinList_of_pos one_mem_smooth3Set (by omega), hlc1,
        Nat.sub_self, greedyCoinList_zero]
  have hopt : optimalCount smooth3Set 41 ≤ 2 :=
    optimalCount_le_of_rep (l := [32, 9])
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact h32
        · exact h9)
      (by decide)
  have h41 := hgo 41
  rw [greedyCount_eq_length, hlist] at h41
  rw [h41] at hopt
  have : 3 ≤ 2 := by exact_mod_cast hopt
  omega

/-- Unconditional termination for `smooth3Set` (`A003586`): by Mathlib's
`Nat.smoothNumbersUpTo_card_le`, `3`-smooth numbers have density `O(N^{-1/2})`, hence unbounded
gaps, so `Single(n, smooth3Set)` and `Total(n, smooth3Set)` are finite for all `n`. -/
theorem smooth3Set_terminates :
    ∀ n : ℕ, single n smooth3Set < ⊤ ∧ total n smooth3Set < ⊤ := by
  rw [finite_iff_unbounded_gaps one_mem_smooth3Set smooth3Set_pos]
  intro B
  let M := 4 * (B + 1) + 1
  let N := M * M
  have hpb : (4 : ℕ).primesBelow.card = 2 := by decide
  have hmathlib : (Nat.smoothNumbersUpTo N 4).card ≤ 4 * M := by
    have h := Nat.smoothNumbersUpTo_card_le N 4
    rw [hpb, Nat.sqrt_eq] at h
    simpa using h
  have hstrict : (Nat.smoothNumbersUpTo N 4).card * (B + 1) < N := by
    have hmul : (4 * M) * (B + 1) < M * M := by
      have : 4 * (B + 1) < M := by omega
      nlinarith
    exact lt_of_le_of_lt (Nat.mul_le_mul_right (B + 1) hmathlib) hmul
  rcases exists_gap_gt_of_card_mul_lt one_mem_smooth3Set (B := B + 1) (N := N)
      (Nat.smoothNumbersUpTo N 4) (fun x _ hxN hxA ↦ Nat.mem_smoothNumbersUpTo.mpr ⟨hxN, hxA⟩)
      hstrict with ⟨x, hxA, hgap⟩
  exact ⟨x, hxA, lt_of_le_of_lt (by exact_mod_cast (show B ≤ B + 1 by omega)) hgap⟩

/-! ### `A005153`: Practical numbers (`main.tex:59-61, 383-387`) -/

/-- A positive integer `n` is *practical* (`A005153`, `main.tex:59-61`) if every nonnegative integer
strictly smaller than `n` is a sum of distinct positive divisors of `n`. -/
def IsPractical (n : ℕ) : Prop :=
  0 < n ∧ ∀ m < n, ∃ s ⊆ n.divisors, s.sum id = m

/-- The set of practical numbers `1, 2, 4, 6, 8, 12, 16, ...` (OEIS `A005153`). -/
def practicalSet : Set ℕ :=
  {n : ℕ | IsPractical n}

theorem mem_practicalSet {n : ℕ} : n ∈ practicalSet ↔ IsPractical n := by rfl

theorem one_mem_practicalSet : 1 ∈ practicalSet := by
  refine ⟨Nat.zero_lt_one, fun m hm ↦ ?_⟩
  have hm0 : m = 0 := by omega
  subst hm0
  exact ⟨∅, Finset.empty_subset _, by simp⟩

theorem practicalSet_pos : ∀ w ∈ practicalSet, 0 < w := fun _ hw ↦ hw.1

/-- Strictly increasing list of all positive divisors of `n`. -/
private def divsSorted (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter (fun d ↦ decide (0 < d ∧ d ∣ n))

/-- Running prefix-sum gap test for practical numbers: returns `true` iff every divisor `d` in the
sorted list satisfies `d ≤ 1 + (sum of strictly smaller divisors)`. -/
private def checkDivGaps (acc : ℕ) : List ℕ → Bool
  | [] => true
  | d :: rest => decide (d ≤ acc + 1) && checkDivGaps (acc + d) rest

/-- Computable decision procedure for `IsPractical n`. -/
def isPracticalBool (n : ℕ) : Bool :=
  decide (0 < n) && checkDivGaps 0 (divsSorted n)

private theorem divsSorted_mem {n d : ℕ} : d ∈ divsSorted n ↔ d ∈ n.divisors := by
  simp only [divsSorted, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.mem_divisors]
  constructor
  · rintro ⟨hd, hd0, hdvd⟩
    exact ⟨hdvd, by intro h0; subst h0; omega⟩
  · rintro ⟨hdvd, hn0⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd),
      Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0), hdvd⟩

private theorem divsSorted_pairwise (n : ℕ) : (divsSorted n).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private theorem checkDivGaps_sound :
    ∀ (l : List ℕ) (S : Finset ℕ) (acc : ℕ),
      l.Nodup →
      (∀ d ∈ l, d ∉ S) →
      (∀ m ≤ acc, ∃ t ⊆ S, t.sum id = m) →
      checkDivGaps acc l = true →
      ∀ m ≤ acc + l.sum, ∃ t ⊆ S ∪ l.toFinset, t.sum id = m
  | [], S, acc, _, _, hS, _, m, hm => by
    simp only [List.sum_nil, add_zero] at hm
    rcases hS m hm with ⟨t, htS, htsum⟩
    exact ⟨t, Finset.Subset.trans htS Finset.subset_union_left, htsum⟩
  | d :: rest, S, acc, hnd, hdisj, hS, hchk, m, hm => by
    simp only [checkDivGaps, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases List.nodup_cons.mp hnd with ⟨hd_not, hnd_rest⟩
    have hS' : ∀ m' ≤ acc + d, ∃ t ⊆ insert d S, t.sum id = m' := by
      intro m' hm'
      by_cases hle : m' ≤ acc
      · rcases hS m' hle with ⟨t, htS, htsum⟩
        exact ⟨t, Finset.Subset.trans htS (Finset.subset_insert d S), htsum⟩
      · have hd_le : d ≤ m' := by omega
        rcases hS (m' - d) (by omega) with ⟨t, htS, htsum⟩
        have hdt : d ∉ t := fun h ↦ hdisj d (by simp) (htS h)
        refine ⟨insert d t, Finset.insert_subset_insert d htS, ?_⟩
        rw [Finset.sum_insert hdt, htsum]
        change d + (m' - d) = m'
        omega
    have hdisj' : ∀ x ∈ rest, x ∉ insert d S := by
      intro x hx hxin
      rcases Finset.mem_insert.mp hxin with rfl | hxS
      · exact hd_not hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hxS
    have hrec := checkDivGaps_sound rest (insert d S) (acc + d) hnd_rest hdisj' hS' hchk.2 m
      (by simp only [List.sum_cons] at hm; omega)
    rcases hrec with ⟨t, ht, htsum⟩
    refine ⟨t, Finset.Subset.trans ht ?_, htsum⟩
    intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
    tauto

private theorem checkDivGaps_false_split :
    ∀ (l : List ℕ) (acc : ℕ),
      checkDivGaps acc l = false →
      ∃ (pref : List ℕ) (d : ℕ) (rest : List ℕ),
        l = pref ++ d :: rest ∧ acc + pref.sum + 1 < d
  | [], _, h => by simp [checkDivGaps] at h
  | d :: rest, acc, h => by
    simp only [checkDivGaps, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    rcases h with hgt | hrest
    · exact ⟨[], d, rest, rfl, by simp; omega⟩
    · rcases checkDivGaps_false_split rest (acc + d) hrest with ⟨pref, d', rest', rfl, hlt⟩
      exact ⟨d :: pref, d', rest', rfl, by simp only [List.sum_cons]; omega⟩

/-- Exact characterization of practical numbers (`main.tex:385`): `IsPractical n` holds iff
`isPracticalBool n = true`, i.e., `n > 0` and every divisor `d ∣ n` is at most `1` plus the sum of
all divisors of `n` strictly smaller than `d`. -/
theorem isPractical_iff_bool (n : ℕ) : IsPractical n ↔ isPracticalBool n = true := by
  constructor
  · rintro ⟨hnpos, hrep⟩
    simp only [isPracticalBool, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hnpos, ?_⟩
    by_contra hfalse
    have hf : checkDivGaps 0 (divsSorted n) = false := Bool.eq_false_iff.mpr hfalse
    rcases checkDivGaps_false_split (divsSorted n) 0 hf with ⟨pref, d, rest, hsplit, hlt⟩
    simp only [zero_add] at hlt
    have hd_mem : d ∈ n.divisors := divsSorted_mem.mp (by rw [hsplit]; simp)
    have hd_le : d ≤ n := Nat.le_of_dvd hnpos (Nat.dvd_of_mem_divisors hd_mem)
    have hM_lt : pref.sum + 1 < n := by omega
    rcases hrep (pref.sum + 1) hM_lt with ⟨s, hs_sub, hs_sum⟩
    have hpw := divsSorted_pairwise n
    rw [hsplit, List.pairwise_append] at hpw
    have hs_pref : s ⊆ pref.toFinset := by
      intro x hx
      have hx_list : x ∈ pref ++ d :: rest := hsplit ▸ divsSorted_mem.mpr (hs_sub hx)
      rcases List.mem_append.mp hx_list with hxp | hxd
      · exact List.mem_toFinset.mpr hxp
      · have hdx : d ≤ x := by
          rcases List.mem_cons.mp hxd with rfl | hxr
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_cons.mp hpw.2.1).1 x hxr)
        have hxs : x ≤ s.sum id := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx
        omega
    have hsum_le : s.sum id ≤ pref.toFinset.sum id :=
      Finset.sum_le_sum_of_subset hs_pref
    have hpref_nd : pref.Nodup := hpw.1.imp (fun h ↦ ne_of_lt h)
    have hfin_sum : pref.toFinset.sum id = pref.sum := by
      clear hsum_le hs_pref hs_sum hs_sub hM_lt hd_le hd_mem hlt hsplit hpw hrep
      induction pref with
      | nil => simp
      | cons a t ih =>
        rcases List.nodup_cons.mp hpref_nd with ⟨hat, htnd⟩
        rw [List.toFinset_cons, Finset.sum_insert (by simpa using hat), ih htnd, List.sum_cons]
        rfl
    omega
  · intro h
    simp only [isPracticalBool, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hnpos, hchk⟩
    refine ⟨hnpos, fun m hm ↦ ?_⟩
    have hnd : (divsSorted n).Nodup := (divsSorted_pairwise n).imp (fun h ↦ ne_of_lt h)
    have hn_mem : n ∈ divsSorted n :=
      divsSorted_mem.mpr (Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩)
    have hn_le : n ≤ (divsSorted n).sum := by
      have : ∀ (x : ℕ) (l : List ℕ), x ∈ l → x ≤ l.sum := by
        intro x l
        induction l with
        | nil => intro hx; cases hx
        | cons a t ih =>
          intro hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · simp
          · have := ih hx'; simp only [List.sum_cons]; omega
      exact this n (divsSorted n) hn_mem
    have hres := checkDivGaps_sound (divsSorted n) ∅ 0 hnd (by simp)
      (fun k hk ↦ ⟨∅, Finset.Subset.refl _, by simp; omega⟩) hchk m (by omega)
    rcases hres with ⟨t, ht, htsum⟩
    refine ⟨t, ?_, htsum⟩
    intro x hx
    have hx' := ht hx
    simp only [Finset.empty_union, List.mem_toFinset] at hx'
    exact divsSorted_mem.mp hx'

/-- Initial 4 terms for practical numbers (`A005153`, `main.tex:386`): `Total(n, practicalSet)` for
`n = 1, 2, 3, 4` equals `1, 3, 11, 191`. -/
theorem total_practicalSet_values :
    total 1 practicalSet = 1 ∧
    total 2 practicalSet = 3 ∧
    total 3 practicalSet = 11 ∧
    total 4 practicalSet = 191 := by
  have h1 := one_mem_practicalSet
  have hpos := practicalSet_pos
  have hstep : ∀ {t s nxt : ℕ} (stones : List ℕ),
      isPracticalBool s = true →
      isPracticalBool nxt = true →
      s < nxt →
      t < nxt - s →
      (List.range (nxt - s - 1)).all (fun i ↦ !(isPracticalBool (s + 1 + i))) = true →
      stones.all isPracticalBool = true →
      checkChainBool t stones = true →
      stones.head? = some 1 →
      stones.getLast? = some s →
      minGapExceeding practicalSet (t : ℕ∞) = (s : ℕ∞) := by
    intro t s nxt stones hs hnxt hslt hgt hno hst hch hhd hlt
    have hsA : s ∈ practicalSet := (isPractical_iff_bool s).mpr hs
    have hnxtA : nxt ∈ practicalSet := (isPractical_iff_bool nxt).mpr hnxt
    have hgap : gap practicalSet s = ((nxt - s : ℕ) : ℕ∞) := by
      refine gap_eq_of_isLeast ⟨⟨hnxtA, hslt⟩, fun z hz ↦ ?_⟩
      by_contra hltz
      have hsz : s < z := hz.2
      have hzlt : z < nxt := Nat.lt_of_not_ge hltz
      have hidx : z - s - 1 ∈ List.range (nxt - s - 1) := List.mem_range.mpr (by omega)
      have hnot := List.all_eq_true.mp hno (z - s - 1) hidx
      rw [Bool.not_eq_true', show s + 1 + (z - s - 1) = z by omega] at hnot
      have htrue := (isPractical_iff_bool z).mp hz.1
      rw [htrue] at hnot
      cases hnot
    exact minGapExceeding_of_stones hpos hsA (by rw [hgap]; exact_mod_cast hgt) stones
      (fun u hu ↦ (isPractical_iff_bool u).mpr (List.all_eq_true.mp hst u hu))
      (isChain_of_checkChainBool hch) hhd hlt
  have htot1 : total 1 practicalSet = 1 := by
    rw [total_recurrence 0 h1 hpos, single_recurrence 0 h1 hpos, total_zero, add_zero]
    exact hstep (t := 0) (s := 1) (nxt := 2) [1] (by decide) (by decide) (by omega) (by omega)
      (by decide) (by decide) (by decide) rfl rfl
  have htot2 : total 2 practicalSet = 3 := by
    rw [total_recurrence 1 h1 hpos, single_recurrence 1 h1 hpos, htot1]
    have hm := hstep (t := 1) (s := 2) (nxt := 4) [1, 2] (by decide) (by decide) (by omega)
      (by omega) (by decide) (by decide) (by decide) rfl rfl
    simp only [Nat.cast_one, Nat.cast_ofNat] at hm
    rw [hm]; rfl
  have htot3 : total 3 practicalSet = 11 := by
    rw [total_recurrence 2 h1 hpos, single_recurrence 2 h1 hpos, htot2]
    have hm := hstep (t := 3) (s := 8) (nxt := 12) [1, 4, 6, 8] (by decide) (by decide) (by omega)
      (by omega) (by decide) (by decide) (by decide) rfl rfl
    simp only [Nat.cast_ofNat] at hm
    rw [hm]; rfl
  have htot4 : total 4 practicalSet = 191 := by
    rw [total_recurrence 3 h1 hpos, single_recurrence 3 h1 hpos, htot3]
    have hm := hstep (t := 11) (s := 180) (nxt := 192)
      [1, 12, 20, 30, 40, 48, 56, 66, 72, 80, 90, 100, 108, 112, 120, 128, 132, 140, 150, 160,
       168, 176, 180]
      (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide) rfl rfl
    simp only [Nat.cast_ofNat] at hm
    rw [hm]; rfl
  exact ⟨htot1, htot2, htot3, htot4⟩

/-- `A005153` (`practicalSet`) is not totally greedy: on the prefix up to `18`, greedy
change-making for `28` uses three coins `[18, 8, 2]`, while `[16, 12]` uses two coins. -/
theorem practicalSet_not_totallyGreedy : ¬ IsTotallyGreedy practicalSet := by
  intro htg
  rw [isTotallyGreedy_iff] at htg
  have hgo := htg 18 (by omega)
  rw [isGreedyOptimal_iff] at hgo
  set P : Set ℕ := {c ∈ practicalSet | c ≤ 18}
  have h1P : 1 ∈ P := ⟨one_mem_practicalSet, by omega⟩
  have h2P : 2 ∈ P := ⟨(isPractical_iff_bool 2).mpr (by decide), by omega⟩
  have h8P : 8 ∈ P := ⟨(isPractical_iff_bool 8).mpr (by decide), by omega⟩
  have h12P : 12 ∈ P := ⟨(isPractical_iff_bool 12).mpr (by decide), by omega⟩
  have h16P : 16 ∈ P := ⟨(isPractical_iff_bool 16).mpr (by decide), by omega⟩
  have h18P : 18 ∈ P := ⟨(isPractical_iff_bool 18).mpr (by decide), by omega⟩
  have hlc28 : largestCoin P 28 = 18 := largestCoin_eq_of_isGreatest
    ⟨⟨h18P, by omega⟩, fun z hz ↦ hz.1.2⟩
  have hlc10 : largestCoin P 10 = 8 := largestCoin_eq_of_isGreatest
    ⟨⟨h8P, by omega⟩, fun z hz ↦ by
      by_contra hgt
      have : z = 9 ∨ z = 10 := by have := hz.2; omega
      rcases this with rfl | rfl
      · exact absurd ((isPractical_iff_bool 9).mp hz.1.1) (by decide)
      · exact absurd ((isPractical_iff_bool 10).mp hz.1.1) (by decide)⟩
  have hlc2 : largestCoin P 2 = 2 := largestCoin_eq_self h2P
  have hlist : greedyCoinList P 28 = [18, 8, 2] := by
    rw [greedyCoinList_of_pos h1P (by omega), hlc28,
        show 28 - 18 = 10 from rfl, greedyCoinList_of_pos h1P (by omega), hlc10,
        show 10 - 8 = 2 from rfl, greedyCoinList_of_pos h1P (by omega), hlc2,
        Nat.sub_self, greedyCoinList_zero]
  have hopt : optimalCount P 28 ≤ 2 :=
    optimalCount_le_of_rep (l := [16, 12])
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact h16P
        · exact h12P)
      (by decide)
  have h28 := hgo 28
  rw [greedyCount_eq_length, hlist] at h28
  rw [h28] at hopt
  have : 3 ≤ 2 := by exact_mod_cast hopt
  omega

/-- Greedy change-making is not optimal on the full set `practicalSet` (`main.tex:96`): for `190`,
greedy uses `[180, 8, 2]` (3 coins) while `[162, 28]` uses 2 coins. -/
theorem practicalSet_not_greedyOptimal : ¬ IsGreedyOptimal practicalSet := by
  intro hgo
  rw [isGreedyOptimal_iff] at hgo
  have h2 : 2 ∈ practicalSet := (isPractical_iff_bool 2).mpr (by decide)
  have h8 : 8 ∈ practicalSet := (isPractical_iff_bool 8).mpr (by decide)
  have h28 : 28 ∈ practicalSet := (isPractical_iff_bool 28).mpr (by decide)
  have h162 : 162 ∈ practicalSet := (isPractical_iff_bool 162).mpr (by decide)
  have h180 : 180 ∈ practicalSet := (isPractical_iff_bool 180).mpr (by decide)
  have hno : (List.range 10).all (fun i ↦ !(isPracticalBool (181 + i))) = true := by decide
  have hlc190 : largestCoin practicalSet 190 = 180 := largestCoin_eq_of_isGreatest
    ⟨⟨h180, by omega⟩, fun z hz ↦ by
      by_contra hgt
      have hidx : z - 181 ∈ List.range 10 := List.mem_range.mpr (by have := hz.2; omega)
      have hnot := List.all_eq_true.mp hno (z - 181) hidx
      rw [Bool.not_eq_true', show 181 + (z - 181) = z by omega] at hnot
      have htrue := (isPractical_iff_bool z).mp hz.1
      rw [htrue] at hnot
      cases hnot⟩
  have hlc10 : largestCoin practicalSet 10 = 8 := largestCoin_eq_of_isGreatest
    ⟨⟨h8, by omega⟩, fun z hz ↦ by
      by_contra hgt
      have : z = 9 ∨ z = 10 := by have := hz.2; omega
      rcases this with rfl | rfl
      · exact absurd ((isPractical_iff_bool 9).mp hz.1) (by decide)
      · exact absurd ((isPractical_iff_bool 10).mp hz.1) (by decide)⟩
  have hlc2 : largestCoin practicalSet 2 = 2 := largestCoin_eq_self h2
  have hlist : greedyCoinList practicalSet 190 = [180, 8, 2] := by
    rw [greedyCoinList_of_pos one_mem_practicalSet (by omega), hlc190,
        show 190 - 180 = 10 from rfl, greedyCoinList_of_pos one_mem_practicalSet (by omega), hlc10,
        show 10 - 8 = 2 from rfl, greedyCoinList_of_pos one_mem_practicalSet (by omega), hlc2,
        Nat.sub_self, greedyCoinList_zero]
  have hopt : optimalCount practicalSet 190 ≤ 2 :=
    optimalCount_le_of_rep (l := [162, 28])
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact h162
        · exact h28)
      (by decide)
  have h190 := hgo 190
  rw [greedyCount_eq_length, hlist] at h190
  rw [h190] at hopt
  have : 3 ≤ 2 := by exact_mod_cast hopt
  omega

/-- Unconditional termination for `practicalSet` (`A005153`, `main.tex:99, 387`): for any `B`,
letting `D = (B + 1)^2 + 1` and `P = D!`, every `P + j` (`1 ≤ j ≤ B`) is non-practical because its
divisors `≤ D` divide `j` and thus cannot sum to `σ(j) + 1 < P + j`. Hence `practicalSet` has
unbounded gaps and `Single(n, practicalSet)` and `Total(n, practicalSet)` are finite for all `n`. -/
theorem practicalSet_terminates :
    ∀ n : ℕ, single n practicalSet < ⊤ ∧ total n practicalSet < ⊤ := by
  rw [finite_iff_unbounded_gaps one_mem_practicalSet practicalSet_pos]
  intro B
  let D := (B + 1) ^ 2 + 1
  let P := D.factorial
  have hP_pos : 0 < P := Nat.factorial_pos D
  have hDP : D ≤ P := Nat.le_of_dvd hP_pos (Nat.dvd_factorial (by omega) le_rfl)
  let x := largestCoin practicalSet P
  have hx_gr := largestCoin_isGreatest one_mem_practicalSet hP_pos
  have hxA : x ∈ practicalSet := hx_gr.1.1
  have hx_le : x ≤ P := hx_gr.1.2
  refine ⟨x, hxA, ?_⟩
  rw [← add_lt_nextElem_iff_lt_gap, lt_nextElem_iff]
  intro z hzA hxz
  have hz_gt : P < z := by
    by_contra hle
    exact absurd (hx_gr.2 ⟨hzA, Nat.le_of_not_lt hle⟩) (not_le_of_gt hxz)
  by_contra hle
  have hz_le : z ≤ x + B := Nat.le_of_not_lt hle
  set j := z - P with hj_def
  have hj_pos : 1 ≤ j := by omega
  have hj_le : j ≤ B := by omega
  have hsub : j.divisors ⊆ Finset.Icc 1 j := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_Icc]
    exact ⟨Nat.pos_of_dvd_of_pos hd.1 (by omega), Nat.le_of_dvd (by omega) hd.1⟩
  have hcard : j.divisors.card ≤ j := by
    calc j.divisors.card ≤ (Finset.Icc 1 j).card := Finset.card_le_card hsub
    _ = j := by simp
  have hsum_le : j.divisors.sum id ≤ j * j := by
    calc j.divisors.sum id ≤ j.divisors.sum (fun _ ↦ j) :=
          Finset.sum_le_sum fun d hd ↦ (Finset.mem_Icc.mp (hsub hd)).2
    _ = j.divisors.card * j := by simp
    _ ≤ j * j := Nat.mul_le_mul_right j hcard
  have hjj : j * j ≤ (B + 1) ^ 2 := by
    have : j * j ≤ (B + 1) * (B + 1) := Nat.mul_le_mul (by omega) (by omega)
    simpa [pow_two] using this
  let k := j.divisors.sum id + 1
  have hkD : k ≤ D := by omega
  have hkz : k < z := by omega
  rcases (mem_practicalSet.mp hzA).2 k hkz with ⟨s, hs_sub, hs_sum⟩
  have hs_j : s ⊆ j.divisors := by
    intro d hd
    have hdz : d ∈ z.divisors := hs_sub hd
    rw [Nat.mem_divisors] at hdz
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdz.1 (by omega)
    have hd_le_k : d ≤ k := by
      rw [← hs_sum]
      exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hd
    have hdP : d ∣ P := Nat.dvd_factorial hd_pos (le_trans hd_le_k hkD)
    have hdz' : d ∣ P + j := (show P + j = z by omega) ▸ hdz.1
    have hdj : d ∣ j := (Nat.dvd_add_right hdP).mp hdz'
    exact Nat.mem_divisors.mpr ⟨hdj, by omega⟩
  have hle_sum : s.sum id ≤ j.divisors.sum id :=
    Finset.sum_le_sum_of_subset hs_j
  omega

/-! ### Joint non-vacuity witness for `thm:xreach` and `recursiveStrategyPlay` -/

/-- Non-vacuity witness for `thm:xreach`, `recursiveStrategyPlay`, and `total_eq_greedyCoins` on
`AGG(3, powersOfTwo)`: the nontrivial multi-tile position `[4, 2, none]` is reachable via a 6-step
play constructed by `recursiveStrategyPlay`, and
`Total(3, powersOfTwo) = GreedyCoins(3, powersOfTwo) = 7`. -/
theorem nonvacuity_recursiveStrategy_2048 :
    ∃ (P : Position 3 powersOfTwo) (hP : Reachable 3 powersOfTwo 1 P),
      P.cells 0 = some 4 ∧
      P.cells 1 = some 2 ∧
      P.cells 2 = none ∧
      (recursiveStrategyPlay one_mem_powersOfTwo powersOfTwo_pos P hP).length = 6 ∧
      total 3 powersOfTwo = greedyCoins 3 powersOfTwo ∧
      total 3 powersOfTwo = 7 := by
  let P : Position 3 powersOfTwo :=
    { cells := fun i ↦ match i with | ⟨0, _⟩ => some 4 | ⟨1, _⟩ => some 2 | ⟨2, _⟩ => none
      valid := by
        intro i v hv
        fin_cases i
        · simp only [Option.some.injEq] at hv; exact mem_powersOfTwo.mpr ⟨2, by omega⟩
        · simp only [Option.some.injEq] at hv; exact mem_powersOfTwo.mpr ⟨1, by omega⟩
        · cases hv }
  have hP : Reachable 3 powersOfTwo 1 P := by
    rw [reachable_iff_sortedValues_le_single powersOfTwo_pos]
    have hle : ∀ i : Fin 3, (P.tileVal (Fin.rev i) : ℕ∞) ≤ single (i.1 + 1) powersOfTwo := by
      intro i
      fin_cases i
      · simp [P]
      · simp [P, single_powersOfTwo 1]
      · simp [P, single_powersOfTwo 2]
    have hrearr := Position.rearrange_le_of_monotone (fun i ↦ P.tileVal (Fin.rev i))
      (fun i ↦ single (i.1 + 1) powersOfTwo)
      (fun i j hij ↦ single_mono powersOfTwo (Nat.add_le_add_right hij 1)) hle
    have hsort : P.sortedValues = fun i ↦ (fun j ↦ P.tileVal (Fin.rev j))
        (Tuple.sort (fun j ↦ P.tileVal (Fin.rev j)) i) := by
      funext i
      rw [Position.sortedValues_apply]
      have h1 := congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort
        (f := P.tileVal) (σ := Fin.revPerm)) i
      exact h1.symm
    intro i
    rw [hsort]
    exact hrearr i
  have hlen : (recursiveStrategyPlay one_mem_powersOfTwo powersOfTwo_pos P hP).length = 6 := by
    have htv := (recursiveStrategyPlay one_mem_powersOfTwo powersOfTwo_pos P hP).totalValue_eq
    rw [Position.empty_totalValue, zero_add, one_mul] at htv
    have hPtv : P.totalValue = 6 := by
      rw [Position.totalValue_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
      simp [P]
    omega
  refine ⟨P, hP, rfl, rfl, rfl, hlen,
    total_eq_greedyCoins 3 one_mem_powersOfTwo powersOfTwo_pos, ?_⟩
  simpa using total_powersOfTwo 3

end Papers.arxiv_1804_07396
