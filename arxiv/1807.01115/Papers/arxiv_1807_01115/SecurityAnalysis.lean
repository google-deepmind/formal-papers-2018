module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Ashouri, "Design of a New
   Stream Cipher: PALS", arXiv:1807.01115, https://arxiv.org/abs/1807.01115. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1807_01115.CipherSpec
public import Papers.arxiv_1807_01115.PrimitiveLFSR
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Security Evaluation of the PALS Stream Cipher

This module formalizes the analytical evaluation in Section VII of Ashouri (2018),
*"Design of a New Stream Cipher: PALS"*:

* Section VII (Joint Period): A bank of `k` synchronously clocked primitive LFSRs with pairwise
  coprime lengths `L_i` and nonzero seeds has exact minimal period `∏ i, (2 ^ L_i - 1)`. For the
  eight PALS LFSR lengths `(239, 163, 223, 181, 199, 173, 193, 229)`, the product `palsBankPeriod`
  lies strictly in `(2 ^ 1599, 2 ^ 1600)` and strictly exceeds `10 ^ 480`.
* Section VII.B (Correlation Immunity & Key Space, Eqs. (6)–(9)): Formalizes the joint key space
  `palsJointKeySpace = ∏ U_i (2 ^ L_i - 1)` (Eq. (7)), the split key space
  `palsSplitKeySpace = ∑ U_i (2 ^ L_i - 1)` (Eq. (8)), and the literal Eq. (9) expression
  `palsEq9Sum = ∑ 2 ^ (L_i - 1) (2 ^ L_i - 1)`. Proves `2 ^ 477 < palsEq9Sum` as written, while
  also proving that `U_L < 2 ^ (L - 1)` for all `L ≥ 3` and that the true Eq. (8) sum satisfies
  `palsSplitKeySpace < 2 ^ 471` (refuting `2 ^ 477 < palsSplitKeySpace`). Via the Mersenne
  prime-divisor lower bound (`q ∣ 2 ^ p - 1 → 2 p + 1 ≤ q`), proves the sharp repair
  `2 ^ 470 < palsSplitKeySpace < 2 ^ 471` (exact binary order `470`) and
  `2 ^ 3126 < palsJointKeySpace < 2 ^ 3144`.
* Section VII.D & E (Time-Memory Tradeoff & Divide-and-Conquer, Eqs. (10)–(13)): Formalizes
  `tmtoTime`, `tmtoMemory`, the optimal balance `m = n / 2`, and exact bounds for `n = 1600`,
  `m = 800`: `tmtoTime 1600 800 ∈ (2 ^ 820, 2 ^ 821)` and
  `tmtoMemory 1600 800 ∈ (2 ^ 811, 2 ^ 812)` (both far above `2 ^ 500`).
* Section VII.F & G (Distinguishing & AIDA/Cube Attacks): Proves that 1000 years at `10 ^ 12`
  bits/s produces fewer than `10 ^ 23 ≪ 10 ^ 480 < palsBankPeriod` bits, and that AIDA/cube
  attack complexity `2 ^ (d - 1) * n + n ^ 2` exceeds `2 ^ 162` for every `d ≥ 163`, `n ≥ 1`.

## Main definitions

* `Papers.arxiv_1807_01115.syncBankStep`: synchronous stepping of `k` primitive LFSRs.
* `Papers.arxiv_1807_01115.palsBankPeriod`: `∏ i : Fin 8, (2 ^ lfsrLengths i - 1)`.
* `Papers.arxiv_1807_01115.palsJointKeySpace`, `Papers.arxiv_1807_01115.palsSplitKeySpace`,
  `Papers.arxiv_1807_01115.palsEq9Sum`: key-space expressions of Eqs. (7)–(9).
* `Papers.arxiv_1807_01115.tmtoTime`, `Papers.arxiv_1807_01115.tmtoMemory`: TMTO complexity
  formulas of Eqs. (10)–(11).
* `Papers.arxiv_1807_01115.distinguishingUpperBits`, `Papers.arxiv_1807_01115.cubeAttackOps`:
  distinguishing and AIDA/cube attack quantities of Sections VII.F–G.

## Main results

* `Papers.arxiv_1807_01115.syncBank_minimalPeriod_eq_prod` and
  `Papers.arxiv_1807_01115.pals_bank_period_eq`.
* `Papers.arxiv_1807_01115.palsBankPeriod_bounds` and
  `Papers.arxiv_1807_01115.ten_pow_480_lt_palsBankPeriod`.
* `Papers.arxiv_1807_01115.palsEq9Sum_gt_two_pow_477`,
  `Papers.arxiv_1807_01115.primPolyCount_lt_two_pow_sub_one`,
  `Papers.arxiv_1807_01115.not_two_pow_477_lt_palsSplitKeySpace`.
* `Papers.arxiv_1807_01115.mersenne_prime_divisor_ge`,
  `Papers.arxiv_1807_01115.palsSplitKeySpace_bounds`,
  `Papers.arxiv_1807_01115.palsJointKeySpace_bounds`.
* `Papers.arxiv_1807_01115.tmto_tradeoff_balance`,
  `Papers.arxiv_1807_01115.pals_tmtoTime_bounds`,
  `Papers.arxiv_1807_01115.pals_tmtoMemory_bounds`,
  `Papers.arxiv_1807_01115.pals_divide_and_conquer_threshold`.
* `Papers.arxiv_1807_01115.pals_distinguishing_bound` and
  `Papers.arxiv_1807_01115.cubeAttackOps_gt_pals`.
* `Papers.arxiv_1807_01115.syncBank_minimalPeriod_witness`: unconditional non-degenerate
  2-LFSR witness of `syncBank_minimalPeriod_eq_prod`.
-/

public section

namespace Papers.arxiv_1807_01115

open Finset Polynomial
open scoped BigOperators

/-! ### 1. Section VII: Joint Minimal Period of Coprime Primitive LFSR Banks -/

/-- Synchronous clock step on a bank of `k` LFSRs defined by feedback polynomials `p`. -/
def syncBankStep {k : ℕ} (p : Fin k → Polynomial (ZMod 2)) (st : ∀ _ : Fin k, List Bool) :
    ∀ _ : Fin k, List Bool :=
  fun i ↦ Cslib.Crypto.PRG.LFSR.step (tapsOfPoly (p i)) (st i)

private theorem iterate_pi_apply {k : ℕ} {α : Fin k → Type*}
    (f : ∀ i : Fin k, α i → α i) (x : ∀ i : Fin k, α i) (t : ℕ) (i : Fin k) :
    ((fun y j ↦ f j (y j))^[t] x) i = (f i)^[t] (x i) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (fun j ↦ f j (x j))

private theorem prod_dvd_of_nat_coprime {ι : Type*} {s : Finset ι}
    {g : ι → ℕ} {t : ℕ}
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (g i) (g j))
    (hdvd : ∀ i ∈ s, g i ∣ t) :
    (∏ i ∈ s, g i) ∣ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (g a) (∏ i ∈ s, g i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    have hdvd_s : (∏ i ∈ s, g i) ∣ t :=
      ih (fun i hi j hj hij ↦
          hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
        (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s)) hdvd_s

/-- General minimal-period product theorem: for `k` independent maps whose orbits have positive,
pairwise coprime minimal periods, the product orbit has exact minimal period equal to the product
of the component minimal periods. -/
theorem minimalPeriod_pi_eq_prod {k : ℕ} {α : Fin k → Type*}
    (f : ∀ i : Fin k, α i → α i) (x : ∀ i : Fin k, α i)
    (hpos : ∀ i : Fin k, 0 < Function.minimalPeriod (f i) (x i))
    (hcop : Pairwise fun i j : Fin k ↦
      Nat.Coprime (Function.minimalPeriod (f i) (x i)) (Function.minimalPeriod (f j) (x j))) :
    Function.minimalPeriod (fun y i ↦ f i (y i)) x =
      ∏ i : Fin k, Function.minimalPeriod (f i) (x i) := by
  set F : (∀ i : Fin k, α i) → (∀ i : Fin k, α i) := fun y i ↦ f i (y i)
  set P : ℕ := ∏ i : Fin k, Function.minimalPeriod (f i) (x i)
  have hPpos : 0 < P := Finset.prod_pos fun i _ ↦ hpos i
  have hper_iff : ∀ t : ℕ, Function.IsPeriodicPt F t x ↔ P ∣ t := by
    intro t
    constructor
    · intro ht
      have hdvd : ∀ i ∈ (Finset.univ : Finset (Fin k)), Function.minimalPeriod (f i) (x i) ∣ t := by
        intro i _
        have hti : Function.IsPeriodicPt (f i) t (x i) := by
          unfold Function.IsPeriodicPt Function.IsFixedPt at ht ⊢
          rw [← iterate_pi_apply f x t i]
          exact congrFun ht i
        exact Function.IsPeriodicPt.minimalPeriod_dvd hti
      exact prod_dvd_of_nat_coprime (fun i _ j _ hij ↦ hcop hij) hdvd
    · intro hPt
      unfold Function.IsPeriodicPt Function.IsFixedPt
      funext i
      rw [iterate_pi_apply]
      have hi_dvd : Function.minimalPeriod (f i) (x i) ∣ t :=
        dvd_trans (Finset.dvd_prod_of_mem (fun j ↦ Function.minimalPeriod (f j) (x j))
          (Finset.mem_univ i)) hPt
      exact Function.isPeriodicPt_minimalPeriod (f i) (x i) |>.trans_dvd hi_dvd
  have hPper : Function.IsPeriodicPt F P x := (hper_iff P).mpr dvd_rfl
  have hmin_pos : 0 < Function.minimalPeriod F x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (Function.mem_periodicPts.mpr ⟨P, hPpos, hPper⟩)
  apply le_antisymm
  · exact Function.IsPeriodicPt.minimalPeriod_le hPpos hPper
  · exact Nat.le_of_dvd hmin_pos ((hper_iff _).mp (Function.isPeriodicPt_minimalPeriod F x))

/-- **Section VII Joint LFSR Period Theorem**: a bank of `k` synchronously clocked primitive LFSRs
of pairwise coprime degrees initialized to nonzero states has exact minimal period equal to
`∏ i, (2 ^ (p i).natDegree - 1)`. -/
theorem syncBank_minimalPeriod_eq_prod {k : ℕ} (p : Fin k → Polynomial (ZMod 2))
    (hp : ∀ i : Fin k, IsPrimitivePoly (p i))
    (hcop : Pairwise fun i j : Fin k ↦ Nat.Coprime (p i).natDegree (p j).natDegree)
    (s : ∀ i : Fin k, Cslib.BitString (p i).natDegree)
    (hs : ∀ i : Fin k, s i ≠ fun _ ↦ false) :
    Function.minimalPeriod (syncBankStep p) (fun i ↦ List.ofFn (s i)) =
      ∏ i : Fin k, (2 ^ (p i).natDegree - 1) := by
  have hcomp : ∀ i : Fin k,
      Function.minimalPeriod (Cslib.Crypto.PRG.LFSR.step (tapsOfPoly (p i)))
        (List.ofFn (s i)) = 2 ^ (p i).natDegree - 1 :=
    fun i ↦ lfsr_step_minimalPeriod (hp i) (s i) (hs i)
  have hpos : ∀ i : Fin k,
      0 < Function.minimalPeriod (Cslib.Crypto.PRG.LFSR.step (tapsOfPoly (p i)))
        (List.ofFn (s i)) := by
    intro i
    rw [hcomp i]
    have hdeg : 1 ≤ (p i).natDegree := (hp i).natDegree_pos
    have h2 : 2 ≤ 2 ^ (p i).natDegree := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (p i).natDegree := Nat.pow_le_pow_right (by decide) hdeg
    omega
  have hcop' : Pairwise fun i j : Fin k ↦
      Nat.Coprime
        (Function.minimalPeriod (Cslib.Crypto.PRG.LFSR.step (tapsOfPoly (p i))) (List.ofFn (s i)))
        (Function.minimalPeriod (Cslib.Crypto.PRG.LFSR.step (tapsOfPoly (p j)))
          (List.ofFn (s j))) := by
    intro i j hij
    rw [hcomp i, hcomp j, Nat.Coprime, gcd_two_pow_sub_one, (hcop hij).gcd_eq_one]
    decide
  unfold syncBankStep
  rw [minimalPeriod_pi_eq_prod _ _ hpos hcop']
  exact Finset.prod_congr rfl fun i _ ↦ hcomp i

/-- Product of the eight individual PALS LFSR periods `∏ i : Fin 8, (2 ^ lfsrLengths i - 1)`. -/
def palsBankPeriod : ℕ :=
  ∏ i : Fin 8, (2 ^ lfsrLengths i - 1)

/-- **Section VII (PALS Bank Period)**: any bank of eight primitive LFSRs of the PALS lengths
`(239, 163, 223, 181, 199, 173, 193, 229)` with nonzero initial states has exact synchronous
minimal period `palsBankPeriod = ∏ i, (2 ^ lfsrLengths i - 1)`. -/
theorem pals_bank_period_eq (p : Fin 8 → Polynomial (ZMod 2))
    (hp : ∀ i : Fin 8, IsPrimitivePoly (p i))
    (hdeg : ∀ i : Fin 8, (p i).natDegree = lfsrLengths i)
    (s : ∀ i : Fin 8, Cslib.BitString (p i).natDegree)
    (hs : ∀ i : Fin 8, s i ≠ fun _ ↦ false) :
    Function.minimalPeriod (syncBankStep p) (fun i ↦ List.ofFn (s i)) = palsBankPeriod := by
  have hcop : Pairwise fun i j : Fin 8 ↦ Nat.Coprime (p i).natDegree (p j).natDegree := by
    intro i j hij
    rw [hdeg i, hdeg j]
    exact lfsrLengths_pairwise_coprime hij
  rw [syncBank_minimalPeriod_eq_prod p hp hcop s hs, palsBankPeriod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [hdeg i]

private theorem nat_prod_pow_eq_pow_sum {ι : Type*} (s : Finset ι) (a : ℕ)
    (f : ι → ℕ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, Nat.pow_add]

private theorem nat_prod_const {ι : Type*} (s : Finset ι) (a : ℕ) :
    ∏ _i ∈ s, a = a ^ #s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, ih, Nat.pow_succ, mul_comm]

private theorem nat_prod_pow {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ) :
    (∏ i ∈ s, f i) ^ n = ∏ i ∈ s, f i ^ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Nat.mul_pow, ih]

private theorem two_pow_eq_mul_of_add {a b c : ℕ} (h : a + b = c) :
    2 ^ c = 2 ^ a * 2 ^ b := by
  rw [← h, Nat.pow_add]

private theorem two_pow_eq_pow_of_mul {a b c : ℕ} (h : a * b = c) :
    2 ^ c = (2 ^ a) ^ b := by
  rw [← h, Nat.pow_mul]

private theorem two_pow_le_two_pow {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem two_pow_lt_two_pow {a b : ℕ} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

private theorem ten_pow_lt_ten_pow {a b : ℕ} (h : a < b) : 10 ^ a < 10 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

private theorem prod_lt_prod_nat {ι : Type*} {s : Finset ι} {f g : ι → ℕ}
    (hs : s.Nonempty) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_lt : f a < g a := hfg a (Finset.mem_insert_self a s)
    by_cases hse : s.Nonempty
    · have ih' : ∏ i ∈ s, f i < ∏ i ∈ s, g i :=
        ih hse fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
      exact Nat.mul_lt_mul'' ha_lt ih'
    · rw [Finset.not_nonempty_iff_eq_empty.mp hse]
      simpa using ha_lt

private theorem palsBankPeriod_lower_helper {n W B : ℕ}
    (hW : W = 2 * 2 ^ n) (hmul : 15 ^ 8 * W < 16 ^ 8 * B) : 2 ^ n < B := by
  rw [hW] at hmul
  have hcmp : 16 ^ 8 < 15 ^ 8 * 2 := by norm_num
  have hP : 0 < 2 ^ n := Nat.two_pow_pos n
  have hchain : 16 ^ 8 * 2 ^ n < 16 ^ 8 * B := by
    calc
      16 ^ 8 * 2 ^ n < (15 ^ 8 * 2) * 2 ^ n := Nat.mul_lt_mul_of_pos_right hcmp hP
      _ = 15 ^ 8 * (2 * 2 ^ n) := mul_assoc _ _ _
      _ < 16 ^ 8 * B := hmul
  exact Nat.lt_of_mul_lt_mul_left hchain

/-- **Section VII**: `palsBankPeriod` lies strictly between `2 ^ 1599` and `2 ^ 1600` ("about
`2 ^ 1600`"). -/
theorem palsBankPeriod_bounds : 2 ^ 1599 < palsBankPeriod ∧ palsBankPeriod < 2 ^ 1600 := by
  have hsum1600 : ∑ i : Fin 8, lfsrLengths i = 1600 := sum_lfsrLengths
  have hprod_pow : ∏ i : Fin 8, 2 ^ lfsrLengths i = 2 ^ 1600 := by
    rw [nat_prod_pow_eq_pow_sum, hsum1600]
  constructor
  · have hfactor : ∀ i : Fin 8, 15 * 2 ^ lfsrLengths i < 16 * (2 ^ lfsrLengths i - 1) := by
      intro i
      have hge : 163 ≤ lfsrLengths i := initWindowCount_le_lfsrLengths i
      have h32 : 32 ≤ 2 ^ lfsrLengths i := by
        calc
          32 = 2 ^ 5 := by decide
          _ ≤ 2 ^ lfsrLengths i := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hmul : ∏ i : Fin 8, (15 * 2 ^ lfsrLengths i) <
        ∏ i : Fin 8, (16 * (2 ^ lfsrLengths i - 1)) :=
      prod_lt_prod_nat Finset.univ_nonempty (fun i _ ↦ hfactor i)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, nat_prod_const, nat_prod_const,
      Finset.card_univ, Fintype.card_fin, hprod_pow] at hmul
    have h1600 : 2 ^ 1600 = 2 * 2 ^ 1599 := by
      rw [two_pow_eq_mul_of_add (a := 1) (b := 1599) (c := 1600) rfl, Nat.pow_one]
    exact palsBankPeriod_lower_helper h1600 hmul
  · unfold palsBankPeriod
    rw [← hprod_pow]
    refine prod_lt_prod_nat Finset.univ_nonempty fun i _ ↦ ?_
    have hpos : 0 < 2 ^ lfsrLengths i := Nat.two_pow_pos _
    omega

private theorem mul_pow_pow_eq {c b k m r : ℕ} (h : k * m = r) :
    (c * b ^ k) ^ m = c ^ m * b ^ r := by
  rw [Nat.mul_pow, ← Nat.pow_mul, h]

private theorem mul_pow_two_eq_succ {c k m r : ℕ} (h : k * m = 1 + r) :
    (c * 2 ^ k) ^ m = c ^ m * (2 * 2 ^ r) := by
  rw [Nat.mul_pow, ← Nat.pow_mul, h, Nat.pow_add, Nat.pow_one]

private theorem ten_pow_480_helper {a b : ℕ}
    (hpow32 : 9 ^ 32 * 10 ^ a < 8 ^ 32 * (2 * 2 ^ b)) : 10 ^ a < 2 ^ b := by
  have hP : 0 < 10 ^ a := Nat.pow_pos (by decide)
  have h98 : 2 * 8 ^ 32 < 9 ^ 32 := by
    have h6 : 2 * 8 ^ 6 < 9 ^ 6 := by norm_num
    have h26 : 8 ^ 26 ≤ 9 ^ 26 := Nat.pow_le_pow_left (by norm_num) 26
    calc
      2 * 8 ^ 32 = (2 * 8 ^ 6) * 8 ^ 26 := by
        rw [mul_assoc, ← Nat.pow_add]
      _ < 9 ^ 6 * 9 ^ 26 := Nat.mul_lt_mul_of_lt_of_le' h6 h26 (Nat.pow_pos (by decide))
      _ = 9 ^ 32 := by rw [← Nat.pow_add]
  have hmul : (2 * 8 ^ 32) * 10 ^ a < (2 * 8 ^ 32) * 2 ^ b := by
    calc
      (2 * 8 ^ 32) * 10 ^ a < 9 ^ 32 * 10 ^ a := Nat.mul_lt_mul_of_pos_right h98 hP
      _ < 8 ^ 32 * (2 * 2 ^ b) := hpow32
      _ = (2 * 8 ^ 32) * 2 ^ b := by rw [← mul_assoc, mul_comm (8 ^ 32) 2]
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Section VII.F**: `10 ^ 480 < 2 ^ 1599 < palsBankPeriod`. -/
theorem ten_pow_480_lt_palsBankPeriod : 10 ^ 480 < palsBankPeriod := by
  have hstep1 : 9 * 10 ^ 15 < 8 * 2 ^ 50 := by norm_num
  have hpow32 : 9 ^ 32 * 10 ^ 480 < 8 ^ 32 * (2 * 2 ^ 1599) := by
    have h := Nat.pow_lt_pow_left hstep1 (by decide : 32 ≠ 0)
    have h1 : (9 * 10 ^ 15) ^ 32 = 9 ^ 32 * 10 ^ 480 :=
      mul_pow_pow_eq (c := 9) (b := 10) (k := 15) (m := 32) (r := 480) rfl
    have h2 : (8 * 2 ^ 50) ^ 32 = 8 ^ 32 * (2 * 2 ^ 1599) :=
      mul_pow_two_eq_succ (c := 8) (k := 50) (m := 32) (r := 1599) rfl
    rwa [h1, h2] at h
  have h1599 : 10 ^ 480 < 2 ^ 1599 := ten_pow_480_helper hpow32
  exact lt_trans h1599 palsBankPeriod_bounds.1

/-! ### 2. Unconditional Non-Degenerate Witness for `syncBank_minimalPeriod_eq_prod` -/

/-- Explicit primitive cubic polynomial `x^3 + x + 1 ∈ (ZMod 2)[X]`. -/
noncomputable def palsPoly3 : Polynomial (ZMod 2) :=
  X ^ 3 + X + 1

private theorem palsPoly3_natDegree : palsPoly3.natDegree = 3 := by
  unfold palsPoly3
  have h1 : (X + 1 : Polynomial (ZMod 2)).degree < ((X : Polynomial (ZMod 2)) ^ 3).degree := by
    rw [Polynomial.degree_X_pow]
    have hle : (X + 1 : Polynomial (ZMod 2)).degree ≤ 1 := by
      calc
        (X + 1 : Polynomial (ZMod 2)).degree ≤ max (X : Polynomial (ZMod 2)).degree
            (1 : Polynomial (ZMod 2)).degree := Polynomial.degree_add_le _ _
        _ ≤ 1 := by simp
    exact lt_of_le_of_lt hle (by decide)
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_degree_lt h1, Polynomial.natDegree_X_pow]

private theorem palsPoly3_monic : palsPoly3.Monic := by
  unfold palsPoly3
  rw [add_assoc]
  apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 3)
  rw [Polynomial.degree_X_pow]
  have hle : (X + 1 : Polynomial (ZMod 2)).degree ≤ 1 := by
    calc
      (X + 1 : Polynomial (ZMod 2)).degree ≤ max (X : Polynomial (ZMod 2)).degree
          (1 : Polynomial (ZMod 2)).degree := Polynomial.degree_add_le _ _
      _ ≤ 1 := by simp
  exact lt_of_le_of_lt hle (by decide)

private theorem palsPoly3_irreducible : Irreducible palsPoly3 := by
  have hno_root : ∀ a : ZMod 2, palsPoly3.eval a ≠ 0 := by
    intro a
    have hlt : a.val < 2 := ZMod.val_lt a
    have hval : a = (a.val : ZMod 2) := (ZMod.natCast_zmod_val a).symm
    have hc : a.val = 0 ∨ a.val = 1 := by omega
    rcases hc with h0 | h1
    · rw [hval, h0]; simp [palsPoly3]
    · rw [hval, h1]
      unfold palsPoly3
      simp only [Nat.cast_one, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      decide
  rw [irreducible_iff]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [palsPoly3_natDegree] at hdeg0
    omega
  · have hne0 : palsPoly3 ≠ 0 := palsPoly3_monic.ne_zero
    have ha0 : a ≠ 0 := fun h ↦ hne0 (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h ↦ hne0 (by rw [hab, h, mul_zero])
    have hsum : a.natDegree + b.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, palsPoly3_natDegree]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      have hc : a.coeff 0 ≠ 0 := fun h ↦ ha0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h, map_zero])
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        have hc : b.coeff 0 ≠ 0 := fun h ↦ hb0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h, map_zero])
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
      · exfalso
        have hlin : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        rcases hlin with h1 | h1
        · have hdeg_a : a.degree = 1 := by
            rw [Polynomial.degree_eq_natDegree ha0, h1]; rfl
          obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one hdeg_a
          have hroot : palsPoly3.eval r = 0 := by
            rw [hab, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hr, zero_mul]
          exact hno_root r hroot
        · have hdeg_b : b.degree = 1 := by
            rw [Polynomial.degree_eq_natDegree hb0, h1]; rfl
          obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one hdeg_b
          have hroot : palsPoly3.eval r = 0 := by
            rw [hab, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hr, mul_zero]
          exact hno_root r hroot

/-- `x^3 + x + 1` is a primitive polynomial over `ZMod 2`. -/
theorem palsPoly3_isPrimitive : IsPrimitivePoly palsPoly3 := by
  have hirr := palsPoly3_irreducible
  have : Fact (Irreducible palsPoly3) := ⟨hirr⟩
  have hdeg : palsPoly3.natDegree = 3 := palsPoly3_natDegree
  rw [isPrimitivePoly_iff]
  refine ⟨palsPoly3_monic, hirr, by omega, ?_⟩
  rw [hdeg]
  let α : AdjoinRoot palsPoly3 := AdjoinRoot.root palsPoly3
  have hne0 : α ≠ 0 := by
    intro h0
    have hdvd : palsPoly3 ∣ X := (AdjoinRoot.mk_eq_zero).mp h0
    have hle := Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
    rw [hdeg, Polynomial.natDegree_X] at hle
    omega
  have hne1 : α ≠ 1 := by
    intro h1
    have hmk : AdjoinRoot.mk palsPoly3 (X - 1) = 0 := by
      rw [map_sub, map_one]; exact sub_eq_zero.mpr h1
    have hdvd : palsPoly3 ∣ X - 1 := (AdjoinRoot.mk_eq_zero).mp hmk
    have hX1 : (X - 1 : Polynomial (ZMod 2)) ≠ 0 := by
      intro hz
      have := congrArg (Polynomial.eval 0) hz
      simp at this
    have hle := Polynomial.natDegree_le_of_dvd hdvd hX1
    have hdeg1 : (X - 1 : Polynomial (ZMod 2)).natDegree ≤ 1 := by
      calc
        (X - 1 : Polynomial (ZMod 2)).natDegree ≤ max (X : Polynomial (ZMod 2)).natDegree
            (1 : Polynomial (ZMod 2)).natDegree := Polynomial.natDegree_sub_le _ _
        _ ≤ 1 := by simp
    omega
  let pb := AdjoinRoot.powerBasis palsPoly3_monic.ne_zero
  let _instFin : Fintype (AdjoinRoot palsPoly3) :=
    Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.toEquiv.symm
  have hcard : Fintype.card (AdjoinRoot palsPoly3) = 8 := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, AdjoinRoot.powerBasis_dim, hdeg]
    norm_num
  have hpow7 : α ^ 7 = 1 := by
    have h7 : Fintype.card (AdjoinRoot palsPoly3) - 1 = 7 := by rw [hcard]
    rw [← h7]
    exact FiniteField.pow_card_sub_one_eq_one α hne0
  have hord_dvd : orderOf α ∣ 7 := orderOf_dvd_of_pow_eq_one hpow7
  have hord_eq : orderOf α = 7 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hord_dvd with h1 | h7
    · exact absurd (orderOf_eq_one_iff.mp h1) hne1
    · exact h7
  exact (IsPrimitiveRoot.iff_orderOf).mpr hord_eq

/-- Unconditional non-degenerate 2-LFSR witness inhabiting `syncBank_minimalPeriod_eq_prod`:
degrees `3` (`x^3 + x + 1`) and `32` (`palsMessageKeyPoly`), with exact joint minimal period
`(2 ^ 3 - 1) * (2 ^ 32 - 1) = 30064771065`. -/
theorem syncBank_minimalPeriod_witness :
    let p : Fin 2 → Polynomial (ZMod 2) := ![palsPoly3, palsMessageKeyPoly]
    let s : ∀ i : Fin 2, Cslib.BitString (p i).natDegree := fun _ _ ↦ true
    Function.minimalPeriod (syncBankStep p) (fun i ↦ List.ofFn (s i)) = 30064771065 := by
  intro p s
  have hp : ∀ i : Fin 2, IsPrimitivePoly (p i) := by
    intro i
    fin_cases i
    · exact palsPoly3_isPrimitive
    · exact palsMessageKeyPoly_isPrimitive
  have hdeg0 : (p 0).natDegree = 3 := palsPoly3_natDegree
  have hdeg1 : (p 1).natDegree = 32 := palsMessageKeyPoly_natDegree
  have hcop : Pairwise fun i j : Fin 2 ↦ Nat.Coprime (p i).natDegree (p j).natDegree := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change (p 0).natDegree.Coprime (p 1).natDegree; rw [hdeg0, hdeg1]; decide
    · change (p 1).natDegree.Coprime (p 0).natDegree; rw [hdeg1, hdeg0]; decide
    · exact absurd rfl hij
  have hs : ∀ i : Fin 2, s i ≠ fun _ ↦ false := by
    intro i h0
    have hpos : 0 < (p i).natDegree := (hp i).natDegree_pos
    have ht := congrFun h0 ⟨0, hpos⟩
    exact Bool.false_ne_true ht.symm
  rw [syncBank_minimalPeriod_eq_prod p hp hcop s hs, Fin.prod_univ_two, hdeg0, hdeg1]
  norm_num

/-! ### 3. Section VII.B: Key-Space Equations (6)–(9), Disproof, and Sharp Repair -/

/-- Total joint key space `∏ i, (2 ^ L_i - 1) * U_i` of Section VII.B, Eq. (7). -/
noncomputable def palsJointKeySpace : ℕ :=
  ∏ i : Fin 8, (2 ^ lfsrLengths i - 1) * primPolyCount (lfsrLengths i)

/-- Separate-LFSR (divide-and-conquer) key space `∑ i, (2 ^ L_i - 1) * U_i` of
Section VII.B, Eq. (8). -/
noncomputable def palsSplitKeySpace : ℕ :=
  ∑ i : Fin 8, (2 ^ lfsrLengths i - 1) * primPolyCount (lfsrLengths i)

/-- Literal sum `∑ i, 2 ^ (L_i - 1) * (2 ^ L_i - 1)` written in Section VII.B, Eq. (9). -/
def palsEq9Sum : ℕ :=
  ∑ i : Fin 8, 2 ^ (lfsrLengths i - 1) * (2 ^ lfsrLengths i - 1)

private theorem eq9_pair_gt {a b c d : ℕ} (h1 : a * b = c) (h2 : a ≤ c) (h3 : a < d) :
    c < a * (b - 1) + d := by
  have h0 : a * (b - 1) + a = c := by
    rw [Nat.mul_sub, mul_one, h1, Nat.sub_add_cancel h2]
  omega

/-- The literal expression written on the left-hand side of Eq. (9) indeed strictly exceeds
`2 ^ 477`. -/
theorem palsEq9Sum_gt_two_pow_477 : 2 ^ 477 < palsEq9Sum := by
  have hsub : ({0, 7} : Finset (Fin 8)) ⊆ Finset.univ := Finset.subset_univ _
  have hle : (∑ i ∈ ({0, 7} : Finset (Fin 8)),
      2 ^ (lfsrLengths i - 1) * (2 ^ lfsrLengths i - 1)) ≤ palsEq9Sum :=
    Finset.sum_le_sum_of_subset hsub
  have h07 : (0 : Fin 8) ≠ 7 := by decide
  rw [Finset.sum_pair h07] at hle
  have hL0 : lfsrLengths 0 = 239 := rfl
  have hL7 : lfsrLengths 7 = 229 := rfl
  have h238 : 239 - 1 = 238 := rfl
  have h228 : 229 - 1 = 228 := rfl
  rw [hL0, hL7, h238, h228] at hle
  have h1 : 2 ^ 238 * 2 ^ 239 = 2 ^ 477 :=
    (two_pow_eq_mul_of_add (a := 238) (b := 239) (c := 477) rfl).symm
  have h2 : 2 ^ 238 ≤ 2 ^ 477 := two_pow_le_two_pow (by decide)
  have h3 : 2 ^ 238 < 2 ^ 228 * (2 ^ 229 - 1) := by
    have hlt1 : 2 ^ 10 < 2 ^ 229 - 1 := by
      have hle' : 2 ^ 11 ≤ 2 ^ 229 := two_pow_le_two_pow (by decide)
      have hlt' : 2 ^ 10 + 1 < 2 ^ 11 := by norm_num
      exact Nat.lt_sub_of_add_lt (lt_of_lt_of_le hlt' hle')
    rw [two_pow_eq_mul_of_add (a := 228) (b := 10) (c := 238) rfl]
    exact Nat.mul_lt_mul_of_pos_left hlt1 (Nat.pow_pos (by decide))
  exact lt_of_lt_of_le (eq9_pair_gt h1 h2 h3) hle

/-- **Disproof of the Eq. (9) substitution `U_L = 2 ^ (L - 1)`**: for every degree `L ≥ 3`, the
exact primitive-polynomial count `U_L = φ(2 ^ L - 1) / L` is strictly smaller than `2 ^ (L - 1)`. -/
theorem primPolyCount_lt_two_pow_sub_one {L : ℕ} (hL : 3 ≤ L) :
    primPolyCount L < 2 ^ (L - 1) := by
  have hmul : L * primPolyCount L = Nat.totient (2 ^ L - 1) :=
    mul_primPolyCount (by omega)
  have hle : Nat.totient (2 ^ L - 1) ≤ 2 ^ L - 1 := Nat.totient_le _
  have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
    have : L = 1 + (L - 1) := by omega
    conv_lhs => rw [this, Nat.pow_add, Nat.pow_one]
  have hlt : L * primPolyCount L < L * 2 ^ (L - 1) := by
    calc
      L * primPolyCount L = Nat.totient (2 ^ L - 1) := hmul
      _ ≤ 2 ^ L - 1 := hle
      _ < 2 ^ L := by
        have : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by decide)
        omega
      _ = 2 * 2 ^ (L - 1) := hpow
      _ < L * 2 ^ (L - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
  exact Nat.lt_of_mul_lt_mul_left hlt

private theorem rewrite_h0_helper {a b c d : ℕ}
    (ht : a * b < 2 ^ c) (ha : a = 239) (hc : c = 20 + d) :
    239 * b < 2 ^ 20 * 2 ^ d := by
  rw [ha, hc, Nat.pow_add] at ht
  exact ht

private theorem split_upper_helper {t0 R n Q A : ℕ}
    (h0 : 239 * t0 < 2 ^ 20 * 2 ^ n) (hR : R ≤ 7 * 2 ^ n)
    (hQ : Q = 2 ^ 13 * 2 ^ n) (hA : A = t0 + R) : A < Q := by
  have hP : 0 < 2 ^ n := Nat.two_pow_pos n
  have hmul : 239 * A < 239 * Q := by
    rw [hA, mul_add, hQ]
    have hstep : 239 * R ≤ 239 * (7 * 2 ^ n) := Nat.mul_le_mul_left 239 hR
    have h1 : 239 * t0 + 239 * R < 2 ^ 20 * 2 ^ n + 239 * (7 * 2 ^ n) :=
      Nat.add_lt_add_of_lt_of_le h0 hstep
    have hc : 2 ^ 20 + 239 * 7 < 239 * 2 ^ 13 := by norm_num
    have h2 : 2 ^ 20 * 2 ^ n + 239 * (7 * 2 ^ n) < 239 * (2 ^ 13 * 2 ^ n) := by
      have ha : 2 ^ 20 * 2 ^ n + 239 * (7 * 2 ^ n) = (2 ^ 20 + 239 * 7) * 2 ^ n := by ring
      have hb : 239 * (2 ^ 13 * 2 ^ n) = (239 * 2 ^ 13) * 2 ^ n := by ring
      rw [ha, hb]
      exact Nat.mul_lt_mul_of_pos_right hc hP
    exact lt_trans h1 h2
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Upper bound on the true Eq. (8) split key space**: `palsSplitKeySpace < 2 ^ 471`. -/
theorem palsSplitKeySpace_lt_two_pow_471 : palsSplitKeySpace < 2 ^ 471 := by
  have hterm_le : ∀ i : Fin 8,
      lfsrLengths i * ((2 ^ lfsrLengths i - 1) * primPolyCount (lfsrLengths i)) <
        2 ^ (2 * lfsrLengths i) := by
    intro i
    have h163 : 163 ≤ lfsrLengths i := initWindowCount_le_lfsrLengths i
    have hL : 1 ≤ lfsrLengths i := by omega
    have hmul : lfsrLengths i * primPolyCount (lfsrLengths i) =
        Nat.totient (2 ^ lfsrLengths i - 1) := mul_primPolyCount hL
    have htot : Nat.totient (2 ^ lfsrLengths i - 1) < 2 ^ lfsrLengths i := by
      have h1 : 1 ≤ 2 ^ lfsrLengths i := Nat.one_le_pow _ _ (by decide)
      exact lt_of_le_of_lt (Nat.totient_le _) (by omega)
    have hsub : 2 ^ lfsrLengths i - 1 < 2 ^ lfsrLengths i := by
      have h1 : 1 ≤ 2 ^ lfsrLengths i := Nat.one_le_pow _ _ (by decide)
      omega
    calc
      lfsrLengths i * ((2 ^ lfsrLengths i - 1) * primPolyCount (lfsrLengths i))
          = (2 ^ lfsrLengths i - 1) * (lfsrLengths i * primPolyCount (lfsrLengths i)) := by ring
      _ = (2 ^ lfsrLengths i - 1) * Nat.totient (2 ^ lfsrLengths i - 1) := by rw [hmul]
      _ < 2 ^ lfsrLengths i * 2 ^ lfsrLengths i := Nat.mul_lt_mul'' hsub htot
      _ = 2 ^ (2 * lfsrLengths i) := by rw [← Nat.pow_add, two_mul]
  have h0 : 239 * ((2 ^ lfsrLengths 0 - 1) * primPolyCount (lfsrLengths 0)) <
      2 ^ 20 * 2 ^ 458 :=
    rewrite_h0_helper (hterm_le 0) (rfl : lfsrLengths 0 = 239)
      (by decide : 2 * lfsrLengths 0 = 20 + 458)
  have hrest : ∀ i : Fin 8, i ≠ 0 →
      (2 ^ lfsrLengths i - 1) * primPolyCount (lfsrLengths i) < 2 ^ 458 := by
    intro i hi
    have hLle : lfsrLengths i ≤ 229 := by
      fin_cases i
      · exact absurd rfl hi
      all_goals decide
    have h163 : 163 ≤ lfsrLengths i := initWindowCount_le_lfsrLengths i
    have hLpos : 1 ≤ lfsrLengths i := by omega
    have hbound := hterm_le i
    have h1 : (2 ^ lfsrLengths i - 1) * primPolyCount (lfsrLengths i) ≤
        lfsrLengths i * ((2 ^ lfsrLengths i - 1) * primPolyCount (lfsrLengths i)) :=
      Nat.le_mul_of_pos_left _ hLpos
    have hpow : 2 ^ (2 * lfsrLengths i) ≤ 2 ^ 458 := two_pow_le_two_pow (by omega)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hbound hpow)
  have hsplit : palsSplitKeySpace =
      (2 ^ lfsrLengths 0 - 1) * primPolyCount (lfsrLengths 0) +
        ∑ i ∈ Finset.univ.erase (0 : Fin 8),
          (2 ^ lfsrLengths i - 1) * primPolyCount (lfsrLengths i) := by
    unfold palsSplitKeySpace
    exact (Finset.add_sum_erase Finset.univ
      (fun i : Fin 8 ↦ (2 ^ lfsrLengths i - 1) * primPolyCount (lfsrLengths i))
      (Finset.mem_univ (0 : Fin 8))).symm
  have hsum_rest : (∑ i ∈ Finset.univ.erase (0 : Fin 8),
      (2 ^ lfsrLengths i - 1) * primPolyCount (lfsrLengths i)) ≤ 7 * 2 ^ 458 := by
    have hle : (∑ i ∈ Finset.univ.erase (0 : Fin 8),
        (2 ^ lfsrLengths i - 1) * primPolyCount (lfsrLengths i)) ≤
        ∑ _i ∈ Finset.univ.erase (0 : Fin 8), 2 ^ 458 :=
      Finset.sum_le_sum fun i hi ↦ le_of_lt (hrest i (Finset.ne_of_mem_erase hi))
    have hconst : (∑ _i ∈ Finset.univ.erase (0 : Fin 8), 2 ^ 458) = 7 * 2 ^ 458 := by
      have hcard : #(Finset.univ.erase (0 : Fin 8)) = 7 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_const, hcard, smul_eq_mul]
    exact le_trans hle (le_of_eq hconst)
  have hQ : 2 ^ 471 = 2 ^ 13 * 2 ^ 458 :=
    two_pow_eq_mul_of_add (a := 13) (b := 458) (c := 471) rfl
  exact split_upper_helper h0 hsum_rest hQ hsplit

/-- **Disproof of `2 ^ 477 < palsSplitKeySpace`** (Section VII.B, Eqs. (8)–(9)): the true split
key space `∑ U_i (2 ^ L_i - 1)` is strictly less than `2 ^ 471`, hence does NOT exceed `2 ^ 477`. -/
theorem not_two_pow_477_lt_palsSplitKeySpace : ¬ (2 ^ 477 < palsSplitKeySpace) := by
  have hlt := palsSplitKeySpace_lt_two_pow_471
  have hpow : 2 ^ 471 < 2 ^ 477 := two_pow_lt_two_pow (by norm_num)
  exact not_lt.mpr (le_of_lt (lt_trans hlt hpow))

/-! ### 4. Mersenne Prime-Divisor Lower Bound & Sharp Repair of Eqs. (7)–(9) -/

/-- **Mersenne Prime-Divisor Lemma**: for any odd prime `p`, every prime divisor `q` of
`2 ^ p - 1` satisfies `2 * p + 1 ≤ q` (since `q` is odd and `orderOf (2 : ZMod q) = p ∣ q - 1`). -/
theorem mersenne_prime_divisor_ge {p q : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hq : Nat.Prime q) (hdvd : q ∣ 2 ^ p - 1) :
    2 * p + 1 ≤ q := by
  have hq_ne2 : q ≠ 2 := by
    intro h2
    subst h2
    have heven : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
    have hdvd1 : 2 ∣ 1 := by
      have := (Nat.dvd_add_right hdvd).mp (by rwa [Nat.sub_add_cancel h1])
      exact this
    omega
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have h2_ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    have hle := Nat.le_of_dvd (by decide) hd
    have hq2 := hq.two_le
    omega
  have h2_ne1 : (2 : ZMod q) ≠ 1 := by
    intro h1
    have h21 : (2 : ZMod q) - 1 = 0 := sub_eq_zero.mpr h1
    have hsub : ((1 : ℕ) : ZMod q) = 0 := by
      rwa [show (2 : ZMod q) - 1 = ((1 : ℕ) : ZMod q) by norm_num] at h21
    have hd : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp hsub
    have hle := Nat.le_of_dvd (by decide) hd
    have hq2 := hq.two_le
    omega
  have hpow_p : (2 : ZMod q) ^ p = 1 := by
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
    have hz : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
    exact sub_eq_zero.mp hz
  have hord_dvd : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one hpow_p
  have hord_eq : orderOf (2 : ZMod q) = p := by
    rcases (Nat.dvd_prime hp).mp hord_dvd with h1 | hpeq
    · exact absurd (orderOf_eq_one_iff.mp h1) h2_ne1
    · exact hpeq
  have hfermat : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
  have hp_dvd : p ∣ q - 1 := by
    rw [← hord_eq]
    exact orderOf_dvd_of_pow_eq_one hfermat
  have h2_dvd : 2 ∣ q - 1 := by
    have hodd : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with h | h
      · exact absurd h hq_ne2
      · exact h
    omega
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  have h2p_dvd : 2 * p ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  have hq1_pos : 0 < q - 1 := by have := hq.two_le; omega
  have hle : 2 * p ≤ q - 1 := Nat.le_of_dvd hq1_pos h2p_dvd
  omega

private theorem bernoulli_sub_le_pow (r : ℚ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    1 - (k : ℚ) * r ≤ (1 - r) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hnonneg : 0 ≤ 1 - r := by linarith
    have h1 : (1 - (k : ℚ) * r) * (1 - r) ≤ (1 - r) ^ k * (1 - r) :=
      mul_le_mul_of_nonneg_right ih hnonneg
    have h2 : 1 - ((k : ℚ) + 1) * r ≤ (1 - (k : ℚ) * r) * (1 - r) := by
      have hkr : 0 ≤ (k : ℚ) * r * r := by positivity
      linarith
    exact le_trans h2 h1

/-- Euler-totient lower bound for Mersenne numbers `2 ^ p - 1` (`p` odd prime): if
`2 ^ p ≤ (2 * p + 1) ^ K`, then `2 ^ p - 1` has fewer than `K` distinct prime factors and
`(2 * p + 1 - K) * (2 ^ p - 1) ≤ (2 * p + 1) * φ(2 ^ p - 1)`. -/
theorem totient_mersenne_prime_lower {p K : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hK : 2 ^ p ≤ (2 * p + 1) ^ K) :
    (2 * p + 1 - K) * (2 ^ p - 1) ≤ (2 * p + 1) * Nat.totient (2 ^ p - 1) := by
  set N := 2 ^ p - 1
  set S := N.primeFactors
  have hNpos : 0 < N := by
    have : 2 ≤ 2 ^ p := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp.one_le
    omega
  have hq_ge : ∀ q ∈ S, 2 * p + 1 ≤ q := by
    intro q hq
    exact mersenne_prime_divisor_ge hp hp2 (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hq)
  have hcard_lt : #S < K := by
    have hprod_le : (2 * p + 1) ^ #S ≤ N := by
      calc
        (2 * p + 1) ^ #S = ∏ _q ∈ S, (2 * p + 1) := (Finset.prod_const _).symm
        _ ≤ ∏ q ∈ S, q := Finset.prod_le_prod fun q hq ↦ hq_ge q hq
        _ ≤ N := Nat.le_of_dvd hNpos (Nat.prod_primeFactors_dvd N)
    have hlt : (2 * p + 1) ^ #S < (2 * p + 1) ^ K := by
      calc
        (2 * p + 1) ^ #S ≤ N := hprod_le
        _ < 2 ^ p := by omega
        _ ≤ (2 * p + 1) ^ K := hK
    have hbase : 1 < 2 * p + 1 := by have := hp.two_le; omega
    exact (Nat.pow_lt_pow_iff_right hbase).mp hlt
  by_cases hKgt : 2 * p + 1 ≤ K
  · have : 2 * p + 1 - K = 0 := Nat.sub_eq_zero_of_le hKgt
    rw [this, zero_mul]
    exact Nat.zero_le _
  · push Not at hKgt
    have hq_eq : (Nat.totient N : ℚ) = (N : ℚ) * ∏ q ∈ S, (1 - (q : ℚ)⁻¹) :=
      Nat.totient_eq_mul_prod_factors N
    have hBpos : (0 : ℚ) < (2 * p + 1 : ℚ) := by positivity
    have hr0 : (0 : ℚ) ≤ ((2 * p + 1 : ℚ))⁻¹ := by positivity
    have hr1 : ((2 * p + 1 : ℚ))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hBpos]
      have : (1 : ℕ) ≤ 2 * p + 1 := by omega
      exact_mod_cast this
    have hprod_ge : (1 - ((2 * p + 1 : ℚ))⁻¹) ^ #S ≤ ∏ q ∈ S, (1 - (q : ℚ)⁻¹) := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun q hq ↦ ?_
      have hle : (2 * p + 1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_ge q hq
      have hinv : (q : ℚ)⁻¹ ≤ ((2 * p + 1 : ℚ))⁻¹ := inv_anti₀ hBpos hle
      linarith
    have hbern := bernoulli_sub_le_pow ((2 * p + 1 : ℚ))⁻¹ hr0 hr1 #S
    have hK_le : ((#S : ℕ) : ℚ) ≤ (K : ℚ) := by exact_mod_cast le_of_lt hcard_lt
    have hlin : 1 - (K : ℚ) * ((2 * p + 1 : ℚ))⁻¹ ≤ 1 - ((#S : ℕ) : ℚ) * ((2 * p + 1 : ℚ))⁻¹ := by
      have := mul_le_mul_of_nonneg_right hK_le hr0
      linarith
    have htot_ge : (N : ℚ) * (1 - (K : ℚ) * ((2 * p + 1 : ℚ))⁻¹) ≤ (Nat.totient N : ℚ) := by
      rw [hq_eq]
      exact mul_le_mul_of_nonneg_left (le_trans (le_trans hlin hbern) hprod_ge) (by positivity)
    have hmul_q : ((2 * p + 1 - K : ℕ) : ℚ) * (N : ℚ) ≤
        ((2 * p + 1 : ℕ) : ℚ) * (Nat.totient N : ℚ) := by
      have hcast_sub : ((2 * p + 1 - K : ℕ) : ℚ) = (2 * p + 1 : ℚ) - (K : ℚ) := by
        rw [Nat.cast_sub (le_of_lt hKgt)]
        push_cast
        ring
      rw [hcast_sub]
      have hmul := mul_le_mul_of_nonneg_left htot_ge (le_of_lt hBpos)
      have hident : (2 * p + 1 : ℚ) * ((N : ℚ) * (1 - (K : ℚ) * ((2 * p + 1 : ℚ))⁻¹)) =
          ((2 * p + 1 : ℚ) - (K : ℚ)) * (N : ℚ) := by
        field_simp [hBpos.ne']
      rw [hident] at hmul
      simpa using hmul
    exact_mod_cast hmul_q

private theorem rewrite_mersenne_totient_239 {A T U : ℕ}
    (htot : (2 * 239 + 1 - 30) * A ≤ (2 * 239 + 1) * T)
    (hdiv : 239 * U = T) :
    449 * A ≤ 479 * (239 * U) := by
  rw [← hdiv] at htot
  exact htot

private theorem single_le_sum_at_zero {f : ℕ → ℕ} {L : Fin 8 → ℕ} {n : ℕ} (h0 : L 0 = n) :
    f n ≤ ∑ i : Fin 8, f (L i) := by
  rw [← h0]
  exact Finset.single_le_sum (f := fun i : Fin 8 ↦ f (L i))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin 8))

private theorem pow_two_sq_eq_mul_of {a b c k : ℕ} (h : a * 2 = b + c) (hk : 2 ^ b = k) :
    (2 ^ a) ^ 2 = k * 2 ^ c := by
  rw [← hk, ← Nat.pow_mul, h, Nat.pow_add]

private theorem mul_two_pow_eq_sq {a b c : ℕ} (h : a + b = c * 2) :
    2 ^ a * 2 ^ b = (2 ^ c) ^ 2 := by
  rw [← Nat.pow_add, h, Nat.pow_mul]

private theorem split_lower_helper {A U S B : ℕ}
    (hA : 1 ≤ A) (hU : 449 * (A - 1) ≤ 479 * (239 * U))
    (hS : (A - 1) * U ≤ S) (hAB : A ^ 2 = 256 * B)
    (hdiff : 449 * (2 * A) < 463 * B) : B < S := by
  have hscaled : 449 * (A - 1) ^ 2 ≤ 114481 * S := by
    have h1 : 449 * (A - 1) ^ 2 ≤ 479 * (239 * U) * (A - 1) := by
      calc
        449 * (A - 1) ^ 2 = 449 * (A - 1) * (A - 1) := by ring
        _ ≤ 479 * (239 * U) * (A - 1) := Nat.mul_le_mul_right _ hU
    have h2 : 479 * (239 * U) * (A - 1) = 114481 * ((A - 1) * U) := by ring
    rw [h2] at h1
    exact le_trans h1 (Nat.mul_le_mul_left 114481 hS)
  have hsq : A ^ 2 ≤ (A - 1) ^ 2 + 2 * A := by
    zify [hA]
    nlinarith
  have hlow : 114481 * B < 449 * (A - 1) ^ 2 := by
    have h1 : 449 * A ^ 2 = 114944 * B := by rw [hAB]; ring
    have h2 : 449 * A ^ 2 ≤ 449 * (A - 1) ^ 2 + 449 * (2 * A) := by nlinarith
    omega
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hlow hscaled)

/-- **Sharp Repair of Section VII.B, Eqs. (8)–(9)**: the exact split key space
`palsSplitKeySpace = ∑ (2 ^ L_i - 1) * U_i` lies strictly in `(2 ^ 470, 2 ^ 471)` (exact binary
order of magnitude `470`). -/
theorem palsSplitKeySpace_bounds :
    2 ^ 470 < palsSplitKeySpace ∧ palsSplitKeySpace < 2 ^ 471 := by
  refine ⟨?_, palsSplitKeySpace_lt_two_pow_471⟩
  have hK : 2 ^ 239 ≤ (2 * 239 + 1) ^ 30 := by
    calc
      2 ^ 239 ≤ 2 ^ 240 := Nat.pow_le_pow_right (by decide) (by decide)
      _ = (2 ^ 8) ^ 30 := two_pow_eq_pow_of_mul (a := 8) (b := 30) (c := 240) rfl
      _ ≤ (2 * 239 + 1) ^ 30 := Nat.pow_le_pow_left (by norm_num) 30
  have htot := totient_mersenne_prime_lower (p := 239) (K := 30)
    (by norm_num) (by decide) hK
  have hdiv : 239 * primPolyCount 239 = Nat.totient (2 ^ 239 - 1) :=
    mul_primPolyCount (by decide)
  have hU : 449 * (2 ^ 239 - 1) ≤ 479 * (239 * primPolyCount 239) :=
    rewrite_mersenne_totient_239 htot hdiv
  have hterm0_le : (2 ^ 239 - 1) * primPolyCount 239 ≤ palsSplitKeySpace :=
    single_le_sum_at_zero (f := fun d ↦ (2 ^ d - 1) * primPolyCount d)
      (L := lfsrLengths) (rfl : lfsrLengths 0 = 239)
  have hAB : (2 ^ 239) ^ 2 = 256 * 2 ^ 470 :=
    pow_two_sq_eq_mul_of (a := 239) (b := 8) (c := 470) (k := 256) rfl (by decide)
  have hdiff : 449 * (2 * 2 ^ 239) < 463 * 2 ^ 470 := by
    have h240 : 2 * 2 ^ 239 = 2 ^ 240 := by
      have h := (two_pow_eq_mul_of_add (a := 1) (b := 239) (c := 240) rfl).symm
      rwa [Nat.pow_one] at h
    have h470 : 2 ^ 470 = 2 ^ 230 * 2 ^ 240 :=
      two_pow_eq_mul_of_add (a := 230) (b := 240) (c := 470) rfl
    have h449_lt : 449 < 463 * 2 ^ 230 := by
      have h1 : 1 ≤ 2 ^ 230 := Nat.one_le_pow _ _ (by decide)
      have h2 : 463 ≤ 463 * 2 ^ 230 := Nat.le_mul_of_pos_right 463 h1
      exact lt_of_lt_of_le (by decide) h2
    rw [h240, h470, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h449_lt (Nat.two_pow_pos 240)
  exact split_lower_helper (Nat.one_le_pow _ _ (by decide)) hU hterm0_le hAB hdiff

private theorem joint_lower_helper {P J L K1 K2 : ℕ}
    (hprod : P ^ 2 ≤ K1 * J) (hK : K1 = K2) (hper : K2 * L < P ^ 2) : L < J := by
  rw [hK] at hprod
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hper hprod)

private theorem joint_upper_helper {J U K1 K2 W : ℕ}
    (hprod : K1 * J < W) (hK : K1 = K2) (hW : W = K2 * U) : J < U := by
  rw [hK, hW] at hprod
  exact Nat.lt_of_mul_lt_mul_left hprod

private theorem prod_two_pow_double_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {S a b : ℕ} (hsum : ∑ i ∈ s, f i = S) (he : 2 * S = a + b) :
    (∏ i ∈ s, 2 ^ (2 * f i)) = 2 ^ a * 2 ^ b := by
  rw [nat_prod_pow_eq_pow_sum, ← Finset.mul_sum, hsum, he, Nat.pow_add]

/-- **Section VII.B, Eq. (7) Joint Key-Space Bounds**:
`2 ^ 3126 < palsJointKeySpace < 2 ^ 3144`. -/
theorem palsJointKeySpace_bounds :
    2 ^ 3126 < palsJointKeySpace ∧ palsJointKeySpace < 2 ^ 3144 := by
  constructor
  · have hfactor : ∀ i : Fin 8,
        (2 ^ lfsrLengths i - 1) ^ 2 ≤
          512 * ((2 ^ lfsrLengths i - 1) * primPolyCount (lfsrLengths i)) := by
      intro i
      have hp : Nat.Prime (lfsrLengths i) := lfsrLengths_prime i
      have hge163 : 163 ≤ lfsrLengths i := initWindowCount_le_lfsrLengths i
      have hle239 : lfsrLengths i ≤ 239 := by fin_cases i <;> decide
      have hp2 : lfsrLengths i ≠ 2 := by omega
      have hK : 2 ^ lfsrLengths i ≤ (2 * lfsrLengths i + 1) ^ 30 := by
        calc
          2 ^ lfsrLengths i ≤ 2 ^ 240 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = (2 ^ 8) ^ 30 := two_pow_eq_pow_of_mul (a := 8) (b := 30) (c := 240) rfl
          _ ≤ (2 * lfsrLengths i + 1) ^ 30 := Nat.pow_le_pow_left (by omega) 30
      have htot := totient_mersenne_prime_lower hp hp2 hK
      have hhalf : 2 ^ lfsrLengths i - 1 ≤ 2 * Nat.totient (2 ^ lfsrLengths i - 1) := by
        have h2 : 2 * lfsrLengths i + 1 ≤ 2 * (2 * lfsrLengths i + 1 - 30) := by omega
        have hmul : (2 * lfsrLengths i + 1) * (2 ^ lfsrLengths i - 1) ≤
            (2 * lfsrLengths i + 1) * (2 * Nat.totient (2 ^ lfsrLengths i - 1)) := by
          calc
            (2 * lfsrLengths i + 1) * (2 ^ lfsrLengths i - 1)
                ≤ 2 * ((2 * lfsrLengths i + 1 - 30) * (2 ^ lfsrLengths i - 1)) := by
              rw [← mul_assoc]
              exact Nat.mul_le_mul_right _ h2
            _ ≤ 2 * ((2 * lfsrLengths i + 1) * Nat.totient (2 ^ lfsrLengths i - 1)) :=
              Nat.mul_le_mul_left 2 htot
            _ = (2 * lfsrLengths i + 1) * (2 * Nat.totient (2 ^ lfsrLengths i - 1)) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
      have hdiv : lfsrLengths i * primPolyCount (lfsrLengths i) =
          Nat.totient (2 ^ lfsrLengths i - 1) := mul_primPolyCount (by omega)
      have h512 : 2 ^ lfsrLengths i - 1 ≤ 512 * primPolyCount (lfsrLengths i) := by
        calc
          2 ^ lfsrLengths i - 1 ≤ 2 * Nat.totient (2 ^ lfsrLengths i - 1) := hhalf
          _ = (2 * lfsrLengths i) * primPolyCount (lfsrLengths i) := by rw [← hdiv, mul_assoc]
          _ ≤ 512 * primPolyCount (lfsrLengths i) := Nat.mul_le_mul_right _ (by omega)
      calc
        (2 ^ lfsrLengths i - 1) ^ 2 = (2 ^ lfsrLengths i - 1) * (2 ^ lfsrLengths i - 1) := sq _
        _ ≤ (2 ^ lfsrLengths i - 1) * (512 * primPolyCount (lfsrLengths i)) :=
          Nat.mul_le_mul_left _ h512
        _ = 512 * ((2 ^ lfsrLengths i - 1) * primPolyCount (lfsrLengths i)) := by ring
    have hprod := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin 8))) fun i _ ↦ hfactor i
    rw [Finset.prod_mul_distrib, nat_prod_const, Finset.card_univ, Fintype.card_fin,
      ← nat_prod_pow] at hprod
    have h512 : 512 ^ 8 = 2 ^ 72 := by norm_num
    have hper : 2 ^ 72 * 2 ^ 3126 < palsBankPeriod ^ 2 := by
      rw [mul_two_pow_eq_sq (a := 72) (b := 3126) (c := 1599) rfl]
      exact Nat.pow_lt_pow_left palsBankPeriod_bounds.1 (by decide)
    exact joint_lower_helper hprod h512 hper
  · have hfactor : ∀ i : Fin 8,
        128 * ((2 ^ lfsrLengths i - 1) * primPolyCount (lfsrLengths i)) <
          2 ^ (2 * lfsrLengths i) := by
      intro i
      have h163 : 163 ≤ lfsrLengths i := initWindowCount_le_lfsrLengths i
      have hge : 128 ≤ lfsrLengths i := by omega
      have hdiv : lfsrLengths i * primPolyCount (lfsrLengths i) =
          Nat.totient (2 ^ lfsrLengths i - 1) := mul_primPolyCount (by omega)
      have htot : Nat.totient (2 ^ lfsrLengths i - 1) < 2 ^ lfsrLengths i := by
        have h1 : 1 ≤ 2 ^ lfsrLengths i := Nat.one_le_pow _ _ (by decide)
        exact lt_of_le_of_lt (Nat.totient_le _) (by omega)
      have hsub : 2 ^ lfsrLengths i - 1 < 2 ^ lfsrLengths i := by
        have h1 : 1 ≤ 2 ^ lfsrLengths i := Nat.one_le_pow _ _ (by decide)
        omega
      calc
        128 * ((2 ^ lfsrLengths i - 1) * primPolyCount (lfsrLengths i))
            ≤ lfsrLengths i * ((2 ^ lfsrLengths i - 1) * primPolyCount (lfsrLengths i)) :=
          Nat.mul_le_mul_right _ hge
        _ = (2 ^ lfsrLengths i - 1) * (lfsrLengths i * primPolyCount (lfsrLengths i)) := by ring
        _ = (2 ^ lfsrLengths i - 1) * Nat.totient (2 ^ lfsrLengths i - 1) := by rw [hdiv]
        _ < 2 ^ lfsrLengths i * 2 ^ lfsrLengths i := Nat.mul_lt_mul'' hsub htot
        _ = 2 ^ (2 * lfsrLengths i) := by rw [← Nat.pow_add, two_mul]
    have hprod := prod_lt_prod_nat Finset.univ_nonempty (fun i _ ↦ hfactor i)
    rw [Finset.prod_mul_distrib, nat_prod_const, Finset.card_univ, Fintype.card_fin] at hprod
    have h128 : 128 ^ 8 = 2 ^ 56 := by norm_num
    have hrhs : (∏ i : Fin 8, 2 ^ (2 * lfsrLengths i)) = 2 ^ 56 * 2 ^ 3144 :=
      prod_two_pow_double_eq Finset.univ lfsrLengths sum_lfsrLengths (by decide)
    exact joint_upper_helper hprod h128 hrhs

/-! ### 5. Section VII.D & E: Time-Memory Tradeoff & Divide-and-Conquer Bounds -/

/-- Time complexity factor `(n + m ^ 2) * (2 ^ m + 2 ^ (n - m))` of the birthday-paradox TMTO
attack in Section VII.D, Eq. (10). -/
def tmtoTime (n m : ℕ) : ℕ :=
  (n + m ^ 2) * (2 ^ m + 2 ^ (n - m))

/-- Memory complexity factor `(n + m) * 2 ^ m` of the birthday-paradox TMTO attack in
Section VII.D, Eq. (11). -/
def tmtoMemory (n m : ℕ) : ℕ :=
  (n + m) * 2 ^ m

/-- Optimal TMTO tradeoff balance (Section VII.D): for an even state size `n = 2 * m`, the
exponential factor `2 ^ k + 2 ^ (2 * m - k)` is minimized at `k = m`, where it equals
`2 ^ (m + 1)`. -/
theorem tmto_tradeoff_balance (m k : ℕ) (hk : k ≤ 2 * m) :
    2 ^ (m + 1) ≤ 2 ^ k + 2 ^ (2 * m - k) := by
  have hsq : (2 ^ (m + 1)) ^ 2 ≤ (2 ^ k + 2 ^ (2 * m - k)) ^ 2 := by
    zify
    have hprod : ((2 : ℤ) ^ k) * ((2 : ℤ) ^ (2 * m - k)) = ((2 : ℤ) ^ m) ^ 2 := by
      rw [← pow_add, ← pow_mul, Nat.add_sub_of_le hk, mul_comm]
    have hnonneg : (0 : ℤ) ≤ ((2 : ℤ) ^ k - (2 : ℤ) ^ (2 * m - k)) ^ 2 := sq_nonneg _
    have hexp : ((2 : ℤ) ^ k + (2 : ℤ) ^ (2 * m - k)) ^ 2 =
        ((2 : ℤ) ^ k - (2 : ℤ) ^ (2 * m - k)) ^ 2 + 4 * ((2 : ℤ) ^ k * (2 : ℤ) ^ (2 * m - k)) := by
      ring
    have hlhs : ((2 : ℤ) ^ (m + 1)) ^ 2 = 4 * ((2 : ℤ) ^ m) ^ 2 := by
      rw [pow_succ']
      ring
    rw [hexp, hprod, hlhs]
    linarith
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq

private theorem tmtoTime_double (m : ℕ) :
    tmtoTime (2 * m) m = (2 * (2 * m + m ^ 2)) * 2 ^ m := by
  unfold tmtoTime
  have hsub : 2 * m - m = m := by omega
  rw [hsub]
  ring

private theorem tmtoMemory_double (m : ℕ) :
    tmtoMemory (2 * m) m = (3 * m) * 2 ^ m := by
  unfold tmtoMemory
  ring

/-- Exact value of the PALS TMTO time formula (Eq. (12)) at `n = 1600, m = 800`. -/
theorem pals_tmtoTime_eq : tmtoTime ivLen 800 = 1283200 * 2 ^ 800 := by
  have h : ivLen = 2 * 800 := rfl
  rw [h, tmtoTime_double]
  exact congrArg (· * 2 ^ 800) (by norm_num)

private theorem mul_two_pow_between_of_lt {lo c hi n : ℕ} (h1 : lo < c) (h2 : c < hi) :
    lo * 2 ^ n < c * 2 ^ n ∧ c * 2 ^ n < hi * 2 ^ n :=
  ⟨Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos n),
    Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos n)⟩

/-- **Section VII.D, Eq. (12)**: `tmtoTime 1600 800` lies strictly in `(2 ^ 820, 2 ^ 821)` (paper
approximates the binary order as `2 ^ 820`). -/
theorem pals_tmtoTime_bounds :
    2 ^ 820 < tmtoTime ivLen 800 ∧ tmtoTime ivLen 800 < 2 ^ 821 := by
  rw [pals_tmtoTime_eq,
    two_pow_eq_mul_of_add (a := 20) (b := 800) (c := 820) rfl,
    two_pow_eq_mul_of_add (a := 21) (b := 800) (c := 821) rfl]
  exact mul_two_pow_between_of_lt (by norm_num) (by norm_num)

/-- Exact value of the PALS TMTO memory formula (Eq. (13)) at `n = 1600, m = 800`. -/
theorem pals_tmtoMemory_eq : tmtoMemory ivLen 800 = 2400 * 2 ^ 800 := by
  have h : ivLen = 2 * 800 := rfl
  rw [h, tmtoMemory_double]

/-- **Section VII.D, Eq. (13)**: `tmtoMemory 1600 800` lies strictly in `(2 ^ 811, 2 ^ 812)` (and
hence strictly exceeds the paper's stated `2 ^ 810` order of magnitude). -/
theorem pals_tmtoMemory_bounds :
    2 ^ 811 < tmtoMemory ivLen 800 ∧ tmtoMemory ivLen 800 < 2 ^ 812 := by
  rw [pals_tmtoMemory_eq,
    two_pow_eq_mul_of_add (a := 11) (b := 800) (c := 811) rfl,
    two_pow_eq_mul_of_add (a := 12) (b := 800) (c := 812) rfl]
  exact mul_two_pow_between_of_lt (by norm_num) (by norm_num)

/-- **Section VII.E**: both the TMTO memory and time requirements for PALS vastly exceed the
`2 ^ 500` threshold cited for divide-and-conquer attacks. -/
theorem pals_divide_and_conquer_threshold :
    2 ^ 500 < tmtoMemory ivLen 800 ∧ 2 ^ 500 < tmtoTime ivLen 800 := by
  constructor
  · exact lt_trans (two_pow_lt_two_pow (by norm_num)) pals_tmtoMemory_bounds.1
  · exact lt_trans (two_pow_lt_two_pow (by norm_num)) pals_tmtoTime_bounds.1

/-! ### 6. Section VII.F & G: Distinguishing and AIDA/Cube Attack Bounds -/

/-- Conservative upper bound on the number of keystream bits observable over `years` years at
`ratePerSec` bits/second (using `366` days/year and `86400` seconds/day, Section VII.F). -/
def distinguishingUpperBits (ratePerSec years : ℕ) : ℕ :=
  ratePerSec * years * 366 * 86400

/-- **Section VII.F (Distinguishing Attack)**: at `10 ^ 12` bits/s over `1000` years, an attacker
collects fewer than `10 ^ 23` bits (`~3.16 × 10 ^ 22`), which is vastly smaller than `10 ^ 480`
and the PALS period `palsBankPeriod`. -/
theorem pals_distinguishing_bound :
    distinguishingUpperBits (10 ^ 12) 1000 < 10 ^ 23 ∧
    10 ^ 23 < 10 ^ 480 ∧
    10 ^ 480 < palsBankPeriod := by
  refine ⟨?_, ?_, ten_pow_480_lt_palsBankPeriod⟩
  · unfold distinguishingUpperBits
    norm_num
  · exact ten_pow_lt_ten_pow (by norm_num)

/-- Bit-operation complexity `2 ^ (d - 1) * n + n ^ 2` of the AIDA/cube attack on a polynomial of
degree `d` in `n` secret variables (Section VII.G). -/
def cubeAttackOps (d n : ℕ) : ℕ :=
  2 ^ (d - 1) * n + n ^ 2

/-- **Section VII.G (AIDA/Cube Attack)**: for every polynomial degree `d ≥ 163` and `n ≥ 1` secret
variables, the cube attack requires strictly more than `2 ^ 162` bit operations. -/
theorem cubeAttackOps_gt_pals {d n : ℕ} (hd : 163 ≤ d) (hn : 1 ≤ n) :
    2 ^ 162 < cubeAttackOps d n := by
  unfold cubeAttackOps
  have hpow : 2 ^ 162 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : 2 ^ 162 ≤ 2 ^ (d - 1) * n := by
    calc
      2 ^ 162 ≤ 2 ^ (d - 1) := hpow
      _ = 2 ^ (d - 1) * 1 := (mul_one _).symm
      _ ≤ 2 ^ (d - 1) * n := Nat.mul_le_mul_left _ hn
  have hsq : 0 < n ^ 2 := Nat.pow_pos hn
  exact lt_of_le_of_lt hmul (Nat.lt_add_of_pos_right hsq)

/-- Every PALS LFSR degree `lfsrLengths i ∈ {163, …, 239}` satisfies the AIDA/cube attack lower
bound `2 ^ 162 < cubeAttackOps (lfsrLengths i) n` for all `n ≥ 1`. -/
theorem cubeAttackOps_gt_pals_all_lfsrs (i : Fin 8) {n : ℕ} (hn : 1 ≤ n) :
    2 ^ 162 < cubeAttackOps (lfsrLengths i) n :=
  cubeAttackOps_gt_pals (initWindowCount_le_lfsrLengths i) hn

end Papers.arxiv_1807_01115
