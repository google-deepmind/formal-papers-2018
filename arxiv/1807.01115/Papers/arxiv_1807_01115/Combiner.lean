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

public import Papers.arxiv_1807_01115.BooleanFunctions

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The PALS 1-Bit Memory Combiner: Equations (4) and (5)

This module formalizes the explicit 9-variable combining functions `h` (memory update, Eq. (4))
and `g` (keystream output, Eq. (5)) from Section VII.A of Mohammadreza Ashouri, *Design of a New
Stream Cipher: PALS* (`arXiv:1807.01115`), and proves their exact cryptographic invariants under
standard Lean axioms:

* `palsG` (`g = X₀ + X₁ + X₂ + X₃ + X₄ + X₅ + X₆ + X₇ + h_{i-1}`): balanced, `8`-resilient
  (maximal correlation immunity order `8`), algebraic degree `1` (attaining Siegenthaler's
  equality `1 + 8 = 9`), and balanced for every fixed input vector and every fixed memory bit.
* `palsH` (the 33-monomial ANF in Eq. (4)): balanced, `1`-resilient (and sharply not
  `2`-correlation-immune since `W_h({0, 1}) = 40 ≠ 0`), exact algebraic degree `7` (attaining
  Siegenthaler's maximum `9 - 1 - 1 = 7` for `1`-resilient `9`-variable Boolean functions), exact
  cryptographic nonlinearity `228` (`max |W_h| = 56`), and balanced in `(X₀, …, X₇)` for every
  fixed memory bit `X₈`.
* 1-bit memory tradeoff-breaking theorems: `palsH` maps any independent memory distribution with
  uniform inputs to a uniform next memory bit, and `palsG` with a uniform memory bit achieves full
  order-`8` independence from all eight current input bits (impossible for any non-constant
  memoryless `8`-variable Boolean function).

## Main definitions

* `Papers.arxiv_1807_01115.snocBit`: append a 1-bit memory state to an 8-bit combiner input.
* `Papers.arxiv_1807_01115.palsHMonomialMasks`: the 33 ANF monomial bitmasks of `h_i` (Eq. (4)).
* `Papers.arxiv_1807_01115.palsH`: the memory-update Boolean function `h_i` (Eq. (4)).
* `Papers.arxiv_1807_01115.palsG`: the keystream-output Boolean function `g` (Eq. (5)).
* `Papers.arxiv_1807_01115.palsCombinerStep`: one step `(x, s) ↦ (g(x, s), h(x, s))`.

## Main results

* `Papers.arxiv_1807_01115.palsG_isResilient`, `Papers.arxiv_1807_01115.palsG_algDegree`,
  `Papers.arxiv_1807_01115.palsG_golic_balanced`.
* `Papers.arxiv_1807_01115.palsH_algDegree`: exact algebraic degree `7`.
* `Papers.arxiv_1807_01115.palsH_isResilient_one` and
  `Papers.arxiv_1807_01115.palsH_not_isCorrelationImmune_two`.
* `Papers.arxiv_1807_01115.palsH_nonlinearity`: exact nonlinearity `228`.
* `Papers.arxiv_1807_01115.palsH_balanced_fixed_mem` and
  `Papers.arxiv_1807_01115.palsH_preserves_uniform_mem`.
* `Papers.arxiv_1807_01115.palsG_independent_of_all_inputs` and
  `Papers.arxiv_1807_01115.memoryless_full_ci_is_const`.
-/

public section

namespace Papers.arxiv_1807_01115

open Finset
open scoped BigOperators

/-! ### 1. Explicit definitions of `palsG` (Eq. 5) and `palsH` (Eq. 4) -/

/-- Append a 1-bit memory state `s` as coordinate `8` of an 8-bit combiner input `x`. -/
def snocBit (x : Cslib.BitString 8) (s : Bool) : Cslib.BitString 9 :=
  fun i ↦ if h : i.val < 8 then x ⟨i.val, h⟩ else s

@[simp]
theorem snocBit_castSucc (x : Cslib.BitString 8) (s : Bool) (i : Fin 8) :
    snocBit x s i.castSucc = x i := by
  simp [snocBit, i.isLt]

@[simp]
theorem snocBit_last (x : Cslib.BitString 8) (s : Bool) :
    snocBit x s 8 = s := by
  simp [snocBit]

/-- The output combiner function `g(X₀, …, X₇, h_{i-1}) = X₀ ⊕ … ⊕ X₇ ⊕ h_{i-1}`
(Section VII.A, Eq. (5)), where coordinate `8` holds the 1-bit memory `h_{i-1}`. -/
def palsG (x : Cslib.BitString 9) : Bool :=
  x 0 ^^ x 1 ^^ x 2 ^^ x 3 ^^ x 4 ^^ x 5 ^^ x 6 ^^ x 7 ^^ x 8

/-- Encode a subset `S : Finset (Fin 9)` as a 9-bit natural-number bitmask. -/
def maskOfFinset9 (S : Finset (Fin 9)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

/-- The 33 ANF monomial bitmasks of `h_i` in Section VII.A, Eq. (4) (with the typographical `+`
between the degree-6 term `X8 X7 X6 X5 X4 X3` and degree-7 term `X8 X7 X6 X5 X4 X3 X2` restored).
Each mask `m` corresponds to the monomial `∏_{j : m.testBit j} X_j`. -/
def palsHMonomialMasks : List ℕ :=
  [ 2, 4, 32, 40, 80, 129, 130, 160, 257, 260,
    385, 386, 396, 404, 412, 420, 428, 436, 444,
    452, 460, 464, 468, 472, 476, 480, 484, 488,
    492, 496, 500, 504, 508 ]

/-- The 9-variable nonlinear memory-update Boolean function `h_i` of Section VII.A, Eq. (4),
written directly from its 33-monomial Algebraic Normal Form. -/
def palsH (x : Cslib.BitString 9) : Bool :=
  x 1 ^^ x 2 ^^ x 5 ^^ (x 5 && x 3) ^^ (x 6 && x 4) ^^
  (x 7 && x 0) ^^ (x 7 && x 1) ^^ (x 7 && x 5) ^^ (x 8 && x 0) ^^ (x 8 && x 2) ^^
  (x 8 && x 7 && x 0) ^^ (x 8 && x 7 && x 1) ^^
  (x 8 && x 7 && x 3 && x 2) ^^ (x 8 && x 7 && x 4 && x 2) ^^
  (x 8 && x 7 && x 4 && x 3 && x 2) ^^ (x 8 && x 7 && x 5 && x 2) ^^
  (x 8 && x 7 && x 5 && x 3 && x 2) ^^ (x 8 && x 7 && x 5 && x 4 && x 2) ^^
  (x 8 && x 7 && x 5 && x 4 && x 3 && x 2) ^^ (x 8 && x 7 && x 6 && x 2) ^^
  (x 8 && x 7 && x 6 && x 3 && x 2) ^^ (x 8 && x 7 && x 6 && x 4) ^^
  (x 8 && x 7 && x 6 && x 4 && x 2) ^^ (x 8 && x 7 && x 6 && x 4 && x 3) ^^
  (x 8 && x 7 && x 6 && x 4 && x 3 && x 2) ^^ (x 8 && x 7 && x 6 && x 5) ^^
  (x 8 && x 7 && x 6 && x 5 && x 2) ^^ (x 8 && x 7 && x 6 && x 5 && x 3) ^^
  (x 8 && x 7 && x 6 && x 5 && x 3 && x 2) ^^ (x 8 && x 7 && x 6 && x 5 && x 4) ^^
  (x 8 && x 7 && x 6 && x 5 && x 4 && x 2) ^^ (x 8 && x 7 && x 6 && x 5 && x 4 && x 3) ^^
  (x 8 && x 7 && x 6 && x 5 && x 4 && x 3 && x 2)

/-- One step of the PALS 1-bit memory combiner: given 8 input bits `x` and current memory bit `s`,
returns `(keystreamBit, nextMemoryBit) = (palsG (x, s), palsH (x, s))`. -/
def palsCombinerStep (x : Cslib.BitString 8) (s : Bool) : Bool × Bool :=
  (palsG (snocBit x s), palsH (snocBit x s))

/-! ### 2. Exact cryptographic properties of `palsG` (Eq. 5) -/

/-- `palsG` is the 9-variable parity function `Cslib.parity 9`. -/
theorem palsG_eq_parity : palsG = Cslib.parity 9 := by
  funext x
  rw [palsG, Cslib.parity, Cslib.parityOn_eq_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Bool.add_eq_xor, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  change (x 0 ^^ x 1 ^^ x 2 ^^ x 3 ^^ x 4 ^^ x 5 ^^ x 6 ^^ x 7 ^^ x 8) =
    (x 0 ^^ (x 1 ^^ (x 2 ^^ (x 3 ^^ (x 4 ^^ (x 5 ^^ (x 6 ^^ (x 7 ^^ (x 8 ^^ false)))))))))
  rw [Bool.xor_false]
  ac_rfl

/-- `palsG` is `8`-resilient (balanced and correlation-immune of maximum order `8`). -/
theorem palsG_isResilient : IsResilient 8 palsG := by
  rw [palsG_eq_parity, Cslib.parity]
  simpa using parity_isResilient (ι := Fin 9)

/-- `palsG` is balanced. -/
theorem palsG_isBalanced : IsBalanced palsG := palsG_isResilient.isBalanced

/-- `palsG` has correlation immunity order `8`. -/
theorem palsG_isCorrelationImmune : IsCorrelationImmune 8 palsG :=
  palsG_isResilient.isCorrelationImmune

/-- Exact ANF coefficients of `palsG`: `1` on singletons `{i}` and `0` elsewhere. -/
theorem anfCoeff_palsG (S : Finset (Fin 9)) :
    anfCoeff palsG S = if #S = 1 then 1 else 0 := by
  have hsum : ∀ x : Cslib.BitString 9,
      toZMod2 palsG x = ∑ S : Finset (Fin 9),
        (if #S = 1 then (1 : ZMod 2) else 0) * Cslib.BitString.monomial (ZMod 2) S x := by
    intro x
    have hfilt :
        (∑ S : Finset (Fin 9),
          (if #S = 1 then (1 : ZMod 2) else 0) * Cslib.BitString.monomial (ZMod 2) S x) =
          ∑ i : Fin 9, Cslib.BitString.bitVal (ZMod 2) (x i) := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun S hS ↦ (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2).choose_spec
        have h2 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₂).2).choose_spec
        rw [h1, h2, heq]
      · intro i _
        refine ⟨{i}, by simp, ?_⟩
        have hspec := (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec
        exact Finset.singleton_injective hspec.symm
      · intro S hS
        have hspec := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose_spec
        conv_lhs => rw [hspec]
        rw [Cslib.BitString.monomial_singleton]
    rw [hfilt, toZMod2_apply]
    have hbit : ∀ b : Bool, (if b = true then (1 : ZMod 2) else 0) =
        Cslib.BitString.bitVal (ZMod 2) b := fun _ ↦ rfl
    rw [hbit, palsG]
    have hxor : ∀ a b : Bool,
        Cslib.BitString.bitVal (ZMod 2) (a ^^ b) =
          Cslib.BitString.bitVal (ZMod 2) a + Cslib.BitString.bitVal (ZMod 2) b := by
      intro a b
      cases a <;> cases b <;> decide
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hxor, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    change Cslib.BitString.bitVal (ZMod 2) (x 0) + Cslib.BitString.bitVal (ZMod 2) (x 1) +
      Cslib.BitString.bitVal (ZMod 2) (x 2) + Cslib.BitString.bitVal (ZMod 2) (x 3) +
      Cslib.BitString.bitVal (ZMod 2) (x 4) + Cslib.BitString.bitVal (ZMod 2) (x 5) +
      Cslib.BitString.bitVal (ZMod 2) (x 6) + Cslib.BitString.bitVal (ZMod 2) (x 7) +
      Cslib.BitString.bitVal (ZMod 2) (x 8) =
      Cslib.BitString.bitVal (ZMod 2) (x 0) + (Cslib.BitString.bitVal (ZMod 2) (x 1) +
      (Cslib.BitString.bitVal (ZMod 2) (x 2) + (Cslib.BitString.bitVal (ZMod 2) (x 3) +
      (Cslib.BitString.bitVal (ZMod 2) (x 4) + (Cslib.BitString.bitVal (ZMod 2) (x 5) +
      (Cslib.BitString.bitVal (ZMod 2) (x 6) + (Cslib.BitString.bitVal (ZMod 2) (x 7) +
      Cslib.BitString.bitVal (ZMod 2) (x 8))))))))
    ring
  exact (congrFun (anf_unique palsG _ hsum) S).symm

/-- `palsG` has exact algebraic degree `1`, attaining Siegenthaler's equality `1 + 8 = 9`. -/
theorem palsG_algDegree : algDegree palsG = 1 := by
  apply le_antisymm
  · rw [algDegree_le_iff]
    intro S hS
    rw [anfCoeff_palsG]
    have hne : #S ≠ 1 := by omega
    simp [hne]
  · by_contra hlt
    have h0 : algDegree palsG ≤ 0 := by omega
    rw [algDegree_le_iff] at h0
    have h1 := h0 {0} (by simp)
    rw [anfCoeff_palsG] at h1
    simp at h1

private theorem palsG_snocBit (x : Cslib.BitString 8) (s : Bool) :
    palsG (snocBit x s) = (x 0 ^^ x 1 ^^ x 2 ^^ x 3 ^^ x 4 ^^ x 5 ^^ x 6 ^^ x 7 ^^ s) := by
  unfold palsG
  change (snocBit x s (0 : Fin 8).castSucc ^^ snocBit x s (1 : Fin 8).castSucc ^^
    snocBit x s (2 : Fin 8).castSucc ^^ snocBit x s (3 : Fin 8).castSucc ^^
    snocBit x s (4 : Fin 8).castSucc ^^ snocBit x s (5 : Fin 8).castSucc ^^
    snocBit x s (6 : Fin 8).castSucc ^^ snocBit x s (7 : Fin 8).castSucc ^^
    snocBit x s 8) = _
  simp only [snocBit_castSucc, snocBit_last]

/-- `palsG` satisfies both Golic balancedness criteria: it is balanced for every fixed input
8-tuple `x` (varying memory `s`) and for every fixed memory bit `s` (varying input `x`). -/
theorem palsG_golic_balanced :
    (∀ x : Cslib.BitString 8,
      #{s : Bool | palsG (snocBit x s) = true} = #{s : Bool | palsG (snocBit x s) = false}) ∧
    (∀ s : Bool, IsBalanced (fun x : Cslib.BitString 8 ↦ palsG (snocBit x s))) := by
  constructor
  · intro x
    simp_rw [palsG_snocBit]
    generalize (x 0 ^^ x 1 ^^ x 2 ^^ x 3 ^^ x 4 ^^ x 5 ^^ x 6 ^^ x 7) = base
    cases base <;> decide
  · intro s
    refine isBalanced_of_flip_invol _ (fun x ↦ Function.update x 0 (!x 0)) ?_ ?_
    · intro x
      funext i
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
    · intro x
      rw [palsG_snocBit, palsG_snocBit]
      simp only [Function.update_self,
        Function.update_of_ne (show (1 : Fin 8) ≠ 0 by decide),
        Function.update_of_ne (show (2 : Fin 8) ≠ 0 by decide),
        Function.update_of_ne (show (3 : Fin 8) ≠ 0 by decide),
        Function.update_of_ne (show (4 : Fin 8) ≠ 0 by decide),
        Function.update_of_ne (show (5 : Fin 8) ≠ 0 by decide),
        Function.update_of_ne (show (6 : Fin 8) ≠ 0 by decide),
        Function.update_of_ne (show (7 : Fin 8) ≠ 0 by decide)]
      generalize (x 1 ^^ x 2 ^^ x 3 ^^ x 4 ^^ x 5 ^^ x 6 ^^ x 7 ^^ s) = tail
      have hassoc : ∀ a : Bool,
          (a ^^ x 1 ^^ x 2 ^^ x 3 ^^ x 4 ^^ x 5 ^^ x 6 ^^ x 7 ^^ s) =
            (a ^^ (x 1 ^^ x 2 ^^ x 3 ^^ x 4 ^^ x 5 ^^ x 6 ^^ x 7 ^^ s)) := by
        intro a; ac_rfl
      rw [hassoc (!x 0), hassoc (x 0)]
      cases x 0 <;> cases (x 1 ^^ x 2 ^^ x 3 ^^ x 4 ^^ x 5 ^^ x 6 ^^ x 7 ^^ s) <;> rfl

/-! ### 3. Algebraic degree and 4-slice Walsh reduction of `palsH` (Eq. 4) -/

/-- Inverse of `maskOfFinset9`: decode a bitmask `m` into a subset of `Fin 9`. -/
private def finsetOfMask9 (m : ℕ) : Finset (Fin 9) :=
  Finset.univ.filter (fun i : Fin 9 ↦ m.testBit i.val)

private theorem sum_pow_two_testBit :
    ∀ (n : ℕ) (f : Fin n → Bool) (j : Fin n),
      (∑ i : Fin n, if f i then 2 ^ i.val else 0).testBit j.val = f j
  | 0, _, j => Fin.elim0 j
  | n + 1, f, j => by
    rw [Fin.sum_univ_succ]
    have hshift :
        (∑ i : Fin n, if f i.succ then 2 ^ i.succ.val else 0) =
          2 * ∑ i : Fin n, if f i.succ then 2 ^ i.val else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp [Fin.val_succ, pow_succ, mul_comm]
    rw [hshift]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
      cases f 0 <;> simp [Nat.add_mod, Nat.mul_mod_right]
    | succ j =>
      simp only [Fin.val_succ]
      cases h0 : f 0 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)]
        exact sum_pow_two_testBit n (fun i ↦ f i.succ) j
      | true =>
        simp only [↓reduceIte, Fin.val_zero, pow_zero]
        rw [Nat.testBit_succ]
        have hdiv : (1 + 2 * ∑ i : Fin n, if f i.succ then 2 ^ i.val else 0) / 2 =
            ∑ i : Fin n, if f i.succ then 2 ^ i.val else 0 := by
          omega
        rw [hdiv]
        exact sum_pow_two_testBit n (fun i ↦ f i.succ) j

private theorem maskOfFinset9_injective : Function.Injective maskOfFinset9 := by
  intro S T hST
  have hbit : ∀ (U : Finset (Fin 9)) (k : Fin 9),
      (maskOfFinset9 U).testBit k.val = decide (k ∈ U) := by
    intro U k
    have hsum : maskOfFinset9 U =
        ∑ i : Fin 9, if decide (i ∈ U) = true then 2 ^ i.val else 0 := by
      unfold maskOfFinset9
      rw [← Finset.univ_inter U, ← Finset.sum_ite_mem]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ U <;> simp [hi]
    rw [hsum]
    exact sum_pow_two_testBit 9 (fun i ↦ decide (i ∈ U)) k
  ext k
  have hk := congrArg (fun m ↦ m.testBit k.val) hST
  rw [hbit S k, hbit T k] at hk
  simpa using hk

private theorem maskOfFinset9_finsetOfMask9 {m : ℕ} (hm : m < 512) :
    maskOfFinset9 (finsetOfMask9 m) = m := by
  have hbit : ∀ k : ℕ, (maskOfFinset9 (finsetOfMask9 m)).testBit k = m.testBit k := by
    intro k
    by_cases hk : k < 9
    · have hsum : maskOfFinset9 (finsetOfMask9 m) =
          ∑ i : Fin 9, if m.testBit i.val then 2 ^ i.val else 0 := by
        unfold maskOfFinset9 finsetOfMask9
        rw [Finset.sum_filter]
      rw [hsum]
      exact sum_pow_two_testBit 9 (fun i ↦ m.testBit i.val) ⟨k, hk⟩
    · have hlt : maskOfFinset9 (finsetOfMask9 m) < 2 ^ k := by
        have hle : maskOfFinset9 (finsetOfMask9 m) ≤ ∑ i : Fin 9, 2 ^ i.val := by
          unfold maskOfFinset9
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
        have h511 : (∑ i : Fin 9, 2 ^ i.val) = 511 := by decide
        have hpow : 512 ≤ 2 ^ k := by
          have : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        omega
      have hmlt : m < 2 ^ k := by
        have : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [Nat.testBit_lt_two_pow hlt, Nat.testBit_lt_two_pow hmlt]
  exact Nat.eq_of_testBit_eq hbit

/-- Exact ANF coefficients of `palsH`: `1` iff the bitmask of `S` belongs to
`palsHMonomialMasks`. -/
theorem anfCoeff_palsH (S : Finset (Fin 9)) :
    anfCoeff palsH S = if maskOfFinset9 S ∈ palsHMonomialMasks then 1 else 0 := by
  have hsum : ∀ x : Cslib.BitString 9,
      toZMod2 palsH x = ∑ U : Finset (Fin 9),
        (if maskOfFinset9 U ∈ palsHMonomialMasks then (1 : ZMod 2) else 0) *
          Cslib.BitString.monomial (ZMod 2) U x := by
    intro x
    have hfilt :
        (∑ U : Finset (Fin 9),
          (if maskOfFinset9 U ∈ palsHMonomialMasks then (1 : ZMod 2) else 0) *
            Cslib.BitString.monomial (ZMod 2) U x) =
          (palsHMonomialMasks.map (fun m ↦
            Cslib.BitString.monomial (ZMod 2) (finsetOfMask9 m) x)).sum := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      have hnodup : palsHMonomialMasks.Nodup := by decide
      have hlt : ∀ m ∈ palsHMonomialMasks, m < 512 := by decide
      rw [← List.sum_toFinset _ hnodup]
      refine Finset.sum_bij (fun U _ ↦ maskOfFinset9 U) ?_ ?_ ?_ ?_
      · intro U hU
        simpa using (Finset.mem_filter.mp hU).2
      · intro U₁ _ U₂ _ h; exact maskOfFinset9_injective h
      · intro m hm
        have hm' : m ∈ palsHMonomialMasks := List.mem_toFinset.mp hm
        refine ⟨finsetOfMask9 m, ?_, maskOfFinset9_finsetOfMask9 (hlt m hm')⟩
        simp [maskOfFinset9_finsetOfMask9 (hlt m hm'), hm']
      · intro U hU
        have hm : maskOfFinset9 U ∈ palsHMonomialMasks := (Finset.mem_filter.mp hU).2
        have hEq : finsetOfMask9 (maskOfFinset9 U) = U :=
          maskOfFinset9_injective (maskOfFinset9_finsetOfMask9 (hlt _ hm))
        rw [hEq]
    rw [hfilt]
    have hbit : ∀ b : Bool, (if b = true then (1 : ZMod 2) else 0) =
        Cslib.BitString.bitVal (ZMod 2) b := fun _ ↦ rfl
    have hxor : ∀ a b : Bool,
        Cslib.BitString.bitVal (ZMod 2) (a ^^ b) =
          Cslib.BitString.bitVal (ZMod 2) a + Cslib.BitString.bitVal (ZMod 2) b := by
      intro a b; cases a <;> cases b <;> decide
    have hand : ∀ a b : Bool,
        Cslib.BitString.bitVal (ZMod 2) (a && b) =
          Cslib.BitString.bitVal (ZMod 2) a * Cslib.BitString.bitVal (ZMod 2) b := by
      intro a b; cases a <;> cases b <;> decide
    have hmon : ∀ (m : ℕ), Cslib.BitString.monomial (ZMod 2) (finsetOfMask9 m) x =
        ∏ i : Fin 9, if m.testBit i.val then Cslib.BitString.bitVal (ZMod 2) (x i) else 1 := by
      intro m
      unfold Cslib.BitString.monomial finsetOfMask9
      rw [Finset.prod_filter]
    rw [toZMod2_apply, hbit, palsH]
    simp only [hxor, hand, palsHMonomialMasks, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, hmon, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero,
      Fin.val_succ, mul_one]
    norm_num [Nat.testBit]
    ring
  exact (congrFun (anf_unique palsH _ hsum) S).symm

/-- `palsH` has exact algebraic degree `7`, attaining Siegenthaler's maximum `9 - 1 - 1 = 7`
for a `1`-resilient `9`-variable Boolean function. -/
theorem palsH_algDegree : algDegree palsH = 7 := by
  have hpop : ∀ (U : Finset (Fin 9)) (m : ℕ), maskOfFinset9 U = m → m < 512 →
      #U = #(finsetOfMask9 m) := by
    intro U m hm hlt
    have hEq : U = finsetOfMask9 m :=
      maskOfFinset9_injective (hm.trans (maskOfFinset9_finsetOfMask9 hlt).symm)
    rw [hEq]
  apply le_antisymm
  · rw [algDegree_le_iff]
    intro S hS
    rw [anfCoeff_palsH]
    have hnot : maskOfFinset9 S ∉ palsHMonomialMasks := by
      intro hmem
      have hcard_le : ∀ m ∈ palsHMonomialMasks, m < 512 ∧ #(finsetOfMask9 m) ≤ 7 := by decide
      have ⟨hlt, hle⟩ := hcard_le (maskOfFinset9 S) hmem
      have hEq := hpop S (maskOfFinset9 S) rfl hlt
      omega
    simp [hnot]
  · by_contra hlt
    have h6 : algDegree palsH ≤ 6 := by omega
    rw [algDegree_le_iff] at h6
    let S7 : Finset (Fin 9) := finsetOfMask9 508
    have hmask : maskOfFinset9 S7 = 508 := maskOfFinset9_finsetOfMask9 (by decide)
    have hmem : 508 ∈ palsHMonomialMasks := by decide
    have hcard : 6 < #S7 := by decide
    have hzero := h6 S7 hcard
    rw [anfCoeff_palsH, hmask, ite_eq_left hmem] at hzero
    exact one_ne_zero hzero

/-- Compact 5-bit representation of the nonlinear core `(X₂, X₃, X₄, X₅, X₆)` on the
`(X₇, X₈) = (true, true)` slice of `palsH`. -/
private def palsHHighRest (y : Fin 32) : Bool :=
  let x2 := y.val.testBit 0
  let x3 := y.val.testBit 1
  let x4 := y.val.testBit 2
  let x5 := y.val.testBit 3
  let x6 := y.val.testBit 4
  (x3 && x2) ^^ (x4 && x2) ^^ (x4 && x3 && x2) ^^
  (x5 && x2) ^^ (x5 && x3 && x2) ^^ (x5 && x4 && x2) ^^ (x5 && x4 && x3 && x2) ^^
  (x6 && x2) ^^ (x6 && x3 && x2) ^^ (x6 && x4) ^^ (x6 && x4 && x2) ^^
  (x6 && x4 && x3) ^^ (x6 && x4 && x3 && x2) ^^ (x6 && x5) ^^ (x6 && x5 && x2) ^^
  (x6 && x5 && x3) ^^ (x6 && x5 && x3 && x2) ^^ (x6 && x5 && x4) ^^
  (x6 && x5 && x4 && x2) ^^ (x6 && x5 && x4 && x3) ^^ (x6 && x5 && x4 && x3 && x2)

/-- The residual 5-variable Boolean function on `(X₂, X₃, X₄, X₅, X₆)` for each `(X₇, X₈)` slice
after factoring out the linear part in `(X₀, X₁)`. -/
private def palsHSlice (b7 b8 : Bool) (y : Fin 32) : Bool :=
  let x2 := y.val.testBit 0
  let x3 := y.val.testBit 1
  let x4 := y.val.testBit 2
  let x5 := y.val.testBit 3
  let x6 := y.val.testBit 4
  let q := (x5 && x3) ^^ (x6 && x4)
  match b7, b8 with
  | false, false => x2 ^^ x5 ^^ q
  | false, true  => x5 ^^ q
  | true,  false => x2 ^^ q
  | true,  true  => q ^^ palsHHighRest y

/-- The linear term in `(X₀, X₁)` on each `(X₇, X₈)` slice of `palsH`. -/
private def palsHLin (b7 b8 x0 x1 : Bool) : Bool :=
  match b7, b8 with
  | false, false => x1
  | false, true  => x0 ^^ x1
  | true,  false => x0
  | true,  true  => x0 ^^ x1

/-- Pack `(x 2, x 3, x 4, x 5, x 6)` into `Fin 32`. -/
private def packMid (x : Cslib.BitString 9) : Fin 32 :=
  ⟨(x 2).toNat + 2 * (x 3).toNat + 4 * (x 4).toNat + 8 * (x 5).toNat + 16 * (x 6).toNat, by
    cases x 2 <;> cases x 3 <;> cases x 4 <;> cases x 5 <;> cases x 6 <;> decide⟩

/-- Unpack `(x0, x1, y, b7, b8)` back to `Cslib.BitString 9`. -/
private def unpackBits (x0 x1 : Bool) (y : Fin 32) (b7 b8 : Bool) : Cslib.BitString 9 :=
  fun i ↦ match i with
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => y.val.testBit 0
  | ⟨3, _⟩ => y.val.testBit 1
  | ⟨4, _⟩ => y.val.testBit 2
  | ⟨5, _⟩ => y.val.testBit 3
  | ⟨6, _⟩ => y.val.testBit 4
  | ⟨7, _⟩ => b7
  | ⟨8, _⟩ => b8

private theorem packMid_testBits (b2 b3 b4 b5 b6 : Bool) :
    let n := b2.toNat + 2 * b3.toNat + 4 * b4.toNat + 8 * b5.toNat + 16 * b6.toNat
    n.testBit 0 = b2 ∧ n.testBit 1 = b3 ∧ n.testBit 2 = b4 ∧
      n.testBit 3 = b5 ∧ n.testBit 4 = b6 := by
  cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

private theorem unpackBits_packMid (x : Cslib.BitString 9) :
    unpackBits (x 0) (x 1) (packMid x) (x 7) (x 8) = x := by
  funext i
  have hbits := packMid_testBits (x 2) (x 3) (x 4) (x 5) (x 6)
  fin_cases i <;> simp [unpackBits, packMid, hbits]

private theorem packMid_unpackBits (x0 x1 : Bool) (y : Fin 32) (b7 b8 : Bool) :
    packMid (unpackBits x0 x1 y b7 b8) = y := by
  ext
  simp only [packMid, unpackBits]
  have hy : ∀ z : Fin 32,
      (z.val.testBit 0).toNat + 2 * (z.val.testBit 1).toNat + 4 * (z.val.testBit 2).toNat +
        8 * (z.val.testBit 3).toNat + 16 * (z.val.testBit 4).toNat = z.val := by
    decide
  exact hy y

/-- Equivalence splitting `Cslib.BitString 9` into `(x0, x1) × y × (x7, x8)` with `y : Fin 32`. -/
private def splitEquiv9 :
    Cslib.BitString 9 ≃ (Bool × Bool) × Fin 32 × (Bool × Bool) where
  toFun x := ((x 0, x 1), packMid x, (x 7, x 8))
  invFun t := unpackBits t.1.1 t.1.2 t.2.1 t.2.2.1 t.2.2.2
  left_inv x := unpackBits_packMid x
  right_inv t := by
    rcases t with ⟨⟨x0, x1⟩, y, ⟨b7, b8⟩⟩
    ext <;> simp [unpackBits, packMid_unpackBits]

/-- Explicit 4-slice factorization of `palsH`: on each `(X₇, X₈)` slice, `palsH` is linear in
`(X₀, X₁)` plus a 5-variable function of `(X₂, …, X₆)`. -/
private theorem palsH_unpackBits (x0 x1 : Bool) (y : Fin 32) (b7 b8 : Bool) :
    palsH (unpackBits x0 x1 y b7 b8) = (palsHLin b7 b8 x0 x1 ^^ palsHSlice b7 b8 y) := by
  have hring : ∀ (a b : Bool), (a ^^ b) = a + b := fun _ _ ↦ rfl
  have hmul : ∀ (a b : Bool), (a && b) = a * b := fun _ _ ↦ rfl
  have h2 : ∀ a : Bool, a * 2 = 0 := fun a ↦ by cases a <;> rfl
  have h3 : ∀ a : Bool, a * 3 = a := fun a ↦ by cases a <;> rfl
  simp only [palsH, unpackBits, palsHLin, palsHSlice, palsHHighRest]
  cases b7 <;> cases b8 <;>
    simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.xor_false] <;>
    simp only [hring, hmul] <;>
    ring_nf <;>
    simp only [h2, h3, zero_add, add_zero]

/-- `palsH` is balanced in `(X₀, …, X₇)` for every fixed value of the memory bit `X₈`
(Golic criterion 2). -/
theorem palsH_balanced_fixed_mem (s : Bool) :
    IsBalanced (fun x : Cslib.BitString 8 ↦ palsH (snocBit x s)) := by
  refine isBalanced_of_flip_invol _
    (fun x ↦ if x 7 then Function.update x 0 (!x 0) else Function.update x 1 (!x 1)) ?_ ?_
  · intro x
    cases h7 : x 7 with
    | true =>
      simp only [↓reduceIte, Function.update_of_ne (show (7 : Fin 8) ≠ 0 by decide), h7]
      funext i
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte,
        Function.update_of_ne (show (7 : Fin 8) ≠ 1 by decide), h7]
      funext i
      by_cases hi : i = 1
      · subst hi; simp
      · simp [hi]
  · intro x
    have hsnoc_eq : ∀ y : Cslib.BitString 8,
        palsH (snocBit y s) =
          (palsHLin (y 7) s (y 0) (y 1) ^^ palsHSlice (y 7) s (packMid (snocBit y s))) := by
      intro y
      have h := palsH_unpackBits (snocBit y s 0) (snocBit y s 1)
        (packMid (snocBit y s)) (snocBit y s 7) (snocBit y s 8)
      rw [unpackBits_packMid] at h
      have h0 : snocBit y s 0 = y 0 := snocBit_castSucc y s 0
      have h1 : snocBit y s 1 = y 1 := snocBit_castSucc y s 1
      have h7 : snocBit y s 7 = y 7 := snocBit_castSucc y s 7
      have h8 : snocBit y s 8 = s := snocBit_last y s
      rw [h0, h1, h7, h8] at h
      exact h
    have hmid_upd : ∀ (j : Fin 8) (_hj : j = 0 ∨ j = 1) (b : Bool),
        packMid (snocBit (Function.update x j b) s) = packMid (snocBit x s) := by
      intro j hj b
      have hne : ∀ k : Fin 8, k.val ≥ 2 → k ≠ j := by
        intro k hk
        rcases hj with rfl | rfl <;> intro h <;> subst h <;> simp at hk
      unfold packMid
      congr 1
      have hstep : ∀ k : Fin 8, k.val ≥ 2 →
          snocBit (Function.update x j b) s k.castSucc = snocBit x s k.castSucc := by
        intro k hk
        rw [snocBit_castSucc, snocBit_castSucc, Function.update_of_ne (hne k hk)]
      have h2 := hstep 2 (by decide)
      have h3 := hstep 3 (by decide)
      have h4 := hstep 4 (by decide)
      have h5 := hstep 5 (by decide)
      have h6 := hstep 6 (by decide)
      exact congrArg (fun t : Bool × Bool × Bool × Bool × Bool ↦
          t.1.toNat + 2 * t.2.1.toNat + 4 * t.2.2.1.toNat +
            8 * t.2.2.2.1.toNat + 16 * t.2.2.2.2.toNat)
        (show (snocBit (Function.update x j b) s 2, snocBit (Function.update x j b) s 3,
              snocBit (Function.update x j b) s 4, snocBit (Function.update x j b) s 5,
              snocBit (Function.update x j b) s 6) =
            (snocBit x s 2, snocBit x s 3, snocBit x s 4, snocBit x s 5, snocBit x s 6) from by
          rw [show (2 : Fin 9) = (2 : Fin 8).castSucc from rfl,
              show (3 : Fin 9) = (3 : Fin 8).castSucc from rfl,
              show (4 : Fin 9) = (4 : Fin 8).castSucc from rfl,
              show (5 : Fin 9) = (5 : Fin 8).castSucc from rfl,
              show (6 : Fin 9) = (6 : Fin 8).castSucc from rfl, h2, h3, h4, h5, h6])
    rw [hsnoc_eq, hsnoc_eq]
    cases h7 : x 7 with
    | true =>
      simp only [↓reduceIte, Function.update_self,
        Function.update_of_ne (show (7 : Fin 8) ≠ 0 by decide),
        Function.update_of_ne (show (1 : Fin 8) ≠ 0 by decide), h7,
        hmid_upd 0 (Or.inl rfl)]
      cases s <;> cases x 0 <;> cases x 1 <;>
        cases palsHSlice true false (packMid (snocBit x false)) <;>
        cases palsHSlice true true (packMid (snocBit x true)) <;> simp [palsHLin]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self,
        Function.update_of_ne (show (7 : Fin 8) ≠ 1 by decide),
        Function.update_of_ne (show (0 : Fin 8) ≠ 1 by decide), h7,
        hmid_upd 1 (Or.inr rfl)]
      cases s <;> cases x 0 <;> cases x 1 <;>
        cases palsHSlice false false (packMid (snocBit x false)) <;>
        cases palsHSlice false true (packMid (snocBit x true)) <;> simp [palsHLin]

/-- Fast computable 5-variable Walsh sum over `Nat` indices `0..31` for `palsHSlice b7 b8`. -/
private def palsHSliceNat (b7 b8 : Bool) (y : ℕ) : Bool :=
  let x2 := y.testBit 0
  let x3 := y.testBit 1
  let x4 := y.testBit 2
  let x5 := y.testBit 3
  let x6 := y.testBit 4
  let q := (x5 && x3) ^^ (x6 && x4)
  match b7, b8 with
  | false, false => x2 ^^ x5 ^^ q
  | false, true  => x5 ^^ q
  | true,  false => x2 ^^ q
  | true,  true  =>
    q ^^ (x3 && x2) ^^ (x4 && x2) ^^ (x4 && x3 && x2) ^^
    (x5 && x2) ^^ (x5 && x3 && x2) ^^ (x5 && x4 && x2) ^^ (x5 && x4 && x3 && x2) ^^
    (x6 && x2) ^^ (x6 && x3 && x2) ^^ (x6 && x4) ^^ (x6 && x4 && x2) ^^
    (x6 && x4 && x3) ^^ (x6 && x4 && x3 && x2) ^^ (x6 && x5) ^^ (x6 && x5 && x2) ^^
    (x6 && x5 && x3) ^^ (x6 && x5 && x3 && x2) ^^ (x6 && x5 && x4) ^^
    (x6 && x5 && x4 && x2) ^^ (x6 && x5 && x4 && x3) ^^ (x6 && x5 && x4 && x3 && x2)

private theorem palsHSlice_eq_nat (b7 b8 : Bool) (y : Fin 32) :
    palsHSlice b7 b8 y = palsHSliceNat b7 b8 y.val := by
  cases b7 <;> cases b8 <;> simp [palsHSlice, palsHSliceNat, palsHHighRest]

private def sliceWalshTermNat (b7 b8 : Bool) (u y : ℕ) : ℤ :=
  (if palsHSliceNat b7 b8 y then (-1 : ℤ) else 1) *
    (if (y.testBit 0 && u.testBit 0) ^^ (y.testBit 1 && u.testBit 1) ^^
        (y.testBit 2 && u.testBit 2) ^^ (y.testBit 3 && u.testBit 3) ^^
        (y.testBit 4 && u.testBit 4)
      then (-1 : ℤ) else 1)

private def sliceWalshTerm (b7 b8 : Bool) (u y : Fin 32) : ℤ :=
  sliceWalshTermNat b7 b8 u.val y.val

private def sliceWalshNat (b7 b8 : Bool) (u : ℕ) : ℤ :=
  (List.range 32).foldl (fun acc y ↦ acc + sliceWalshTermNat b7 b8 u y) 0

private def sliceWalsh (b7 b8 : Bool) (u : Fin 32) : ℤ :=
  sliceWalshNat b7 b8 u.val

private theorem sliceWalsh_eq_sum (b7 b8 : Bool) (u : Fin 32) :
    sliceWalsh b7 b8 u = ∑ y : Fin 32, sliceWalshTerm b7 b8 u y := by
  unfold sliceWalsh sliceWalshNat sliceWalshTerm
  have hfold : ∀ (l : List ℕ) (init : ℤ),
      l.foldl (fun acc y ↦ acc + sliceWalshTermNat b7 b8 u.val y) init =
        init + (l.map (sliceWalshTermNat b7 b8 u.val)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ring
  rw [hfold, zero_add]
  have hnodup : (List.range 32).Nodup := List.nodup_range
  rw [← List.sum_toFinset _ hnodup]
  refine Finset.sum_bij (fun y hy ↦ ⟨y, List.mem_range.mp (List.mem_toFinset.mp hy)⟩)
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ h; exact congrArg Fin.val h
  · intro y _
    exact ⟨y.val, List.mem_toFinset.mpr (List.mem_range.mpr y.isLt), rfl⟩
  · intro _ _; rfl

/-- Pack the middle 5 mask bits of `S : Finset (Fin 9)` into `Fin 32`. -/
private def maskMid (S : Finset (Fin 9)) : Fin 32 :=
  ⟨(decide ((2 : Fin 9) ∈ S)).toNat + 2 * (decide ((3 : Fin 9) ∈ S)).toNat +
    4 * (decide ((4 : Fin 9) ∈ S)).toNat + 8 * (decide ((5 : Fin 9) ∈ S)).toNat +
    16 * (decide ((6 : Fin 9) ∈ S)).toNat, by
    cases decide ((2 : Fin 9) ∈ S) <;> cases decide ((3 : Fin 9) ∈ S) <;>
      cases decide ((4 : Fin 9) ∈ S) <;> cases decide ((5 : Fin 9) ∈ S) <;>
      cases decide ((6 : Fin 9) ∈ S) <;> decide⟩

private theorem inner_sum_palsHLin (b7 b8 c0 c1 : Bool) :
    (∑ ab : Bool × Bool,
      (if palsHLin b7 b8 ab.1 ab.2 then (-1 : ℤ) else 1) *
        (if (ab.1 && c0) ^^ (ab.2 && c1) then (-1 : ℤ) else 1)) =
      match c0, c1, b7, b8 with
      | false, true, false, false => 4
      | true, false, true, false => 4
      | true, true, _, true => 4
      | _, _, _, _ => 0 := by
  cases b7 <;> cases b8 <;> cases c0 <;> cases c1 <;> decide

/-- Exact reduction of the 512-term Walsh-Hadamard transform `walshSum palsH S` to the 32-term
slice sums `sliceWalsh`. -/
private theorem walshSum_palsH_eq (S : Finset (Fin 9)) :
    walshSum palsH S =
      match decide ((0 : Fin 9) ∈ S), decide ((1 : Fin 9) ∈ S) with
      | false, false => 0
      | false, true  => 4 * sliceWalsh false false (maskMid S)
      | true,  false => 4 * (if (7 : Fin 9) ∈ S then (-1 : ℤ) else 1) *
          sliceWalsh true false (maskMid S)
      | true,  true  => 4 * (if (8 : Fin 9) ∈ S then (-1 : ℤ) else 1) *
          (sliceWalsh false true (maskMid S) +
            (if (7 : Fin 9) ∈ S then (-1 : ℤ) else 1) * sliceWalsh true true (maskMid S)) := by
  have hmid := packMid_testBits (decide ((2 : Fin 9) ∈ S)) (decide ((3 : Fin 9) ∈ S))
    (decide ((4 : Fin 9) ∈ S)) (decide ((5 : Fin 9) ∈ S)) (decide ((6 : Fin 9) ∈ S))
  have hchi : ∀ (x0 x1 : Bool) (y : Fin 32) (b7 b8 : Bool),
      Cslib.BitString.chi ℤ S (unpackBits x0 x1 y b7 b8) =
        (if (x0 && decide ((0 : Fin 9) ∈ S)) ^^ (x1 && decide ((1 : Fin 9) ∈ S)) then (-1 : ℤ)
          else 1) *
        (if (y.val.testBit 0 && (maskMid S).val.testBit 0) ^^
            (y.val.testBit 1 && (maskMid S).val.testBit 1) ^^
            (y.val.testBit 2 && (maskMid S).val.testBit 2) ^^
            (y.val.testBit 3 && (maskMid S).val.testBit 3) ^^
            (y.val.testBit 4 && (maskMid S).val.testBit 4) then (-1 : ℤ) else 1) *
        (if b7 && decide ((7 : Fin 9) ∈ S) then (-1 : ℤ) else 1) *
        (if b8 && decide ((8 : Fin 9) ∈ S) then (-1 : ℤ) else 1) := by
    intro x0 x1 y b7 b8
    rw [Cslib.BitString.chi_eq_prod_univ]
    have hm0 : (maskMid S).val.testBit 0 = decide ((2 : Fin 9) ∈ S) := hmid.1
    have hm1 : (maskMid S).val.testBit 1 = decide ((3 : Fin 9) ∈ S) := hmid.2.1
    have hm2 : (maskMid S).val.testBit 2 = decide ((4 : Fin 9) ∈ S) := hmid.2.2.1
    have hm3 : (maskMid S).val.testBit 3 = decide ((5 : Fin 9) ∈ S) := hmid.2.2.2.1
    have hm4 : (maskMid S).val.testBit 4 = decide ((6 : Fin 9) ∈ S) := hmid.2.2.2.2
    rw [hm0, hm1, hm2, hm3, hm4]
    have hprod9 : ∀ f : Fin 9 → ℤ,
        (∏ i : Fin 9, f i) =
          f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 := by
      intro f
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
      change f 0 * (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * (f 7 * f 8))))))) = _
      ring
    rw [hprod9]
    have hbool : ∀ (b : Bool) (p : Prop) [Decidable p],
        (if p then (-1 : ℤ) ^ b.toNat else 1) = if b && decide p then (-1 : ℤ) else 1 := by
      intro b p _
      by_cases hp : p <;> cases b <;> simp [hp]
    have hmul : ∀ a b : Bool,
        (if a then (-1 : ℤ) else 1) * (if b then (-1 : ℤ) else 1) =
          if a ^^ b then (-1 : ℤ) else 1 := by
      intro a b
      cases a <;> cases b <;> rfl
    simp only [unpackBits, hbool]
    simp only [← hmul]
    ring
  rw [walshSum_eq_sum]
  rw [← Equiv.sum_comp splitEquiv9.symm]
  have hsplit_eq :
      (∑ x : (Bool × Bool) × Fin 32 × (Bool × Bool),
        (if palsH (splitEquiv9.symm x) then (-1 : ℤ) else 1) *
          Cslib.BitString.chi ℤ S (splitEquiv9.symm x)) =
      ∑ x : (Bool × Bool) × Fin 32 × (Bool × Bool),
        (if palsH (unpackBits x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) then (-1 : ℤ) else 1) *
          Cslib.BitString.chi ℤ S (unpackBits x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsplit_eq]
  have hinner : ∀ (y : Fin 32) (b7 b8 : Bool),
      (∑ ab : Bool × Bool,
        (if palsH (unpackBits ab.1 ab.2 y b7 b8) then (-1 : ℤ) else 1) *
          Cslib.BitString.chi ℤ S (unpackBits ab.1 ab.2 y b7 b8)) =
        (∑ ab : Bool × Bool,
          (if palsHLin b7 b8 ab.1 ab.2 then (-1 : ℤ) else 1) *
            (if (ab.1 && decide ((0 : Fin 9) ∈ S)) ^^ (ab.2 && decide ((1 : Fin 9) ∈ S))
              then (-1 : ℤ) else 1)) *
        (sliceWalshTerm b7 b8 (maskMid S) y *
          (if b7 && decide ((7 : Fin 9) ∈ S) then (-1 : ℤ) else 1) *
          (if b8 && decide ((8 : Fin 9) ∈ S) then (-1 : ℤ) else 1)) := by
    intro y b7 b8
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [palsH_unpackBits, hchi]
    unfold sliceWalshTerm sliceWalshTermNat
    rw [← palsHSlice_eq_nat]
    have hxorSign : ∀ a b : Bool,
        (if a ^^ b then (-1 : ℤ) else 1) =
          (if a then (-1 : ℤ) else 1) * (if b then (-1 : ℤ) else 1) := by
      intro a b; cases a <;> cases b <;> rfl
    rw [hxorSign]
    ring
  have hreord :
      (∑ x : (Bool × Bool) × Fin 32 × (Bool × Bool),
        (if palsH (unpackBits x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) then (-1 : ℤ) else 1) *
          Cslib.BitString.chi ℤ S (unpackBits x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)) =
      ∑ y : Fin 32, ∑ b7 : Bool, ∑ b8 : Bool, ∑ ab : Bool × Bool,
        (if palsH (unpackBits ab.1 ab.2 y b7 b8) then (-1 : ℤ) else 1) *
          Cslib.BitString.chi ℤ S (unpackBits ab.1 ab.2 y b7 b8) := by
    rw [Fintype.sum_prod_type]
    have hstep1 :
        (∑ ab : Bool × Bool, ∑ ycd : Fin 32 × (Bool × Bool),
          (if palsH (unpackBits ab.1 ab.2 ycd.1 ycd.2.1 ycd.2.2) then (-1 : ℤ) else 1) *
            Cslib.BitString.chi ℤ S (unpackBits ab.1 ab.2 ycd.1 ycd.2.1 ycd.2.2)) =
        ∑ ab : Bool × Bool, ∑ y : Fin 32, ∑ cd : Bool × Bool,
          (if palsH (unpackBits ab.1 ab.2 y cd.1 cd.2) then (-1 : ℤ) else 1) *
            Cslib.BitString.chi ℤ S (unpackBits ab.1 ab.2 y cd.1 cd.2) :=
      Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm, Fintype.sum_prod_type]
  rw [hreord]
  simp_rw [hinner, inner_sum_palsHLin, Fintype.sum_bool]
  simp_rw [sliceWalsh_eq_sum]
  cases decide ((0 : Fin 9) ∈ S) <;> cases decide ((1 : Fin 9) ∈ S) <;>
    by_cases h7 : (7 : Fin 9) ∈ S <;> by_cases h8 : (8 : Fin 9) ∈ S <;>
    simp only [h7, h8, decide_true, decide_false, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, zero_add, mul_one, mul_neg,
      Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
  all_goals ring

private theorem sliceWalsh_zero :
    sliceWalsh false false 0 = 0 ∧ sliceWalsh true false 0 = 0 ∧
      sliceWalsh false true 0 = 8 ∧ sliceWalsh true true 0 = 2 := by
  decide

private theorem sliceWalsh_bounds_nat :
    (List.range 32).all (fun u ↦
      decide ((4 * sliceWalshNat false false u).natAbs ≤ 56) &&
      decide ((4 * sliceWalshNat true false u).natAbs ≤ 56) &&
      decide ((4 * (sliceWalshNat false true u + sliceWalshNat true true u)).natAbs ≤ 56) &&
      decide ((4 * (sliceWalshNat false true u - sliceWalshNat true true u)).natAbs ≤ 56)) =
    true := by
  decide

private theorem sliceWalsh_bounds :
    (∀ u : Fin 32, (4 * sliceWalsh false false u).natAbs ≤ 56) ∧
    (∀ u : Fin 32, (4 * sliceWalsh true false u).natAbs ≤ 56) ∧
    (∀ u : Fin 32, (4 * (sliceWalsh false true u + sliceWalsh true true u)).natAbs ≤ 56) ∧
    (∀ u : Fin 32, (4 * (sliceWalsh false true u - sliceWalsh true true u)).natAbs ≤ 56) := by
  have hall := List.all_eq_true.mp sliceWalsh_bounds_nat
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · have h := hall u.val (List.mem_range.mpr u.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  · have h := hall u.val (List.mem_range.mpr u.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  · have h := hall u.val (List.mem_range.mpr u.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  · have h := hall u.val (List.mem_range.mpr u.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2

private theorem sliceWalsh_attains_56 :
    (4 * (sliceWalsh false true 27 - sliceWalsh true true 27)).natAbs = 56 := by
  decide

/-- `palsH` is balanced (`weight palsH = 256`). -/
theorem palsH_isBalanced : IsBalanced palsH := by
  rw [isBalanced_iff_fourierCoeff_empty, fourierCoeff_signVal_eq_walshSum, walshSum_palsH_eq]
  simp

/-- `palsH` is correlation-immune of order `1`. -/
theorem palsH_isCorrelationImmune_one : IsCorrelationImmune 1 palsH := by
  rw [isCorrelationImmune_iff_fourierCoeff_eq_zero]
  intro S hS1 hSle
  rw [fourierCoeff_signVal_eq_walshSum, walshSum_palsH_eq]
  have hcard1 : #S = 1 := by omega
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard1
  fin_cases i
  · have hmid : maskMid {(0 : Fin 9)} = 0 := by decide
    simp [hmid, sliceWalsh_zero.2.1]
  · have hmid : maskMid {(1 : Fin 9)} = 0 := by decide
    simp [hmid, sliceWalsh_zero.1]
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp

/-- `palsH` is `1`-resilient (balanced and correlation-immune of order `1`). -/
theorem palsH_isResilient_one : IsResilient 1 palsH :=
  (isResilient_iff 1 palsH).mpr ⟨palsH_isBalanced, palsH_isCorrelationImmune_one⟩

/-- Sharpness of correlation immunity for `palsH`: `walshSum palsH {0, 1} = 40 ≠ 0`, so `palsH` is
not `2`-correlation-immune. -/
theorem palsH_not_isCorrelationImmune_two : ¬IsCorrelationImmune 2 palsH := by
  rw [isCorrelationImmune_iff_fourierCoeff_eq_zero]
  push Not
  refine ⟨{0, 1}, by decide, by decide, ?_⟩
  rw [fourierCoeff_signVal_eq_walshSum, walshSum_palsH_eq]
  have h0 : (0 : Fin 9) ∈ ({0, 1} : Finset (Fin 9)) := by decide
  have h1 : (1 : Fin 9) ∈ ({0, 1} : Finset (Fin 9)) := by decide
  have h7 : (7 : Fin 9) ∉ ({0, 1} : Finset (Fin 9)) := by decide
  have h8 : (8 : Fin 9) ∉ ({0, 1} : Finset (Fin 9)) := by decide
  have hmid : maskMid ({0, 1} : Finset (Fin 9)) = 0 := by decide
  simp [h0, h1, h7, h8, hmid, sliceWalsh_zero.2.2.1, sliceWalsh_zero.2.2.2]

/-- Maximum absolute Walsh-Hadamard coefficient of `palsH` is `56`. -/
theorem palsH_maxAbsWalsh : maxAbsWalsh palsH = 56 := by
  apply le_antisymm
  · rw [maxAbsWalsh_le_iff]
    intro S
    rw [walshSum_palsH_eq]
    cases decide ((0 : Fin 9) ∈ S) <;> cases decide ((1 : Fin 9) ∈ S)
    · simp
    · exact sliceWalsh_bounds.1 (maskMid S)
    · by_cases h7 : (7 : Fin 9) ∈ S
      · simp only [h7, ↓reduceIte, mul_neg, mul_one, neg_mul, Int.natAbs_neg]
        exact sliceWalsh_bounds.2.1 (maskMid S)
      · simp only [h7, ↓reduceIte, mul_one]
        exact sliceWalsh_bounds.2.1 (maskMid S)
    · by_cases h8 : (8 : Fin 9) ∈ S <;> by_cases h7 : (7 : Fin 9) ∈ S
      · simp only [h8, h7, ↓reduceIte, mul_neg, mul_one, neg_mul, Int.natAbs_neg]
        simpa [sub_eq_add_neg] using sliceWalsh_bounds.2.2.2 (maskMid S)
      · simp only [h8, h7, ↓reduceIte, mul_neg, mul_one, neg_mul, one_mul, Int.natAbs_neg]
        exact sliceWalsh_bounds.2.2.1 (maskMid S)
      · simp only [h8, h7, ↓reduceIte, mul_one, neg_mul, one_mul]
        simpa [sub_eq_add_neg] using sliceWalsh_bounds.2.2.2 (maskMid S)
      · simp only [h8, h7, ↓reduceIte, mul_one, one_mul]
        exact sliceWalsh_bounds.2.2.1 (maskMid S)
  · let S27 : Finset (Fin 9) := {0, 1, 2, 3, 5, 6, 7}
    have hle : (walshSum palsH S27).natAbs ≤ maxAbsWalsh palsH :=
      natAbs_walshSum_le_maxAbsWalsh palsH S27
    have hval : (walshSum palsH S27).natAbs = 56 := by
      rw [walshSum_palsH_eq]
      have h0 : (0 : Fin 9) ∈ S27 := by decide
      have h1 : (1 : Fin 9) ∈ S27 := by decide
      have h7 : (7 : Fin 9) ∈ S27 := by decide
      have h8 : (8 : Fin 9) ∉ S27 := by decide
      have hmid : maskMid S27 = 27 := by decide
      simp only [h0, h1, h7, h8, hmid, decide_true, ↓reduceIte, mul_one, neg_mul, one_mul]
      simpa [sub_eq_add_neg] using sliceWalsh_attains_56
    omega

/-- Exact cryptographic nonlinearity of `palsH` (Eq. (4)): `nonlinearity palsH = 228`
(since `2 * 228 + 56 = 512 = 2 ^ 9`). -/
theorem palsH_nonlinearity : nonlinearity palsH = 228 := by
  have h := two_mul_nonlinearity_add_maxAbsWalsh palsH
  rw [palsH_maxAbsWalsh, Fintype.card_fin] at h
  omega

/-! ### 4. Breaking Siegenthaler's memoryless tradeoff with 1-bit memory (Section VII.A) -/

/-- Any memoryless `n`-variable Boolean function that is correlation-immune of full order `n`
must be constant (algebraic degree `0`). -/
theorem memoryless_full_ci_is_const {n : ℕ} (f : Cslib.BooleanFunction n)
    (hCI : IsCorrelationImmune n f) : algDegree f = 0 := by
  have h := siegenthaler_bound (m := n) (f := f) (by simp) hCI
  simp only [Fintype.card_fin] at h
  omega

/-- With a single bit of memory, `palsG` achieves vanishing mutual information with **all eight**
current input variables `{0, 1, 2, 3, 4, 5, 6, 7}` simultaneously (Section VII.A). -/
theorem palsG_independent_of_all_inputs :
    mutualInfo palsG ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 9)) = 0 := by
  exact (isCorrelationImmune_iff_mutualInfo_eq_zero 8 palsG).mp palsG_isCorrelationImmune _
    (by decide)

/-- **Uniform memory preservation**: for any probability distribution `μ : Bool → ℝ` on the
previous memory bit `s` (i.e. `μ false + μ true = 1`), feeding uniform 8-bit inputs into `palsH`
produces an **exact uniform** next memory bit (`P(h_i = b) = 1 / 2`). -/
theorem palsH_preserves_uniform_mem (μ : Bool → ℝ) (hμ : μ false + μ true = 1) (b : Bool) :
    ∑ s : Bool, μ s * ((#{x : Cslib.BitString 8 | palsH (snocBit x s) = b} : ℝ) / 256) =
      1 / 2 := by
  have hhalf : ∀ s : Bool,
      #{x : Cslib.BitString 8 | palsH (snocBit x s) = b} = 128 := by
    intro s
    have hbal := (isBalanced_iff_card _).mp (palsH_balanced_fixed_mem s)
    have hsum := card_true_add_card_false (fun x : Fin 8 → Bool ↦ palsH (snocBit x s))
    simp only [Fintype.card_fin] at hsum
    change #{x : Fin 8 → Bool | palsH (snocBit x s) = b} = 128
    cases b <;> omega
  simp_rw [hhalf, Fintype.sum_bool]
  linarith

end Papers.arxiv_1807_01115
