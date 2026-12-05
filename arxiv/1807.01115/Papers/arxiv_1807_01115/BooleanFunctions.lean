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

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Functions, ANF, Correlation Immunity, and Siegenthaler's Bound

This module formalizes the Boolean function foundations used in Sections III.A and VII.A of
Mohammadreza Ashouri, *Design of a New Stream Cipher: PALS* (`arXiv:1807.01115`), building
directly on `Cslib.BooleanFunction`, `Cslib.BitString.monomial`, `Cslib.BitString.subsetMobius`,
`Cslib.BitString.totalDegree`, and `Cslib.BitString.fourierCoeff` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_1807_01115.toZMod2`: reads a Boolean function into `ZMod 2`.
* `Papers.arxiv_1807_01115.anfCoeff`: the Algebraic Normal Form (ANF) coefficient on a subset of
  variables (Section III.A, Definition 2, Eq. (1)).
* `Papers.arxiv_1807_01115.algDegree`: the algebraic degree over `ZMod 2`.
* `Papers.arxiv_1807_01115.IsBalanced`: balancedness of a Boolean function.
* `Papers.arxiv_1807_01115.IsCorrelationImmune`: correlation immunity of order `m`
  (Section VII.A, Eq. (3)).
* `Papers.arxiv_1807_01115.mutualInfo`: Shannon mutual information `I(f(X); X_T)` in bits.
* `Papers.arxiv_1807_01115.IsResilient`: `m`-resilience (balanced and `m`-correlation-immune).
* `Papers.arxiv_1807_01115.walshSum` and `Papers.arxiv_1807_01115.nonlinearity`: unnormalized
  Walsh-Hadamard transform and cryptographic nonlinearity (minimum Hamming distance to affine
  Boolean functions).

## Main results

* `Papers.arxiv_1807_01115.card_booleanFunction`: cardinality `2 ^ (2 ^ n)` (Definition 1).
* `Papers.arxiv_1807_01115.anf_expansion` and `Papers.arxiv_1807_01115.anf_unique`: existence
  and uniqueness of the Algebraic Normal Form (Definition 2, Eq. (1)).
* `Papers.arxiv_1807_01115.isCorrelationImmune_iff_mutualInfo_eq_zero`: exact equivalence between
  correlation immunity and vanishing mutual information `I(Z; X_T) = 0` (Eq. (3)).
* `Papers.arxiv_1807_01115.isCorrelationImmune_iff_fourierCoeff_eq_zero`: Xiao-Massey
  Walsh-Hadamard characterization of correlation immunity.
* `Papers.arxiv_1807_01115.golic_conditions_of_isResilient`: `(k+m, 1, max m k)`-resilience
  implies Golic's input-fixed and memory-fixed balancedness criteria (Section III.A).
* `Papers.arxiv_1807_01115.siegenthaler_bound` and
  `Papers.arxiv_1807_01115.siegenthaler_bound_balanced`: Siegenthaler's tradeoff between algebraic
  degree and correlation immunity (Section III.A and Section VII.A).
* `Papers.arxiv_1807_01115.two_mul_nonlinearity_add_maxAbsWalsh`: the exact Walsh-Hadamard
  nonlinearity identity.
-/

public section

namespace Papers.arxiv_1807_01115

open Finset
open scoped BigOperators

private theorem card_filter_true_add_false {α : Type*}
    (s : Finset α) (f : α → Bool) :
    #{x ∈ s | f x = true} + #{x ∈ s | f x = false} = #s := by
  classical
  have hdisj : Disjoint (s.filter (fun x ↦ f x = true)) (s.filter (fun x ↦ f x = false)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    exact Bool.false_ne_true h2.2.symm
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  cases f x <;> simp

/-! ### 1. Boolean functions and Algebraic Normal Form (Section III.A, Definitions 1–2) -/

/-- The number of Boolean functions of `n` variables is `2 ^ (2 ^ n)`
(Section III.A, Definition 1). -/
theorem card_booleanFunction (n : ℕ) :
    Fintype.card (Cslib.BooleanFunction n) = 2 ^ (2 ^ n) := by
  change Fintype.card ((Fin n → Bool) → Bool) = 2 ^ (2 ^ n)
  simp

/-- Read a Boolean function into `ZMod 2` via `Cslib.BitString.bitVal (ZMod 2)`. -/
def toZMod2 {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Bool) : ZMod 2 :=
  Cslib.BitString.bitVal (ZMod 2) (f x)

/-- Evaluation formula for `toZMod2`. -/
theorem toZMod2_apply {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Bool) :
    toZMod2 f x = if f x then 1 else 0 := by
  unfold toZMod2 Cslib.BitString.bitVal
  rfl

/-- The Algebraic Normal Form (ANF) coefficient of a Boolean function `f` on a monomial `S`,
defined via the subset Möbius transform over `ZMod 2` (Section III.A, Definition 2, Eq. (1)). -/
def anfCoeff {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → Bool) (S : Finset ι) : ZMod 2 :=
  Cslib.BitString.subsetMobius (fun T ↦ toZMod2 f (fun i ↦ decide (i ∈ T))) S

/-- Over `ZMod 2`, where `-1 = 1`, the ANF coefficient on `S` is simply the sum over all
subsets `T ⊆ S` of `f` evaluated at the indicator of `T`. -/
theorem anfCoeff_eq_sum {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → Bool) (S : Finset ι) :
    anfCoeff f S = ∑ T ∈ S.powerset, toZMod2 f (fun i ↦ decide (i ∈ T)) := by
  unfold anfCoeff Cslib.BitString.subsetMobius
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hneg : (-1 : ZMod 2) = 1 := by decide
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, hneg, one_pow, one_mul]

/-- Every Boolean function on finitely many variables equals its Algebraic Normal Form
(Section III.A, Definition 2, Eq. (1)). -/
theorem anf_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (x : ι → Bool) :
    toZMod2 f x = ∑ S : Finset ι, anfCoeff f S * Cslib.BitString.monomial (ZMod 2) S x := by
  have h := congrFun (Cslib.BitString.eq_sum_subsetMobius_smul_monomial (toZMod2 f)) x
  simpa [anfCoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h

/-- The Algebraic Normal Form of a Boolean function is unique: if `toZMod2 f` is a `ZMod 2`-linear
combination of Boolean monomials with coefficients `a`, then `a = anfCoeff f`. -/
theorem anf_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (a : Finset ι → ZMod 2)
    (ha : ∀ x, toZMod2 f x = ∑ S : Finset ι, a S * Cslib.BitString.monomial (ZMod 2) S x) :
    a = anfCoeff f := by
  funext S
  have hfun : (fun T : Finset ι ↦ toZMod2 f (fun i ↦ decide (i ∈ T))) =
      fun T ↦ ∑ U : Finset ι, a U * Cslib.BitString.monomial (ZMod 2) U (fun i ↦ decide (i ∈ T)) :=
    funext fun T ↦ ha _
  unfold anfCoeff
  rw [hfun]
  have hlin :
      Cslib.BitString.subsetMobius
          (fun T ↦ ∑ U : Finset ι,
            a U * Cslib.BitString.monomial (ZMod 2) U (fun i ↦ decide (i ∈ T))) S =
        ∑ U : Finset ι, a U *
          Cslib.BitString.subsetMobius
            (fun T ↦ Cslib.BitString.monomial (ZMod 2) U (fun i ↦ decide (i ∈ T))) S := by
    simp only [Cslib.BitString.subsetMobius, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [zsmul_eq_mul]
    ring
  rw [hlin]
  simp only [Cslib.BitString.subsetMobius_monomial, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The algebraic degree of a Boolean function over `ZMod 2`, defined directly via
`Cslib.BitString.totalDegree`. -/
noncomputable def algDegree {ι : Type*} (f : (ι → Bool) → Bool) : ℕ :=
  Cslib.BitString.totalDegree (toZMod2 f)

/-- A Boolean function has algebraic degree at most `D` if and only if all ANF coefficients on sets
of cardinality strictly greater than `D` vanish. -/
theorem algDegree_le_iff {ι : Type*} [Finite ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (D : ℕ) :
    algDegree f ≤ D ↔ ∀ S : Finset ι, D < #S → anfCoeff f S = 0 := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [algDegree, Cslib.BitString.totalDegree_le_iff_mem_lowDegree,
    Cslib.BitString.mem_lowDegree_iff_subsetMobius_eq_zero]
  rfl

/-- The algebraic degree of an `n`-variable Boolean function is at most `n`. -/
theorem algDegree_le_card {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) :
    algDegree f ≤ Fintype.card ι :=
  Cslib.BitString.totalDegree_le_card (toZMod2 f)

/-- A Boolean function has algebraic degree `0` if and only if it is constant. -/
theorem algDegree_eq_zero_iff {ι : Type*} [Finite ι]
    (f : (ι → Bool) → Bool) :
    algDegree f = 0 ↔ ∃ c : Bool, ∀ x, f x = c := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [← Nat.le_zero, algDegree_le_iff]
  constructor
  · intro h
    refine ⟨f (fun _ ↦ false), fun x ↦ ?_⟩
    have hx := anf_expansion f x
    have h0 := anf_expansion f (fun _ ↦ false)
    have hsum : ∀ y : ι → Bool,
        (∑ S : Finset ι, anfCoeff f S * Cslib.BitString.monomial (ZMod 2) S y) = anfCoeff f ∅ := by
      intro y
      rw [Finset.sum_eq_single ∅]
      · simp
      · intro S _ hS
        rw [h S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)), zero_mul]
      · simp
    rw [hsum x] at hx
    rw [hsum (fun _ ↦ false)] at h0
    have heq : toZMod2 f x = toZMod2 f (fun _ ↦ false) := hx.trans h0.symm
    cases hfx : f x <;> cases hf0 : f (fun _ ↦ false) <;>
      simp [toZMod2_apply, hfx, hf0] at heq ⊢
  · rintro ⟨c, hc⟩ S hS
    have ha : ∀ x, toZMod2 f x =
        ∑ U : Finset ι,
          (if U = ∅ then Cslib.BitString.bitVal (ZMod 2) c else 0) *
            Cslib.BitString.monomial (ZMod 2) U x := by
      intro x
      simp [toZMod2, hc x]
    have huniq := congrFun (anf_unique f _ ha) S
    rw [← huniq]
    have hne : S ≠ ∅ := by
      intro hempty
      simp [hempty] at hS
    simp [hne]

/-! ### 2. Balancedness, correlation immunity, mutual information, and resilience -/

/-- The Hamming weight of a Boolean function: the number of inputs where it outputs `true`. -/
def weight {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) : ℕ :=
  #{x : ι → Bool | f x = true}

/-- A Boolean function is *balanced* if it takes the values `true` and `false` equally often. -/
def IsBalanced {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) : Prop :=
  #{x : ι → Bool | f x = true} = #{x : ι → Bool | f x = false}

/-- Characterization of balancedness by equality of `true` and `false` output counts. -/
theorem isBalanced_iff_card {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    IsBalanced f ↔ #{x : ι → Bool | f x = true} = #{x : ι → Bool | f x = false} := by
  rfl

/-- The counts of `true` and `false` outputs sum to `2 ^ |ι|`. -/
theorem card_true_add_card_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    #{x : ι → Bool | f x = true} + #{x : ι → Bool | f x = false} = 2 ^ Fintype.card ι := by
  have h := card_filter_true_add_false (Finset.univ : Finset (ι → Bool)) f
  simpa [Fintype.card_fun, Fintype.card_bool] using h

/-- A Boolean function is balanced if and only if twice its weight equals `2 ^ |ι|`. -/
theorem isBalanced_iff_two_mul_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    IsBalanced f ↔ 2 * weight f = 2 ^ Fintype.card ι := by
  have hsum := card_true_add_card_false f
  unfold IsBalanced weight
  omega

/-- The unnormalized Walsh-Hadamard transform `W_f(S) = ∑_x (-1)^(f x) χ_S(x)`. -/
def walshSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (S : Finset ι) : ℤ :=
  ∑ x : ι → Bool, (if f x then (-1 : ℤ) else 1) * Cslib.BitString.chi ℤ S x

/-- Expansion of the unnormalized Walsh-Hadamard sum. -/
theorem walshSum_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (S : Finset ι) :
    walshSum f S = ∑ x : ι → Bool, (if f x then (-1 : ℤ) else 1) * Cslib.BitString.chi ℤ S x := by
  rfl

/-- Relationship between the integer Walsh-Hadamard sum and `Cslib.BitString.fourierCoeff`. -/
theorem fourierCoeff_signVal_eq_walshSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (S : Finset ι) :
    Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (f x)) S =
      (walshSum f S : ℝ) / (2 : ℝ) ^ Fintype.card ι := by
  rw [Cslib.BitString.fourierCoeff_eq_sum]
  congr 1
  unfold walshSum
  push_cast
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hchi : (Cslib.BitString.chi ℤ S x : ℝ) = Cslib.BitString.chi ℝ S x := by
    simp only [Cslib.BitString.chi_eq_neg_one_pow_parityOn]
    norm_cast
  rw [hchi]
  cases f x <;> simp [Cslib.BitString.signVal]

/-- The empty-set Walsh sum equals `2 ^ |ι| - 2 * weight f`. -/
theorem walshSum_empty {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    walshSum f ∅ = (2 : ℤ) ^ Fintype.card ι - 2 * (weight f : ℤ) := by
  have hsum :
      ∑ x : ι → Bool, (if f x then (-1 : ℤ) else 1) =
        (∑ _x : ι → Bool, (1 : ℤ)) - 2 * ∑ x : ι → Bool, (if f x then (1 : ℤ) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases f x <;> norm_num
  unfold walshSum weight
  simp only [Cslib.BitString.chi_empty, mul_one, hsum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, Finset.sum_boole]
  norm_cast

/-- A Boolean function is balanced if and only if its zero-order Fourier coefficient vanishes. -/
theorem isBalanced_iff_fourierCoeff_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    IsBalanced f ↔
      Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (f x)) ∅ = 0 := by
  rw [fourierCoeff_signVal_eq_walshSum, div_eq_zero_iff]
  have hpow : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := by positivity
  simp only [hpow, or_false, Int.cast_eq_zero, walshSum_empty, isBalanced_iff_two_mul_weight]
  rw [sub_eq_zero]
  constructor
  · intro h
    have h' : ((2 * weight f : ℕ) : ℤ) = ((2 ^ Fintype.card ι : ℕ) : ℤ) := congrArg Nat.cast h
    push_cast at h'
    exact h'.symm
  · intro h
    have h' : ((2 ^ Fintype.card ι : ℕ) : ℤ) = ((2 * weight f : ℕ) : ℤ) := by
      push_cast
      exact h
    exact (Nat.cast_inj.mp h').symm

/-- An involution that flips the output of `f` on every input proves `f` is balanced. -/
theorem isBalanced_of_flip_invol {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool)
    (σ : (ι → Bool) → (ι → Bool)) (hinv : ∀ x, σ (σ x) = x)
    (hflip : ∀ x, f (σ x) = !f x) : IsBalanced f := by
  unfold IsBalanced
  refine Finset.card_bij (fun x _ ↦ σ x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hflip x, hx]
    rfl
  · intro x _ y _ hxy
    have := congrArg σ hxy
    rwa [hinv, hinv] at this
  · intro y hy
    refine ⟨σ y, ?_, hinv y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [hflip y, hy]
    rfl

/-- An involution preserving a predicate `P` while flipping `f` proves `f` is balanced on the
subset `{x | P x}`. -/
theorem card_filter_eq_of_flip_invol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (P : (ι → Bool) → Prop) [DecidablePred P]
    (σ : (ι → Bool) → (ι → Bool)) (hinv : ∀ x, σ (σ x) = x)
    (hP : ∀ x, P x → P (σ x)) (hflip : ∀ x, P x → f (σ x) = !f x) :
    #{x : ι → Bool | P x ∧ f x = true} = #{x : ι → Bool | P x ∧ f x = false} := by
  refine Finset.card_bij (fun x _ ↦ σ x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hP x hx.1, by rw [hflip x hx.1, hx.2]; rfl⟩
  · intro x _ y _ hxy
    have := congrArg σ hxy
    rwa [hinv, hinv] at this
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨σ y, ?_, hinv y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hP y hy.1, by rw [hflip y hy.1, hy.2]; rfl⟩

/-- The subcube of assignments agreeing with `a` on coordinates in `T`. -/
def subcube {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι) (a : ι → Bool) :
    Finset (ι → Bool) :=
  Finset.univ.filter (fun x ↦ ∀ i ∈ T, x i = a i)

/-- The cardinality of the subcube fixing `T` is `2 ^ (|ι| - |T|)`. -/
theorem card_subcube {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι) (a : ι → Bool) :
    #(subcube T a) = 2 ^ (Fintype.card ι - #T) := by
  let e : {x : ι → Bool // ∀ i ∈ T, x i = a i} ≃ ({i : ι // i ∉ T} → Bool) :=
    { toFun := fun x j ↦ x.1 j.1
      invFun := fun y ↦ ⟨fun i ↦ if hi : i ∈ T then a i else y ⟨i, hi⟩,
        fun i hi ↦ by simp [hi]⟩
      left_inv := fun x ↦ by
        ext i
        by_cases hi : i ∈ T
        · simp [hi, x.2 i hi]
        · simp [hi]
      right_inv := fun y ↦ by
        ext j
        simp [j.2] }
  have h1 : #(subcube T a) = Fintype.card {x : ι → Bool // ∀ i ∈ T, x i = a i} := by
    rw [subcube, Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
  congr 1
  have hcompl : Fintype.card {i : ι // i ∉ T} = #(Tᶜ) := by
    rw [Fintype.card_subtype]
    congr 1
    ext i
    simp
  rw [hcompl, Finset.card_compl]

/-- The sum of `(-1)^(f x)` over a subcube fixing `T` to `a`, expressed via Fourier coefficients
of `signVal ∘ f`. -/
theorem sum_subcube_signVal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (T : Finset ι) (a : ι → Bool) :
    (∑ x ∈ subcube T a, Cslib.BitString.signVal (f x)) =
      (2 : ℝ) ^ (Fintype.card ι - #T) *
        ∑ S ∈ T.powerset,
          Cslib.BitString.chi ℝ S a *
            Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (f x)) S := by
  have hpow : (2 : ℝ) ^ #T * (2 : ℝ) ^ (Fintype.card ι - #T) = (2 : ℝ) ^ Fintype.card ι := by
    rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_univ T)]
  have hne : ((2 : ℝ) ^ #T) ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  calc
    (2 : ℝ) ^ #T * ∑ x ∈ subcube T a, Cslib.BitString.signVal (f x)
      = ∑ x : ι → Bool,
          Cslib.BitString.signVal (f x) *
            (if ∀ i ∈ T, x i = a i then (2 : ℝ) ^ #T else 0) := by
        rw [Finset.mul_sum, subcube, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> ring
    _ = ∑ x : ι → Bool,
          Cslib.BitString.signVal (f x) *
            ∑ S ∈ T.powerset, Cslib.BitString.chi ℝ S x * Cslib.BitString.chi ℝ S a := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Cslib.BitString.sum_powerset_chi_mul_chi T x a]
    _ = ∑ S ∈ T.powerset,
          Cslib.BitString.chi ℝ S a *
            ∑ x : ι → Bool, Cslib.BitString.signVal (f x) * Cslib.BitString.chi ℝ S x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    _ = (2 : ℝ) ^ Fintype.card ι *
          ∑ S ∈ T.powerset,
            Cslib.BitString.chi ℝ S a *
              Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (f x)) S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Cslib.BitString.fourierCoeff_eq_sum]
        have h2 : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := by positivity
        field_simp [h2]
    _ = (2 : ℝ) ^ #T *
          ((2 : ℝ) ^ (Fintype.card ι - #T) *
            ∑ S ∈ T.powerset,
              Cslib.BitString.chi ℝ S a *
                Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (f x)) S) := by
        rw [← mul_assoc, hpow]

/-- A Boolean function `f` is *correlation-immune of order `m`* if the output `f(X)` is
statistically independent of every subset of at most `m` input variables under the uniform
distribution on `ι → Bool` (Section VII.A, Eq. (3)). -/
def IsCorrelationImmune {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (f : (ι → Bool) → Bool) : Prop :=
  ∀ T : Finset ι, #T ≤ m → ∀ a : ι → Bool,
    2 ^ #T * #{x ∈ subcube T a | f x = true} = weight f

/-- Correlation immunity is downward monotone in the order `m`. -/
theorem IsCorrelationImmune.mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ : ℕ} {f : (ι → Bool) → Bool}
    (h : IsCorrelationImmune m₂ f) (hm : m₁ ≤ m₂) : IsCorrelationImmune m₁ f :=
  fun T hT a ↦ h T (hT.trans hm) a

/-- Every Boolean function is correlation-immune of order `0`. -/
theorem isCorrelationImmune_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    IsCorrelationImmune 0 f := by
  intro T hT a
  have hTe : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
  subst hTe
  simp [subcube, weight]

/-- **Xiao-Massey Theorem**: a Boolean function is correlation-immune of order `m` if and only if
every Walsh-Hadamard (Fourier) coefficient on a nonempty set `S` of size `1 ≤ |S| ≤ m` vanishes. -/
theorem isCorrelationImmune_iff_fourierCoeff_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (f : (ι → Bool) → Bool) :
    IsCorrelationImmune m f ↔
      ∀ S : Finset ι, 1 ≤ #S → #S ≤ m →
        Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (f x)) S = 0 := by
  have hsub_eq : ∀ (T : Finset ι) (a : ι → Bool),
      (∑ x ∈ subcube T a, Cslib.BitString.signVal (f x)) =
        (2 : ℝ) ^ (Fintype.card ι - #T) - 2 * (#{x ∈ subcube T a | f x = true} : ℝ) := by
    intro T a
    have h1 :
        ∑ x ∈ subcube T a, Cslib.BitString.signVal (f x) =
          (∑ _x ∈ subcube T a, (1 : ℝ)) -
            2 * ∑ x ∈ subcube T a, (if f x then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases f x <;> simp [Cslib.BitString.signVal] ; norm_num
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, card_subcube, Finset.sum_boole]
    norm_cast
  have hcond_iff : ∀ (T : Finset ι) (a : ι → Bool),
      (2 ^ #T * #{x ∈ subcube T a | f x = true} = weight f) ↔
        (∑ S ∈ T.powerset,
          Cslib.BitString.chi ℝ S a *
            Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (f x)) S) =
          Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (f x)) ∅ := by
    intro T a
    have hpow : (2 : ℝ) ^ #T * (2 : ℝ) ^ (Fintype.card ι - #T) = (2 : ℝ) ^ Fintype.card ι := by
      rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_univ T)]
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card ι - #T) := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
    have hlin := sum_subcube_signVal f T a
    rw [hsub_eq T a] at hlin
    have h0 : Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (f x)) ∅ =
        ((2 : ℝ) ^ Fintype.card ι - 2 * (weight f : ℝ)) / (2 : ℝ) ^ Fintype.card ι := by
      rw [fourierCoeff_signVal_eq_walshSum, walshSum_empty]
      push_cast
      rfl
    constructor
    · intro h
      have hr : ((2 : ℝ) ^ #T) * (#{x ∈ subcube T a | f x = true} : ℝ) = (weight f : ℝ) := by
        exact_mod_cast h
      apply mul_left_cancel₀ hpos1.ne'
      rw [← hlin, h0]
      apply mul_left_cancel₀ (show (2 : ℝ) ^ #T ≠ 0 by positivity)
      calc
        (2 : ℝ) ^ #T * ((2 : ℝ) ^ (Fintype.card ι - #T) -
            2 * (#{x ∈ subcube T a | f x = true} : ℝ))
          = (2 : ℝ) ^ Fintype.card ι - 2 * (weight f : ℝ) := by
            linarith [hpow, hr]
        _ = (2 : ℝ) ^ Fintype.card ι *
            (((2 : ℝ) ^ Fintype.card ι - 2 * (weight f : ℝ)) / (2 : ℝ) ^ Fintype.card ι) := by
            field_simp [hpos2.ne']
        _ = (2 : ℝ) ^ #T * ((2 : ℝ) ^ (Fintype.card ι - #T) *
            (((2 : ℝ) ^ Fintype.card ι - 2 * (weight f : ℝ)) / (2 : ℝ) ^ Fintype.card ι)) := by
            rw [← mul_assoc, hpow]
    · intro h
      rw [h, h0] at hlin
      have hmul : (2 : ℝ) ^ #T * ((2 : ℝ) ^ (Fintype.card ι - #T) -
          2 * (#{x ∈ subcube T a | f x = true} : ℝ)) =
          (2 : ℝ) ^ Fintype.card ι - 2 * (weight f : ℝ) := by
        rw [hlin, ← mul_assoc, hpow]
        field_simp [hpos2.ne']
      have hr : (2 : ℝ) ^ #T * (#{x ∈ subcube T a | f x = true} : ℝ) = (weight f : ℝ) := by
        linarith [hpow, hmul]
      exact_mod_cast hr
  constructor
  · intro hCI S hS1 hSm
    have hfor : ∀ a : ι → Bool,
        (∑ U ∈ S.powerset,
          Cslib.BitString.chi ℝ U a *
            Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (f x)) U) =
          Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (f x)) ∅ :=
      fun a ↦ (hcond_iff S a).mp (hCI S hSm a)
    have hmul := congrArg
      (fun g : (ι → Bool) → ℝ ↦ 𝔼 a : ι → Bool, g a * Cslib.BitString.chi ℝ S a) (funext hfor)
    have hSne : S ≠ ∅ := by
      intro hempty
      simp [hempty] at hS1
    have hLHS :
        (𝔼 a : ι → Bool,
          (∑ U ∈ S.powerset,
            Cslib.BitString.chi ℝ U a *
              Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (f x)) U) *
            Cslib.BitString.chi ℝ S a) =
          Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (f x)) S := by
      simp_rw [Finset.sum_mul]
      rw [Finset.expect_sum_comm]
      rw [Finset.sum_eq_single S]
      · simp_rw [mul_comm (Cslib.BitString.chi ℝ S _)
          (Cslib.BitString.fourierCoeff _ S), mul_assoc]
        rw [← Finset.mul_expect, Cslib.BitString.expect_chi_mul_chi]
        simp
      · intro U _ hUS
        simp_rw [mul_comm (Cslib.BitString.chi ℝ U _)
          (Cslib.BitString.fourierCoeff _ U), mul_assoc]
        rw [← Finset.mul_expect, Cslib.BitString.expect_chi_mul_chi]
        simp [hUS]
      · intro hnot
        exact absurd (Finset.mem_powerset_self S) hnot
    have hRHS :
        (𝔼 a : ι → Bool,
          Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (f x)) ∅ *
            Cslib.BitString.chi ℝ S a) = 0 := by
      rw [← Finset.mul_expect, Cslib.BitString.expect_chi]
      simp [hSne]
    exact hLHS.symm.trans (hmul.trans hRHS)
  · intro hF T hT a
    rw [hcond_iff T a]
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro S hST hSne
      have hcard : 1 ≤ #S := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
      have hle : #S ≤ m := (Finset.card_le_card (Finset.mem_powerset.mp hST)).trans hT
      rw [hF S hcard hle, mul_zero]
    · intro hnot
      exact absurd (Finset.empty_mem_powerset T) hnot

/-- Joint probability `P(f(X) = b, X|_T = a)` under the uniform distribution on `ι → Bool`. -/
noncomputable def jointProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (T : Finset ι) (a : T → Bool) (b : Bool) : ℝ :=
  (#{x : ι → Bool | (∀ i : T, x i.1 = a i) ∧ f x = b} : ℝ) / (2 : ℝ) ^ Fintype.card ι

/-- Marginal output probability `P(f(X) = b)` under the uniform distribution on `ι → Bool`. -/
noncomputable def outputProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (b : Bool) : ℝ :=
  (#{x : ι → Bool | f x = b} : ℝ) / (2 : ℝ) ^ Fintype.card ι

/-- Shannon mutual information `I(f(X); X_T)` (in bits, `log₂`) between the Boolean function
output `Z = f(X)` and the coordinate projection `X_T` under the uniform distribution on `ι → Bool`
(Section VII.A, Eq. (3)). -/
noncomputable def mutualInfo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (T : Finset ι) : ℝ :=
  ∑ b : Bool, ∑ a : T → Bool,
    if jointProb f T a b = 0 then 0
    else jointProb f T a b *
      Real.logb 2 (jointProb f T a b / (outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T)))

private theorem sum_jointProb_eq_outputProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (T : Finset ι) (b : Bool) :
    ∑ a : T → Bool, jointProb f T a b = outputProb f b := by
  unfold jointProb outputProb
  rw [← Finset.sum_div]
  congr 1
  norm_cast
  have hpart :
      #{x : ι → Bool | f x = b} =
        ∑ a : T → Bool, #{x ∈ Finset.univ.filter (fun x : ι → Bool ↦ f x = b) |
          (fun i : T ↦ x i.1) = a} := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun x : ι → Bool ↦ fun i : T ↦ x i.1)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, and_comm]

private theorem jointProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (T : Finset ι) (a : T → Bool) (b : Bool) :
    0 ≤ jointProb f T a b := by
  unfold jointProb
  positivity

private theorem jointProb_le_outputProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (T : Finset ι) (a : T → Bool) (b : Bool) :
    jointProb f T a b ≤ outputProb f b := by
  rw [← sum_jointProb_eq_outputProb f T b]
  exact Finset.single_le_sum (f := fun a' ↦ jointProb f T a' b)
    (fun a' _ ↦ jointProb_nonneg f T a' b) (Finset.mem_univ a)

private theorem sum_gibbs_linear_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (T : Finset ι) :
    (∑ b : Bool, ∑ a : T → Bool,
      (jointProb f T a b - outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T)) / Real.log 2) = 0 := by
  have hinner : ∀ b : Bool,
      (∑ a : T → Bool, (jointProb f T a b - outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T))) = 0 := by
    intro b
    rw [Finset.sum_sub_distrib, sum_jointProb_eq_outputProb, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, nsmul_eq_mul]
    have hpow : ((2 : ℝ) ^ #T) ≠ 0 := by positivity
    push_cast
    field_simp [hpow]
    ring
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [← Finset.sum_div, hinner b, zero_div]

private theorem gibbs_term_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (T : Finset ι) (b : Bool) (a : T → Bool) :
    (jointProb f T a b - outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T)) / Real.log 2 ≤
      if jointProb f T a b = 0 then 0
      else jointProb f T a b *
        Real.logb 2 (jointProb f T a b / (outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T))) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  by_cases h0 : jointProb f T a b = 0
  · simp only [h0, ↓reduceIte, zero_sub]
    have hq : 0 ≤ outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T) := by
      unfold outputProb; positivity
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hlog2.le
  · simp only [h0, ↓reduceIte]
    have hp_pos : 0 < jointProb f T a b :=
      lt_of_le_of_ne (jointProb_nonneg f T a b) (Ne.symm h0)
    have hpa_pos : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ #T := by positivity
    have hq_pos : 0 < outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T) :=
      mul_pos (lt_of_lt_of_le hp_pos (jointProb_le_outputProb f T a b)) hpa_pos
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
    rw [Real.logb, ← mul_div_assoc (jointProb f T a b)]
    apply div_le_div_of_nonneg_right _ hlog2.le
    have hinv : Real.log (jointProb f T a b / (outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T))) =
        -Real.log (outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T) / jointProb f T a b) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
    have hsimp : jointProb f T a b *
        (outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T) / jointProb f T a b - 1) =
        outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T) - jointProb f T a b := by
      field_simp [hp_pos.ne']
    linarith

/-- Gibbs' inequality for discrete mutual information: `I(f(X); X_T) ≥ 0`. -/
theorem mutualInfo_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (T : Finset ι) : 0 ≤ mutualInfo f T := by
  have hsum_le :
      (∑ b : Bool, ∑ a : T → Bool,
        (jointProb f T a b - outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T)) / Real.log 2) ≤
        mutualInfo f T := by
    unfold mutualInfo
    exact Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun a _ ↦ gibbs_term_nonneg f T b a
  linarith [sum_gibbs_linear_eq_zero f T]

/-- Vanishing Shannon mutual information `I(f(X); X_T) = 0` holds if and only if `f(X)` is
statistically independent of `X_T`. -/
theorem mutualInfo_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (T : Finset ι) :
    mutualInfo f T = 0 ↔
      ∀ (b : Bool) (a : T → Bool),
        jointProb f T a b = outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro hI b a
    let g : Bool × (T → Bool) → ℝ := fun p ↦
      (if jointProb f T p.2 p.1 = 0 then 0
      else jointProb f T p.2 p.1 *
        Real.logb 2 (jointProb f T p.2 p.1 / (outputProb f p.1 * ((1 : ℝ) / (2 : ℝ) ^ #T)))) -
      (jointProb f T p.2 p.1 - outputProb f p.1 * ((1 : ℝ) / (2 : ℝ) ^ #T)) / Real.log 2
    have hg_nonneg : ∀ p : Bool × (T → Bool), 0 ≤ g p :=
      fun p ↦ sub_nonneg.mpr (gibbs_term_nonneg f T p.1 p.2)
    have hg_sum : ∑ p : Bool × (T → Bool), g p = 0 := by
      rw [Fintype.sum_prod_type]
      have h1 :
          (∑ b' : Bool, ∑ a' : T → Bool, g (b', a')) =
            mutualInfo f T -
              ∑ b' : Bool, ∑ a' : T → Bool,
                (jointProb f T a' b' -
                  outputProb f b' * ((1 : ℝ) / (2 : ℝ) ^ #T)) / Real.log 2 := by
        unfold mutualInfo
        simp only [g, Finset.sum_sub_distrib]
      rw [h1, hI, sum_gibbs_linear_eq_zero f T, sub_zero]
    have hg_eq : g (b, a) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ hg_nonneg p).mp hg_sum (b, a) (Finset.mem_univ _)
    dsimp only [g] at hg_eq
    by_cases h0 : jointProb f T a b = 0
    · simp only [h0, ↓reduceIte, zero_sub, neg_div, neg_neg, div_eq_zero_iff] at hg_eq
      rcases hg_eq with hq0 | hl0
      · exact h0.trans hq0.symm
      · exact absurd hl0 hlog2.ne'
    · simp only [h0, ↓reduceIte] at hg_eq
      have hp_pos : 0 < jointProb f T a b :=
        lt_of_le_of_ne (jointProb_nonneg f T a b) (Ne.symm h0)
      have hpa_pos : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ #T := by positivity
      have hq_pos : 0 < outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T) :=
        mul_pos (lt_of_lt_of_le hp_pos (jointProb_le_outputProb f T a b)) hpa_pos
      have hlog_eq : Real.log (outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T) / jointProb f T a b) =
          outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T) / jointProb f T a b - 1 := by
        rw [Real.logb, ← mul_div_assoc, ← sub_div, div_eq_zero_iff] at hg_eq
        have hnum : jointProb f T a b *
            Real.log (jointProb f T a b / (outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T))) -
            (jointProb f T a b - outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T)) = 0 :=
          hg_eq.resolve_right hlog2.ne'
        have hinv : Real.log (jointProb f T a b / (outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T))) =
            -Real.log (outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T) / jointProb f T a b) := by
          rw [← Real.log_inv, inv_div]
        rw [hinv] at hnum
        have hmul_eq : jointProb f T a b *
            Real.log (outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T) / jointProb f T a b) =
            outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T) - jointProb f T a b := by
          linarith
        have hdiv : (jointProb f T a b *
            Real.log (outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T) / jointProb f T a b)) /
            jointProb f T a b =
            (outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T) - jointProb f T a b) /
            jointProb f T a b :=
          congrArg (· / jointProb f T a b) hmul_eq
        rw [mul_div_cancel_left₀ _ hp_pos.ne', sub_div, div_self hp_pos.ne'] at hdiv
        exact hdiv
      have hratio : outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T) / jointProb f T a b = 1 := by
        by_contra hne
        exact absurd hlog_eq (ne_of_lt (Real.log_lt_sub_one_of_pos (div_pos hq_pos hp_pos) hne))
      exact ((div_eq_one_iff_eq hp_pos.ne').mp hratio).symm
  · intro hind
    unfold mutualInfo
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    split_ifs with h0
    · rfl
    · rw [hind b a]
      have hne : outputProb f b * ((1 : ℝ) / (2 : ℝ) ^ #T) ≠ 0 := by rwa [← hind b a]
      rw [div_self hne, Real.logb_one, mul_zero]

/-- **Section VII.A, Eq. (3)**: a Boolean function `f` is correlation-immune of order `m` if and
only if `I(f(X); X_T) = 0` for every subset `T` of at most `m` input coordinates. -/
theorem isCorrelationImmune_iff_mutualInfo_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (f : (ι → Bool) → Bool) :
    IsCorrelationImmune m f ↔ ∀ T : Finset ι, #T ≤ m → mutualInfo f T = 0 := by
  constructor
  · intro hCI T hT
    rw [mutualInfo_eq_zero_iff]
    intro b a
    let aExt : ι → Bool := fun i ↦ if hi : i ∈ T then a ⟨i, hi⟩ else false
    have htrue : 2 ^ #T * #{x ∈ subcube T aExt | f x = true} = weight f := hCI T hT aExt
    have hcard_eq : ∀ b' : Bool,
        #{x : ι → Bool | (∀ i : T, x i.1 = a i) ∧ f x = b'} =
          #{x ∈ subcube T aExt | f x = b'} := by
      intro b'
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, subcube, aExt]
      constructor
      · rintro ⟨hx, hfb⟩
        exact ⟨fun i hi ↦ by rw [dite_eq_left hi]; exact hx ⟨i, hi⟩, hfb⟩
      · rintro ⟨hx, hfb⟩
        exact ⟨fun i ↦ by have h := hx i.1 i.2; rwa [dite_eq_left i.2] at h, hfb⟩
    have hnat : 2 ^ #T * #{x : ι → Bool | (∀ i : T, x i.1 = a i) ∧ f x = b} =
        #{x : ι → Bool | f x = b} := by
      rw [hcard_eq b]
      cases b with
      | true => exact htrue
      | false =>
        have hpart1 := card_filter_true_add_false (subcube T aExt) f
        rw [card_subcube] at hpart1
        have hpart2 := card_true_add_card_false f
        have hpow : 2 ^ #T * 2 ^ (Fintype.card ι - #T) = 2 ^ Fintype.card ι := by
          rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_univ T)]
        unfold weight at htrue
        have hmul := congrArg (2 ^ #T * ·) hpart1
        rw [mul_add, hpow] at hmul
        omega
    unfold jointProb outputProb
    have h2T : ((2 : ℝ) ^ #T) ≠ 0 := by positivity
    have h2n : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := by positivity
    have hr : ((2 : ℝ) ^ #T) *
        (#{x : ι → Bool | (∀ i : T, x i.1 = a i) ∧ f x = b} : ℝ) =
        (#{x : ι → Bool | f x = b} : ℝ) := by
      exact_mod_cast hnat
    field_simp [h2T, h2n]
    linarith
  · intro hMI T hT a
    have hEq := (mutualInfo_eq_zero_iff f T).mp (hMI T hT) true (fun i : T ↦ a i.1)
    unfold jointProb outputProb at hEq
    have h2T : ((2 : ℝ) ^ #T) ≠ 0 := by positivity
    have h2n : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := by positivity
    have hr : (2 : ℝ) ^ #T *
        (#{x : ι → Bool | (∀ i : T, x i.1 = a i.1) ∧ f x = true} : ℝ) =
        (#{x : ι → Bool | f x = true} : ℝ) := by
      have h1 : (#{x : ι → Bool | (∀ i : T, x i.1 = a i.1) ∧ f x = true} : ℝ) /
          (2 : ℝ) ^ Fintype.card ι * ((2 : ℝ) ^ Fintype.card ι * (2 : ℝ) ^ #T) =
          (#{x : ι → Bool | f x = true} : ℝ) / (2 : ℝ) ^ Fintype.card ι *
            (1 / (2 : ℝ) ^ #T) * ((2 : ℝ) ^ Fintype.card ι * (2 : ℝ) ^ #T) :=
        congrArg (· * ((2 : ℝ) ^ Fintype.card ι * (2 : ℝ) ^ #T)) hEq
      field_simp [h2T, h2n] at h1
      linarith
    have hnat : 2 ^ #T * #{x : ι → Bool | (∀ i : T, x i.1 = a i.1) ∧ f x = true} =
        #{x : ι → Bool | f x = true} := by
      exact_mod_cast hr
    have hset : #{x : ι → Bool | (∀ i : T, x i.1 = a i.1) ∧ f x = true} =
        #{x ∈ subcube T a | f x = true} := by
      congr 1
      ext x
      simp [subcube]
    rw [← hset]
    exact hnat

/-- A Boolean function is *`m`-resilient* if it is balanced and correlation-immune of order `m`
(Section III.A). -/
def IsResilient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (f : (ι → Bool) → Bool) : Prop :=
  IsBalanced f ∧ IsCorrelationImmune m f

/-- Characterization of `m`-resilience as balancedness together with `m`-correlation-immunity. -/
theorem isResilient_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (f : (ι → Bool) → Bool) :
    IsResilient m f ↔ IsBalanced f ∧ IsCorrelationImmune m f := by
  rfl

/-- An `m`-resilient function is balanced. -/
theorem IsResilient.isBalanced {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {f : (ι → Bool) → Bool} (h : IsResilient m f) : IsBalanced f := by
  exact h.1

/-- An `m`-resilient function is correlation-immune of order `m`. -/
theorem IsResilient.isCorrelationImmune {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {f : (ι → Bool) → Bool} (h : IsResilient m f) : IsCorrelationImmune m f := by
  exact h.2

/-- `m`-resilience is equivalent to vanishing of all Fourier coefficients of order at most `m`. -/
theorem isResilient_iff_fourierCoeff_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (f : (ι → Bool) → Bool) :
    IsResilient m f ↔
      ∀ S : Finset ι, #S ≤ m →
        Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (f x)) S = 0 := by
  rw [IsResilient, isBalanced_iff_fourierCoeff_empty,
    isCorrelationImmune_iff_fourierCoeff_eq_zero]
  constructor
  · rintro ⟨h0, hCI⟩ S hS
    by_cases hSe : S = ∅
    · subst hSe; exact h0
    · exact hCI S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSe)) hS
  · intro h
    exact ⟨h ∅ (by simp), fun S _ hSm ↦ h S hSm⟩

/-- `m`-resilience is equivalent to being balanced on every subcube fixing at most `m`
coordinates. -/
theorem isResilient_iff_subcube_balanced {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (f : (ι → Bool) → Bool) :
    IsResilient m f ↔
      ∀ T : Finset ι, #T ≤ m → ∀ a : ι → Bool,
        #{x ∈ subcube T a | f x = true} = #{x ∈ subcube T a | f x = false} := by
  have hpart : ∀ (T : Finset ι) (a : ι → Bool),
      #{x ∈ subcube T a | f x = true} + #{x ∈ subcube T a | f x = false} =
        2 ^ (Fintype.card ι - #T) := by
    intro T a
    rw [card_filter_true_add_false, card_subcube]
  constructor
  · rintro ⟨hBal, hCI⟩ T hT a
    have hwt := (isBalanced_iff_two_mul_weight f).mp hBal
    have hsub := hCI T hT a
    have hpow : 2 ^ #T * 2 ^ (Fintype.card ι - #T) = 2 ^ Fintype.card ι := by
      rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_univ T)]
    have h2T : 0 < 2 ^ #T := by positivity
    have hmul : 2 ^ #T * (2 * #{x ∈ subcube T a | f x = true}) =
        2 ^ #T * 2 ^ (Fintype.card ι - #T) := by
      calc
        2 ^ #T * (2 * #{x ∈ subcube T a | f x = true})
          = 2 * (2 ^ #T * #{x ∈ subcube T a | f x = true}) := by ring
        _ = 2 * weight f := by rw [hsub]
        _ = 2 ^ Fintype.card ι := hwt
        _ = 2 ^ #T * 2 ^ (Fintype.card ι - #T) := hpow.symm
    have h2eq : 2 * #{x ∈ subcube T a | f x = true} = 2 ^ (Fintype.card ι - #T) :=
      Nat.eq_of_mul_eq_mul_left h2T hmul
    have hp := hpart T a
    omega
  · intro hsub
    have hBal : IsBalanced f := by
      have h0 := hsub ∅ (Nat.zero_le m) (fun _ ↦ false)
      simpa [IsBalanced, subcube] using h0
    refine ⟨hBal, fun T hT a ↦ ?_⟩
    have hbalT := hsub T hT a
    have hp := hpart T a
    have hwt := (isBalanced_iff_two_mul_weight f).mp hBal
    have hpow : 2 ^ #T * 2 ^ (Fintype.card ι - #T) = 2 ^ Fintype.card ι := by
      rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_univ T)]
    have h2 : 2 * (2 ^ #T * #{x ∈ subcube T a | f x = true}) = 2 * weight f := by
      calc
        2 * (2 ^ #T * #{x ∈ subcube T a | f x = true})
          = 2 ^ #T * (2 * #{x ∈ subcube T a | f x = true}) := by ring
        _ = 2 ^ #T * 2 ^ (Fintype.card ι - #T) := by rw [← hp, ← hbalT, two_mul]
        _ = 2 ^ Fintype.card ι := hpow
        _ = 2 * weight f := hwt.symm
    omega

/-- The parity function on all coordinates of `ι` is `(|ι| - 1)`-resilient whenever `ι` is
nonempty. -/
theorem parity_isResilient {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsResilient (Fintype.card ι - 1) (Cslib.parityOn Finset.univ : (ι → Bool) → Bool) := by
  rw [isResilient_iff_fourierCoeff_eq_zero]
  intro S hS
  rw [Cslib.BitString.fourierCoeff_signVal_parityOn]
  have hne : S ≠ Finset.univ := by
    intro heq
    rw [heq, Finset.card_univ] at hS
    have hpos : 0 < Fintype.card ι := Fintype.card_pos
    omega
  simp [hne]

/-! ### 3. Golic's resilient combiner criteria (Section III.A) -/

/-- **Section III.A Golic Criterion**: if a combiner `f` on `k` input bits and `m` memory bits is
`max m k`-resilient, then `f` is balanced both (1) for every fixed choice of input bits
`x : Fin k → Bool` and (2) for every fixed choice of memory state `s : Fin m → Bool`. -/
theorem golic_conditions_of_isResilient {k m : ℕ}
    (f : (Fin k ⊕ Fin m → Bool) → Bool) (hf : IsResilient (max m k) f) :
    (∀ x : Fin k → Bool, IsBalanced (fun s : Fin m → Bool ↦ f (Sum.elim x s))) ∧
      (∀ s : Fin m → Bool, IsBalanced (fun x : Fin k → Bool ↦ f (Sum.elim x s))) := by
  rw [isResilient_iff_subcube_balanced] at hf
  constructor
  · intro x
    let T : Finset (Fin k ⊕ Fin m) := Finset.univ.image Sum.inl
    have hTcard : #T = k := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    have hTle : #T ≤ max m k := by
      rw [hTcard]
      exact le_max_right m k
    have hsub := hf T hTle (Sum.elim x (fun _ ↦ false))
    unfold IsBalanced
    have hbij : ∀ b : Bool,
        #{s : Fin m → Bool | f (Sum.elim x s) = b} =
          #{z ∈ subcube T (Sum.elim x (fun _ ↦ false)) | f z = b} := by
      intro b
      refine Finset.card_bij (fun s _ ↦ Sum.elim x s) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, subcube, T,
          Finset.mem_image] at hs ⊢
        refine ⟨?_, hs⟩
        rintro z ⟨i, _, rfl⟩
        rfl
      · intro s₁ _ s₂ _ heq
        funext j
        simpa using congrFun heq (Sum.inr j)
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, subcube, T,
          Finset.mem_image] at hz
        refine ⟨fun j ↦ z (Sum.inr j), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hzeq : Sum.elim x (fun j ↦ z (Sum.inr j)) = z := by
            funext u
            cases u with
            | inl i => exact (hz.1 (Sum.inl i) ⟨i, rfl⟩).symm
            | inr j => rfl
          rw [hzeq]
          exact hz.2
        · funext u
          cases u with
          | inl i => exact (hz.1 (Sum.inl i) ⟨i, rfl⟩).symm
          | inr j => rfl
    rw [hbij true, hbij false]
    exact hsub
  · intro s
    let T : Finset (Fin k ⊕ Fin m) := Finset.univ.image Sum.inr
    have hTcard : #T = m := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
    have hTle : #T ≤ max m k := by
      rw [hTcard]
      exact le_max_left m k
    have hsub := hf T hTle (Sum.elim (fun _ ↦ false) s)
    unfold IsBalanced
    have hbij : ∀ b : Bool,
        #{x : Fin k → Bool | f (Sum.elim x s) = b} =
          #{z ∈ subcube T (Sum.elim (fun _ ↦ false) s) | f z = b} := by
      intro b
      refine Finset.card_bij (fun x _ ↦ Sum.elim x s) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, subcube, T,
          Finset.mem_image] at hx ⊢
        refine ⟨?_, hx⟩
        rintro z ⟨j, _, rfl⟩
        rfl
      · intro x₁ _ x₂ _ heq
        funext i
        simpa using congrFun heq (Sum.inl i)
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, subcube, T,
          Finset.mem_image] at hz
        refine ⟨fun i ↦ z (Sum.inl i), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hzeq : Sum.elim (fun i ↦ z (Sum.inl i)) s = z := by
            funext u
            cases u with
            | inl i => rfl
            | inr j => exact (hz.1 (Sum.inr j) ⟨j, rfl⟩).symm
          rw [hzeq]
          exact hz.2
        · funext u
          cases u with
          | inl i => rfl
          | inr j => exact (hz.1 (Sum.inr j) ⟨j, rfl⟩).symm
    rw [hbij true, hbij false]
    exact hsub

/-- Non-degenerate witness for `golic_conditions_of_isResilient` on `(k = 8, m = 1)` (the PALS
combiner dimensions): parity on `Fin 8 ⊕ Fin 1` is `8`-resilient and satisfies both Golic
balancedness conditions. -/
theorem golic_conditions_witness :
    IsResilient (max 1 8) (Cslib.parityOn Finset.univ : (Fin 8 ⊕ Fin 1 → Bool) → Bool) := by
  have h := parity_isResilient (ι := Fin 8 ⊕ Fin 1)
  simpa using h

/-! ### 4. Siegenthaler's Inequality (Section III.A and Section VII.A) -/

/-- Auxiliary bridge: `anfCoeff f S` equals the mod-2 parity of the number of `true` outputs of
`f` on the subcube `subcube Sᶜ (fun _ ↦ false)`. -/
theorem anfCoeff_eq_card_subcube_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (S : Finset ι) :
    anfCoeff f S = (#{x ∈ subcube Sᶜ (fun _ ↦ false) | f x = true} : ZMod 2) := by
  rw [anfCoeff_eq_sum]
  have hbij :
      (∑ T ∈ S.powerset, toZMod2 f (fun i ↦ decide (i ∈ T))) =
        ∑ x ∈ subcube Sᶜ (fun _ ↦ false), toZMod2 f x := by
    refine Finset.sum_bij (fun T _ ↦ fun i ↦ decide (i ∈ T)) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [subcube, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      intro i hi
      have hnot : i ∉ T := fun h ↦ hi (Finset.mem_powerset.mp hT h)
      simp [hnot]
    · intro T₁ _ T₂ _ heq
      ext i
      simpa using congrFun heq i
    · intro x hx
      simp only [subcube, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hx
      refine ⟨Finset.univ.filter (fun i ↦ x i = true), ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_contra hnot
        have := hx i hnot
        simp [hi] at this
      · funext i
        simp
    · intro _ _; rfl
  rw [hbij]
  simp only [toZMod2_apply, Finset.sum_boole]

/-- **Siegenthaler's Inequality (General Case)** (Section VII.A): for any `m`-correlation-immune
Boolean function `f` on `n = |ι|` variables with `m ≤ n`, `algDegree f + m ≤ n`. -/
theorem siegenthaler_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {f : (ι → Bool) → Bool} (hm : m ≤ Fintype.card ι)
    (hCI : IsCorrelationImmune m f) :
    algDegree f + m ≤ Fintype.card ι := by
  have hle : algDegree f ≤ Fintype.card ι - m := by
    rw [algDegree_le_iff]
    intro S hS
    rw [anfCoeff_eq_card_subcube_compl]
    have hScard : #S ≤ Fintype.card ι := Finset.card_le_univ S
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hjS⟩ := hSne
    let T0 : Finset ι := insert j Sᶜ
    have hjnot : j ∉ Sᶜ := by simp [hjS]
    have hT0card : #T0 ≤ m := by
      rw [Finset.card_insert_of_notMem hjnot, Finset.card_compl]
      omega
    have hsplit :
        #{x ∈ subcube Sᶜ (fun _ ↦ false) | f x = true} =
          #{x ∈ subcube T0 (fun _ ↦ false) | f x = true} +
            #{x ∈ subcube T0 (Function.update (fun _ ↦ false) j true) | f x = true} := by
      have hdisj : Disjoint
          (Finset.filter (fun x ↦ f x = true) (subcube T0 (fun _ ↦ false)))
          (Finset.filter (fun x ↦ f x = true)
            (subcube T0 (Function.update (fun _ ↦ false) j true))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, subcube, Finset.mem_univ, true_and, T0,
          Finset.mem_insert] at hx1 hx2
        have h0 := hx1.1 j (Or.inl rfl)
        have h1 := hx2.1 j (Or.inl rfl)
        simp only [Function.update_self] at h1
        rw [h0] at h1
        exact Bool.false_ne_true h1
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, subcube, Finset.mem_univ, true_and, T0,
        Finset.mem_insert]
      constructor
      · rintro ⟨hx, hfx⟩
        cases hxj : x j with
        | false =>
          left
          refine ⟨fun i hi ↦ ?_, hfx⟩
          rcases hi with rfl | hi
          · exact hxj
          · exact hx i hi
        | true =>
          right
          refine ⟨fun i hi ↦ ?_, hfx⟩
          rcases hi with rfl | hi
          · simp [hxj]
          · have hij : i ≠ j := fun h ↦ hjnot (h ▸ hi)
            simp [Function.update_of_ne hij, hx i hi]
      · rintro (⟨hx, hfx⟩ | ⟨hx, hfx⟩)
        · exact ⟨fun i hi ↦ hx i (Or.inr hi), hfx⟩
        · refine ⟨fun i hi ↦ ?_, hfx⟩
          have hij : i ≠ j := fun h ↦ hjnot (h ▸ hi)
          simpa [Function.update_of_ne hij] using hx i (Or.inr hi)
    have h0 := hCI T0 hT0card (fun _ ↦ false)
    have h1 := hCI T0 hT0card (Function.update (fun _ ↦ false) j true)
    have heq : #{x ∈ subcube T0 (fun _ ↦ false) | f x = true} =
        #{x ∈ subcube T0 (Function.update (fun _ ↦ false) j true) | f x = true} :=
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ #T0) (h0.trans h1.symm)
    rw [hsplit, ← heq, ← two_mul, Nat.cast_mul]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [Nat.cast_ofNat, h2, zero_mul]
  omega

/-- **Siegenthaler's Inequality (Balanced / `m`-Resilient Case)** (Section III.A and Section VII.A):
if `f` is `m`-resilient on `n = |ι|` variables and `m ≤ n - 2`, then `algDegree f + m ≤ n - 1`
(equivalently `algDegree f ≤ n - m - 1`). Together with `siegenthaler_bound` for `m = 0` or
`m = n - 1`, this gives the complete two-branch tradeoff stated in Section VII.A. -/
theorem siegenthaler_bound_balanced {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {f : (ι → Bool) → Bool} (hm : m + 2 ≤ Fintype.card ι)
    (hRes : IsResilient m f) :
    algDegree f + m ≤ Fintype.card ι - 1 := by
  have hle : algDegree f ≤ Fintype.card ι - m - 1 := by
    rw [algDegree_le_iff]
    intro S hS
    rw [anfCoeff_eq_card_subcube_compl]
    have hSc : #Sᶜ ≤ m := by
      rw [Finset.card_compl]
      omega
    have hbal := (isResilient_iff_subcube_balanced m f).mp hRes Sᶜ hSc (fun _ ↦ false)
    have hpart := card_filter_true_add_false (subcube Sᶜ (fun _ ↦ false)) f
    rw [card_subcube] at hpart
    have hSge2 : 2 ≤ Fintype.card ι - #Sᶜ := by
      rw [Finset.card_compl]
      omega
    have h2pow : 2 ^ (Fintype.card ι - #Sᶜ) = 4 * 2 ^ (Fintype.card ι - #Sᶜ - 2) := by
      have hsub : Fintype.card ι - #Sᶜ = (Fintype.card ι - #Sᶜ - 2) + 2 := by omega
      conv_lhs => rw [hsub]
      rw [pow_add]
      ring
    have heven : 2 ∣ #{x ∈ subcube Sᶜ (fun _ ↦ false) | f x = true} := by
      refine ⟨2 ^ (Fintype.card ι - #Sᶜ - 2), ?_⟩
      omega
    obtain ⟨k, hk⟩ := heven
    rw [hk, Nat.cast_mul]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [Nat.cast_ofNat, h2, zero_mul]
  omega

/-- Combined two-branch form of Siegenthaler's balanced tradeoff exactly as stated in
Section VII.A (lines 204–208): `algDegree f + m ≤ n` for `m = 0` or `m = n - 1`, and
`algDegree f + m ≤ n - 1` for `1 ≤ m ≤ n - 2`. -/
theorem siegenthaler_tradeoff_balanced {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {f : (ι → Bool) → Bool} (hm : m ≤ Fintype.card ι) (hRes : IsResilient m f) :
    ((m = 0 ∨ m = Fintype.card ι - 1) → algDegree f + m ≤ Fintype.card ι) ∧
      (1 ≤ m ∧ m + 2 ≤ Fintype.card ι → algDegree f + m ≤ Fintype.card ι - 1) :=
  ⟨fun _ ↦ siegenthaler_bound hm hRes.2,
    fun h ↦ siegenthaler_bound_balanced h.2 hRes⟩

/-! ### 5. Nonlinearity and Walsh-Hadamard spectrum -/

/-- The Hamming distance between two Boolean functions on `ι → Bool`. -/
def boolHammingDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → Bool) → Bool) : ℕ :=
  #{x : ι → Bool | f x ≠ g x}

/-- An affine Boolean function `x ↦ parityOn S x ^^ c`. -/
def affineBool {ι : Type*} (S : Finset ι) (c : Bool) (x : ι → Bool) : Bool :=
  Cslib.parityOn S x ^^ c

/-- Exact identity relating the Hamming distance to an affine function and the Walsh-Hadamard
transform: `2 * d(f, ℓ_{S,c}) = 2 ^ |ι| - (-1)^c * W_f(S)`. -/
theorem two_mul_boolHammingDist_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (S : Finset ι) (c : Bool) :
    2 * (boolHammingDist f (affineBool S c) : ℤ) =
      (2 : ℤ) ^ Fintype.card ι - (if c then (-1 : ℤ) else 1) * walshSum f S := by
  have hterm : ∀ x : ι → Bool,
      2 * (if f x ≠ affineBool S c x then (1 : ℤ) else 0) =
        1 - (if c then (-1 : ℤ) else 1) *
          ((if f x then (-1 : ℤ) else 1) * Cslib.BitString.chi ℤ S x) := by
    intro x
    rw [Cslib.BitString.chi_eq_neg_one_pow_parityOn, affineBool]
    cases f x <;> cases Cslib.parityOn S x <;> cases c <;> norm_num
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (ι → Bool))) rfl fun x _ ↦ hterm x
  rw [← Finset.mul_sum, Finset.sum_boole, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  unfold boolHammingDist walshSum
  simpa [Finset.sum_const, Fintype.card_fun, Fintype.card_bool] using hsum

/-- The cryptographic nonlinearity of a Boolean function: the minimum Hamming distance to all
affine Boolean functions. -/
noncomputable def nonlinearity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset (Finset ι × Bool)).Nonempty)
    (fun p ↦ boolHammingDist f (affineBool p.1 p.2))

/-- Maximum absolute value of the Walsh-Hadamard transform of `f`. -/
noncomputable def maxAbsWalsh {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : ℕ :=
  Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Finset ι)).Nonempty)
    (fun S ↦ (walshSum f S).natAbs)

/-- Upper-bound characterization of `maxAbsWalsh`. -/
theorem maxAbsWalsh_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (k : ℕ) :
    maxAbsWalsh f ≤ k ↔ ∀ S : Finset ι, (walshSum f S).natAbs ≤ k := by
  unfold maxAbsWalsh
  simp [Finset.sup'_le_iff]

/-- Every Walsh-Hadamard coefficient magnitude is bounded by `maxAbsWalsh`. -/
theorem natAbs_walshSum_le_maxAbsWalsh {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (S : Finset ι) :
    (walshSum f S).natAbs ≤ maxAbsWalsh f := by
  exact Finset.le_sup' (f := fun T : Finset ι ↦ (walshSum f T).natAbs) (Finset.mem_univ S)

/-- **Walsh-Hadamard Nonlinearity Formula**:
`2 * nonlinearity f + maxAbsWalsh f = 2 ^ |ι|`. -/
theorem two_mul_nonlinearity_add_maxAbsWalsh {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    2 * nonlinearity f + maxAbsWalsh f = 2 ^ Fintype.card ι := by
  have hdist : ∀ (S : Finset ι) (c : Bool),
      2 * (boolHammingDist f (affineBool S c) : ℤ) +
        (if c then (-1 : ℤ) else 1) * walshSum f S = ((2 ^ Fintype.card ι : ℕ) : ℤ) := by
    intro S c
    have h := two_mul_boolHammingDist_affine f S c
    push_cast
    omega
  have hle : 2 * nonlinearity f + maxAbsWalsh f ≤ 2 ^ Fintype.card ι := by
    obtain ⟨S, _, hSmax⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (Finset ι)).Nonempty)
      (fun S ↦ (walshSum f S).natAbs)
    have hmax_eq : maxAbsWalsh f = (walshSum f S).natAbs := hSmax
    let c : Bool := decide (walshSum f S < 0)
    have hnl : nonlinearity f ≤ boolHammingDist f (affineBool S c) :=
      Finset.inf'_le (f := fun p : Finset ι × Bool ↦ boolHammingDist f (affineBool p.1 p.2))
        (Finset.mem_univ (S, c))
    have hsign : (if c then (-1 : ℤ) else 1) * walshSum f S = ((walshSum f S).natAbs : ℤ) := by
      dsimp only [c]
      split_ifs with hneg
      · rw [decide_eq_true_iff] at hneg
        omega
      · rw [decide_eq_true_iff] at hneg
        omega
    have hEq := hdist S c
    rw [hsign] at hEq
    have hnat : 2 * boolHammingDist f (affineBool S c) + (walshSum f S).natAbs =
        2 ^ Fintype.card ι := by
      exact_mod_cast hEq
    omega
  have hge : 2 ^ Fintype.card ι ≤ 2 * nonlinearity f + maxAbsWalsh f := by
    obtain ⟨⟨S, c⟩, _, hSmin⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty : (Finset.univ : Finset (Finset ι × Bool)).Nonempty)
      (fun p ↦ boolHammingDist f (affineBool p.1 p.2))
    have hmin_eq : nonlinearity f = boolHammingDist f (affineBool S c) := hSmin
    have hW : (walshSum f S).natAbs ≤ maxAbsWalsh f :=
      Finset.le_sup' (f := fun S : Finset ι ↦ (walshSum f S).natAbs) (Finset.mem_univ S)
    have hEq := hdist S c
    have habs : (if c then (-1 : ℤ) else 1) * walshSum f S ≤ ((walshSum f S).natAbs : ℤ) := by
      split_ifs <;> omega
    have hnat : 2 ^ Fintype.card ι ≤ 2 * boolHammingDist f (affineBool S c) +
        (walshSum f S).natAbs := by
      have : ((2 ^ Fintype.card ι : ℕ) : ℤ) ≤
          2 * (boolHammingDist f (affineBool S c) : ℤ) + ((walshSum f S).natAbs : ℤ) := by
        omega
      exact_mod_cast this
    omega
  omega

end Papers.arxiv_1807_01115
