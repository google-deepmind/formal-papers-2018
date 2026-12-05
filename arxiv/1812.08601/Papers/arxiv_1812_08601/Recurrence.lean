module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Innocent Ndikubwayo, "Criterion of reality
   of zeros in a polynomial sequence satisfying a three-term recurrence relation",
   arXiv:1812.08601, https://arxiv.org/abs/1812.08601. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Linear Recurrence Polynomials, Generating Functions, and Tran's Curve Theorem

This module formalizes the polynomial recurrence setup from Section 1 of Innocent Ndikubwayo,
"Criterion of reality of zeros in a polynomial sequence satisfying a three-term recurrence
relation" (`arXiv:1812.08601`), together with Tran's root-localization and density theorem for
three-term recurrences:

1. **General $k$-term and three-term recurrence sequences**:
   `generalRecurrencePoly` and `threeTermPoly`, with standard initial conditions
   $P_0 = 1$, $P_{-1} = \dots = P_{-k+1} = 0$, and the formal power series generating function
   identities `generalRecurrence_generatingFunction` and `threeTermPoly_generatingFunction`.
2. **Chebyshev second-kind evaluation and exact root characterization**:
   For $Q_1, Q_2 \in \mathbb{C}[X]$ and any $z \in \mathbb{C}$ with $Q_2(z) \neq 0$,
   `threeTermPoly_isRoot_iff_cos_sq` establishes that $P_i(z) = 0$ ($i \ge 1$) if and only if
   $Q_1(z)^2 / Q_2(z) = 4 \cos^2(m \pi / (i + 1))$ for some $1 \le m \le i$.
3. **Tran's theorem (Theorem 2)**:
   Containment `tran_zeros_mem_gammaQ` of all roots (where $Q_2(z) \neq 0$) in
   `gammaQ Q₁ Q₂`, and density `tran_zeros_dense_in_gammaQ` /
   `tran_eventually_exists_isRoot_ball` when $Q_1^2 / Q_2$ is non-constant.

## Main declarations

* `Papers.arxiv_1812_08601.generalRecurrencePoly`,
  `Papers.arxiv_1812_08601.generalRecurrence_generatingFunction`
* `Papers.arxiv_1812_08601.threeTermPoly`,
  `Papers.arxiv_1812_08601.threeTermPoly_generatingFunction`,
  `Papers.arxiv_1812_08601.common_zero_is_zero_of_all`
* `Papers.arxiv_1812_08601.threeTermPoly_isRoot_iff_cos_sq`
* `Papers.arxiv_1812_08601.gammaQ`, `Papers.arxiv_1812_08601.gammaQReal`,
  `Papers.arxiv_1812_08601.tran_zeros_mem_gammaQ`,
  `Papers.arxiv_1812_08601.tran_zeros_dense_in_gammaQ`,
  `Papers.arxiv_1812_08601.tran_eventually_exists_isRoot_ball`
-/

namespace Papers.arxiv_1812_08601

open Polynomial
open scoped BigOperators

@[expose] public section

section GeneralRecurrence

variable {R : Type*} [CommRing R]

/-- Natural-number indexed polynomial sequence for the `k`-term linear recurrence. -/
noncomputable def generalRecurrenceNat (k : ℕ) (Q : Fin k → R[X]) : ℕ → R[X]
  | 0 => 1
  | n + 1 => - ∑ j : Fin k,
      if _ : j.1 ≤ n then Q j * generalRecurrenceNat k Q (n - j.1) else 0

/-- Polynomial sequence indexed by `ℤ` satisfying the `k`-term linear recurrence
`P i + ∑ j : Fin k, Q j * P (i - 1 - j) = 0` for `i ≥ 1` with standard initial conditions
`P 0 = 1` and `P i = 0` for `i < 0`. -/
noncomputable def generalRecurrencePoly (k : ℕ) (Q : Fin k → R[X]) : ℤ → R[X]
  | Int.ofNat n => generalRecurrenceNat k Q n
  | Int.negSucc _ => 0

/-- Definitional unfolding of `generalRecurrencePoly`. -/
theorem generalRecurrencePoly_def (k : ℕ) (Q : Fin k → R[X]) :
    generalRecurrencePoly k Q = fun
      | Int.ofNat n => generalRecurrenceNat k Q n
      | Int.negSucc _ => 0 :=
  rfl

@[simp]
theorem generalRecurrencePoly_zero (k : ℕ) (Q : Fin k → R[X]) :
    generalRecurrencePoly k Q 0 = 1 := by
  simp [generalRecurrencePoly, generalRecurrenceNat]

@[simp]
theorem generalRecurrencePoly_neg (k : ℕ) (Q : Fin k → R[X]) {i : ℤ} (hi : i < 0) :
    generalRecurrencePoly k Q i = 0 := by
  obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hi
  rfl

theorem generalRecurrencePoly_succ (k : ℕ) (Q : Fin k → R[X]) (n : ℕ) :
    generalRecurrencePoly k Q (n + 1 : ℕ) =
      - ∑ j : Fin k, Q j * generalRecurrencePoly k Q ((n : ℤ) - j.1) := by
  change generalRecurrenceNat k Q (n + 1) = _
  rw [generalRecurrenceNat]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : j.1 ≤ n
  · split_ifs
    rw [← Int.ofNat_sub h]
    rfl
  · split_ifs
    have hlt : (n : ℤ) - j.1 < 0 := by
      have hgt : (n : ℤ) < j.1 := Int.ofNat_lt.mpr (lt_of_not_ge h)
      omega
    rw [generalRecurrencePoly_neg k Q hlt, mul_zero]

/-- The `k`-term recurrence relation `P i + ∑ j, Q j * P (i - 1 - j) = 0` for all `i ≥ 1`. -/
theorem generalRecurrencePoly_add_sum_eq_zero (k : ℕ) (Q : Fin k → R[X]) {i : ℤ} (hi : 1 ≤ i) :
    generalRecurrencePoly k Q i +
      ∑ j : Fin k, Q j * generalRecurrencePoly k Q (i - 1 - j.1) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n + 1 : ℕ) := ⟨(i - 1).toNat, by omega⟩
  rw [generalRecurrencePoly_succ]
  have hcast : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
  simp_rw [hcast]
  ring

/-- Formal power series generating function identity for the `k`-term linear recurrence:
`(∑ i, P i * t ^ i) * (1 + ∑ j : Fin k, Q j * t ^ (j + 1)) = 1`. -/
theorem generalRecurrence_generatingFunction (k : ℕ) (Q : Fin k → R[X]) :
    (PowerSeries.mk fun n : ℕ ↦ generalRecurrencePoly k Q n) *
      (1 + ∑ j : Fin k, PowerSeries.C (Q j) * PowerSeries.X ^ (j.1 + 1)) = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  simp only [map_add, map_sum, PowerSeries.coeff_mk, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul_X_pow]
  rcases n with _ | n
  · simp
  · have hne0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
    simp only [hne0, ↓reduceIte]
    have hanti : ∑ p ∈ Finset.antidiagonal (n + 1),
        generalRecurrencePoly k Q p.1 *
          ((if p.2 = 0 then (1 : R[X]) else 0) +
            ∑ j : Fin k, if p.2 = j.1 + 1 then Q j else 0) =
        generalRecurrencePoly k Q (n + 1 : ℕ) +
          ∑ j : Fin k, Q j * generalRecurrencePoly k Q ((n : ℤ) - j.1) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ generalRecurrencePoly k Q a *
          ((if b = 0 then (1 : R[X]) else 0) +
            ∑ j : Fin k, if b = j.1 + 1 then Q j else 0)) (n + 1)]
      rw [Finset.sum_range_succ]
      have h0 : generalRecurrencePoly k Q (n + 1 : ℕ) *
          ((if n + 1 - (n + 1) = 0 then (1 : R[X]) else 0) +
            ∑ j : Fin k, if n + 1 - (n + 1) = j.1 + 1 then Q j else 0) =
          generalRecurrencePoly k Q (n + 1 : ℕ) := by
        simp
      rw [h0, add_comm]
      congr 1
      have hswap : ∑ m ∈ Finset.range (n + 1),
          generalRecurrencePoly k Q m *
            ((if n + 1 - m = 0 then (1 : R[X]) else 0) +
              ∑ j : Fin k, if n + 1 - m = j.1 + 1 then Q j else 0) =
          ∑ j : Fin k, ∑ m ∈ Finset.range (n + 1),
            if n + 1 - m = j.1 + 1 then Q j * generalRecurrencePoly k Q m else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        have hne : n + 1 - m ≠ 0 := by omega
        simp only [hne, ↓reduceIte, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rw [hswap]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 ≤ n
      · have hmem : n - j.1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (n - j.1)]
        · have heq : n + 1 - (n - j.1) = j.1 + 1 := by omega
          simp only [heq, ↓reduceIte]
          rw [← Int.ofNat_sub hj]
        · intro m hm hne
          rw [Finset.mem_range] at hm
          have hne' : ¬ (n + 1 - m = j.1 + 1) := by omega
          simp only [hne', ↓reduceIte]
        · intro hnot
          exact absurd hmem hnot
      · have hlt : (n : ℤ) - j.1 < 0 := by
          have hgt : (n : ℤ) < j.1 := Int.ofNat_lt.mpr (lt_of_not_ge hj)
          omega
        rw [generalRecurrencePoly_neg k Q hlt, mul_zero]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        have hne' : ¬ (n + 1 - m = j.1 + 1) := by omega
        simp only [hne', ↓reduceIte]
    have hrec := generalRecurrencePoly_add_sum_eq_zero k Q (i := (n + 1 : ℕ)) (by omega)
    have hcast : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
    simp_rw [hcast] at hrec
    have hsum_eq : ∑ p ∈ Finset.antidiagonal (n + 1),
        generalRecurrencePoly k Q p.1 *
          ((if p.2 = 0 then (1 : R[X]) else 0) +
            ∑ j : Fin k, if p.2 = j.1 + 1 then Q j else 0) = 0 :=
      hanti.trans hrec
    rw [hsum_eq, Polynomial.coeff_zero]

end GeneralRecurrence

section ThreeTermRecurrence

variable {R : Type*} [CommRing R]

/-- Polynomial sequence `{P_i(x)}` generated by the three-term recurrence
`P_i(x) + Q₁(x) P_{i-1}(x) + Q₂(x) P_{i-2}(x) = 0` with `P_0(x) = 1` and `P_{-1}(x) = 0`. -/
noncomputable def threeTermPoly (Q₁ Q₂ : R[X]) : ℕ → R[X]
  | 0 => 1
  | 1 => -Q₁
  | n + 2 => -Q₁ * threeTermPoly Q₁ Q₂ (n + 1) - Q₂ * threeTermPoly Q₁ Q₂ n

@[simp]
theorem threeTermPoly_zero (Q₁ Q₂ : R[X]) : threeTermPoly Q₁ Q₂ 0 = 1 :=
  rfl

@[simp]
theorem threeTermPoly_one (Q₁ Q₂ : R[X]) : threeTermPoly Q₁ Q₂ 1 = -Q₁ :=
  rfl

@[simp]
theorem threeTermPoly_add_two (Q₁ Q₂ : R[X]) (n : ℕ) :
    threeTermPoly Q₁ Q₂ (n + 2) =
      -Q₁ * threeTermPoly Q₁ Q₂ (n + 1) - Q₂ * threeTermPoly Q₁ Q₂ n :=
  rfl

/-- Agreement between `threeTermPoly` and the `k = 2` specialization of `generalRecurrencePoly`. -/
theorem threeTermPoly_eq_generalRecurrencePoly (Q₁ Q₂ : R[X]) (n : ℕ) :
    threeTermPoly Q₁ Q₂ n = generalRecurrencePoly 2 ![Q₁, Q₂] n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · have h1 := generalRecurrencePoly_succ 2 ![Q₁, Q₂] 0
      simp only [Fin.sum_univ_two, Fin.val_zero, CharP.cast_eq_zero,
        Matrix.cons_val_zero, Fin.val_one, Nat.cast_one, zero_sub, neg_zero,
        Matrix.cons_val_one] at h1
      have h0 : generalRecurrencePoly 2 ![Q₁, Q₂] (0 : ℤ) = 1 :=
        generalRecurrencePoly_zero 2 ![Q₁, Q₂]
      have hneg1 : generalRecurrencePoly 2 ![Q₁, Q₂] (-1 : ℤ) = 0 :=
        generalRecurrencePoly_neg 2 ![Q₁, Q₂] (by decide)
      change generalRecurrencePoly 2 ![Q₁, Q₂] (1 : ℕ) = _ at h1
      rw [h0, mul_one, hneg1, mul_zero, add_zero] at h1
      exact h1.symm
    · have h2 := generalRecurrencePoly_succ 2 ![Q₁, Q₂] (n + 1)
      simp only [Fin.sum_univ_two, Fin.val_zero, CharP.cast_eq_zero, sub_zero,
        Matrix.cons_val_zero, Fin.val_one, Nat.cast_one, Matrix.cons_val_one] at h2
      have hsub1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      rw [hsub1] at h2
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      rw [threeTermPoly_add_two, ih1, ih0, h2]
      ring

/-- Formal power series generating function for the three-term recurrence:
`(∑ i, P_i * t ^ i) * (1 + Q₁ * t + Q₂ * t ^ 2) = 1`. -/
theorem threeTermPoly_generatingFunction (Q₁ Q₂ : R[X]) :
    (PowerSeries.mk (threeTermPoly Q₁ Q₂)) *
      (1 + PowerSeries.C Q₁ * PowerSeries.X + PowerSeries.C Q₂ * PowerSeries.X ^ 2) = 1 := by
  have hgen := generalRecurrence_generatingFunction 2 ![Q₁, Q₂]
  have hmk : (PowerSeries.mk fun n : ℕ ↦ generalRecurrencePoly 2 ![Q₁, Q₂] n) =
      PowerSeries.mk (threeTermPoly Q₁ Q₂) := by
    ext n
    simp [threeTermPoly_eq_generalRecurrencePoly]
  rw [hmk] at hgen
  simpa [Fin.sum_univ_two, add_assoc] using hgen

/-- Functoriality of `threeTermPoly` under ring homomorphisms `R →+* S`. -/
theorem threeTermPoly_map {S : Type*} [CommRing S] (f : R →+* S) (Q₁ Q₂ : R[X]) (n : ℕ) :
    (threeTermPoly Q₁ Q₂ n).map f = threeTermPoly (Q₁.map f) (Q₂.map f) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · simp only [threeTermPoly_add_two, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_neg]
      rw [ih (n + 1) (by omega), ih n (by omega)]

/-- Evaluation of `threeTermPoly Q₁ Q₂ n` at a point `x : R` satisfies the scalar recurrence. -/
theorem threeTermPoly_eval_add_two (Q₁ Q₂ : R[X]) (x : R) (n : ℕ) :
    (threeTermPoly Q₁ Q₂ (n + 2)).eval x +
      Q₁.eval x * (threeTermPoly Q₁ Q₂ (n + 1)).eval x +
      Q₂.eval x * (threeTermPoly Q₁ Q₂ n).eval x = 0 := by
  rw [threeTermPoly_add_two]
  simp only [eval_sub, eval_mul, eval_neg]
  ring

/-- If `Q₁` and `Q₂` share a common root `x₀`, then `x₀` is a root of `P_i` for every `i ≥ 1`. -/
theorem common_zero_is_zero_of_all (Q₁ Q₂ : R[X]) {x₀ : R}
    (h1 : Q₁.eval x₀ = 0) (h2 : Q₂.eval x₀ = 0) {i : ℕ} (hi : 1 ≤ i) :
    (threeTermPoly Q₁ Q₂ i).eval x₀ = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  rcases n with _ | n
  · simp [h1]
  · have h := threeTermPoly_eval_add_two Q₁ Q₂ x₀ n
    rw [h1, h2, zero_mul, zero_mul, add_zero, add_zero] at h
    exact h

/-- When `Q₂.eval x₀ = 0`, `(threeTermPoly Q₁ Q₂ n).eval x₀ = (-Q₁.eval x₀) ^ n` for all `n`. -/
theorem threeTermPoly_eval_of_eval_eq_zero (Q₁ Q₂ : R[X]) {x₀ : R}
    (h2 : Q₂.eval x₀ = 0) (n : ℕ) :
    (threeTermPoly Q₁ Q₂ n).eval x₀ = (-Q₁.eval x₀) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [threeTermPoly_add_two, eval_sub, eval_mul, eval_mul, eval_neg, h2, zero_mul, sub_zero,
        ih (n + 1) (by omega)]
      ring

end ThreeTermRecurrence

section ChebyshevAndTran

private theorem chebyshevU_complex_eq_map (n : ℕ) :
    Polynomial.Chebyshev.U ℂ (n : ℤ) =
      (Polynomial.Chebyshev.U ℝ (n : ℤ)).map (algebraMap ℝ ℂ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · have hcast : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by omega
      have hcast1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      rw [hcast, Polynomial.Chebyshev.U_add_two ℂ, Polynomial.Chebyshev.U_add_two ℝ]
      rw [← hcast1, ih (n + 1) (by omega), ih n (by omega)]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X]

private theorem threeTermPoly_eval_eq_chebyshevU (a b s : ℂ) (hs : b = s ^ 2) (hs0 : s ≠ 0)
    (n : ℕ) :
    (threeTermPoly (Polynomial.C a) (Polynomial.C b) n).eval 0 =
      (-s) ^ n * (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval (a / (2 * s)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · have hu1 : Polynomial.Chebyshev.U ℂ ((1 : ℕ) : ℤ) = 2 * X := by
        simp
      rw [threeTermPoly_one, hu1]
      simp only [eval_neg, eval_C, eval_mul, eval_ofNat, eval_X]
      field_simp [hs0]
      ring
    · have hcast : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by omega
      have hcast1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      rw [threeTermPoly_add_two, eval_sub, eval_mul, eval_mul, eval_neg, eval_C, eval_C]
      rw [ih (n + 1) (by omega), ih n (by omega)]
      rw [hcast, Polynomial.Chebyshev.U_add_two ℂ, ← hcast1]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
      rw [hs]
      field_simp [hs0]
      ring

private theorem threeTermPoly_eval_eq_const (Q₁ Q₂ : ℂ[X]) (z : ℂ) (n : ℕ) :
    (threeTermPoly Q₁ Q₂ n).eval z =
      (threeTermPoly (Polynomial.C (Q₁.eval z)) (Polynomial.C (Q₂.eval z)) n).eval 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · simp only [threeTermPoly_add_two, eval_sub, eval_mul, eval_neg, eval_C]
      rw [ih (n + 1) (by omega), ih n (by omega)]

/-- Exact trigonometric root characterization for `threeTermPoly` over `ℂ`:
when `Q₂.eval z ≠ 0`, `z` is a root of `P_i` (`i ≥ 1`) if and only if
`Q₁(z)^2 / Q₂(z) = 4 * cos^2((m + 1) * π / (i + 1))` for some `m : Fin i`. -/
theorem threeTermPoly_isRoot_iff_cos_sq (Q₁ Q₂ : ℂ[X]) {i : ℕ} (hi : 1 ≤ i) {z : ℂ}
    (hz : Q₂.eval z ≠ 0) :
    (threeTermPoly Q₁ Q₂ i).IsRoot z ↔
      ∃ m : Fin i, Q₁.eval z ^ 2 / Q₂.eval z =
        4 * ((Real.cos (((m.1 : ℝ) + 1) * Real.pi / ((i : ℝ) + 1)) : ℂ)) ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, Q₂.eval z = s ^ 2 := (IsAlgClosed.isSquare (Q₂.eval z)).exists_sq
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hz (hs.trans (zero_pow two_ne_zero))
  rw [IsRoot.def, threeTermPoly_eval_eq_const, threeTermPoly_eval_eq_chebyshevU _ _ s hs hs0 i]
  rw [mul_eq_zero, pow_eq_zero_iff (by omega), neg_eq_zero, or_iff_right hs0]
  rw [chebyshevU_complex_eq_map i]
  set Pℂ : ℂ[X] := (Polynomial.Chebyshev.U ℝ (i : ℤ)).map (algebraMap ℝ ℂ)
  have hne : Pℂ ≠ 0 := by
    intro h0
    have hdeg := congr_arg Polynomial.natDegree h0
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      Polynomial.Chebyshev.natDegree_U ℝ (i : ℤ), Polynomial.natDegree_zero] at hdeg
    omega
  let rootFn : ℕ → ℝ := fun m ↦ Real.cos (((m : ℝ) + 1) * Real.pi / ((i : ℝ) + 1))
  let S : Finset ℂ := (Finset.range i).image (fun m ↦ (rootFn m : ℂ))
  have hS_inj : Set.InjOn (fun m ↦ (rootFn m : ℂ)) (Finset.range i : Set ℕ) := by
    have hinjR : Set.InjOn rootFn (Finset.range i : Set ℕ) :=
      (Finset.range i).nodup_map_iff_injOn.mp (Polynomial.Chebyshev.roots_U_real_nodup i)
    intro a ha b hb hab
    exact hinjR ha hb (Complex.ofReal_injective hab)
  have hS_sub : S.val ≤ Pℂ.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro w hw
    rw [Finset.mem_val, Finset.mem_image] at hw
    obtain ⟨m, hm, rfl⟩ := hw
    have hneR : Polynomial.Chebyshev.U ℝ (i : ℤ) ≠ 0 := by
      intro h0
      have hdeg := congr_arg Polynomial.natDegree h0
      rw [Polynomial.Chebyshev.natDegree_U ℝ (i : ℤ), Polynomial.natDegree_zero] at hdeg
      omega
    have hr : (Polynomial.Chebyshev.U ℝ (i : ℤ)).eval (rootFn m) = 0 := by
      rw [← Polynomial.IsRoot.def, ← Polynomial.mem_roots hneR,
        Polynomial.Chebyshev.roots_U_real i]
      simp only [Finset.mem_val, Finset.mem_image, Finset.mem_range]
      exact ⟨m, Finset.mem_range.mp hm, rfl⟩
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, eval_map]
    change eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ (rootFn m))
      (Polynomial.Chebyshev.U ℝ (i : ℤ)) = 0
    rw [eval₂_hom, hr, map_zero]
  have hroots_eq : Pℂ.roots = S.val := by
    refine (Multiset.eq_of_le_of_card_le hS_sub ?_).symm
    rw [Finset.card_val, Finset.card_image_of_injOn hS_inj, Finset.card_range]
    have hle := Polynomial.card_roots' Pℂ
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      Polynomial.Chebyshev.natDegree_U ℝ (i : ℤ)] at hle
    have hdeg_eq : (((i : ℤ) + 1).natAbs - 1) = i := by
      rw [← Int.natCast_succ, Int.natAbs_natCast]
      rfl
    exact hle.trans_eq hdeg_eq
  have hmap : Pℂ.eval (Q₁.eval z / (2 * s)) = 0 ↔
      ∃ m : ℕ, m < i ∧ Q₁.eval z / (2 * s) = (rootFn m : ℂ) := by
    rw [← Polynomial.IsRoot.def, ← Polynomial.mem_roots hne, hroots_eq,
      Finset.mem_val, Finset.mem_image]
    simp only [Finset.mem_range]
    exact ⟨fun ⟨m, hm, h⟩ ↦ ⟨m, hm, h.symm⟩, fun ⟨m, hm, h⟩ ↦ ⟨m, hm, h.symm⟩⟩
  rw [hmap]
  constructor
  · rintro ⟨m, hm, hreq⟩
    refine ⟨⟨m, hm⟩, ?_⟩
    have h1 : Q₁.eval z = 2 * s * (rootFn m : ℂ) := by
      rw [← hreq]
      field_simp [hs0]
    rw [h1, hs]
    field_simp [hs0]
    ring
  · rintro ⟨⟨m, hm⟩, hdiv⟩
    dsimp only at hdiv
    have hsq : (Q₁.eval z / (2 * s)) ^ 2 = (rootFn m : ℂ) ^ 2 := by
      calc (Q₁.eval z / (2 * s)) ^ 2
          = (Q₁.eval z ^ 2 / Q₂.eval z) / 4 := by rw [div_pow, mul_pow, hs]; ring
        _ = (rootFn m : ℂ) ^ 2 := by
          rw [hdiv]
          simp only [rootFn]
          ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact ⟨m, hm, hpos⟩
    · refine ⟨i - 1 - m, by omega, ?_⟩
      rw [hneg]
      have hcast : (((i - 1 - m : ℕ) : ℝ) + 1) = (i : ℝ) + 1 - ((m : ℝ) + 1) := by
        have hsub : (i - 1 - m : ℕ) + 1 = i - m := by omega
        calc (((i - 1 - m : ℕ) : ℝ) + 1)
            = (((i - 1 - m + 1 : ℕ) : ℝ)) := by push_cast; rfl
          _ = ((i - m : ℕ) : ℝ) := by rw [hsub]
          _ = (i : ℝ) - m := by rw [Nat.cast_sub (by omega)]
          _ = (i : ℝ) + 1 - ((m : ℝ) + 1) := by ring
      have harg : ((i : ℝ) + 1 - ((m : ℝ) + 1)) * Real.pi / ((i : ℝ) + 1) =
          Real.pi - ((m : ℝ) + 1) * Real.pi / ((i : ℝ) + 1) := by
        have hi0 : ((i : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      simp only [rootFn, hcast, harg, Real.cos_pi_sub, Complex.ofReal_neg]

/-- Tran's curve `Γ_Q ⊂ ℂ`: points `z ∈ ℂ` with `Q₂(z) ≠ 0`, `Im(Q₁(z)^2 / Q₂(z)) = 0`, and
`0 ≤ Re(Q₁(z)^2 / Q₂(z)) ≤ 4`. -/
def gammaQ (Q₁ Q₂ : ℂ[X]) : Set ℂ :=
  {z : ℂ | Q₂.eval z ≠ 0 ∧ (Q₁.eval z ^ 2 / Q₂.eval z).im = 0 ∧
    0 ≤ (Q₁.eval z ^ 2 / Q₂.eval z).re ∧ (Q₁.eval z ^ 2 / Q₂.eval z).re ≤ 4}

/-- Real-polynomial specialization of `gammaQ`. -/
noncomputable def gammaQReal (Q₁ Q₂ : ℝ[X]) : Set ℂ :=
  gammaQ (Q₁.map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ))

theorem gammaQ_def (Q₁ Q₂ : ℂ[X]) :
    gammaQ Q₁ Q₂ = {z : ℂ | Q₂.eval z ≠ 0 ∧ (Q₁.eval z ^ 2 / Q₂.eval z).im = 0 ∧
      0 ≤ (Q₁.eval z ^ 2 / Q₂.eval z).re ∧ (Q₁.eval z ^ 2 / Q₂.eval z).re ≤ 4} :=
  rfl

@[simp]
theorem mem_gammaQ_iff (Q₁ Q₂ : ℂ[X]) (z : ℂ) :
    z ∈ gammaQ Q₁ Q₂ ↔ Q₂.eval z ≠ 0 ∧ (Q₁.eval z ^ 2 / Q₂.eval z).im = 0 ∧
      0 ≤ (Q₁.eval z ^ 2 / Q₂.eval z).re ∧ (Q₁.eval z ^ 2 / Q₂.eval z).re ≤ 4 :=
  Iff.rfl

@[simp]
theorem mem_gammaQReal_iff (Q₁ Q₂ : ℝ[X]) (z : ℂ) :
    z ∈ gammaQReal Q₁ Q₂ ↔
      z ∈ gammaQ (Q₁.map (algebraMap ℝ ℂ)) (Q₂.map (algebraMap ℝ ℂ)) :=
  Iff.rfl

/-- All zeros of every polynomial `P_i` (`i ≥ 1`) satisfying `Q₂(z) ≠ 0` lie on `gammaQ Q₁ Q₂`. -/
theorem tran_zeros_mem_gammaQ (Q₁ Q₂ : ℂ[X]) {i : ℕ} (hi : 1 ≤ i) {z : ℂ}
    (hz2 : Q₂.eval z ≠ 0) (hroot : (threeTermPoly Q₁ Q₂ i).IsRoot z) :
    z ∈ gammaQ Q₁ Q₂ := by
  obtain ⟨m, hm⟩ := (threeTermPoly_isRoot_iff_cos_sq Q₁ Q₂ hi hz2).mp hroot
  set c : ℝ := Real.cos (((m.1 : ℝ) + 1) * Real.pi / ((i : ℝ) + 1))
  have hreal : Q₁.eval z ^ 2 / Q₂.eval z = ((4 * c ^ 2 : ℝ) : ℂ) := by
    rw [hm]
    push_cast
    rfl
  refine ⟨hz2, ?_, ?_, ?_⟩
  · rw [hreal, Complex.ofReal_im]
  · rw [hreal, Complex.ofReal_re]
    positivity
  · rw [hreal, Complex.ofReal_re]
    have hle : c ^ 2 ≤ 1 := Real.cos_sq_le_one _
    linarith

private theorem exists_cos_sq_mem_Ioo {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 4) (hab : a < b) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i → ∃ m : Fin i,
      a < 4 * Real.cos (((m.1 : ℝ) + 1) * Real.pi / ((i : ℝ) + 1)) ^ 2 ∧
        4 * Real.cos (((m.1 : ℝ) + 1) * Real.pi / ((i : ℝ) + 1)) ^ 2 < b := by
  set θ₁ := Real.arccos (Real.sqrt (b / 4))
  set θ₂ := Real.arccos (Real.sqrt (a / 4))
  have hsqrt_b_nonneg : 0 ≤ Real.sqrt (b / 4) := Real.sqrt_nonneg _
  have hsqrt_b_le : Real.sqrt (b / 4) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hsqrt_a_nonneg : 0 ≤ Real.sqrt (a / 4) := Real.sqrt_nonneg _
  have hsqrt_a_le : Real.sqrt (a / 4) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hsqrt_lt : Real.sqrt (a / 4) < Real.sqrt (b / 4) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hθ_lt : θ₁ < θ₂ :=
    Real.arccos_lt_arccos (by linarith) hsqrt_lt hsqrt_b_le
  have hθ₁_nonneg : 0 ≤ θ₁ := Real.arccos_nonneg _
  have hθ₂_le : θ₂ ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr hsqrt_a_nonneg
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / (θ₂ - θ₁))
  refine ⟨N + 1, fun i hi ↦ ?_⟩
  have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hstep : Real.pi / ((i : ℝ) + 1) < θ₂ - θ₁ := by
    have hlt : Real.pi / (θ₂ - θ₁) < (i : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ i + 1))
    have hmul : Real.pi < ((i : ℝ) + 1) * (θ₂ - θ₁) :=
      (div_lt_iff₀ (sub_pos.mpr hθ_lt)).mp hlt
    rw [mul_comm] at hmul
    exact (div_lt_iff₀ hi_pos).mpr hmul
  set k : ℕ := Nat.floor (θ₁ * ((i : ℝ) + 1) / Real.pi) + 1
  have hk_gt : θ₁ * ((i : ℝ) + 1) / Real.pi < (k : ℝ) := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hk_le : (k : ℝ) ≤ θ₁ * ((i : ℝ) + 1) / Real.pi + 1 := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    gcongr
    exact Nat.floor_le (by positivity)
  have hk_lt_upper : (k : ℝ) < θ₂ * ((i : ℝ) + 1) / Real.pi := by
    have h1 : θ₁ * ((i : ℝ) + 1) / Real.pi + 1 < θ₂ * ((i : ℝ) + 1) / Real.pi := by
      have hmul : Real.pi < (θ₂ - θ₁) * ((i : ℝ) + 1) :=
        (div_lt_iff₀ hi_pos).mp hstep
      rw [← sub_pos]
      have heq : θ₂ * ((i : ℝ) + 1) / Real.pi - (θ₁ * ((i : ℝ) + 1) / Real.pi + 1) =
          ((θ₂ - θ₁) * ((i : ℝ) + 1) - Real.pi) / Real.pi := by
        field_simp
        ring
      rw [heq]
      exact div_pos (sub_pos.mpr hmul) Real.pi_pos
    exact lt_of_le_of_lt hk_le h1
  have hk_lt_half : (k : ℝ) < ((i : ℝ) + 1) / 2 := by
    have h2 : θ₂ * ((i : ℝ) + 1) / Real.pi ≤ ((i : ℝ) + 1) / 2 := by
      have heq : ((i : ℝ) + 1) / 2 = (Real.pi / 2) * ((i : ℝ) + 1) / Real.pi := by
        field_simp
      rw [heq]
      gcongr
    exact lt_of_lt_of_le hk_lt_upper h2
  have hk_lt_i : k ≤ i := by
    have hk2 : (2 * k : ℝ) < (i : ℝ) + 1 := by
      linarith
    have hk2' : 2 * k < i + 1 := by exact_mod_cast hk2
    omega
  have hk_pos : 1 ≤ k := by omega
  have hcast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by
    have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
    exact_mod_cast hsub
  have hθ_lt_k : θ₁ < (k : ℝ) * Real.pi / ((i : ℝ) + 1) := by
    rw [lt_div_iff₀ hi_pos]
    exact (div_lt_iff₀ Real.pi_pos).mp hk_gt
  have hk_lt_θ₂ : (k : ℝ) * Real.pi / ((i : ℝ) + 1) < θ₂ := by
    rw [div_lt_iff₀ hi_pos]
    exact (lt_div_iff₀ Real.pi_pos).mp hk_lt_upper
  refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
  · rw [hcast]
    have hcos_lt : Real.sqrt (a / 4) <
        Real.cos ((k : ℝ) * Real.pi / ((i : ℝ) + 1)) := by
      rw [← Real.cos_arccos (by linarith) hsqrt_a_le]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (le_trans hθ₁_nonneg (le_of_lt hθ_lt_k))
        (le_trans hθ₂_le (by linarith [Real.pi_pos])) hk_lt_θ₂
    have hsq_lt : a / 4 < Real.cos ((k : ℝ) * Real.pi / ((i : ℝ) + 1)) ^ 2 := by
      have hsq_eq : Real.sqrt (a / 4) ^ 2 = a / 4 := Real.sq_sqrt (by linarith)
      rw [← hsq_eq]
      exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (a / 4)]) hcos_lt
    linarith
  · rw [hcast]
    have hcos_lt : Real.cos ((k : ℝ) * Real.pi / ((i : ℝ) + 1)) <
        Real.sqrt (b / 4) := by
      rw [← Real.cos_arccos (by linarith) hsqrt_b_le]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ₁_nonneg
        (le_trans (le_of_lt hk_lt_θ₂) (le_trans hθ₂_le (by linarith [Real.pi_pos]))) hθ_lt_k
    have hcos_nonneg : 0 ≤ Real.cos ((k : ℝ) * Real.pi / ((i : ℝ) + 1)) := by
      apply Real.cos_nonneg_of_mem_Icc
      refine ⟨by linarith [Real.pi_pos], le_trans (le_of_lt hk_lt_θ₂) hθ₂_le⟩
    have hsq_lt : Real.cos ((k : ℝ) * Real.pi / ((i : ℝ) + 1)) ^ 2 < b / 4 := by
      have hsq_eq : Real.sqrt (b / 4) ^ 2 = b / 4 := Real.sq_sqrt (by linarith)
      rw [← hsq_eq]
      exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (b / 4)]) hcos_lt
    linarith

/-- Quantitative `i → ∞` zero accumulation on `gammaQ Q₁ Q₂`: when `Q₁^2 / Q₂` is non-constant,
for every `z₀ ∈ gammaQ Q₁ Q₂` and `ε > 0`, for all sufficiently large `i`, `P_i` has a zero
`z ∈ Metric.ball z₀ ε` with `Q₂(z) ≠ 0`. -/
theorem tran_eventually_exists_isRoot_ball (Q₁ Q₂ : ℂ[X])
    (hnc : ∀ c : ℂ, Q₁ ^ 2 ≠ Polynomial.C c * Q₂) {z₀ : ℂ} (hz₀ : z₀ ∈ gammaQ Q₁ Q₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
      ∃ z ∈ Metric.ball z₀ ε, Q₂.eval z ≠ 0 ∧ (threeTermPoly Q₁ Q₂ i).IsRoot z := by
  obtain ⟨hz₀_ne, hz₀_im, hz₀_ge, hz₀_le⟩ := hz₀
  let f : ℂ → ℂ := fun z ↦ Q₁.eval z ^ 2 / Q₂.eval z
  have hf_diff : DifferentiableOn ℂ f {z : ℂ | Q₂.eval z ≠ 0} := by
    intro z hz
    exact ((Q₁.differentiable.differentiableAt.pow 2).div
      Q₂.differentiable.differentiableAt hz).differentiableWithinAt
  have hopen_dom : IsOpen {z : ℂ | Q₂.eval z ≠ 0} :=
    Q₂.continuous.isOpen_preimage _ isOpen_compl_singleton
  have hf_ana : AnalyticAt ℂ f z₀ :=
    hf_diff.analyticAt (hopen_dom.mem_nhds hz₀_ne)
  have hnot_const : ¬ ∀ᶠ z in nhds z₀, f z = f z₀ := by
    intro hev
    let R : ℂ[X] := Q₁ ^ 2 - Polynomial.C (f z₀) * Q₂
    have hpoly_ne : R ≠ 0 := fun h0 ↦ hnc (f z₀) (sub_eq_zero.mp h0)
    have hpoly_ana : AnalyticOnNhd ℂ (fun z ↦ R.eval z) Set.univ := fun z _ ↦
      DifferentiableOn.analyticAt
        (fun w _ ↦ R.differentiable.differentiableAt.differentiableWithinAt) Filter.univ_mem
    have hpoly_ev : ∀ᶠ z in nhds z₀, R.eval z = 0 := by
      filter_upwards [hev, hopen_dom.mem_nhds hz₀_ne] with z hfz hz2
      simp only [R, eval_sub, eval_pow, eval_mul, eval_C]
      have hfz' : Q₁.eval z ^ 2 / Q₂.eval z = f z₀ := hfz
      rw [← hfz']
      field_simp [hz2]
      ring
    have hfreq : ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, R.eval z = 0 :=
      (hpoly_ev.filter_mono nhdsWithin_le_nhds).frequently
    have hident :=
      ((hpoly_ana z₀ (Set.mem_univ z₀)).eventually_eq_or_eventually_ne
        analyticAt_const).resolve_right
        (Filter.not_eventually.mpr (hfreq.mono fun x hx ↦ not_not.mpr hx))
    have hzero_on : ∀ z : ℂ, R.eval z = 0 := fun z ↦
      hpoly_ana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
        (Set.mem_univ z₀) hident (Set.mem_univ z)
    have hinf : Set.Infinite {z : ℂ | R.IsRoot z} := by
      simpa [Polynomial.IsRoot, hzero_on] using Set.infinite_univ
    exact hpoly_ne (Polynomial.eq_zero_of_infinite_isRoot R hinf)
  have hmap := (hf_ana.eventually_constant_or_nhds_le_map_nhds).resolve_left hnot_const
  have hnhds_ball : Metric.ball z₀ ε ∩ {z : ℂ | Q₂.eval z ≠ 0} ∈ nhds z₀ :=
    Filter.inter_mem (Metric.ball_mem_nhds z₀ hε) (hopen_dom.mem_nhds hz₀_ne)
  have himg_nhds : f '' (Metric.ball z₀ ε ∩ {z : ℂ | Q₂.eval z ≠ 0}) ∈ nhds (f z₀) :=
    hmap (Filter.mem_map.mpr (Filter.mem_of_superset hnhds_ball (Set.subset_preimage_image f _)))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp himg_nhds
  set w₀ : ℝ := (f z₀).re
  have hw₀_eq : (w₀ : ℂ) = f z₀ := Complex.ext rfl hz₀_im.symm
  set a : ℝ := max 0 (w₀ - δ / 2)
  set b : ℝ := min 4 (w₀ + δ / 2)
  have ha_ge : 0 ≤ a := le_max_left _ _
  have hb_le : b ≤ 4 := min_le_left _ _
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    refine ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨N, hN⟩ := exists_cos_sq_mem_Ioo ha_ge hb_le hab
  refine ⟨max N 1, fun i hi ↦ ?_⟩
  obtain ⟨m, hm_gt, hm_lt⟩ := hN i (le_trans (le_max_left _ _) hi)
  set w : ℝ := 4 * Real.cos (((m.1 : ℝ) + 1) * Real.pi / ((i : ℝ) + 1)) ^ 2
  have hw_ball : (w : ℂ) ∈ Metric.ball (f z₀) δ := by
    rw [Metric.mem_ball, Complex.dist_eq, ← hw₀_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    have ha1 : w₀ - δ / 2 ≤ a := le_max_right _ _
    have hb1 : b ≤ w₀ + δ / 2 := min_le_right _ _
    constructor <;> linarith
  obtain ⟨z, ⟨hz_ball, hz_ne⟩, hfz⟩ := hδ_sub hw_ball
  refine ⟨z, hz_ball, hz_ne, (threeTermPoly_isRoot_iff_cos_sq Q₁ Q₂ (le_trans (le_max_right _ _) hi)
    hz_ne).mpr ⟨m, ?_⟩⟩
  simpa [f, w] using hfz

/-- Density of zeros on `gammaQ Q₁ Q₂`: when `Q₁^2 / Q₂` is non-constant, the union of the zeros
of `P_i` (`i ≥ 1`) with `Q₂(z) ≠ 0` is dense in `gammaQ Q₁ Q₂`. -/
theorem tran_zeros_dense_in_gammaQ (Q₁ Q₂ : ℂ[X])
    (hnc : ∀ c : ℂ, Q₁ ^ 2 ≠ Polynomial.C c * Q₂) :
    gammaQ Q₁ Q₂ ⊆
      closure {z : ℂ | Q₂.eval z ≠ 0 ∧ ∃ i : ℕ, 1 ≤ i ∧ (threeTermPoly Q₁ Q₂ i).IsRoot z} := by
  intro z₀ hz₀
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := tran_eventually_exists_isRoot_ball Q₁ Q₂ hnc hz₀ hε
  obtain ⟨z, hz_ball, hz_ne, hroot⟩ := hN (max N 1) (le_max_left _ _)
  exact ⟨z, ⟨hz_ne, max N 1, le_max_right _ _, hroot⟩, by simpa [dist_comm] using hz_ball⟩

end ChebyshevAndTran

end

end Papers.arxiv_1812_08601
