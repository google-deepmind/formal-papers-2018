module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Zielinski, "Faulhaber and Bernoulli",
   arXiv:1812.07633 (v1), https://arxiv.org/abs/1812.07633v1. Original paper copyright (c) 2018
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Rat.Init
public import Papers.arxiv_1812_07633.TelescopingIdentities

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Faulhaber's Formula for Odd Power Sums

Formalization of Section 2 (lines 95-116, equation ) of Ryan Zielinski,
*Faulhaber and Bernoulli* (`arXiv:1812.07633v1`, *Fibonacci Quart.* 57 (2019), no. 1, 32-34).

## Main declarations

- `Papers.arxiv_1812_07633.powerSum_five`, `Papers.arxiv_1812_07633.powerSum_seven`:
  explicit Faulhaber expressions for $\sum_{k=1}^n k^5$ and $\sum_{k=1}^n k^7$.
- `Papers.arxiv_1812_07633.faulhaberInnerPoly`: inductively defined rational polynomial
  $Q_m(X) \in \mathbb{Q}[X]$ of degree $m - 1$ such that
  $\sum_{k=1}^n k^{2m+1} = \frac{1}{m+1} Q_m(T_n) T_n^2$ for all $m \ge 1$.
- `Papers.arxiv_1812_07633.faulhaber_odd_powerSum`: polynomial representation of
  $\sum_{k=1}^n k^{2m+1}$ in terms of $T_n = \frac{n(n+1)}{2}$ for all $m \ge 1$.
- `Papers.arxiv_1812_07633.faulhaber_formula_expanded`: exact expanded representation
   for $m \ge 3$ with rational coefficients $a_2, \dots, a_{m-1}$.
- `Papers.arxiv_1812_07633.faulhaberPoly`, `Papers.arxiv_1812_07633.X_sq_dvd_faulhaberPoly`,
  `Papers.arxiv_1812_07633.coeff_one_faulhaberPoly`: composite polynomial in $n$ representing
  , showing that $X^2$ divides `faulhaberPoly m` and its $X^1$ coefficient vanishes.

## Source correspondence

- Section 2 (`main.tex`, lines 98-100): `powerSum_five_step`, `powerSum_five`.
- Section 2 (`main.tex`, lines 103-105): `powerSum_seven_step`, `powerSum_seven`.
- Section 2 (`main.tex`, lines 107-113, ): `faulhaberInnerPoly`,
  `faulhaber_odd_powerSum`, `faulhaber_formula_expanded`.
- Section 4 (`main.tex`, lines 142-143): `faulhaberPoly`, `X_sq_dvd_faulhaberPoly`,
  `coeff_one_faulhaberPoly`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1812_07633

open Finset Nat Polynomial

/-- First step solving for $\sum_{k=1}^n k^5$ from the $m = 3$ triangular-power identity. -/
theorem powerSum_five_step (n : ℕ) :
    powerSum n 5 =
      (1 / (Nat.choose 3 2 : ℚ)) *
        ((2 : ℚ) ^ 2 * (triangularNumber n) ^ 3 - (Nat.choose 3 0 : ℚ) * powerSum n 3) := by
  have h := triangular_pow_three_eq n
  have hc : (Nat.choose 3 2 : ℚ) = 3 := by norm_num
  rw [hc] at h ⊢
  linarith

/-- Faulhaber's formula for fifth powers:
$\sum_{k=1}^n k^5 =
\frac{1}{3} \left(4 \frac{n(n+1)}{2} - 1\right) \left(\sum_{k=1}^n k\right)^2$. -/
theorem powerSum_five (n : ℕ) :
    powerSum n 5 =
      (1 / 3 : ℚ) * (4 * triangularNumber n - 1) * (powerSum n 1) ^ 2 := by
  rw [powerSum_five_step, powerSum_three, ← triangularNumber_eq_powerSum_one]
  have hc0 : (Nat.choose 3 0 : ℚ) = 1 := by norm_num
  have hc2 : (Nat.choose 3 2 : ℚ) = 3 := by norm_num
  rw [hc0, hc2]
  ring

/-- First step solving for $\sum_{k=1}^n k^7$ from the $m = 4$ triangular-power identity. -/
theorem powerSum_seven_step (n : ℕ) :
    powerSum n 7 =
      (1 / (Nat.choose 4 3 : ℚ)) *
        ((2 : ℚ) ^ 3 * (triangularNumber n) ^ 4 - (Nat.choose 4 1 : ℚ) * powerSum n 5) := by
  have h := triangular_pow_four_eq n
  have hc : (Nat.choose 4 3 : ℚ) = 4 := by norm_num
  rw [hc] at h ⊢
  linarith

/-- Faulhaber's formula for seventh powers:
$\sum_{k=1}^n k^7 = \frac{1}{4}\left[2^3 \left(\frac{n(n+1)}{2}\right)^2 -
4 \cdot \frac{1}{3}\left(4 \frac{n(n+1)}{2} - 1\right)\right]\left(\sum_{k=1}^n k\right)^2$. -/
theorem powerSum_seven (n : ℕ) :
    powerSum n 7 =
      (1 / 4 : ℚ) *
        ((2 : ℚ) ^ 3 * (triangularNumber n) ^ 2 -
          4 * ((1 / 3 : ℚ) * (4 * triangularNumber n - 1))) *
        (powerSum n 1) ^ 2 := by
  rw [powerSum_seven_step, powerSum_five, ← triangularNumber_eq_powerSum_one]
  have hc1 : (Nat.choose 4 1 : ℚ) = 4 := by norm_num
  have hc3 : (Nat.choose 4 3 : ℚ) = 4 := by norm_num
  rw [hc1, hc3]
  ring

/-- Inductively defined rational polynomial $Q_m(X) \in \mathbb{Q}[X]$ (`m ≥ 1`) such that
$\sum_{k=1}^n k^{2m+1} = \frac{1}{m+1} Q_m\left(\frac{n(n+1)}{2}\right)
\left(\frac{n(n+1)}{2}\right)^2$. -/
noncomputable def faulhaberInnerPoly : ℕ → ℚ[X]
  | 0 => 0
  | 1 => Polynomial.C 2
  | m + 2 =>
    Polynomial.C ((2 : ℚ) ^ (m + 2)) * Polynomial.X ^ (m + 1) -
      ∑ r ∈ Finset.range ((m + 2) / 2),
        Polynomial.C ((((m + 3).choose (2 * r + 3) : ℚ)) / ((m + 2 - r : ℕ) : ℚ)) *
          faulhaberInnerPoly (m + 1 - r)

/-- Unfolding equation for `faulhaberInnerPoly` at indices `m + 2`. -/
theorem faulhaberInnerPoly_add_two (m : ℕ) :
    faulhaberInnerPoly (m + 2) =
      Polynomial.C ((2 : ℚ) ^ (m + 2)) * Polynomial.X ^ (m + 1) -
        ∑ r ∈ Finset.range ((m + 2) / 2),
          Polynomial.C ((((m + 3).choose (2 * r + 3) : ℚ)) / ((m + 2 - r : ℕ) : ℚ)) *
            faulhaberInnerPoly (m + 1 - r) := by
  rw [faulhaberInnerPoly]

@[simp]
theorem faulhaberInnerPoly_one : faulhaberInnerPoly 1 = Polynomial.C 2 := by
  rw [faulhaberInnerPoly]

@[simp]
theorem faulhaberInnerPoly_two :
    faulhaberInnerPoly 2 = Polynomial.C 4 * Polynomial.X - 1 := by
  rw [faulhaberInnerPoly_add_two 0]
  simp only [Nat.reduceAdd, Nat.reduceDiv, Finset.range_one, Finset.sum_singleton, mul_zero,
    Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.cast_ofNat, pow_one,
    faulhaberInnerPoly_one, ← Polynomial.C_mul]
  norm_num

/-- Faulhaber's odd power-sum representation for all $m \ge 1$:
$\sum_{k=1}^n k^{2m+1} = \frac{1}{m+1} Q_m\left(\frac{n(n+1)}{2}\right)
\left(\frac{n(n+1)}{2}\right)^2$. -/
theorem faulhaber_odd_powerSum (n m : ℕ) (hm : 1 ≤ m) :
    powerSum n (2 * m + 1) =
      ((m + 1 : ℚ))⁻¹ * (faulhaberInnerPoly m).eval (triangularNumber n) *
        (triangularNumber n) ^ 2 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · omega
    · simp only [Nat.reduceAdd, mul_one, faulhaberInnerPoly_one, Polynomial.eval_C,
        Nat.cast_one, one_add_one_eq_two]
      rw [powerSum_three]
      ring
    · have htri := two_pow_mul_triangular_pow n (m + 3) (by omega)
      have hdiv : (m + 3 + 1) / 2 = (m + 2) / 2 + 1 := by omega
      have hsub : m + 3 - 1 = m + 2 := by omega
      rw [hdiv, hsub, Finset.sum_range_succ'] at htri
      simp only [mul_zero, zero_add, Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat,
        show 2 * (m + 3) - 1 = 2 * (m + 2) + 1 by omega] at htri
      have hsum_ih :
          (∑ x ∈ Finset.range ((m + 2) / 2),
            ((m + 3).choose (2 * (x + 1) + 1) : ℚ) *
              powerSum n (2 * (m + 3) - (2 * (x + 1) + 1))) =
          (∑ r ∈ Finset.range ((m + 2) / 2),
            ((((m + 3).choose (2 * r + 3) : ℚ)) / ((m + 2 - r : ℕ) : ℚ)) *
              (faulhaberInnerPoly (m + 1 - r)).eval (triangularNumber n)) *
            (triangularNumber n) ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hr
        have hidx1 : 2 * (r + 1) + 1 = 2 * r + 3 := by omega
        have hidx2 : 2 * (m + 3) - (2 * r + 3) = 2 * (m + 1 - r) + 1 := by omega
        rw [hidx1, hidx2, ih (m + 1 - r) (by omega) (by omega)]
        have hcast : ((m + 1 - r : ℕ) : ℚ) + 1 = ((m + 2 - r : ℕ) : ℚ) := by
          have : m + 1 - r + 1 = m + 2 - r := by omega
          exact_mod_cast this
        rw [hcast]
        ring
      rw [hsum_ih] at htri
      have hm3_ne : ((m : ℚ) + 3) ≠ 0 := by positivity
      have hsolve : powerSum n (2 * (m + 2) + 1) =
          ((m : ℚ) + 3)⁻¹ *
            ((2 : ℚ) ^ (m + 2) * (triangularNumber n) ^ (m + 1) -
              ∑ r ∈ Finset.range ((m + 2) / 2),
                ((((m + 3).choose (2 * r + 3) : ℚ)) / ((m + 2 - r : ℕ) : ℚ)) *
                  (faulhaberInnerPoly (m + 1 - r)).eval (triangularNumber n)) *
            (triangularNumber n) ^ 2 := by
        have hpow_split : (2 : ℚ) ^ (m + 2) * (triangularNumber n) ^ (m + 3) =
            (2 : ℚ) ^ (m + 2) * (triangularNumber n) ^ (m + 1) * (triangularNumber n) ^ 2 := by
          rw [mul_assoc, ← pow_add]
        rw [hpow_split] at htri
        apply mul_left_cancel₀ hm3_ne
        calc ((m : ℚ) + 3) * powerSum n (2 * (m + 2) + 1)
          _ = (2 : ℚ) ^ (m + 2) * (triangularNumber n) ^ (m + 1) * (triangularNumber n) ^ 2 -
                (∑ r ∈ Finset.range ((m + 2) / 2),
                  ((((m + 3).choose (2 * r + 3) : ℚ)) / ((m + 2 - r : ℕ) : ℚ)) *
                    (faulhaberInnerPoly (m + 1 - r)).eval (triangularNumber n)) *
                  (triangularNumber n) ^ 2 := by linarith
          _ = ((m : ℚ) + 3) *
                (((m : ℚ) + 3)⁻¹ *
                  ((2 : ℚ) ^ (m + 2) * (triangularNumber n) ^ (m + 1) -
                    ∑ r ∈ Finset.range ((m + 2) / 2),
                      ((((m + 3).choose (2 * r + 3) : ℚ)) / ((m + 2 - r : ℕ) : ℚ)) *
                        (faulhaberInnerPoly (m + 1 - r)).eval (triangularNumber n)) *
                  (triangularNumber n) ^ 2) := by
              rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hm3_ne]
              ring
      rw [hsolve, faulhaberInnerPoly_add_two]
      simp only [Nat.cast_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum]
      ring

private lemma natDegree_finsetSum_le {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

private lemma natDegree_faulhaberInnerPoly_le :
    ∀ m : ℕ, 1 ≤ m → (faulhaberInnerPoly m).natDegree ≤ m - 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases m with _ | _ | m
    · omega
    · simp
    · rw [faulhaberInnerPoly_add_two]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · refine le_trans Polynomial.natDegree_mul_le ?_
        simp
      · refine natDegree_finsetSum_le _ _ _ fun r hr => ?_
        rw [Finset.mem_range] at hr
        refine le_trans Polynomial.natDegree_mul_le ?_
        simp only [Polynomial.natDegree_C, zero_add]
        have hih := ih (m + 1 - r) (by omega) (by omega)
        omega

private lemma coeff_top_faulhaberInnerPoly (m : ℕ) (hm : 1 ≤ m) :
    (faulhaberInnerPoly m).coeff (m - 1) = (2 : ℚ) ^ m := by
  rcases m with _ | _ | m
  · omega
  · simp
  · rw [faulhaberInnerPoly_add_two, Nat.add_sub_cancel, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one,
      Polynomial.finsetSum_coeff]
    have hzero : (∑ r ∈ Finset.range ((m + 2) / 2),
        (Polynomial.C ((((m + 3).choose (2 * r + 3) : ℚ)) / ((m + 2 - r : ℕ) : ℚ)) *
          faulhaberInnerPoly (m + 1 - r)).coeff (m + 1)) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
      have hdeg := natDegree_faulhaberInnerPoly_le (m + 1 - r) (by omega)
      omega
    rw [hzero, sub_zero]

private lemma linear_constant_relation_faulhaberInnerPoly :
    ∀ m : ℕ, 2 ≤ m →
      4 * (faulhaberInnerPoly m).coeff 0 + (faulhaberInnerPoly m).coeff 1 = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases m with _ | _ | _ | m
    · omega
    · omega
    · simp only [Nat.reduceAdd, faulhaberInnerPoly_two, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
      norm_num
    · rw [faulhaberInnerPoly_add_two (m + 1)]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.finsetSum_coeff]
      have hc0 : (if (0 : ℕ) = m + 1 + 1 then (1 : ℚ) else 0) = 0 :=
        ite_eq_right (fun h => by omega)
      have hc1 : (if (1 : ℕ) = m + 1 + 1 then (1 : ℚ) else 0) = 0 :=
        ite_eq_right (fun h => by omega)
      rw [hc0, hc1, mul_zero, zero_sub, zero_sub]
      have hsum :
          4 * (∑ r ∈ Finset.range ((m + 1 + 2) / 2),
            (((m + 1 + 3).choose (2 * r + 3) : ℚ) / ((m + 1 + 2 - r : ℕ) : ℚ)) *
              (faulhaberInnerPoly (m + 1 + 1 - r)).coeff 0) +
          (∑ r ∈ Finset.range ((m + 1 + 2) / 2),
            (((m + 1 + 3).choose (2 * r + 3) : ℚ) / ((m + 1 + 2 - r : ℕ) : ℚ)) *
              (faulhaberInnerPoly (m + 1 + 1 - r)).coeff 1) = 0 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [Finset.mem_range] at hr
        have hih := ih (m + 1 + 1 - r) (by omega) (by omega)
        calc 4 * ((((m + 1 + 3).choose (2 * r + 3) : ℚ) / ((m + 1 + 2 - r : ℕ) : ℚ)) *
                (faulhaberInnerPoly (m + 1 + 1 - r)).coeff 0) +
              (((m + 1 + 3).choose (2 * r + 3) : ℚ) / ((m + 1 + 2 - r : ℕ) : ℚ)) *
                (faulhaberInnerPoly (m + 1 + 1 - r)).coeff 1
          _ = (((m + 1 + 3).choose (2 * r + 3) : ℚ) / ((m + 1 + 2 - r : ℕ) : ℚ)) *
                (4 * (faulhaberInnerPoly (m + 1 + 1 - r)).coeff 0 +
                  (faulhaberInnerPoly (m + 1 + 1 - r)).coeff 1) := by ring
          _ = 0 := by rw [hih, mul_zero]
      linarith

/-- Expanded Faulhaber's formula for all $m \ge 3$: there exist rational coefficients
$a_2, \dots, a_{m-1}$ such that
$\sum_{k=1}^n k^{2m+1} =
\frac{1}{m+1}\left[2^m T_n^{m-1} + \sum_{i=2}^{m-2} (-1)^{i-1} a_i T_n^{m-i}
+ (-1)^{m-2} a_{m-1} \cdot \frac{1}{3}(4 T_n - 1)\right] \left(\sum_{k=1}^n k\right)^2$. -/
theorem faulhaber_formula_expanded (m : ℕ) (hm : 3 ≤ m) :
    ∃ a : ℕ → ℚ, ∀ n : ℕ,
      powerSum n (2 * m + 1) =
        ((m + 1 : ℚ))⁻¹ *
          ((2 : ℚ) ^ m * (triangularNumber n) ^ (m - 1) +
            (∑ i ∈ Finset.Icc 2 (m - 2),
              (-1 : ℚ) ^ (i - 1) * a i * (triangularNumber n) ^ (m - i)) +
            (-1 : ℚ) ^ (m - 2) * a (m - 1) *
              ((1 / 3 : ℚ) * (4 * triangularNumber n - 1))) *
          (powerSum n 1) ^ 2 := by
  let a : ℕ → ℚ := fun i =>
    if i = m - 1 then
      (-1 : ℚ) ^ (m - 2) * (3 / 4 : ℚ) * (faulhaberInnerPoly m).coeff 1
    else
      (-1 : ℚ) ^ (i - 1) * (faulhaberInnerPoly m).coeff (m - i)
  refine ⟨a, fun n => ?_⟩
  rw [faulhaber_odd_powerSum n m (by omega), ← triangularNumber_eq_powerSum_one]
  congr 2
  have hdeg := natDegree_faulhaberInnerPoly_le m (by omega)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Nat.succ_eq_add_one]
  have hm1_split : m - 1 + 1 = (m - 2) + 2 := by omega
  rw [hm1_split, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  have hrel := linear_constant_relation_faulhaberInnerPoly m (by omega)
  have hlin :
      (faulhaberInnerPoly m).coeff 1 * triangularNumber n + (faulhaberInnerPoly m).coeff 0 =
        (-1 : ℚ) ^ (m - 2) * a (m - 1) * ((1 / 3 : ℚ) * (4 * triangularNumber n - 1)) := by
    have ha_last : a (m - 1) =
        (-1 : ℚ) ^ (m - 2) * (3 / 4 : ℚ) * (faulhaberInnerPoly m).coeff 1 := by
      simp [a]
    have hsign : (-1 : ℚ) ^ (m - 2) * (-1 : ℚ) ^ (m - 2) = 1 := by
      rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]
    rw [ha_last]
    calc (faulhaberInnerPoly m).coeff 1 * triangularNumber n + (faulhaberInnerPoly m).coeff 0
      _ = (faulhaberInnerPoly m).coeff 1 * triangularNumber n -
            (1 / 4 : ℚ) * (faulhaberInnerPoly m).coeff 1 := by linarith
      _ = 1 * ((3 / 4 : ℚ) * (faulhaberInnerPoly m).coeff 1 *
            ((1 / 3 : ℚ) * (4 * triangularNumber n - 1))) := by ring
      _ = ((-1 : ℚ) ^ (m - 2) * (-1 : ℚ) ^ (m - 2)) *
            ((3 / 4 : ℚ) * (faulhaberInnerPoly m).coeff 1 *
              ((1 / 3 : ℚ) * (4 * triangularNumber n - 1))) := by rw [hsign]
      _ = (-1 : ℚ) ^ (m - 2) *
            ((-1 : ℚ) ^ (m - 2) * (3 / 4 : ℚ) * (faulhaberInnerPoly m).coeff 1) *
            ((1 / 3 : ℚ) * (4 * triangularNumber n - 1)) := by ring
  have hmid :
      (∑ x ∈ Finset.range (m - 2),
        (faulhaberInnerPoly m).coeff (x + 2) * (triangularNumber n) ^ (x + 2)) =
      (2 : ℚ) ^ m * (triangularNumber n) ^ (m - 1) +
        ∑ i ∈ Finset.Icc 2 (m - 2),
          (-1 : ℚ) ^ (i - 1) * a i * (triangularNumber n) ^ (m - i) := by
    have hm2 : m - 2 = (m - 3) + 1 := by omega
    rw [hm2, Finset.sum_range_succ, add_comm]
    have htop_idx : m - 3 + 2 = m - 1 := by omega
    rw [htop_idx, coeff_top_faulhaberInnerPoly m (by omega)]
    congr 1
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    have hrange_eq : Order.succ (m - 3 + 1) - 2 = m - 3 := by
      rw [Order.succ_eq_add_one]
      omega
    rw [hrange_eq, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hidx_lhs : m - 3 - 1 - j + 2 = m - (2 + j) := by omega
    rw [hidx_lhs]
    have ha_mid : a (2 + j) =
        (-1 : ℚ) ^ (2 + j - 1) * (faulhaberInnerPoly m).coeff (m - (2 + j)) := by
      simp [a, show 2 + j ≠ m - 1 by omega]
    have hsign : (-1 : ℚ) ^ (2 + j - 1) * (-1 : ℚ) ^ (2 + j - 1) = 1 := by
      rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]
    rw [ha_mid, ← mul_assoc, hsign, one_mul]
  linarith

/-- The composite Faulhaber polynomial in `ℚ[X]` whose evaluation at `n` equals
$\sum_{k=1}^n k^{2m+1}$. -/
@[expose] noncomputable def faulhaberPoly (m : ℕ) : ℚ[X] :=
  Polynomial.C (((m + 1 : ℚ))⁻¹) * (faulhaberInnerPoly m).comp triangularPoly *
    triangularPoly ^ 2

/-- Definitional unfolding lemma for `faulhaberPoly`. -/
theorem faulhaberPoly_def (m : ℕ) :
    faulhaberPoly m =
      Polynomial.C (((m + 1 : ℚ))⁻¹) * (faulhaberInnerPoly m).comp triangularPoly *
        triangularPoly ^ 2 :=
  rfl

/-- Evaluating `faulhaberPoly m` at `(n : ℚ)` yields $\sum_{k=1}^n k^{2m+1}$ for all $m \ge 1$. -/
theorem faulhaberPoly_eval_natCast (m n : ℕ) (hm : 1 ≤ m) :
    (faulhaberPoly m).eval (n : ℚ) = powerSum n (2 * m + 1) := by
  rw [faulhaberPoly_def, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_pow, triangularPoly_eval_natCast,
    faulhaber_odd_powerSum n m hm]

/-- `X ^ 2` divides `faulhaberPoly m`. -/
theorem X_sq_dvd_faulhaberPoly (m : ℕ) :
    Polynomial.X ^ 2 ∣ faulhaberPoly m := by
  obtain ⟨q, hq⟩ := X_sq_dvd_triangularPoly_sq
  refine ⟨Polynomial.C (((m + 1 : ℚ))⁻¹) * (faulhaberInnerPoly m).comp triangularPoly * q, ?_⟩
  rw [faulhaberPoly_def, hq]
  ring

/-- Multiplying out Faulhaber's formula produces no linear `n` term: the coefficient of `X ^ 1` in
`faulhaberPoly m` is zero. -/
theorem coeff_one_faulhaberPoly (m : ℕ) :
    (faulhaberPoly m).coeff 1 = 0 := by
  obtain ⟨q, hq⟩ := X_sq_dvd_faulhaberPoly m
  rw [hq, sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]

end Papers.arxiv_1812_07633
