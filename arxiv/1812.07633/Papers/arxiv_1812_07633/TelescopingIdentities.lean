module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Zielinski, "Faulhaber and Bernoulli",
   arXiv:1812.07633 (v1), https://arxiv.org/abs/1812.07633v1. Original paper copyright (c) 2018
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangular-Power Identities and Pascal's Telescoping Sum

Formalization of Sections 1 and 2 (equations  through ) of
Ryan Zielinski, *Faulhaber and Bernoulli* (`arXiv:1812.07633v1`, *Fibonacci Quart.* 57 (2019),
no. 1, 32-34).

## Main declarations

- `Papers.arxiv_1812_07633.powerSum`: the finite power sum $\sum_{k=1}^n k^m$ in `ℚ`.
- `Papers.arxiv_1812_07633.triangularNumber`, `Papers.arxiv_1812_07633.triangularPoly`:
  the $n$-th triangular number $n(n+1)/2$ and its polynomial $X(X+1)/2 \in \mathbb{Q}[X]$.
- `Papers.arxiv_1812_07633.triangular_pow_telescoping`: Pascal's telescoping sum identity
   expressing $(n(n+1)/2)^m$ as a sum of differences.
- `Papers.arxiv_1812_07633.two_pow_mul_triangular_pow`,
  `Papers.arxiv_1812_07633.two_pow_mul_triangular_pow_odd`,
  `Papers.arxiv_1812_07633.two_pow_mul_triangular_pow_even`: general identities
  and  expanding $2^{m-1}(n(n+1)/2)^m$ in terms of odd power sums.
- `Papers.arxiv_1812_07633.powerSum_three`, `Papers.arxiv_1812_07633.triangular_pow_two_eq`,
  `Papers.arxiv_1812_07633.triangular_pow_three_eq`,
  `Papers.arxiv_1812_07633.triangular_pow_four_eq`,
  `Papers.arxiv_1812_07633.triangular_pow_five_eq`,
  `Papers.arxiv_1812_07633.triangular_pow_six_eq`: the sum-of-cubes identity and the five
  explicit cases in .

## Source correspondence

- Section 1 (`main.tex`, line 40): `triangularNumber_sq_expand`.
- Section 2 (`main.tex`, line 47): `powerSum_three`, `powerSum_three_eq_powerSum_one_sq`.
- Section 2 (`main.tex`, lines 55-60, ): `triangular_pow_two_eq`,
  `triangular_pow_three_eq`, `triangular_pow_four_eq`, `triangular_pow_five_eq`,
  `triangular_pow_six_eq`.
- Section 2 (`main.tex`, lines 64-72,  and ):
  `two_pow_mul_triangular_pow`, `two_pow_mul_triangular_pow_odd`,
  `two_pow_mul_triangular_pow_even`.
- Section 2 (`main.tex`, lines 78-90, ): `triangular_pow_telescoping_three`,
  `triangular_pow_telescoping`, `triangular_diff_factor`, `one_add_pow_sub_neg_one_add_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1812_07633

open Finset Nat Polynomial

/-- The finite sum of $m$-th powers $\sum_{k=1}^n k^m$ in `ℚ`. -/
@[expose] def powerSum (n m : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ m

/-- Definitional unfolding lemma for `powerSum`. -/
theorem powerSum_def (n m : ℕ) :
    powerSum n m = ∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ m :=
  rfl

@[simp]
theorem powerSum_zero_left (m : ℕ) : powerSum 0 m = 0 := by
  simp [powerSum_def]

@[simp]
theorem powerSum_succ (n m : ℕ) :
    powerSum (n + 1) m = powerSum n m + ((n + 1 : ℚ)) ^ m := by
  rw [powerSum_def, powerSum_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n),
    Nat.cast_add, Nat.cast_one]

/-- Rewrites `powerSum n m` as a sum over `Finset.Ico 1 (n + 1)` to match Mathlib's
`sum_Ico_pow`. -/
theorem powerSum_eq_sum_Ico (n m : ℕ) :
    powerSum n m = ∑ k ∈ Finset.Ico 1 (n + 1), (k : ℚ) ^ m := by
  rw [powerSum_def]
  congr 1

/-- The $n$-th triangular number $\frac{n(n+1)}{2}$ in `ℚ`. -/
@[expose] def triangularNumber (n : ℕ) : ℚ :=
  (n : ℚ) * ((n : ℚ) + 1) / 2

/-- Definitional unfolding lemma for `triangularNumber`. -/
theorem triangularNumber_def (n : ℕ) :
    triangularNumber n = (n : ℚ) * ((n : ℚ) + 1) / 2 :=
  rfl

@[simp]
theorem triangularNumber_zero : triangularNumber 0 = 0 := by
  simp [triangularNumber_def]

theorem triangularNumber_succ (n : ℕ) :
    triangularNumber (n + 1) = triangularNumber n + ((n + 1 : ℚ)) := by
  simp only [triangularNumber_def, Nat.cast_add, Nat.cast_one]
  ring

/-- The $n$-th triangular number equals the sum of the first $n$ positive integers. -/
theorem triangularNumber_eq_powerSum_one (n : ℕ) :
    triangularNumber n = powerSum n 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [triangularNumber_succ, ih, powerSum_succ, pow_one]

/-- Expanded polynomial form $\left(\sum_{k=1}^n k\right)^2 = \frac{n^2 + 2n^3 + n^4}{4}$. -/
theorem triangularNumber_sq_expand (n : ℕ) :
    (triangularNumber n) ^ 2 =
      ((n : ℚ) ^ 2 + 2 * (n : ℚ) ^ 3 + (n : ℚ) ^ 4) / 4 := by
  rw [triangularNumber_def]
  ring

/-- The triangular-number polynomial $\frac{1}{2} X (X + 1)$ in `ℚ[X]`. -/
@[expose] noncomputable def triangularPoly : ℚ[X] :=
  Polynomial.C (1 / 2 : ℚ) * (Polynomial.X * (Polynomial.X + 1))

/-- Definitional unfolding lemma for `triangularPoly`. -/
theorem triangularPoly_def :
    triangularPoly = Polynomial.C (1 / 2 : ℚ) * (Polynomial.X * (Polynomial.X + 1)) :=
  rfl

@[simp]
theorem triangularPoly_eval (x : ℚ) :
    triangularPoly.eval x = x * (x + 1) / 2 := by
  rw [triangularPoly_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_one]
  ring

/-- Evaluating `triangularPoly` at `(n : ℚ)` yields the $n$-th triangular number. -/
theorem triangularPoly_eval_natCast (n : ℕ) :
    triangularPoly.eval (n : ℚ) = triangularNumber n := by
  rw [triangularPoly_eval, triangularNumber_def]

/-- `X` divides `triangularPoly`. -/
theorem X_dvd_triangularPoly : Polynomial.X ∣ triangularPoly := by
  refine ⟨Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1), ?_⟩
  rw [triangularPoly_def]
  ring

/-- `X ^ 2` divides `triangularPoly ^ 2`. -/
theorem X_sq_dvd_triangularPoly_sq : Polynomial.X ^ 2 ∣ triangularPoly ^ 2 := by
  obtain ⟨q, hq⟩ := X_dvd_triangularPoly
  refine ⟨q ^ 2, ?_⟩
  rw [hq]
  ring

/-- Pascal's telescoping sum for powers of triangular numbers (`m ≥ 1`). -/
theorem triangular_pow_telescoping (n m : ℕ) (hm : 1 ≤ m) :
    (triangularNumber n) ^ m =
      ∑ k ∈ Finset.Icc 1 n, ((triangularNumber k) ^ m - (triangularNumber (k - 1)) ^ m) := by
  induction n with
  | zero =>
    have hm0 : m ≠ 0 := by omega
    simp [hm0]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ← ih, Nat.add_sub_cancel]
    ring

/-- The explicit $n = 3$ telescoping identity for powers of triangular numbers (`m ≥ 1`). -/
theorem triangular_pow_telescoping_three (m : ℕ) (hm : 1 ≤ m) :
    (triangularNumber 3) ^ m =
      ∑ k ∈ Finset.Icc 1 3, ((triangularNumber k) ^ m - (triangularNumber (k - 1)) ^ m) :=
  triangular_pow_telescoping 3 m hm

/-- Factorization of consecutive $m$-th powers of triangular numbers. -/
theorem triangular_diff_factor (k m : ℕ) :
    (triangularNumber (k + 1)) ^ m - (triangularNumber k) ^ m =
      (((k + 1 : ℚ)) / 2) ^ m * ((1 + (k + 1 : ℚ)) ^ m - (-1 + (k + 1 : ℚ)) ^ m) := by
  simp only [triangularNumber_def, Nat.cast_add, Nat.cast_one]
  have h1 : ((k : ℚ) + 1) * ((k : ℚ) + 1 + 1) / 2 =
      ((k : ℚ) + 1) / 2 * (1 + ((k : ℚ) + 1)) := by ring
  have h2 : (k : ℚ) * ((k : ℚ) + 1) / 2 =
      ((k : ℚ) + 1) / 2 * (-1 + ((k : ℚ) + 1)) := by ring
  rw [h1, h2, mul_pow, mul_pow, ← mul_sub]

/-- Binomial expansion of $(1 + x)^m - (-1 + x)^m$ keeping only odd binomial indices. -/
theorem one_add_pow_sub_neg_one_add_pow (x : ℚ) (m : ℕ) :
    (1 + x) ^ m - (-1 + x) ^ m =
      2 * ∑ j ∈ Finset.range ((m + 1) / 2),
        (m.choose (2 * j + 1) : ℚ) * x ^ (m - (2 * j + 1)) := by
  rw [add_pow, add_pow, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      (1 : ℚ) ^ i * x ^ (m - i) * (m.choose i : ℚ) -
        (-1 : ℚ) ^ i * x ^ (m - i) * (m.choose i : ℚ) =
      if Odd i then 2 * ((m.choose i : ℚ) * x ^ (m - i)) else 0 := by
    intro i _
    rcases Nat.even_or_odd i with he | ho
    · simp [he.neg_one_pow, Nat.not_odd_iff_even.mpr he]
    · simp only [ho, ↓reduceIte, ho.neg_one_pow, one_pow, one_mul]
      ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  symm
  refine Finset.sum_bij (fun j _ => 2 * j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, ⟨j, rfl⟩⟩
  · intro j₁ _ j₂ _ h
    omega
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_range] at hs
    rcases hs with ⟨hs_lt, ⟨j, rfl⟩⟩
    exact ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
  · intro _ _
    rfl

/-- Unified triangular-power identity expanding $2^{m-1} (n(n+1)/2)^m$ as a binomial combination
of odd-index power sums for every $m \ge 1$. -/
theorem two_pow_mul_triangular_pow (n m : ℕ) (hm : 1 ≤ m) :
    (2 : ℚ) ^ (m - 1) * (triangularNumber n) ^ m =
      ∑ j ∈ Finset.range ((m + 1) / 2),
        (m.choose (2 * j + 1) : ℚ) * powerSum n (2 * m - (2 * j + 1)) := by
  rw [triangular_pow_telescoping n m hm, Finset.mul_sum]
  have hstep : ∀ k ∈ Finset.Icc 1 n,
      (2 : ℚ) ^ (m - 1) * ((triangularNumber k) ^ m - (triangularNumber (k - 1)) ^ m) =
        ∑ j ∈ Finset.range ((m + 1) / 2),
          (m.choose (2 * j + 1) : ℚ) * (k : ℚ) ^ (2 * m - (2 * j + 1)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.succ_sub_one k', triangular_diff_factor, one_add_pow_sub_neg_one_add_pow]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hj_le : 2 * j + 1 ≤ m := by omega
    have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hpow2 : (2 : ℚ) ^ (m - 1) * (((k' + 1 : ℚ) / 2) ^ m * 2) =
        ((k' + 1 : ℚ)) ^ m := by
      rw [div_pow, ← mul_assoc, mul_comm ((2 : ℚ) ^ (m - 1)), mul_assoc,
        mul_comm ((2 : ℚ) ^ (m - 1)) 2, ← pow_succ' (2 : ℚ), hm_eq]
      field_simp
    have hpowk : ((k' + 1 : ℚ)) ^ m * ((k' + 1 : ℚ)) ^ (m - (2 * j + 1)) =
        ((k' + 1 : ℚ)) ^ (2 * m - (2 * j + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    calc (2 : ℚ) ^ (m - 1) *
          ((((k' + 1 : ℚ) / 2) ^ m *
            (2 * ((m.choose (2 * j + 1) : ℚ) * ((k' + 1 : ℚ)) ^ (m - (2 * j + 1))))))
      _ = ((2 : ℚ) ^ (m - 1) * (((k' + 1 : ℚ) / 2) ^ m * 2)) *
            (m.choose (2 * j + 1) : ℚ) * ((k' + 1 : ℚ)) ^ (m - (2 * j + 1)) := by ring
      _ = ((k' + 1 : ℚ)) ^ m * (m.choose (2 * j + 1) : ℚ) *
            ((k' + 1 : ℚ)) ^ (m - (2 * j + 1)) := by rw [hpow2]
      _ = (m.choose (2 * j + 1) : ℚ) *
            (((k' + 1 : ℚ)) ^ m * ((k' + 1 : ℚ)) ^ (m - (2 * j + 1))) := by ring
      _ = (m.choose (2 * j + 1) : ℚ) * ((k' + 1 : ℚ)) ^ (2 * m - (2 * j + 1)) := by
          rw [hpowk]
      _ = (m.choose (2 * j + 1) : ℚ) * (k'.succ : ℚ) ^ (2 * m - (2 * j + 1)) := by
          rw [Nat.cast_succ]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, powerSum_def]

/-- Odd-exponent triangular-power identity (`m = 2r + 1`):
$2^{2r} \left(\frac{n(n+1)}{2}\right)^{2r+1} =
\sum_{i=0}^r \binom{2r+1}{2i} \sum_{k=1}^n k^{2r+1+2i}$. -/
theorem two_pow_mul_triangular_pow_odd (n r : ℕ) :
    (2 : ℚ) ^ (2 * r) * (triangularNumber n) ^ (2 * r + 1) =
      ∑ i ∈ Finset.range (r + 1),
        ((2 * r + 1).choose (2 * i) : ℚ) * powerSum n (2 * r + 1 + 2 * i) := by
  have h := two_pow_mul_triangular_pow n (2 * r + 1) (by omega)
  have hsub : 2 * r + 1 - 1 = 2 * r := by omega
  have hdiv : (2 * r + 1 + 1) / 2 = r + 1 := by omega
  rw [hsub, hdiv] at h
  rw [h, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hidx : r + 1 - 1 - i = r - i := by omega
  rw [hidx]
  have hchoose : (2 * r + 1).choose (2 * (r - i) + 1) = (2 * r + 1).choose (2 * i) := by
    rw [← Nat.choose_symm (by omega : 2 * i ≤ 2 * r + 1)]
    congr 1
    omega
  have hexp : 2 * (2 * r + 1) - (2 * (r - i) + 1) = 2 * r + 1 + 2 * i := by omega
  rw [hchoose, hexp]

/-- Even-exponent triangular-power identity (`m = 2r`, `r ≥ 1`):
$2^{2r-1} \left(\frac{n(n+1)}{2}\right)^{2r} =
\sum_{i=0}^{r-1} \binom{2r}{2i+1} \sum_{k=1}^n k^{2r+2i+1}$. -/
theorem two_pow_mul_triangular_pow_even (n r : ℕ) (hr : 1 ≤ r) :
    (2 : ℚ) ^ (2 * r - 1) * (triangularNumber n) ^ (2 * r) =
      ∑ i ∈ Finset.range r,
        ((2 * r).choose (2 * i + 1) : ℚ) * powerSum n (2 * r + 2 * i + 1) := by
  have h := two_pow_mul_triangular_pow n (2 * r) (by omega)
  have hdiv : (2 * r + 1) / 2 = r := by omega
  rw [hdiv] at h
  rw [h, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hchoose : (2 * r).choose (2 * (r - 1 - i) + 1) = (2 * r).choose (2 * i + 1) := by
    rw [← Nat.choose_symm (by omega : 2 * i + 1 ≤ 2 * r)]
    congr 1
    omega
  have hexp : 2 * (2 * r) - (2 * (r - 1 - i) + 1) = 2 * r + 2 * i + 1 := by omega
  rw [hchoose, hexp]

/-- The $m = 2$ triangular-power identity:
$2^1 \left(\frac{n(n+1)}{2}\right)^2 = \binom{2}{1} \sum_{k=1}^n k^3$. -/
theorem triangular_pow_two_eq (n : ℕ) :
    (2 : ℚ) ^ 1 * (triangularNumber n) ^ 2 =
      (Nat.choose 2 1 : ℚ) * powerSum n 3 := by
  have h := two_pow_mul_triangular_pow_even n 1 (le_refl 1)
  simpa [Finset.sum_range_one] using h

/-- Sum of cubes equals the square of the $n$-th triangular number:
$\sum_{k=1}^n k^3 = \left(\frac{n(n+1)}{2}\right)^2$. -/
theorem powerSum_three (n : ℕ) :
    powerSum n 3 = (triangularNumber n) ^ 2 := by
  have h := triangular_pow_two_eq n
  have hc : (Nat.choose 2 1 : ℚ) = 2 := by norm_num
  rw [hc, pow_one] at h
  linarith

/-- Sum of cubes equals the square of the sum of the first $n$ positive integers:
$\sum_{k=1}^n k^3 = \left(\sum_{k=1}^n k\right)^2$. -/
theorem powerSum_three_eq_powerSum_one_sq (n : ℕ) :
    powerSum n 3 = (powerSum n 1) ^ 2 := by
  rw [powerSum_three, triangularNumber_eq_powerSum_one]

/-- The $m = 3$ triangular-power identity:
$2^2 \left(\frac{n(n+1)}{2}\right)^3 =
\binom{3}{0} \sum_{k=1}^n k^3 + \binom{3}{2} \sum_{k=1}^n k^5$. -/
theorem triangular_pow_three_eq (n : ℕ) :
    (2 : ℚ) ^ 2 * (triangularNumber n) ^ 3 =
      (Nat.choose 3 0 : ℚ) * powerSum n 3 + (Nat.choose 3 2 : ℚ) * powerSum n 5 := by
  have h := two_pow_mul_triangular_pow_odd n 1
  simpa [Finset.sum_range_succ, Finset.sum_range_zero] using h

/-- The $m = 4$ triangular-power identity:
$2^3 \left(\frac{n(n+1)}{2}\right)^4 =
\binom{4}{1} \sum_{k=1}^n k^5 + \binom{4}{3} \sum_{k=1}^n k^7$. -/
theorem triangular_pow_four_eq (n : ℕ) :
    (2 : ℚ) ^ 3 * (triangularNumber n) ^ 4 =
      (Nat.choose 4 1 : ℚ) * powerSum n 5 + (Nat.choose 4 3 : ℚ) * powerSum n 7 := by
  have h := two_pow_mul_triangular_pow_even n 2 (by omega)
  simpa [Finset.sum_range_succ, Finset.sum_range_zero] using h

/-- The $m = 5$ triangular-power identity:
$2^4 \left(\frac{n(n+1)}{2}\right)^5 =
\binom{5}{0} \sum_{k=1}^n k^5 + \binom{5}{2} \sum_{k=1}^n k^7 + \binom{5}{4} \sum_{k=1}^n k^9$. -/
theorem triangular_pow_five_eq (n : ℕ) :
    (2 : ℚ) ^ 4 * (triangularNumber n) ^ 5 =
      (Nat.choose 5 0 : ℚ) * powerSum n 5 +
        (Nat.choose 5 2 : ℚ) * powerSum n 7 +
        (Nat.choose 5 4 : ℚ) * powerSum n 9 := by
  have h := two_pow_mul_triangular_pow_odd n 2
  simpa [Finset.sum_range_succ, Finset.sum_range_zero, add_assoc] using h

/-- The $m = 6$ triangular-power identity:
$2^5 \left(\frac{n(n+1)}{2}\right)^6 =
\binom{6}{1}\sum_{k=1}^n k^7 + \binom{6}{3}\sum_{k=1}^n k^9 + \binom{6}{5}\sum_{k=1}^n k^{11}$. -/
theorem triangular_pow_six_eq (n : ℕ) :
    (2 : ℚ) ^ 5 * (triangularNumber n) ^ 6 =
      (Nat.choose 6 1 : ℚ) * powerSum n 7 +
        (Nat.choose 6 3 : ℚ) * powerSum n 9 +
        (Nat.choose 6 5 : ℚ) * powerSum n 11 := by
  have h := two_pow_mul_triangular_pow_even n 3 (by omega)
  simpa [Finset.sum_range_succ, Finset.sum_range_zero, add_assoc] using h

end Papers.arxiv_1812_07633
