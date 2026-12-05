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
public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_1812_07633.FaulhaberPolynomial
public import Papers.arxiv_1812_07633.TelescopingIdentities

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vanishing of Odd Bernoulli Numbers via Faulhaber's Formula

Formalization of Sections 3 and 4 (equation  and the main result $B_{2m+1} = 0$
for all $m \ge 3$) of Ryan Zielinski, *Faulhaber and Bernoulli* (`arXiv:1812.07633v1`,
*Fibonacci Quart.* 57 (2019), no. 1, 32-34).

## Main declarations

- `Papers.arxiv_1812_07633.bernoulli_zero_eq`,
  `Papers.arxiv_1812_07633.bernoulli_recurrence`,
  `Papers.arxiv_1812_07633.bernoulli_one_eq`,
  `Papers.arxiv_1812_07633.bernoulli_three_eq`,
  `Papers.arxiv_1812_07633.bernoulli_five_eq`: the defining recurrence and initial values
  $B_0 = 1$, $B_1 = -1/2$, $B_3 = B_5 = 0$.
- `Papers.arxiv_1812_07633.bernoulliPowerSumPoly`: the Bernoulli polynomial expansion
   in `ℚ[X]` for $\sum_{k=1}^n k^{2m+1}$.
- `Papers.arxiv_1812_07633.bernoulli_odd_powerSum`: explicit Bernoulli formula
  for $\sum_{k=1}^n k^{2m+1}$ (`m ≥ 3`).
- `Papers.arxiv_1812_07633.coeff_one_bernoulliPowerSumPoly`: extraction of the coefficient of
  `X ^ 1` in `bernoulliPowerSumPoly m`, namely $-\frac{1}{2m+2}\binom{2m+2}{2m+1} B_{2m+1}$.
- `Papers.arxiv_1812_07633.faulhaberPoly_eq_bernoulliPowerSumPoly`: polynomial equality between
   and .
- `Papers.arxiv_1812_07633.bernoulli_two_mul_add_one_eq_zero`,
  `Papers.arxiv_1812_07633.bernoulli_odd_ge_seven_eq_zero`: main theorem establishing
  $B_{2m+1} = 0$ for all $m \ge 3$ (all odd integers $\ge 7$).

## Source correspondence

- Section 3 (`main.tex`, lines 122-129): `bernoulli_zero_eq`, `bernoulli_recurrence`,
  `bernoulli_one_eq`, `bernoulli_three_eq`, `bernoulli_five_eq`.
- Section 3 (`main.tex`, lines 132-136, ): `bernoulliPowerSumPoly`,
  `bernoulli_odd_powerSum`.
- Section 4 (`main.tex`, lines 141-148): `faulhaberPoly_eq_bernoulliPowerSumPoly`,
  `coeff_one_bernoulliPowerSumPoly`, `bernoulli_two_mul_add_one_eq_zero`,
  `bernoulli_odd_ge_seven_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1812_07633

open Finset Nat Polynomial

/-- The zeroth Bernoulli number satisfies $B_0 = 1$. -/
theorem bernoulli_zero_eq : _root_.bernoulli 0 = 1 :=
  _root_.bernoulli_zero

/-- Defining recurrence for the Bernoulli numbers:
$\sum_{k=0}^n \binom{n+1}{k} B_k = 0$ for all $n \ge 1$. -/
theorem bernoulli_recurrence (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 0 n, ((n + 1).choose k : ℚ) * _root_.bernoulli k) = 0 := by
  rw [← Nat.range_succ_eq_Icc_zero, _root_.sum_bernoulli (n + 1), ite_eq_right (fun _ => by omega)]

/-- The first Bernoulli number is $B_1 = -\frac{1}{2}$, deduced from
$\binom{2}{0} B_0 + \binom{2}{1} B_1 = 0$. -/
theorem bernoulli_one_eq : _root_.bernoulli 1 = -1 / 2 := by
  have h := bernoulli_recurrence 1 (le_refl 1)
  rw [← Nat.range_succ_eq_Icc_zero, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.reduceAdd, Nat.choose_zero_right, Nat.cast_one, one_mul, bernoulli_zero_eq,
    Nat.choose_one_right, Nat.cast_ofNat] at h
  linarith

/-- The third Bernoulli number vanishes: $B_3 = 0$. -/
theorem bernoulli_three_eq : _root_.bernoulli 3 = 0 := by
  have h := bernoulli_recurrence 3 (by omega)
  rw [← Nat.range_succ_eq_Icc_zero, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hb2 : _root_.bernoulli 2 = 1 / 6 := by norm_num [_root_.bernoulli_two]
  norm_num [bernoulli_zero_eq, bernoulli_one_eq, hb2, hc42] at h
  linarith

/-- The fifth Bernoulli number vanishes: $B_5 = 0$. -/
theorem bernoulli_five_eq : _root_.bernoulli 5 = 0 := by
  have h := bernoulli_recurrence 5 (by omega)
  rw [← Nat.range_succ_eq_Icc_zero, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  have hc62 : Nat.choose 6 2 = 15 := by decide
  have hc64 : Nat.choose 6 4 = 15 := by decide
  have hb2 : _root_.bernoulli 2 = 1 / 6 := by norm_num [_root_.bernoulli_two]
  have hb4 : _root_.bernoulli 4 = -1 / 30 := by
    rw [_root_.bernoulli_eq_bernoulli'_of_ne_one (by decide), _root_.bernoulli'_four]
  norm_num [bernoulli_zero_eq, bernoulli_one_eq, hb2, bernoulli_three_eq, hb4, hc62, hc64] at h
  linarith

/-- The Bernoulli polynomial expression in `ℚ[X]` for $\sum_{k=1}^n k^{2m+1}$:
$\frac{1}{2m+2} \sum_{j=0}^{2m+1} (-1)^j \binom{2m+2}{j} B_j X^{2m+2-j}$. -/
@[expose] noncomputable def bernoulliPowerSumPoly (m : ℕ) : ℚ[X] :=
  Polynomial.C (((2 * m + 2 : ℚ))⁻¹) *
    ∑ j ∈ Finset.range (2 * m + 2),
      Polynomial.C ((-1 : ℚ) ^ j * ((2 * m + 2).choose j : ℚ) * _root_.bernoulli j) *
        Polynomial.X ^ (2 * m + 2 - j)

/-- Definitional unfolding lemma for `bernoulliPowerSumPoly`. -/
theorem bernoulliPowerSumPoly_def (m : ℕ) :
    bernoulliPowerSumPoly m =
      Polynomial.C (((2 * m + 2 : ℚ))⁻¹) *
        ∑ j ∈ Finset.range (2 * m + 2),
          Polynomial.C ((-1 : ℚ) ^ j * ((2 * m + 2).choose j : ℚ) * _root_.bernoulli j) *
            Polynomial.X ^ (2 * m + 2 - j) :=
  rfl

/-- Evaluating `bernoulliPowerSumPoly m` at `(n : ℚ)` equals $\sum_{k=1}^n k^{2m+1}$. -/
theorem bernoulliPowerSumPoly_eval_natCast (m n : ℕ) :
    (bernoulliPowerSumPoly m).eval (n : ℚ) = powerSum n (2 * m + 1) := by
  rw [bernoulliPowerSumPoly_def, powerSum_eq_sum_Ico, _root_.sum_Ico_pow]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.bernoulli'_eq_bernoulli j]
  have hcast : ((2 * m + 1 : ℕ) : ℚ) + 1 = (2 * (m : ℚ) + 2) := by
    push_cast
    ring
  rw [hcast]
  ring

/-- Bernoulli formula for odd power sums (`m ≥ 3`):
$\sum_{k=1}^n k^{2m+1} = \frac{1}{2m+2}\sum_{j=0}^{2m+1} (-1)^j \binom{2m+2}{j} B_j n^{2m+2-j}$. -/
theorem bernoulli_odd_powerSum (m n : ℕ) (_hm : 3 ≤ m) :
    powerSum n (2 * m + 1) =
      ((2 * m + 2 : ℚ))⁻¹ *
        ∑ j ∈ Finset.range (2 * m + 2),
          (-1 : ℚ) ^ j * ((2 * m + 2).choose j : ℚ) * _root_.bernoulli j *
            (n : ℚ) ^ (2 * m + 2 - j) := by
  rw [← bernoulliPowerSumPoly_eval_natCast, bernoulliPowerSumPoly_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- The coefficient of `X ^ 1` in `bernoulliPowerSumPoly m` is
$-\frac{1}{2m+2}\binom{2m+2}{2m+1} B_{2m+1}$. -/
theorem coeff_one_bernoulliPowerSumPoly (m : ℕ) :
    (bernoulliPowerSumPoly m).coeff 1 =
      -((2 * m + 2 : ℚ))⁻¹ * ((2 * m + 2).choose (2 * m + 1) : ℚ) *
        _root_.bernoulli (2 * m + 1) := by
  rw [bernoulliPowerSumPoly_def, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single (2 * m + 1)]
  · have hsub : 2 * m + 2 - (2 * m + 1) = 1 := by omega
    have hodd : ((-1 : ℚ)) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    rw [ite_eq_left hsub.symm, hodd]
    ring
  · intro j hj hne
    rw [Finset.mem_range] at hj
    rw [ite_eq_right (fun _ => by omega), mul_zero]
  · intro hnotmem
    exfalso
    exact hnotmem (Finset.mem_range.mpr (by omega))

private lemma eq_of_natCast_eval_eq (p q : ℚ[X])
    (h : ∀ n : ℕ, p.eval (n : ℚ) = q.eval (n : ℚ)) : p = q := by
  by_contra hne
  have hpq : p - q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℚ := (Finset.range ((p - q).natDegree + 1)).image Nat.cast
  have hsub : ∀ x ∈ S, x ∈ (p - q).roots := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨n, _, rfl⟩
    rw [Polynomial.mem_roots hpq, Polynomial.IsRoot, Polynomial.eval_sub, h n, sub_self]
  have hcard_le : S.card ≤ (p - q).roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub)
  have hcard_S : S.card = (p - q).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hroots_le := Polynomial.card_roots' (p - q)
  omega

/-- Equating Faulhaber's formula and the Bernoulli power-sum formula yields equality of the
corresponding polynomials in `ℚ[X]` for all $m \ge 1$. -/
theorem faulhaberPoly_eq_bernoulliPowerSumPoly (m : ℕ) (hm : 1 ≤ m) :
    faulhaberPoly m = bernoulliPowerSumPoly m := by
  refine eq_of_natCast_eval_eq _ _ fun n => ?_
  rw [faulhaberPoly_eval_natCast m n hm, bernoulliPowerSumPoly_eval_natCast m n]

/-- Main Theorem: for every integer $m \ge 3$, the $(2m+1)$-th Bernoulli number equals zero:
$B_{2m+1} = 0$. -/
theorem bernoulli_two_mul_add_one_eq_zero (m : ℕ) (hm : 3 ≤ m) :
    _root_.bernoulli (2 * m + 1) = 0 := by
  have hpoly := faulhaberPoly_eq_bernoulliPowerSumPoly m (by omega)
  have hcoeff : (faulhaberPoly m).coeff 1 = (bernoulliPowerSumPoly m).coeff 1 := by
    rw [hpoly]
  rw [coeff_one_faulhaberPoly, coeff_one_bernoulliPowerSumPoly] at hcoeff
  have hchoose : ((2 * m + 2).choose (2 * m + 1) : ℚ) = (2 * m + 2 : ℚ) := by
    have hnat : (2 * m + 2).choose (2 * m + 1) = 2 * m + 2 := by
      rw [← Nat.choose_symm (by omega : 2 * m + 1 ≤ 2 * m + 2)]
      simp [show 2 * m + 2 - (2 * m + 1) = 1 by omega]
    exact_mod_cast hnat
  have hne : (2 * (m : ℚ) + 2) ≠ 0 := by positivity
  rw [hchoose, neg_mul, inv_mul_cancel₀ hne, neg_one_mul, zero_eq_neg] at hcoeff
  exact hcoeff

/-- Every odd Bernoulli number $B_k$ with $k \ge 7$ vanishes. -/
theorem bernoulli_odd_ge_seven_eq_zero {k : ℕ} (hk_odd : Odd k) (hk_ge : 7 ≤ k) :
    _root_.bernoulli k = 0 := by
  rcases hk_odd with ⟨m, rfl⟩
  exact bernoulli_two_mul_add_one_eq_zero m (by omega)

end Papers.arxiv_1812_07633
