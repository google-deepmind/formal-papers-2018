module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas F. Bloom, Olof Sisask, "Logarithmic
   bounds for Roth's theorem via almost-periodicity", arXiv:1810.12791,
   https://arxiv.org/abs/1810.12791, DOI: https://doi.org/10.19086/da.7884. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.AssociatedStirling
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $2$-Associated Stirling Binomial Recurrence and Moment-Bounding Polynomials

Formalizes the combinatorial core of Appendix B of Thomas F. Bloom and Olof Sisask,
*"Logarithmic bounds for Roth's theorem via almost-periodicity"* (`arXiv:1810.12791`,
Discrete Analysis 2019:4): the binomial recurrence for $2$-associated Stirling numbers of the
second kind (`stirlingSecondAssoc2_eq_sum_choose`) and the moment-bounding polynomial sequence
$\nu_r(x)$ (`binomMomentBoundPoly`), including its explicit Stirling expansion, degree,
vanishing constant term, and uniform upper bound for $\nu_{2m}(x)$.

## Main declarations

- `Papers.arxiv_1810_12791.stirlingSecondAssoc2_eq_sum_choose`: binomial recurrence for
  `Nat.stirlingSecondAssoc2`.
- `Papers.arxiv_1810_12791.binomMomentBoundPoly`,
  `Papers.arxiv_1810_12791.binomMomentBoundPoly_eq_sum_stirlingSecondAssoc2`,
  `Papers.arxiv_1810_12791.eval_binomMomentBoundPoly_eq_sum`,
  `Papers.arxiv_1810_12791.degree_binomMomentBoundPoly`,
  `Papers.arxiv_1810_12791.natDegree_binomMomentBoundPoly`,
  `Papers.arxiv_1810_12791.coeff_binomMomentBoundPoly_zero_of_pos`,
  `Papers.arxiv_1810_12791.eval_binomMomentBoundPoly_two_mul_le`.

## Source correspondence

Source: `bloomsisask2019.tex` (`arXiv:1810.12791`, Appendix B):
- Lemma B.5 (`\label{lemma:stir2rec}`, lines 793–799): `stirlingSecondAssoc2_eq_sum_choose`.
- Proposition B.4 (`\label{prop:nuformula}`, lines 785–803): `binomMomentBoundPoly`,
  `binomMomentBoundPoly_eq_sum_stirlingSecondAssoc2`, `eval_binomMomentBoundPoly_eq_sum`,
  `degree_binomMomentBoundPoly`, `natDegree_binomMomentBoundPoly`,
  `coeff_binomMomentBoundPoly_zero_of_pos`.
- Proposition B.6 (`\label{prop:nubound}`, lines 808–820): `eval_binomMomentBoundPoly_two_mul_le`.

## Formalization notes

None.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_1810_12791

/-! ### Binomial recurrence for $2$-associated Stirling numbers of the second kind -/

private def assoc2ChooseSum (r k : ℕ) : ℕ :=
  ∑ j ∈ range (r - 1), (r - 1).choose j * Nat.stirlingSecondAssoc2 j (k - 1)

private lemma stirlingSecondAssoc2_add_two_one :
    ∀ n : ℕ, Nat.stirlingSecondAssoc2 (n + 2) 1 = 1
  | 0 => by simp
  | m + 1 => by
    rw [Nat.stirlingSecondAssoc2_add_two_succ, stirlingSecondAssoc2_add_two_one m,
      Nat.stirlingSecondAssoc2_succ_zero]
    simp

private lemma assoc2ChooseSum_add_two_one (n : ℕ) : assoc2ChooseSum (n + 2) 1 = 1 := by
  simp only [assoc2ChooseSum, show n + 2 - 1 = n + 1 by omega, Nat.sub_self]
  rw [Finset.sum_range_succ' _ n]
  simp

private lemma assoc2ChooseSum_add_two_eq_sum_add_two (m k' : ℕ) :
    assoc2ChooseSum (m + 2) (k' + 2) + Nat.stirlingSecondAssoc2 (m + 1) (k' + 1) =
      ∑ t ∈ range m, (m + 1).choose (t + 2) * Nat.stirlingSecondAssoc2 (t + 2) (k' + 1) := by
  cases m with
  | zero => simp [assoc2ChooseSum]
  | succ u =>
    simp only [assoc2ChooseSum, show u + 3 - 1 = u + 2 by omega, show k' + 2 - 1 = k' + 1 by omega]
    rw [Finset.sum_range_succ' _ (u + 1), Nat.stirlingSecondAssoc2_zero_succ, mul_zero, add_zero,
      Finset.sum_range_succ' _ u, Nat.stirlingSecondAssoc2_one_succ, mul_zero, add_zero,
      Finset.sum_range_succ _ u, Nat.choose_self, one_mul]

section

local notation "S₂" => Nat.stirlingSecondAssoc2

private lemma assoc2ChooseSum_add_three_add_two (m k' : ℕ) :
    assoc2ChooseSum (m + 3) (k' + 2) =
      (assoc2ChooseSum (m + 2) (k' + 2) + S₂ (m + 1) (k' + 1)) +
        (k' + 1) * assoc2ChooseSum (m + 2) (k' + 2) +
        (m + 1) * assoc2ChooseSum (m + 1) (k' + 1) := by
  have hstart : assoc2ChooseSum (m + 3) (k' + 2) =
      ∑ t ∈ range m, (m + 2).choose (t + 2) * S₂ (t + 2) (k' + 1) := by
    simp only [assoc2ChooseSum, show m + 3 - 1 = m + 2 by omega, show k' + 2 - 1 = k' + 1 by omega]
    rw [Finset.sum_range_succ' _ (m + 1), Nat.stirlingSecondAssoc2_zero_succ, mul_zero, add_zero,
      Finset.sum_range_succ' _ m, Nat.stirlingSecondAssoc2_one_succ, mul_zero, add_zero]
  have hsplit : ∑ t ∈ range m, (m + 2).choose (t + 2) * S₂ (t + 2) (k' + 1) =
      (∑ t ∈ range m, (m + 1).choose (t + 2) * S₂ (t + 2) (k' + 1)) +
        ∑ t ∈ range m, (m + 1).choose (t + 1) * S₂ (t + 2) (k' + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [Nat.choose_succ_succ (m + 1) (t + 1)]; ring
  have hterm : ∀ t ∈ range m, (m + 1).choose (t + 1) * S₂ (t + 2) (k' + 1) =
      (k' + 1) * ((m + 1).choose (t + 1) * S₂ (t + 1) (k' + 1)) +
        (m + 1) * (m.choose t * S₂ t k') := fun t _ ↦ by
    rw [Nat.stirlingSecondAssoc2_add_two_succ]
    linarith [congrArg (· * S₂ t k') (Nat.add_one_mul_choose_eq m t)]
  have ha : ∑ t ∈ range m, (m + 1).choose (t + 1) * S₂ (t + 1) (k' + 1) =
      assoc2ChooseSum (m + 2) (k' + 2) := by
    simp only [assoc2ChooseSum, show m + 2 - 1 = m + 1 by omega, show k' + 2 - 1 = k' + 1 by omega]
    rw [Finset.sum_range_succ' _ m, Nat.stirlingSecondAssoc2_zero_succ, mul_zero, add_zero]
  rw [hstart, hsplit, ← assoc2ChooseSum_add_two_eq_sum_add_two m k', Finset.sum_congr rfl hterm,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha]
  simp only [assoc2ChooseSum, show m + 1 - 1 = m by omega, show k' + 1 - 1 = k' by omega]
  ring

end

/-- Binomial recurrence for $2$-associated Stirling numbers of the second kind: for every
$r \in \mathbb{N}$ and $k \ge 1$, $S_2(r, k) = \sum_{j=0}^{r-2} \binom{r - 1}{j} S_2(j, k - 1)$. -/
theorem stirlingSecondAssoc2_eq_sum_choose {r k : ℕ} (hk : 1 ≤ k) :
    Nat.stirlingSecondAssoc2 r k =
      ∑ j ∈ Finset.range (r - 1), (r - 1).choose j * Nat.stirlingSecondAssoc2 j (k - 1) := by
  change Nat.stirlingSecondAssoc2 r k = assoc2ChooseSum r k
  induction r using Nat.strong_induction_on generalizing k with
  | ind r ih =>
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
    match r with
    | 0 | 1 => simp [assoc2ChooseSum]
    | 2 =>
      cases d with
      | zero => rw [stirlingSecondAssoc2_add_two_one 0, assoc2ChooseSum_add_two_one 0]
      | succ k' => simp [assoc2ChooseSum]
    | m + 3 =>
      cases d with
      | zero => rw [stirlingSecondAssoc2_add_two_one (m + 1), assoc2ChooseSum_add_two_one (m + 1)]
      | succ k' =>
        rw [assoc2ChooseSum_add_three_add_two m k',
          ← ih (m + 2) (by omega) (by omega : 1 ≤ k' + 2),
          ← ih (m + 1) (by omega) (by omega : 1 ≤ k' + 1),
          show m + 3 = (m + 1) + 2 by omega, Nat.stirlingSecondAssoc2_add_two_succ]
        ring

private lemma factorial_mul_stirlingSecondAssoc2_le_pow (n k : ℕ) :
    k.factorial * Nat.stirlingSecondAssoc2 n k ≤ k ^ n := by
  refine (Nat.mul_le_mul_left _ (Nat.stirlingSecondAssoc2_le_stirlingSecond n k)).trans ?_
  by_cases hkn : k ≤ n
  · rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k n, mul_comm, ← Nat.descFactorial_self k]
    exact Finset.single_le_sum (f := fun j ↦ Nat.stirlingSecond n j * k.descFactorial j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k), mul_zero]
    exact Nat.zero_le _

/-! ### Bounding polynomials $\nu_r$ for binomial central moments -/

/-- Recursive polynomial sequence $\nu_r \in \mathbb{R}[X]$ bounding the central moments of the
binomial distribution: $\nu_0 = 1$, $\nu_1 = 0$, and
$\nu_{r + 2} = X \sum_{j=0}^{r} \binom{r + 1}{j} \nu_j$. -/
noncomputable def binomMomentBoundPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => 0
  | r + 2 => Polynomial.X *
      ∑ j ∈ (Finset.range (r + 1)).attach, ((r + 1).choose j.1 : ℝ) • binomMomentBoundPoly j.1
termination_by r => r
decreasing_by have := Finset.mem_range.mp j.2; omega

@[simp, grind =] theorem binomMomentBoundPoly_zero : binomMomentBoundPoly 0 = 1 := by
  rw [binomMomentBoundPoly]

@[simp, grind =] theorem binomMomentBoundPoly_one : binomMomentBoundPoly 1 = 0 := by
  rw [binomMomentBoundPoly]

@[simp, grind =] theorem binomMomentBoundPoly_add_two (r : ℕ) :
    binomMomentBoundPoly (r + 2) = Polynomial.X *
      ∑ j ∈ Finset.range (r + 1), ((r + 1).choose j : ℝ) • binomMomentBoundPoly j := by
  conv_lhs => rw [binomMomentBoundPoly]
  rw [Finset.sum_attach (Finset.range (r + 1))
    (fun j ↦ ((r + 1).choose j : ℝ) • binomMomentBoundPoly j)]

/-- Pattern-matching characterization of `binomMomentBoundPoly`. -/
theorem binomMomentBoundPoly_def (r : ℕ) : binomMomentBoundPoly r =
    match r with
    | 0 => 1
    | 1 => 0
    | r + 2 => Polynomial.X *
        ∑ j ∈ Finset.range (r + 1), ((r + 1).choose j : ℝ) • binomMomentBoundPoly j := by
  rcases r with _ | _ | r <;> simp

theorem eval_binomMomentBoundPoly_zero (x : ℝ) :
    (binomMomentBoundPoly 0).eval x = 1 := by simp

theorem eval_binomMomentBoundPoly_one (x : ℝ) :
    (binomMomentBoundPoly 1).eval x = 0 := by simp

theorem eval_binomMomentBoundPoly_add_two (r : ℕ) (x : ℝ) :
    (binomMomentBoundPoly (r + 2)).eval x =
      x * ∑ j ∈ Finset.range (r + 1),
        ((r + 1).choose j : ℝ) * (binomMomentBoundPoly j).eval x := by
  simp [Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul]

/-- Explicit expansion of $\nu_r$ in terms of $2$-associated Stirling numbers of the second kind:
$\nu_r = \sum_{k=0}^{r} S_2(r, k) X^k$ for all $r \in \mathbb{N}$. -/
theorem binomMomentBoundPoly_eq_sum_stirlingSecondAssoc2 (r : ℕ) :
    binomMomentBoundPoly r =
      ∑ k ∈ Finset.range (r + 1), (Nat.stirlingSecondAssoc2 r k : ℝ) • Polynomial.X ^ k := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | n
    · simp
    · simp [Finset.sum_range_succ]
    · rw [binomMomentBoundPoly_add_two]
      have hinner : ∀ j ∈ range (n + 1), ((n + 1).choose j : ℝ) • binomMomentBoundPoly j =
          ∑ k ∈ range (n + 2),
            (((n + 1).choose j * Nat.stirlingSecondAssoc2 j k : ℕ) : ℝ) • Polynomial.X ^ k := by
        intro j hj; have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [ih j (by omega), Finset.smul_sum,
          Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ n + 2)) fun k _ hkj ↦ by
            simp only [Finset.mem_range, not_lt] at hkj
            rw [Nat.stirlingSecondAssoc2_eq_zero_of_lt_two_mul (by omega : j < 2 * k),
              Nat.cast_zero, zero_smul, smul_zero]]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, Nat.cast_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]; symm
      rw [Finset.sum_range_succ' _ (n + 2), Nat.stirlingSecondAssoc2_succ_zero, Nat.cast_zero,
        zero_smul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [stirlingSecondAssoc2_eq_sum_choose (Nat.succ_pos k), show n + 2 - 1 = n + 1 by omega,
        Nat.succ_sub_one, Nat.cast_sum, Finset.sum_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul_comm, ← pow_succ']

/-- The $k$-th coefficient of `binomMomentBoundPoly r` equals $S_2(r, k)$ for all $r, k$. -/
theorem coeff_binomMomentBoundPoly (r k : ℕ) :
    (binomMomentBoundPoly r).coeff k = Nat.stirlingSecondAssoc2 r k := by
  rw [binomMomentBoundPoly_eq_sum_stirlingSecondAssoc2, Polynomial.finsetSum_coeff]
  simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hkr
  · rfl
  · symm; exact_mod_cast Nat.stirlingSecondAssoc2_eq_zero_of_lt_two_mul (by omega : r < 2 * k)

/-- For $r \ge 1$, the bounding polynomial $\nu_r$ has zero constant term. -/
theorem coeff_binomMomentBoundPoly_zero_of_pos {r : ℕ} (hr : 1 ≤ r) :
    (binomMomentBoundPoly r).coeff 0 = 0 := by
  rw [coeff_binomMomentBoundPoly, show r = (r - 1) + 1 by omega, Nat.stirlingSecondAssoc2_succ_zero,
    Nat.cast_zero]

/-- Evaluation of $\nu_r(x)$ truncated to $0 \le k \le \lfloor r / 2 \rfloor$:
$\nu_r(x) = \sum_{k=0}^{\lfloor r / 2 \rfloor} S_2(r, k) x^k$. -/
theorem eval_binomMomentBoundPoly_eq_sum (r : ℕ) (x : ℝ) :
    (binomMomentBoundPoly r).eval x =
      ∑ k ∈ Finset.range (r / 2 + 1), (Nat.stirlingSecondAssoc2 r k : ℝ) * x ^ k := by
  rw [binomMomentBoundPoly_eq_sum_stirlingSecondAssoc2, Polynomial.eval_finsetSum]
  simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]; symm
  refine Finset.sum_subset (Finset.range_mono (by omega : r / 2 + 1 ≤ r + 1)) fun k _ hk ↦ ?_
  simp only [Finset.mem_range, not_lt] at hk
  rw [Nat.stirlingSecondAssoc2_eq_zero_of_lt_two_mul (by omega : r < 2 * k), Nat.cast_zero,
    zero_mul]

/-- For every $r \ne 1$, the polynomial $\nu_r$ has degree $\lfloor r / 2 \rfloor$. -/
theorem degree_binomMomentBoundPoly {r : ℕ} (hr : r ≠ 1) :
    (binomMomentBoundPoly r).degree = (r / 2 : ℕ) := by
  refine le_antisymm ?_ (Polynomial.le_degree_of_ne_zero ?_)
  · rw [Polynomial.degree_le_iff_coeff_zero]; intro k hk
    have hkr : r / 2 < k := WithBot.coe_lt_coe.mp hk
    rw [coeff_binomMomentBoundPoly,
      Nat.stirlingSecondAssoc2_eq_zero_of_lt_two_mul (by omega : r < 2 * k), Nat.cast_zero]
  · rw [coeff_binomMomentBoundPoly]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · exact Nat.cast_ne_zero.mpr
        (Nat.stirlingSecondAssoc2_pos (by omega : 1 ≤ r / 2) (by omega : 2 * (r / 2) ≤ r)).ne'

/-- For every $r \in \mathbb{N}$, the `natDegree` of $\nu_r$ equals $\lfloor r / 2 \rfloor$. -/
theorem natDegree_binomMomentBoundPoly (r : ℕ) :
    (binomMomentBoundPoly r).natDegree = r / 2 := by
  by_cases hr : r = 1
  · subst hr; simp
  · exact Polynomial.natDegree_eq_of_degree_eq_some (degree_binomMomentBoundPoly hr)

private lemma pow_self_le_exp_sub_one_mul_factorial {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ k ≤ Real.exp ((k : ℝ) - 1) * (k.factorial : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1k : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (k : ℝ))]
    have hstep : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 :=
      (pow_le_pow_left₀ (by positivity) h1k k).trans_eq <| by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
    have hk1 : ((k + 1 : ℕ) : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) := by
      rw [show ((k + 1 : ℕ) : ℝ) ^ k = (1 + 1 / (k : ℝ)) ^ k * (k : ℝ) ^ k by
        rw [← mul_pow]; congr 1; push_cast; field_simp]
      refine (mul_le_mul hstep ih (by positivity) (by positivity)).trans_eq ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [pow_succ', Nat.factorial_succ]
    refine (mul_le_mul_of_nonneg_left hk1 (by positivity)).trans_eq ?_; push_cast; ring_nf

private lemma stirlingSecondAssoc2_two_mul_term_le {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    {x : ℝ} (hx : 0 ≤ x) : (Nat.stirlingSecondAssoc2 (2 * m) k : ℝ) * x ^ k ≤
      Real.exp (-1) * (m : ℝ) ^ (2 * m) *
        max ((x * Real.exp 1 / (m : ℝ)) ^ m) (x * Real.exp 1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_fac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hst : (Nat.stirlingSecondAssoc2 (2 * m) k : ℝ) ≤
      Real.exp ((k : ℝ) - 1) * (k : ℝ) ^ (2 * m - k) := by
    refine le_of_mul_le_mul_left ?_ hk_fac_pos
    have hnat : (k.factorial : ℝ) * (Nat.stirlingSecondAssoc2 (2 * m) k : ℝ) ≤
        (k : ℝ) ^ (2 * m) := by exact_mod_cast factorial_mul_stirlingSecondAssoc2_le_pow _ _
    rw [show (k : ℝ) ^ (2 * m) = (k : ℝ) ^ k * (k : ℝ) ^ (2 * m - k) by
      rw [← pow_add, show k + (2 * m - k) = 2 * m by omega]] at hnat
    exact hnat.trans <| (mul_le_mul_of_nonneg_right (pow_self_le_exp_sub_one_mul_factorial hk1)
      (by positivity)).trans_eq (by ring)
  set u : ℝ := x * Real.exp 1 / (m : ℝ)
  have hu_max : u ^ k ≤ max (u ^ m) u := by
    rcases le_total u 1 with hu1 | hu1
    · exact (pow_le_pow_of_le_one (by positivity) hu1 hk1).trans ((pow_one u).trans_le (by simp))
    · exact (pow_le_pow_right₀ hu1 hkm).trans (le_max_left _ _)
  refine (mul_le_mul_of_nonneg_right hst (pow_nonneg hx k)).trans
    ((by gcongr : _ ≤ (Real.exp ((k : ℝ) - 1) * (m : ℝ) ^ (2 * m - k)) * x ^ k).trans ?_)
  rw [show Real.exp ((k : ℝ) - 1) * (m : ℝ) ^ (2 * m - k) * x ^ k =
      Real.exp (-1) * (m : ℝ) ^ (2 * m) * u ^ k by
    dsimp [u]
    rw [show (m : ℝ) ^ (2 * m) = (m : ℝ) ^ (2 * m - k) * (m : ℝ) ^ k by
        rw [← pow_add, show 2 * m - k + k = 2 * m by omega],
      show Real.exp ((k : ℝ) - 1) = Real.exp (-1) * (Real.exp 1) ^ k by
        rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]; congr 1; ring,
      div_pow, mul_pow]; field_simp]
  exact mul_le_mul_of_nonneg_left hu_max (by positivity)

/-- Uniform upper bound on $\nu_{2m}$: for $m \ge 1$ and $x \ge 0$,
$\nu_{2m}(x) \le m \max\bigl(e^{m - 1} (m x)^m,\, m^{2m - 1} x\bigr)$. -/
theorem eval_binomMomentBoundPoly_two_mul_le {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    (binomMomentBoundPoly (2 * m)).eval x ≤
      (m : ℝ) * max (Real.exp ((m : ℝ) - 1) * ((m : ℝ) * x) ^ m) ((m : ℝ) ^ (2 * m - 1) * x) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [eval_binomMomentBoundPoly_eq_sum, Nat.mul_div_right m (by decide : 0 < 2),
    Finset.sum_range_succ' _ m, show 2 * m = (2 * m - 1) + 1 by omega,
    Nat.stirlingSecondAssoc2_succ_zero, ← show 2 * m = (2 * m - 1) + 1 by omega]
  simp only [Nat.cast_zero, pow_zero, mul_one, add_zero]
  set C : ℝ := Real.exp (-1) * (m : ℝ) ^ (2 * m)
  set u : ℝ := x * Real.exp 1 / (m : ℝ)
  have hsum := Finset.sum_le_sum fun j (hj : j ∈ range m) ↦
    stirlingSecondAssoc2_two_mul_term_le (Nat.succ_pos j) (Finset.mem_range.mp hj) hx
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  refine hsum.trans ?_; rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ C)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hb1 : C * u ^ m = Real.exp ((m : ℝ) - 1) * ((m : ℝ) * x) ^ m := by
    dsimp [C, u]
    rw [show (m : ℝ) ^ (2 * m) = (m : ℝ) ^ m * (m : ℝ) ^ m by rw [← pow_add, two_mul],
      div_pow, mul_pow, mul_pow, ← show Real.exp (-1) * (Real.exp 1) ^ m = Real.exp ((m : ℝ) - 1) by
        rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]; congr 1; ring]; field_simp
  have hb2 : C * u = (m : ℝ) ^ (2 * m - 1) * x := by
    dsimp [C, u]
    have hexp1 : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [show (m : ℝ) ^ (2 * m) = (m : ℝ) ^ (2 * m - 1) * (m : ℝ) by
      rw [← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega]]
    calc Real.exp (-1) * ((m : ℝ) ^ (2 * m - 1) * (m : ℝ)) * (x * Real.exp 1 / (m : ℝ))
        = (Real.exp (-1) * Real.exp 1) * ((m : ℝ) ^ (2 * m - 1) * x) := by field_simp
      _ = (m : ℝ) ^ (2 * m - 1) * x := by rw [hexp1, one_mul]
  rw [hb1, hb2]

end Papers.arxiv_1810_12791
