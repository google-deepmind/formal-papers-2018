/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Mabud Ali Sarkar, "On
   convergence and rational summation of power series in p-adic field", arXiv:1809.07705 (v9),
   https://arxiv.org/abs/1809.07705. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial
public import TauCeti.NumberTheory.Padics.Factorial
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Foundations, $p$-adic Valuation, and Binomial Power Series

This module formalizes Sections 2 and 3 together with the foundational power-series and
binomial-coefficient results of Section 4 (Lemmas 4.1, 4.2, 4.4, 4.5 and Theorem 4.3) of
Absos Ali Shaikh and Mabud Ali Sarkar, *On convergence and rational summation of power series in
p-adic field* (`arXiv:1809.07705v9`).

## Main declarations

* `usualAbsRat`, `padicAbsRat`: the Archimedean and $p$-adic absolute values on $\mathbb{Q}$
  (Definitions 2.1 and 2.2), together with Example 2.1 numerical verifications, the ultrametric
  inequality, boundedness of integers, and non-orderedness of $\mathbb{Q}_p$.
* `padicAbsRat_eq_zpow_neg_padicValRat`, `example_3_1`: the $p$-adic valuation
  $\mathrm{ord}_p$ (`padicValRat`), its relation $|x|_p = p^{-\mathrm{ord}_p(x)}$,
  Example 3.1, and the ultrametric series convergence criterion in $\mathbb{Q}_p$.
* `genBinomialSeries`: the generalized binomial power series
  $\sum_{n=0}^{\infty} \binom{b}{n} X^n$ (`PowerSeries.binomialSeries`), with initial disc bounds
  for $|b|_p > 1$ and $|b|_p \le 1$.
* `lemma_4_1_summable_of_padicInt_powerSeries`: every $f \in \mathbb{Z}_p\llbracket X \rrbracket$
  converges on the open unit disc $D(1^-)$ in $\mathbb{Q}_p$ (Lemma 4.1).
* `lemma_4_2_choose_mem_padicInt`, `padicIntBinomialSeries`: for $b \in \mathbb{Z}_p$,
  $\binom{b}{n} \in \mathbb{Z}_p$ for all $n \in \mathbb{N}$ (Lemma 4.2).
* `thm_4_3_real_radius_eq_one`, `thm_4_3_padic_radius_eq_one`, `thm_4_3_common_convergence_set`:
  equal real and $p$-adic radii of convergence $1$ for
  $b \in \mathbb{Q} \cap (\mathbb{Z}_p \setminus \mathbb{Z})$ and characterization of rational
  points inside the common open unit disc (Theorem 4.3).
* `lemma_4_4_powerSeries_eq_of_eqOn_ball`, `lemma_4_4_subst_congr`: formal power series
  uniqueness from analytic agreement near $0$ and preservation under substitution (Lemma 4.4).
* `lemma_4_5_norm_pow_sub_one_lt_one_iff`: congruence criterion $u^N \equiv v^N \pmod p \iff
  |(u/v)^N - 1|_p < 1$ (Lemma 4.5).

## Source correspondence

* `main.tex` (Section 2, lines 64–105): Definitions 2.1–2.2,
  Example 2.1, ultrametric and non-ordered properties of $\mathbb{Q}_p$.
* `main.tex` (Section 3, lines 106–129): $p$-adic valuation,
  Example 3.1, non-Archimedean series convergence criterion.
* `main.tex` (Section 4, lines 133–184): Disc bounds for
  $B(b, p, X)$, Lemma 4.1, Lemma 4.2, Theorem 4.3, Lemma 4.4, Lemma 4.5.
-/

@[expose] public section

open Filter Topology
open scoped Nat

namespace Papers.arxiv_1809_07705

private lemma padicInt_norm_le_zpow_iff_pow_dvd {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (n : ℕ) :
    ‖x‖ ≤ (p : ℝ) ^ (-(n : ℤ)) ↔ ((p : ℤ_[p]) ^ n) ∣ x := by
  have hp_norm : ‖(p : ℤ_[p]) ^ n‖ = (p : ℝ) ^ (-(n : ℤ)) := by
    rw [norm_pow, PadicInt.norm_p, zpow_neg, zpow_natCast, inv_pow]
  refine ⟨fun h ↦ PadicInt.dvd_of_norm_le (h.trans_eq hp_norm.symm), ?_⟩
  rintro ⟨y, rfl⟩
  rw [norm_mul, hp_norm]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)

private lemma choose_mul_pow_add_modEq {p : ℕ} [hp : Fact p.Prime] (k d r : ℕ) (hr : r < p ^ k) :
    Nat.choose (d * p ^ k + r) (p ^ k) ≡ d [MOD p] := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero] at hr ⊢
    have hr0 : r = 0 := by omega
    subst hr0
    simp [Nat.ModEq.refl]
  | succ k ih =>
    have hp_pos : 0 < p := hp.out.pos
    have hstep := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
      (n := d * p ^ (k + 1) + r) (k := p ^ (k + 1))
    have hmod_n : (d * p ^ (k + 1) + r) % p = r % p := by
      rw [pow_succ, ← mul_assoc, mul_comm _ p, Nat.mul_add_mod_self_left]
    have hmod_k : p ^ (k + 1) % p = 0 := by
      rw [pow_succ]
      exact Nat.mul_mod_left _ _
    have hdiv_n : (d * p ^ (k + 1) + r) / p = d * p ^ k + r / p := by
      rw [pow_succ, ← mul_assoc, mul_comm _ p, Nat.mul_add_div hp_pos]
    have hdiv_k : p ^ (k + 1) / p = p ^ k := by
      rw [pow_succ]
      exact Nat.mul_div_left _ hp_pos
    rw [hmod_n, hmod_k, hdiv_n, hdiv_k, Nat.choose_zero_right, one_mul] at hstep
    have hr' : r / p < p ^ k := by
      rw [Nat.div_lt_iff_lt_mul hp_pos, ← pow_succ]
      exact hr
    exact hstep.trans (ih (r / p) hr')

/-! ### Section 2: Usual and $p$-adic absolute values on $\mathbb{Q}$ -/

/-- Definition 2.1: the usual Archimedean absolute value on $\mathbb{Q}$, implemented via the
canonical real embedding `Rat.cast : ℚ → ℝ`. -/
def usualAbsRat (x : ℚ) : ℝ :=
  |(x : ℝ)|

/-- Definitional unfolding of `usualAbsRat`. -/
theorem usualAbsRat_def (x : ℚ) : usualAbsRat x = |(x : ℝ)| := rfl

/-- Piecewise sign formula of Definition 2.1: `|x| = x` for `0 ≤ x` and `-x` for `x < 0`. -/
theorem usualAbsRat_eq_ite (x : ℚ) :
    usualAbsRat x = if 0 ≤ x then (x : ℝ) else -(x : ℝ) := by
  rw [usualAbsRat_def]
  split_ifs with hx
  · exact abs_of_nonneg (Rat.cast_nonneg.mpr hx)
  · push Not at hx
    have hx' : (x : ℝ) < 0 := by exact_mod_cast hx
    exact abs_of_neg hx'

/-- Property (i) of Definition 2.1: `|x| = 0` if and only if `x = 0`. -/
@[simp]
theorem usualAbsRat_eq_zero_iff (x : ℚ) : usualAbsRat x = 0 ↔ x = 0 := by
  simp [usualAbsRat_def]

/-- Property (ii) of Definition 2.1: multiplicativity `|x * y| = |x| * |y|`. -/
theorem usualAbsRat_mul (x y : ℚ) : usualAbsRat (x * y) = usualAbsRat x * usualAbsRat y := by
  simp [usualAbsRat_def, abs_mul]

/-- Property (iii) of Definition 2.1: the triangle inequality `|x + y| ≤ |x| + |y|`. -/
theorem usualAbsRat_add_le (x y : ℚ) : usualAbsRat (x + y) ≤ usualAbsRat x + usualAbsRat y := by
  simpa [usualAbsRat_def] using abs_add_le (x : ℝ) (y : ℝ)

/-- Definition 2.2: the $p$-adic absolute value on $\mathbb{Q}$ for a prime $p$, given by
Mathlib's canonical `Rat.AbsoluteValue.padic p` (equivalently `(padicNorm p x : ℝ)` and
`‖(x : ℚ_[p])‖`). -/
noncomputable def padicAbsRat (p : ℕ) [Fact p.Prime] (x : ℚ) : ℝ :=
  Rat.AbsoluteValue.padic p x

/-- Definitional unfolding of `padicAbsRat`. -/
theorem padicAbsRat_def (p : ℕ) [Fact p.Prime] (x : ℚ) :
    padicAbsRat p x = Rat.AbsoluteValue.padic p x := rfl

/-- Agreement of `padicAbsRat p x` with the norm in the $p$-adic completion `ℚ_[p]`. -/
theorem padicAbsRat_eq_norm_padic (p : ℕ) [Fact p.Prime] (x : ℚ) :
    padicAbsRat p x = ‖(x : ℚ_[p])‖ := by
  rw [padicAbsRat_def, Rat.AbsoluteValue.padic_eq_padicNorm, Padic.eq_padicNorm]

/-- Explicit prime-power representation formula from Definition 2.2: if $x = p^n (a / b)$ with
$b \neq 0$ and $p \nmid a, b$, then $|x|_p = p^{-n}$. -/
theorem padicAbsRat_prime_pow_mul_div (p : ℕ) [hp : Fact p.Prime] (n : ℤ) {a b : ℤ}
    (hb0 : b ≠ 0) (ha : ¬(p : ℤ) ∣ a) (hb : ¬(p : ℤ) ∣ b) :
    padicAbsRat p ((p : ℚ) ^ n * ((a : ℚ) / (b : ℚ))) = (p : ℝ) ^ (-n) := by
  have ha1 : ‖(a : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.coe_intCast, ← PadicInt.norm_def]
    exact PadicInt.isUnit_iff.mp (PadicInt.isUnit_intCast_iff.mpr ha)
  have hb1 : ‖(b : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.coe_intCast, ← PadicInt.norm_def]
    exact PadicInt.isUnit_iff.mp (PadicInt.isUnit_intCast_iff.mpr hb)
  have _ := hb0
  rw [padicAbsRat_eq_norm_padic, Rat.cast_mul, Rat.cast_zpow, Rat.cast_natCast, Rat.cast_div,
    Rat.cast_intCast, Rat.cast_intCast, norm_mul, norm_div, norm_zpow, Padic.norm_p,
    ha1, hb1, div_one, mul_one, inv_zpow, zpow_neg]

/-- Value group of `padicAbsRat p`: every value lies in `{p ^ n : n : ℤ} ∪ {0}`. -/
theorem padicAbsRat_mem_range_zpow_or_zero (p : ℕ) [hp : Fact p.Prime] (x : ℚ) :
    padicAbsRat p x ∈ Set.range (fun n : ℤ ↦ (p : ℝ) ^ n) ∪ {0} := by
  rw [padicAbsRat_eq_norm_padic]
  rcases eq_or_ne (x : ℚ_[p]) 0 with hx | hx
  · simp [hx]
  · left
    obtain ⟨u, hxu⟩ := Padic.exists_eq_zpow_valuation_mul hx
    refine ⟨-(x : ℚ_[p]).valuation, ?_⟩
    dsimp only
    have hu : ‖(u : ℚ_[p])‖ = 1 := by
      rw [← PadicInt.norm_def]
      exact PadicInt.isUnit_iff.mp u.isUnit
    calc
      (p : ℝ) ^ (-(x : ℚ_[p]).valuation)
          = ((p : ℝ)⁻¹) ^ (x : ℚ_[p]).valuation * 1 := by rw [mul_one, inv_zpow, zpow_neg]
      _ = ‖(p : ℚ_[p])‖ ^ (x : ℚ_[p]).valuation * ‖(u : ℚ_[p])‖ := by rw [hu, Padic.norm_p]
      _ = ‖(p : ℚ_[p]) ^ (x : ℚ_[p]).valuation * (u : ℚ_[p])‖ := by rw [norm_mul, norm_zpow]
      _ = ‖(x : ℚ_[p])‖ := by rw [← hxu]

/-- Property (i) of the $p$-adic absolute value: `|x|_p = 0` iff `x = 0`. -/
@[simp]
theorem padicAbsRat_eq_zero_iff (p : ℕ) [Fact p.Prime] (x : ℚ) :
    padicAbsRat p x = 0 ↔ x = 0 :=
  (Rat.AbsoluteValue.padic p).eq_zero

/-- Property (ii) of the $p$-adic absolute value: multiplicativity `|x * y|_p = |x|_p * |y|_p`. -/
theorem padicAbsRat_mul (p : ℕ) [Fact p.Prime] (x y : ℚ) :
    padicAbsRat p (x * y) = padicAbsRat p x * padicAbsRat p y :=
  (Rat.AbsoluteValue.padic p).map_mul x y

/-- Property (iii) of the $p$-adic absolute value: strong (ultrametric) triangle inequality. -/
theorem padicAbsRat_add_le_max (p : ℕ) [Fact p.Prime] (x y : ℚ) :
    padicAbsRat p (x + y) ≤ max (padicAbsRat p x) (padicAbsRat p y) := by
  simpa only [padicAbsRat_eq_norm_padic, Rat.cast_add] using
    IsUltrametricDist.norm_add_le_max (x : ℚ_[p]) (y : ℚ_[p])

/-- Non-Archimedean bound on integers: `|(n : ℚ)|_p ≤ 1` for every `n : ℤ`. -/
theorem padicAbsRat_intCast_le_one (p : ℕ) [Fact p.Prime] (n : ℤ) :
    padicAbsRat p n ≤ 1 := by
  rw [padicAbsRat_eq_norm_padic, Rat.cast_intCast]
  exact Padic.norm_int_le_one n

/-- Example 2.1 and ultrametric distance comparison from Section 2:
`|25|_5 = 1/25`, `|100|_2 = 1/4`, `|196/5|_7 = 1/49`, and `|6879 - 4|_5 < |5 - 4|_5`. -/
theorem example_2_1 :
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    padicAbsRat 5 25 = 1 / 25 ∧
    padicAbsRat 2 100 = 1 / 4 ∧
    padicAbsRat 7 (196 / 5) = 1 / 49 ∧
    padicAbsRat 5 (6879 - 4) < padicAbsRat 5 (5 - 4) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := padicAbsRat_prime_pow_mul_div 5 2 (a := 1) (b := 1)
      (by decide) (by decide) (by decide)
    norm_num at h ⊢
    exact h
  · have h := padicAbsRat_prime_pow_mul_div 2 2 (a := 25) (b := 1)
      (by decide) (by decide) (by decide)
    norm_num at h ⊢
    exact h
  · have h := padicAbsRat_prime_pow_mul_div 7 2 (a := 4) (b := 5)
      (by decide) (by decide) (by decide)
    norm_num at h ⊢
    exact h
  · have h1 := padicAbsRat_prime_pow_mul_div 5 4 (a := 11) (b := 1)
      (by decide) (by decide) (by decide)
    have h2 := padicAbsRat_prime_pow_mul_div 5 0 (a := 1) (b := 1)
      (by decide) (by decide) (by decide)
    norm_num at h1 h2 ⊢
    linarith

/-- Non-orderedness of $\mathbb{Q}_p$ (Section 2): `-7` is a square in `ℚ_[2]`, hence `ℚ_[2]` admits
no `LinearOrder` compatible with `IsStrictOrderedRing` (in which every nonzero square is
positive). -/
theorem isSquare_neg_seven_padicTwo :
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    IsSquare (-7 : ℚ_[2]) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let F : Polynomial ℤ_[2] := Polynomial.X ^ 2 + Polynomial.C 7
  have hnorm : ‖F.eval 1‖ < ‖F.derivative.eval 1‖ ^ 2 := by
    have heval : F.eval (1 : ℤ_[2]) = (8 : ℤ_[2]) := by
      simp only [F, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, one_pow]
      norm_num
    have hder : F.derivative.eval (1 : ℤ_[2]) = (2 : ℤ_[2]) := by
      simp only [F, Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C,
        Polynomial.eval_mul, Polynomial.eval_X, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one,
        pow_one, mul_one]
      norm_num
    rw [heval, hder]
    have h8 : ‖(8 : ℤ_[2])‖ = (2 : ℝ) ^ (-3 : ℤ) := by
      rw [show (8 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 3 by norm_num, norm_pow, PadicInt.norm_p]
      norm_num
    have h2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ) ^ (-1 : ℤ) := by
      rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_num, PadicInt.norm_p]
      norm_num
    rw [h8, h2]
    norm_num
  obtain ⟨z, hz, _, _⟩ := hensels_lemma hnorm
  simp only [F, map_add, map_pow, Polynomial.aeval_X, map_ofNat] at hz
  have h7 : ((7 : ℤ_[2]) : ℚ_[2]) = 7 := rfl
  have hz' : ((z ^ 2 + 7 : ℤ_[2]) : ℚ_[2]) = 0 := by simp [hz]
  rw [PadicInt.coe_add, PadicInt.coe_pow, h7] at hz'
  refine ⟨(z : ℚ_[2]), ?_⟩
  rw [← sq]
  linear_combination -hz'

/-! ### Section 3: $p$-adic valuation and convergence in $\mathbb{Q}_p$ -/

/-- Relation between $p$-adic valuation `padicValRat p x` ($\mathrm{ord}_p(x)$) and the
$p$-adic absolute value $|x|_p = p^{-\mathrm{ord}_p(x)}$ for $x \neq 0$ (Section 3). -/
theorem padicAbsRat_eq_zpow_neg_padicValRat (p : ℕ) [hp : Fact p.Prime] {x : ℚ} (hx : x ≠ 0) :
    padicAbsRat p x = (p : ℝ) ^ (-padicValRat p x) := by
  rw [padicAbsRat_def, Rat.AbsoluteValue.padic_eq_padicNorm,
    padicNorm.eq_zpow_of_ne_zero hx, Rat.cast_zpow, Rat.cast_natCast]

/-- Example 3.1 from Section 3: $\mathrm{ord}_5(25) = 2$, $\mathrm{ord}_3(2) = 0$,
and $\mathrm{ord}_7(50/49) = -2$. -/
theorem example_3_1 :
    padicValRat 5 25 = 2 ∧
    padicValRat 3 2 = 0 ∧
    padicValRat 7 (50 / 49) = -2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · have h5 : padicValRat 5 (5 : ℕ) = 1 := padicValRat.self (by decide)
    norm_num at h5
    rw [show (25 : ℚ) = (5 : ℚ) ^ (2 : ℤ) by norm_num, padicValRat.zpow, h5]
    norm_num
  · rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide)]
    rfl
  · have h7 : padicValRat 7 (7 : ℕ) = 1 := padicValRat.self (by decide)
    norm_num at h7
    rw [show (50 / 49 : ℚ) = ((50 : ℕ) : ℚ) * (7 : ℚ) ^ (-2 : ℤ) by norm_num,
      padicValRat.mul (by norm_num) (by positivity), padicValRat.zpow, h7, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide)]
    norm_num

/-- Non-Archimedean series convergence criterion (Section 3): in $\mathbb{Q}_p$, a power series
$\sum_{n=0}^\infty a_n x^n$ converges iff $|a_n x^n|_p \to 0$ as $n \to \infty$. -/
theorem padic_powerSeries_summable_iff (p : ℕ) [Fact p.Prime] (a : ℕ → ℚ_[p]) (x : ℚ_[p]) :
    Summable (fun n ↦ a n * x ^ n) ↔ Tendsto (fun n ↦ ‖a n * x ^ n‖) atTop (𝓝 0) :=
  ⟨fun h ↦ tendsto_zero_iff_norm_tendsto_zero.mp h.tendsto_atTop_zero,
   fun h ↦ NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
     (Nat.cofinite_eq_atTop ▸ tendsto_zero_iff_norm_tendsto_zero.mpr h)⟩

/-! ### Section 4: Generalized binomial series, Lemmas 4.1–4.5, and Theorem 4.3 -/

/-- Generalized binomial power series $B(b, X) = \sum_{n=0}^{\infty} \binom{b}{n} X^n$ over a
characteristic-zero field $K$, implemented via Mathlib's `PowerSeries.binomialSeries K b`. -/
noncomputable def genBinomialSeries (K : Type*) [Field K] [CharZero K] (b : K) :
    PowerSeries K :=
  PowerSeries.binomialSeries K b

/-- Definitional unfolding lemma for `genBinomialSeries`. -/
theorem genBinomialSeries_def (K : Type*) [Field K] [CharZero K] (b : K) :
    genBinomialSeries K b = PowerSeries.binomialSeries K b := rfl

/-- The $n$-th coefficient of `genBinomialSeries K b` is `Ring.choose b n`, which equals
`b * (b - 1) * ... * (b - n + 1) / n!`. -/
theorem coeff_genBinomialSeries (K : Type*) [Field K] [CharZero K] (b : K) (n : ℕ) :
    (genBinomialSeries K b).coeff n =
      (∏ j ∈ Finset.range n, (b - (j : K))) / (n ! : K) := by
  rw [genBinomialSeries, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
    eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_comm,
    ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, npow_one, ih, Finset.prod_range_succ]
    simp

/-- Unlabelled Section 4 norm identity for $|b|_p > 1$: for every $j \in \mathbb{N}$,
$|b - j|_p = |b|_p$, so $|\binom{b}{n} x^n|_p = |b x|_p^n / |n!|_p$. -/
theorem norm_choose_mul_pow_of_one_lt_norm {p : ℕ} [Fact p.Prime] {b : ℚ_[p]} (hb : 1 < ‖b‖)
    (x : ℚ_[p]) (n : ℕ) :
    ‖Ring.choose b n * x ^ n‖ = (‖b‖ * ‖x‖) ^ n / ‖(n ! : ℚ_[p])‖ := by
  have hcoeff : Ring.choose b n = (∏ j ∈ Finset.range n, (b - (j : ℚ_[p]))) / (n ! : ℚ_[p]) := by
    simpa [genBinomialSeries, PowerSeries.binomialSeries_coeff] using
      coeff_genBinomialSeries ℚ_[p] b n
  rw [hcoeff, norm_mul, norm_div, norm_prod, norm_pow, div_mul_eq_mul_div, mul_pow]
  congr 2
  have hprod : ∏ j ∈ Finset.range n, ‖b - (j : ℚ_[p])‖ = ∏ _j ∈ Finset.range n, ‖b‖ := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : ‖(j : ℚ_[p])‖ < ‖b‖ := by
      rw [← PadicInt.coe_natCast, ← PadicInt.norm_def]
      exact (PadicInt.norm_le_one _).trans_lt hb
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using hj.ne'),
      norm_neg, max_eq_left hj.le]
  rw [hprod, Finset.prod_const, Finset.card_range]

/-- Unlabelled Section 4 convergence disc when $|b|_p > 1$: the generalized binomial series
converges whenever $|x|_p < p^{-1/(p-1)} / |b|_p$. -/
theorem summable_genBinomialSeries_of_one_lt_norm {p : ℕ} [hp : Fact p.Prime] {b x : ℚ_[p]}
    (hb : 1 < ‖b‖) (hx : ‖x‖ < (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) / ‖b‖) :
    Summable (fun n ↦ Ring.choose b n * x ^ n) := by
  rw [padic_powerSeries_summable_iff]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hb0 : 0 < ‖b‖ := zero_lt_one.trans hb
  have hbx : ‖b‖ * ‖x‖ < (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
    rwa [lt_div_iff₀ hb0, mul_comm] at hx
  set r : ℝ := ‖b‖ * ‖x‖ * (p : ℝ) ^ (1 / ((p : ℝ) - 1))
  have hr₀ : 0 ≤ r := by positivity
  have hr₁ : r < 1 := by
    dsimp [r]
    rw [Real.rpow_neg (by positivity)] at hbx
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
    have hmul := mul_lt_mul_of_pos_right hbx
      (Real.rpow_pos_of_pos hp_pos (1 / ((p : ℝ) - 1)))
    rwa [inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hp_pos _))] at hmul
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁)
  rw [norm_choose_mul_pow_of_one_lt_norm hb x n]
  have hfac := Padic.rpow_neg_div_le_norm_factorial (p := p) n
  calc
    (‖b‖ * ‖x‖) ^ n / ‖(n ! : ℚ_[p])‖
        ≤ (‖b‖ * ‖x‖) ^ n / (p : ℝ) ^ (-((n : ℝ) / ((p : ℝ) - 1))) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) _) hfac
    _ = r ^ n := by
          rw [Real.rpow_neg (by positivity), div_inv_eq_mul,
            show ((n : ℝ) / ((p : ℝ) - 1)) = (1 / ((p : ℝ) - 1)) * (n : ℝ) by ring,
            Real.rpow_mul (by positivity), Real.rpow_natCast, ← mul_pow]

/-- Lemma 4.1 (`\cite{abc}`): every formal power series
$f(X) \in \mathbb{Z}_p\llbracket X \rrbracket$ lies on the open unit disc over $\mathbb{Q}_p$
and hence converges for all $x \in \mathbb{Q}_p$ with $|x|_p < 1$. -/
theorem lemma_4_1_onOpenDisc (p : ℕ) [Fact p.Prime] (f : PowerSeries ℤ_[p]) :
    (f.map (algebraMap ℤ_[p] ℚ_[p])).OnOpenDisc 1 := by
  refine PowerSeries.onOpenDisc_of_bddAbove_norm_coeff ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [PowerSeries.coeff_map]
  exact PadicInt.norm_le_one _

/-- Lemma 4.1 (pointwise convergence): for every $f \in \mathbb{Z}_p\llbracket X \rrbracket$ and
every $x \in \mathbb{Q}_p$ with $|x|_p < 1$, the series $\sum_{n=0}^\infty f_n x^n$ converges in
$\mathbb{Q}_p$. -/
theorem lemma_4_1_summable_of_padicInt_powerSeries (p : ℕ) [Fact p.Prime] (f : PowerSeries ℤ_[p])
    {x : ℚ_[p]} (hx : ‖x‖ < 1) :
    Summable (fun n ↦ (f.coeff n : ℚ_[p]) * x ^ n) := by
  simpa using (lemma_4_1_onOpenDisc p f).summable_coeff_mul_pow hx

/-- Lemma 4.2: if $b \in \mathbb{Z}_p$, then $\binom{b}{n} \in \mathbb{Z}_p$ for every $n \in
\mathbb{N}$, proved via density of $\mathbb{Z}$ in $\mathbb{Z}_p$ and continuity of the
binomial polynomial. -/
theorem lemma_4_2_choose_mem_padicInt (p : ℕ) [Fact p.Prime] (b : ℤ_[p]) (n : ℕ) :
    ∃ c : ℤ_[p], (c : ℚ_[p]) = Ring.choose (b : ℚ_[p]) n := by
  suffices hnorm : ‖Ring.choose (b : ℚ_[p]) n‖ ≤ 1 by
    exact ⟨⟨Ring.choose (b : ℚ_[p]) n, hnorm⟩, rfl⟩
  let g : ℚ_[p] → ℚ_[p] := fun y ↦ (∏ j ∈ Finset.range n, (y - (j : ℚ_[p]))) / (n ! : ℚ_[p])
  have hg_eq (y : ℚ_[p]) : g y = Ring.choose y n := by
    have hcoeff := coeff_genBinomialSeries ℚ_[p] y n
    rw [genBinomialSeries, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one] at hcoeff
    exact hcoeff.symm
  have hprod_cont (k : ℕ) :
      Continuous (fun y : ℚ_[p] ↦ ∏ j ∈ Finset.range k, (y - (j : ℚ_[p]))) := by
    induction k with
    | zero => simp [continuous_const]
    | succ k ih =>
      simp only [Finset.prod_range_succ]
      exact ih.mul (continuous_id.sub continuous_const)
  have hg_cont : Continuous g := (hprod_cont n).div_const _
  rw [← hg_eq]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt ε hε
  obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp PadicInt.denseRange_intCast b δ hδ
  have hm' : dist ((m : ℤ_[p]) : ℚ_[p]) (b : ℚ_[p]) < δ := by
    rw [dist_comm]
    exact hm
  have hgb : ‖g (b : ℚ_[p])‖ ≤ ‖g ((m : ℤ_[p]) : ℚ_[p])‖ + ε := by
    have h1 := norm_sub_norm_le (g (b : ℚ_[p])) (g ((m : ℤ_[p]) : ℚ_[p]))
    have h2 : ‖g (b : ℚ_[p]) - g ((m : ℤ_[p]) : ℚ_[p])‖ < ε := by
      rw [← dist_eq_norm, dist_comm]
      exact hdist hm'
    linarith
  have hgm : ‖g ((m : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := by
    rw [hg_eq, PadicInt.coe_intCast]
    change ‖Ring.choose ((Int.castRingHom ℚ_[p]) m) n‖ ≤ 1
    rw [← Ring.map_choose (Int.castRingHom ℚ_[p]) m n]
    exact Padic.norm_int_le_one (Ring.choose m n)
  linarith

/-- Bundled power series $B(b, p, X) \in \mathbb{Z}_p\llbracket X \rrbracket$ for $b \in
\mathbb{Z}_p$, given by Lemma 4.2. -/
noncomputable def padicIntBinomialSeries (p : ℕ) [Fact p.Prime] (b : ℤ_[p]) :
    PowerSeries ℤ_[p] :=
  PowerSeries.mk fun n ↦ Classical.choose (lemma_4_2_choose_mem_padicInt p b n)

/-- Coefficients of `padicIntBinomialSeries` map to `Ring.choose (b : ℚ_[p]) n` in `ℚ_[p]`. -/
@[simp]
theorem coe_coeff_padicIntBinomialSeries (p : ℕ) [Fact p.Prime] (b : ℤ_[p]) (n : ℕ) :
    ((padicIntBinomialSeries p b).coeff n : ℚ_[p]) = Ring.choose (b : ℚ_[p]) n := by
  rw [padicIntBinomialSeries, PowerSeries.coeff_mk]
  exact Classical.choose_spec (lemma_4_2_choose_mem_padicInt p b n)

/-- Theorem 4.3 (i), real part: for $b \in \mathbb{Q} \cap (\mathbb{Z}_p \setminus \mathbb{Z})$,
the real radius of convergence of $\sum_{n=0}^\infty \binom{b}{n} x^n$ is equal to $1$. -/
theorem thm_4_3_real_radius_eq_one (b : ℚ) (hbZ : ∀ m : ℤ, b ≠ m) :
    (binomialSeries ℝ (b : ℝ)).radius = 1 := by
  refine binomialSeries_radius_eq_one fun k ↦ ?_
  intro hk
  apply hbZ k
  exact Rat.cast_injective (α := ℝ) (by simpa using hk)

/-- Helper: for $b \in \mathbb{Z}_p \setminus \mathbb{N}$ and any $N$, there exists $k \ge N$
with `‖Ring.choose (b : ℚ_[p]) (p ^ k)‖ = 1`. -/
private lemma exists_gt_norm_choose_prime_pow_eq_one {p : ℕ} [hp : Fact p.Prime] (b : ℤ_[p])
    (hbN : ∀ m : ℕ, b ≠ m) (N : ℕ) :
    ∃ k ≥ N, ‖Ring.choose (b : ℚ_[p]) (p ^ k)‖ = 1 := by
  let r : ℕ → ℕ := b.appr
  have hr_lt (k : ℕ) : r k < p ^ k := PadicInt.appr_lt b k
  have hr_mono : Monotone r := PadicInt.appr_mono b
  have hr_dvd (k : ℕ) : ((p : ℤ_[p]) ^ k) ∣ (b - (r k : ℤ_[p])) :=
    Ideal.mem_span_singleton.mp (PadicInt.appr_spec k b)
  have hex : ∃ k ≥ N, r (k + 1) ≠ r k := by
    by_contra! hconst
    have hstab : ∀ k ≥ N, r k = r N := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih => rw [hconst k hk, ih]
    apply hbN (r N)
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
    let m := max N k
    have hmN : N ≤ m := le_max_left _ _
    have hmk : k ≤ m := le_max_right _ _
    rw [dist_eq_norm, ← hstab m hmN]
    have hnorm : ‖b - (r m : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℤ)) :=
      (padicInt_norm_le_zpow_iff_pow_dvd (b - (r m : ℤ_[p])) m).mpr (hr_dvd m)
    rw [zpow_neg, zpow_natCast, ← inv_pow] at hnorm
    exact hnorm.trans ((pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ hp1.le) hmk).trans hk.le)
  obtain ⟨k, hkN, hne⟩ := hex
  refine ⟨k, hkN, ?_⟩
  have hle_rk : r k ≤ r (k + 1) := hr_mono (Nat.le_succ k)
  have hdvd_sub : p ^ k ∣ r (k + 1) - r k :=
    PadicInt.dvd_appr_sub_appr b k (k + 1) (Nat.le_succ k)
  have hmod : r (k + 1) % p ^ k = r k := by
    obtain ⟨q, hq⟩ := hdvd_sub
    have heq : r (k + 1) = r k + p ^ k * q := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hr_lt k)]
  set d := r (k + 1) / p ^ k
  have hr_decomp : r (k + 1) = d * p ^ k + r k := by
    have hdm := Nat.div_add_mod (r (k + 1)) (p ^ k)
    rw [hmod, mul_comm (p ^ k) d] at hdm
    exact hdm.symm
  have hd_pos : 1 ≤ d := by
    by_contra! hd0
    have hd_eq : d = 0 := Nat.lt_one_iff.mp hd0
    rw [hd_eq, zero_mul, zero_add] at hr_decomp
    exact hne hr_decomp
  have hd_lt : d < p := by
    have hdiv : d * p ^ k ≤ r (k + 1) := by
      dsimp [d]
      exact Nat.div_mul_le_self _ _
    have hlt1 := hr_lt (k + 1)
    rw [pow_succ'] at hlt1
    nlinarith
  have hterm_norm : ∀ j ∈ Finset.range (p ^ k),
      ‖(b : ℚ_[p]) - (j : ℚ_[p])‖ = ‖((r (k + 1) : ℕ) : ℚ_[p]) - (j : ℚ_[p])‖ := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hpk_le : p ^ k ≤ d * p ^ k := Nat.le_mul_of_pos_left _ (by omega)
    have hpos : 1 ≤ r (k + 1) - j := by omega
    have hlt_pk1 : r (k + 1) - j < p ^ (k + 1) := by
      have := hr_lt (k + 1)
      omega
    have hnot_dvd : ¬(p ^ (k + 1) ∣ (r (k + 1) - j)) :=
      Nat.not_dvd_of_pos_of_lt hpos hlt_pk1
    have hval_le : padicValNat p (r (k + 1) - j) ≤ k := by
      by_contra! hgt
      apply hnot_dvd
      have hdvd_val : p ^ padicValNat p (r (k + 1) - j) ∣ (r (k + 1) - j) := by
        rw [Nat.padicValNat_def]
        exact pow_multiplicity_dvd p _
      exact (Nat.pow_dvd_pow p (by omega)).trans hdvd_val
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hnorm_rj : (p : ℝ) ^ (-(k : ℤ)) ≤ ‖((r (k + 1) : ℕ) : ℚ_[p]) - (j : ℚ_[p])‖ := by
      have hcast_sub : ((r (k + 1) : ℕ) : ℚ_[p]) - (j : ℚ_[p]) =
          (((r (k + 1) - j : ℕ) : ℚ_[p])) := by
        rw [Nat.cast_sub (by omega : j ≤ r (k + 1))]
      rw [hcast_sub, Padic.norm_natCast_eq_zpow (by omega : r (k + 1) - j ≠ 0),
        zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos hp_pos _) (pow_le_pow_right₀ hp1.le hval_le)
    have hnorm_diff :
        ‖(b : ℚ_[p]) - ((r (k + 1) : ℕ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
      have hd := (padicInt_norm_le_zpow_iff_pow_dvd (b - (r (k + 1) : ℤ_[p])) (k + 1)).mpr
        (hr_dvd (k + 1))
      simpa [PadicInt.norm_def] using hd
    have hlt_strict : ‖(b : ℚ_[p]) - ((r (k + 1) : ℕ) : ℚ_[p])‖ <
        ‖((r (k + 1) : ℕ) : ℚ_[p]) - (j : ℚ_[p])‖ := by
      have hpow_lt : (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < (p : ℝ) ^ (-(k : ℤ)) := by
        rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
        exact inv_strictAnti₀ (pow_pos hp_pos _) (pow_lt_pow_right₀ hp1 (Nat.lt_succ_self k))
      exact hnorm_diff.trans_lt (hpow_lt.trans_le hnorm_rj)
    have hsplit : (b : ℚ_[p]) - (j : ℚ_[p]) =
        (((r (k + 1) : ℕ) : ℚ_[p]) - (j : ℚ_[p])) +
          ((b : ℚ_[p]) - ((r (k + 1) : ℕ) : ℚ_[p])) := by ring
    rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt_strict.ne',
      max_eq_left hlt_strict.le]
  have hchoose_eq : ‖Ring.choose (b : ℚ_[p]) (p ^ k)‖ =
      ‖((Nat.choose (r (k + 1)) (p ^ k) : ℕ) : ℚ_[p])‖ := by
    have hb_coeff := coeff_genBinomialSeries ℚ_[p] (b : ℚ_[p]) (p ^ k)
    rw [genBinomialSeries, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one] at hb_coeff
    have hr_coeff := coeff_genBinomialSeries ℚ_[p] ((r (k + 1) : ℕ) : ℚ_[p]) (p ^ k)
    rw [genBinomialSeries, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one] at hr_coeff
    have hnat_choose : Ring.choose ((r (k + 1) : ℕ) : ℚ_[p]) (p ^ k) =
        ((Nat.choose (r (k + 1)) (p ^ k) : ℕ) : ℚ_[p]) := by
      change Ring.choose ((Int.castRingHom ℚ_[p]) (r (k + 1) : ℤ)) (p ^ k) = _
      rw [← Ring.map_choose (Int.castRingHom ℚ_[p]), Ring.choose_natCast]
      simp
    rw [hnat_choose] at hr_coeff
    rw [hb_coeff, hr_coeff, norm_div, norm_div, norm_prod, norm_prod]
    congr 1
    exact Finset.prod_congr rfl hterm_norm
  rw [hchoose_eq, ← PadicInt.coe_natCast, ← PadicInt.norm_def]
  refine PadicInt.isUnit_iff.mp (PadicInt.isUnit_natCast_iff.mpr ?_)
  have hmod_d := choose_mul_pow_add_modEq k d (r k) (hr_lt k)
  rw [hr_decomp]
  intro hdvd
  have hmod0 : (d * p ^ k + r k).choose (p ^ k) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [hmod_d, Nat.mod_eq_of_lt hd_lt] at hmod0
  omega

/-- Theorem 4.3 (i), $p$-adic part: for $b \in \mathbb{Z}_p \setminus \mathbb{N}$ (in particular
$b \in \mathbb{Q} \cap (\mathbb{Z}_p \setminus \mathbb{Z})$), the $p$-adic series
$\sum_{n=0}^\infty \binom{b}{n} x^n$ converges for $|x|_p < 1$ and diverges for $|x|_p > 1$, so
its $p$-adic radius of convergence is equal to $1$. -/
theorem thm_4_3_padic_radius_eq_one {p : ℕ} [Fact p.Prime] (b : ℤ_[p]) (hbN : ∀ m : ℕ, b ≠ m) :
    (∀ x : ℚ_[p], ‖x‖ < 1 → Summable (fun n ↦ Ring.choose (b : ℚ_[p]) n * x ^ n)) ∧
    (∀ x : ℚ_[p], 1 < ‖x‖ → ¬Summable (fun n ↦ Ring.choose (b : ℚ_[p]) n * x ^ n)) := by
  refine ⟨fun x hx ↦ ?_, fun x hx hsum ↦ ?_⟩
  · simpa using lemma_4_1_summable_of_padicInt_powerSeries p (padicIntBinomialSeries p b) hx
  · have htend := tendsto_zero_iff_norm_tendsto_zero.mp hsum.tendsto_atTop_zero
    have hex := Metric.tendsto_atTop.mp htend 1 zero_lt_one
    obtain ⟨N, hN⟩ := hex
    obtain ⟨k, hkN, hchoose1⟩ := exists_gt_norm_choose_prime_pow_eq_one b hbN N
    have hpk : N ≤ p ^ k := hkN.trans (Nat.le_of_lt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt))
    have hlt1 := hN (p ^ k) hpk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, hchoose1, one_mul,
      norm_pow] at hlt1
    have hge1 : 1 ≤ ‖x‖ ^ (p ^ k) := one_le_pow₀ hx.le
    linarith

/-- Theorem 4.3 (ii): the rational numbers $x \in \mathbb{Q}$ lying in the common open unit disc
$\{x \in \mathbb{Q} : |x|_\infty < 1\} \cap \{x \in \mathbb{Q} : |x|_p < 1\}$ are precisely
$\{x \in \mathbb{Q} : x = u/v,\ u, v \in \mathbb{Z},\ (u, v) = 1,\ |u|_\infty \le |v|_\infty,\
p \mid u,\ p \nmid v\}$. -/
theorem thm_4_3_common_convergence_set (p : ℕ) [hp : Fact p.Prime] :
    {x : ℚ | usualAbsRat x < 1 ∧ padicAbsRat p x < 1} =
      {x : ℚ | ∃ u v : ℤ, Int.gcd u v = 1 ∧ |u| ≤ |v| ∧ (p : ℤ) ∣ u ∧ ¬(p : ℤ) ∣ v ∧
        x = (u : ℚ) / (v : ℚ)} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hreal, hpadic⟩
    refine ⟨x.num, (x.den : ℤ), x.reduced, ?_, ?_, ?_, (Rat.num_div_den x).symm⟩
    · rw [usualAbsRat_def, ← Rat.num_div_den x, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
        abs_div, div_lt_one (abs_pos.mpr (Nat.cast_ne_zero.mpr x.den_pos.ne'))] at hreal
      have hnum : (|x.num| : ℝ) < |(x.den : ℝ)| := hreal
      exact_mod_cast hnum.le
    · rw [padicAbsRat_eq_norm_padic, ← Rat.num_div_den x, Rat.cast_div, Rat.cast_intCast,
        Rat.cast_natCast, norm_div] at hpadic
      have hden1 : ‖(x.den : ℚ_[p])‖ = 1 := by
        rw [← PadicInt.coe_natCast, ← PadicInt.norm_def]
        refine PadicInt.isUnit_iff.mp (PadicInt.isUnit_natCast_iff.mpr fun hdvd ↦ ?_)
        have hlt : ‖(x.num : ℚ_[p])‖ < ‖(x.den : ℚ_[p])‖ :=
          (div_lt_one (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr x.den_pos.ne'))).mp hpadic
        have hden_le : ‖(x.den : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)) := by
          rw [← PadicInt.coe_natCast, ← PadicInt.norm_def,
            padicInt_norm_le_zpow_iff_pow_dvd _ 1, PadicInt.pow_p_dvd_natCast_iff, pow_one]
          exact hdvd
        have hnum_dvd : (p : ℤ) ∣ x.num := by
          rw [← pow_one (p : ℤ), ← PadicInt.pow_p_dvd_int_iff,
            ← padicInt_norm_le_zpow_iff_pow_dvd _ 1, PadicInt.norm_def]
          exact hlt.le.trans hden_le
        have hg : p ∣ x.num.natAbs.gcd x.den :=
          Nat.dvd_gcd (Int.natCast_dvd.mp hnum_dvd) hdvd
        rw [x.reduced] at hg
        exact hp.out.not_dvd_one hg
      rw [hden1, div_one, ← PadicInt.coe_intCast, ← PadicInt.norm_def,
        PadicInt.norm_lt_one_iff_dvd, ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_int_iff,
        pow_one] at hpadic
      exact hpadic
    · intro hdvd
      rw [Int.natCast_dvd_natCast] at hdvd
      have hden1 : ‖(x.den : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)) := by
        rw [← PadicInt.coe_natCast, ← PadicInt.norm_def,
          padicInt_norm_le_zpow_iff_pow_dvd _ 1, PadicInt.pow_p_dvd_natCast_iff, pow_one]
        exact hdvd
      rw [padicAbsRat_eq_norm_padic, ← Rat.num_div_den x, Rat.cast_div, Rat.cast_intCast,
        Rat.cast_natCast, norm_div] at hpadic
      have hnum_lt : ‖(x.num : ℚ_[p])‖ < ‖(x.den : ℚ_[p])‖ :=
        (div_lt_one (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr x.den_pos.ne'))).mp hpadic
      have hnum_dvd : (p : ℤ) ∣ x.num := by
        rw [← pow_one (p : ℤ), ← PadicInt.pow_p_dvd_int_iff,
          ← padicInt_norm_le_zpow_iff_pow_dvd _ 1, PadicInt.norm_def]
        exact hnum_lt.le.trans hden1
      have hg : p ∣ x.num.natAbs.gcd x.den :=
        Nat.dvd_gcd (Int.natCast_dvd.mp hnum_dvd) hdvd
      rw [x.reduced] at hg
      exact hp.out.not_dvd_one hg
  · rintro ⟨u, v, hcop, huv_le, hpu, hpv, rfl⟩
    have hv0 : v ≠ 0 := fun h ↦ hpv (h ▸ dvd_zero _)
    have huv_ne : |u| ≠ |v| := by
      intro heq
      have hnat : v.natAbs = u.natAbs := by
        rcases abs_eq_abs.mp heq with rfl | rfl <;> simp
      have hg : Int.gcd u v = u.natAbs := by
        rw [Int.gcd, hnat]
        exact Nat.gcd_self _
      rw [hcop] at hg
      have hu1 : u.natAbs = 1 := hg.symm
      have hp_dvd_abs : p ∣ u.natAbs := Int.natCast_dvd.mp hpu
      rw [hu1] at hp_dvd_abs
      exact hp.out.not_dvd_one hp_dvd_abs
    have huv_lt : |u| < |v| := lt_of_le_of_ne huv_le huv_ne
    refine ⟨?_, ?_⟩
    · rw [usualAbsRat_def, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, abs_div,
        div_lt_one (abs_pos.mpr (Int.cast_ne_zero.mpr hv0))]
      exact_mod_cast huv_lt
    · rw [padicAbsRat_eq_norm_padic, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, norm_div]
      have hv1 : ‖(v : ℚ_[p])‖ = 1 := by
        rw [← PadicInt.coe_intCast, ← PadicInt.norm_def]
        exact PadicInt.isUnit_iff.mp (PadicInt.isUnit_intCast_iff.mpr hpv)
      rw [hv1, div_one, ← PadicInt.coe_intCast, ← PadicInt.norm_def,
        PadicInt.norm_lt_one_iff_dvd, ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_int_iff,
        pow_one]
      exact hpu

/-- Lemma 4.4 (uniqueness of formal power series coefficients): if two formal power series
$f, g \in \mathbb{Q}\llbracket X \rrbracket$ converge on an open real disc $|x| < r$ ($r > 0$) and
agree as functions there, then $f = g$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem lemma_4_4_powerSeries_eq_of_eqOn_ball {f g : PowerSeries ℚ} {r : ℝ} (hr : 0 < r)
    (hf : (f.map (algebraMap ℚ ℝ)).OnOpenDisc r)
    (hg : (g.map (algebraMap ℚ ℝ)).OnOpenDisc r)
    (heq : ∀ x : ℝ, |x| < r →
      (f.map (algebraMap ℚ ℝ)).evalAt x = (g.map (algebraMap ℚ ℝ)).evalAt x) :
    f = g := by
  have hfps (h : PowerSeries ℚ) (hh : (h.map (algebraMap ℚ ℝ)).OnOpenDisc r) :
      HasFPowerSeriesOnBall (fun x : ℝ ↦ (h.map (algebraMap ℚ ℝ)).evalAt x)
        (FormalMultilinearSeries.ofScalars ℝ fun n ↦ (h.coeff n : ℝ)) 0 (ENNReal.ofReal r) := by
    refine ⟨?_, ENNReal.ofReal_pos.mpr hr, ?_⟩
    · refine le_of_forall_lt fun r' hr' ↦ ?_
      obtain ⟨t, _, htr', htr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr'
      have ht0 : 0 < t := ENNReal.ofReal_pos.mp (bot_le.trans_lt htr')
      have htr_real : t < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp htr
      obtain ⟨s, hts, hsr⟩ := exists_between htr_real
      have hs0 : 0 < s := ht0.trans hts
      have hisr := PowerSeries.onOpenDisc_iff.mp hh s hs0 hsr
      obtain ⟨C, hC⟩ := TauCeti.PowerSeries.hasGaussNorm_of_isRestricted hisr
      refine htr'.trans_le (FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_)
      rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, Real.coe_toNNReal t ht0.le]
      have hn : ‖(h.map (algebraMap ℚ ℝ)).coeff n‖ * s ^ n ≤ C := hC ⟨n, rfl⟩
      rw [PowerSeries.coeff_map, eq_ratCast, Real.norm_eq_abs] at hn
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hts.le n)
        (abs_nonneg _)).trans hn
    · intro y hy
      rw [zero_add]
      have hy_lt : ‖y‖ < r := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hy
        exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hy
      have hs := hh.hasSum_evalAt hy_lt
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs
  have h1 := (hfps f hf).hasFPowerSeriesAt
  have h2 := (hfps g hg).hasFPowerSeriesAt
  have hev : (fun x : ℝ ↦ (f.map (algebraMap ℚ ℝ)).evalAt x) =ᶠ[𝓝 0]
      (fun x : ℝ ↦ (g.map (algebraMap ℚ ℝ)).evalAt x) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    exact heq x hx
  have hser := (h1.congr hev).eq_formalMultilinearSeries h2
  ext n
  have hcoeff := congrArg (fun S ↦ S n (fun _ : Fin n ↦ (1 : ℝ))) hser
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at hcoeff
  exact Rat.cast_injective hcoeff

/-- Lemma 4.4 (compatibility with formal ring operations and substitution): formal identities
in $\mathbb{Q}\llbracket X \rrbracket$ are preserved by addition, multiplication, and
substitution (`PowerSeries.subst`). -/
theorem lemma_4_4_subst_congr {f₁ f₂ g₁ g₂ : PowerSeries ℚ} (hf : f₁ = f₂) (hg : g₁ = g₂) :
    f₁.subst g₁ = f₂.subst g₂ := by
  rw [hf, hg]

/-- Lemma 4.5: if $u, v \in \mathbb{Z}$ are coprime and $p \nmid v$, then for every
$N \in \mathbb{N}$, $u^N \equiv v^N \pmod p \iff |(u/v)^N - 1|_p < 1$. -/
theorem lemma_4_5_norm_pow_sub_one_lt_one_iff (p : ℕ) [Fact p.Prime] {u v : ℤ}
    (hpv : ¬(p : ℤ) ∣ v) (N : ℕ) :
    u ^ N ≡ v ^ N [ZMOD p] ↔ ‖(((u : ℚ_[p]) / (v : ℚ_[p])) ^ N - 1)‖ < 1 := by
  have hv0 : (v : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr fun h ↦ hpv (h ▸ dvd_zero _)
  have hv1 : ‖(v : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.coe_intCast, ← PadicInt.norm_def]
    exact PadicInt.isUnit_iff.mp (PadicInt.isUnit_intCast_iff.mpr hpv)
  have heq : ((u : ℚ_[p]) / (v : ℚ_[p])) ^ N - 1 =
      (((u ^ N - v ^ N : ℤ) : ℚ_[p]) / ((v : ℚ_[p]) ^ N)) := by
    rw [div_pow, div_sub_one (pow_ne_zero N hv0)]
    push_cast
    rfl
  rw [heq, norm_div, norm_pow, hv1, one_pow, div_one, ← PadicInt.coe_intCast, ← PadicInt.norm_def,
    PadicInt.norm_lt_one_iff_dvd, ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_int_iff, pow_one,
    Int.modEq_iff_dvd, dvd_sub_comm]

end Papers.arxiv_1809_07705
