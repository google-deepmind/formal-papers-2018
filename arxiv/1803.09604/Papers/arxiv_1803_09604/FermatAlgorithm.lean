module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Halbeisen, Norbert Hungerbühler, "A
   Theorem of Fermat on Congruent Number Curves", arXiv:1803.09604v1,
   https://arxiv.org/abs/1803.09604v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Function.Iterate
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_1803_09604.CongruentNumber

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fermat's Algorithm and 2-adic Descent on Rational Pythagorean Triples

This module formalizes Section 2 of Lorenz Halbeisen and Norbert Hungerbühler, *A Theorem of
Fermat on Congruent Number Curves* (`arXiv:1803.09604v1`), under standard Lean axioms.

Starting from a rational Pythagorean `A`-triple `(a₀, b₀, c₀)`, Fermat's algorithm constructs a
new rational Pythagorean `A`-triple `(a₁, b₁, c₁)` with the same signed leg product
`a₁ * b₁ = a₀ * b₀`. Iterating this map yields a sequence `(aₙ, bₙ, cₙ)` whose hypotenuses satisfy
strict 2-adic valuation descent `v₂(cₙ₊₁) = v₂(cₙ) - 1`, proving Fermat's claim that the absolute
hypotenuses `|cₙ|` are pairwise distinct for all `n ≠ n'`. We also formalize the radical
reformulation of Fermat's step in terms of `Real.sqrt (c₀^4 - 16 A^2)` with positivity guards on
the radicand.

## Main declarations

* `Papers.arxiv_1803_09604.fermatStep`: one step of Fermat's algorithm sending `(a₀, b₀, c₀)` to
  `(4 c₀^2 a₀ b₀ / d, (c₀^4 - 4 a₀^2 b₀^2) / d, (c₀^4 + 4 a₀^2 b₀^2) / d)` where
  `d = 2 c₀ (a₀^2 - b₀^2)`.
* `Papers.arxiv_1803_09604.IsRatPythagoreanTriple.fermatStep`,
  `Papers.arxiv_1803_09604.fermatStep_isRatPythagoreanTriple`,
  `Papers.arxiv_1803_09604.fermatStep_mul_eq`, and
  `Papers.arxiv_1803_09604.fermatStep_mem_pythagoreanAreaSet`: preservation of rational
  Pythagorean `A`-triples, signed leg products, and `P(ℚ)` under Fermat's algorithm.
* `Papers.arxiv_1803_09604.fermatIter`: `n`-fold iteration of `fermatStep`.
* `Papers.arxiv_1803_09604.padicValRat_two_fermatStep_hypotenuse` and
  `Papers.arxiv_1803_09604.padicValRat_two_fermatIter_hypotenuse`: exact 2-adic valuation descent
  `padicValRat 2 cₙ = padicValRat 2 c₀ - n`.
* `Papers.arxiv_1803_09604.abs_hypotenuse_fermatIter_ne` and
  `Papers.arxiv_1803_09604.injective_abs_hypotenuse_fermatIter`: Fermat's theorem that
  `|cₙ| ≠ |cₙ'|` for all `n ≠ n'`.
* `Papers.arxiv_1803_09604.fermatStepSqrt` and
  `Papers.arxiv_1803_09604.exists_ratPythagoreanTriple_eq_sqrt_formula`: the radical
  reformulation of Fermat's algorithm via `Real.sqrt (c₀^4 - 16 A^2)`.

## Source correspondence

* Section 2, lines 287–325 (Fermat's Algorithm 2, Eq. (5)): Fermat's algorithm and proof of
  invariance of `IsRatPythagoreanTriple A` and `P(ℚ)`.
* Section 2, lines 327–385 (Theorem 3, Eq. (6)): quartic identities
  `cₙ^4 - 16 A^2 = (aₙ^2 - bₙ^2)^2 > 0`, 2-adic valuation descent of `cₙ`, and pairwise
  distinctness of `|cₙ|`.
* Section 2, lines 390–404 (Corollary 4): radical reformulation of Fermat's step in terms of
  `√(c₀^4 - 16 A^2)`.
-/

public section

namespace Papers.arxiv_1803_09604

/-! ### Fermat's algorithm on rational Pythagorean `A`-triples -/

/-- One step of Fermat's algorithm sending a rational triple `(a₀, b₀, c₀)` to
`(4 c₀^2 a₀ b₀ / d, (c₀^4 - 4 a₀^2 b₀^2) / d, (c₀^4 + 4 a₀^2 b₀^2) / d)` where
`d = 2 c₀ (a₀^2 - b₀^2)`. -/
def fermatStep (t : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  let a₀ := t.1
  let b₀ := t.2.1
  let c₀ := t.2.2
  let d := 2 * c₀ * (a₀ ^ 2 - b₀ ^ 2)
  (4 * c₀ ^ 2 * a₀ * b₀ / d,
   (c₀ ^ 4 - 4 * a₀ ^ 2 * b₀ ^ 2) / d,
   (c₀ ^ 4 + 4 * a₀ ^ 2 * b₀ ^ 2) / d)

/-- Definitional unfolding of `fermatStep`. -/
theorem fermatStep_def (t : ℚ × ℚ × ℚ) :
    fermatStep t =
      let a₀ := t.1
      let b₀ := t.2.1
      let c₀ := t.2.2
      let d := 2 * c₀ * (a₀ ^ 2 - b₀ ^ 2)
      (4 * c₀ ^ 2 * a₀ * b₀ / d,
       (c₀ ^ 4 - 4 * a₀ ^ 2 * b₀ ^ 2) / d,
       (c₀ ^ 4 + 4 * a₀ ^ 2 * b₀ ^ 2) / d) :=
  (rfl)

/-- First coordinate of `fermatStep t`. -/
@[simp, grind =]
theorem fst_fermatStep (t : ℚ × ℚ × ℚ) :
    (fermatStep t).1 =
      4 * t.2.2 ^ 2 * t.1 * t.2.1 / (2 * t.2.2 * (t.1 ^ 2 - t.2.1 ^ 2)) :=
  (rfl)

/-- Second coordinate of `fermatStep t`. -/
@[simp, grind =]
theorem snd_fst_fermatStep (t : ℚ × ℚ × ℚ) :
    (fermatStep t).2.1 =
      (t.2.2 ^ 4 - 4 * t.1 ^ 2 * t.2.1 ^ 2) / (2 * t.2.2 * (t.1 ^ 2 - t.2.1 ^ 2)) :=
  (rfl)

/-- Third (hypotenuse) coordinate of `fermatStep t`. -/
@[simp, grind =]
theorem snd_snd_fermatStep (t : ℚ × ℚ × ℚ) :
    (fermatStep t).2.2 =
      (t.2.2 ^ 4 + 4 * t.1 ^ 2 * t.2.1 ^ 2) / (2 * t.2.2 * (t.1 ^ 2 - t.2.1 ^ 2)) :=
  (rfl)

/-- For a rational Pythagorean `A`-triple `(a₀, b₀, c₀)`, the common denominator
`2 * c₀ * (a₀^2 - b₀^2)` in `fermatStep` is nonzero. -/
theorem fermatStep_denom_ne_zero {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    2 * c₀ * (a₀ ^ 2 - b₀ ^ 2) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero ht.c_ne_zero) ht.sq_sub_sq_ne_zero

/-- For a rational Pythagorean `A`-triple `(a₀, b₀, c₀)`,
`c₀^4 - 4 * a₀^2 * b₀^2 = (a₀^2 - b₀^2)^2`. -/
theorem pow_four_sub_four_mul_sq_eq {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    c₀ ^ 4 - 4 * a₀ ^ 2 * b₀ ^ 2 = (a₀ ^ 2 - b₀ ^ 2) ^ 2 := by
  linear_combination -(a₀ ^ 2 + b₀ ^ 2 + c₀ ^ 2) * ht.sq_add_sq

/-- For a rational Pythagorean `A`-triple `(a₀, b₀, c₀)`,
`c₀^4 - 16 * A^2 = (a₀^2 - b₀^2)^2`. -/
theorem pow_four_sub_sixteen_mul_sq_eq {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    c₀ ^ 4 - 16 * (A : ℚ) ^ 2 = (a₀ ^ 2 - b₀ ^ 2) ^ 2 := by
  calc
    c₀ ^ 4 - 16 * (A : ℚ) ^ 2 = c₀ ^ 4 - 4 * (a₀ ^ 2 * b₀ ^ 2) := by
      rw [ht.sq_mul_sq_eq]
      ring
    _ = c₀ ^ 4 - 4 * a₀ ^ 2 * b₀ ^ 2 := by ring
    _ = (a₀ ^ 2 - b₀ ^ 2) ^ 2 := pow_four_sub_four_mul_sq_eq ht

/-- For a rational Pythagorean `A`-triple `(a₀, b₀, c₀)`, `c₀^4 - 4 * a₀^2 * b₀^2 > 0`. -/
theorem pow_four_sub_four_mul_sq_pos {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    0 < c₀ ^ 4 - 4 * a₀ ^ 2 * b₀ ^ 2 := by
  rw [pow_four_sub_four_mul_sq_eq ht]
  exact sq_pos_of_ne_zero ht.sq_sub_sq_ne_zero

/-- For a rational Pythagorean `A`-triple `(a₀, b₀, c₀)`, `c₀^4 - 16 * A^2 > 0`. -/
theorem pow_four_sub_sixteen_mul_sq_pos {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    0 < c₀ ^ 4 - 16 * (A : ℚ) ^ 2 := by
  rw [pow_four_sub_sixteen_mul_sq_eq ht]
  exact sq_pos_of_ne_zero ht.sq_sub_sq_ne_zero

/-- For a rational Pythagorean `A`-triple `(a₀, b₀, c₀)`, `c₀^4 + 4 * a₀^2 * b₀^2 > 0`. -/
theorem pow_four_add_four_mul_sq_pos {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    0 < c₀ ^ 4 + 4 * a₀ ^ 2 * b₀ ^ 2 := by
  have hc4 : 0 < c₀ ^ 4 := Even.pow_pos (by decide) ht.c_ne_zero
  have hab : 0 ≤ 4 * a₀ ^ 2 * b₀ ^ 2 := by positivity
  linarith

/-- For a rational Pythagorean `A`-triple `(a₀, b₀, c₀)`,
`c₀^4 + 16 * A^2 = c₀^4 + 4 * a₀^2 * b₀^2`. -/
theorem pow_four_add_sixteen_mul_sq_eq {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    c₀ ^ 4 + 16 * (A : ℚ) ^ 2 = c₀ ^ 4 + 4 * a₀ ^ 2 * b₀ ^ 2 := by
  linear_combination -4 * ht.sq_mul_sq_eq

/-- For a rational Pythagorean `A`-triple `(a₀, b₀, c₀)`, `c₀^4 + 16 * A^2 > 0`. -/
theorem pow_four_add_sixteen_mul_sq_pos {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    0 < c₀ ^ 4 + 16 * (A : ℚ) ^ 2 := by
  rw [pow_four_add_sixteen_mul_sq_eq ht]
  exact pow_four_add_four_mul_sq_pos ht

/-- Fermat's step preserves the signed leg product: `a₁ * b₁ = a₀ * b₀`. -/
theorem fermatStep_mul_eq {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    (fermatStep (a₀, b₀, c₀)).1 * (fermatStep (a₀, b₀, c₀)).2.1 = a₀ * b₀ := by
  have hc : c₀ ≠ 0 := ht.c_ne_zero
  have hsub : a₀ ^ 2 - b₀ ^ 2 ≠ 0 := ht.sq_sub_sq_ne_zero
  simp only [fst_fermatStep, snd_fst_fermatStep]
  rw [pow_four_sub_four_mul_sq_eq ht]
  field_simp
  ring

/-- Simplified expression for the sum `b₁ + c₁` of the second leg and hypotenuse produced by
`fermatStep`. -/
theorem fermatStep_add_snd_eq {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    (fermatStep (a₀, b₀, c₀)).2.1 + (fermatStep (a₀, b₀, c₀)).2.2 =
      c₀ ^ 3 / (a₀ ^ 2 - b₀ ^ 2) := by
  have hc : c₀ ≠ 0 := ht.c_ne_zero
  have hsub : a₀ ^ 2 - b₀ ^ 2 ≠ 0 := ht.sq_sub_sq_ne_zero
  simp only [snd_fst_fermatStep, snd_snd_fermatStep]
  field_simp
  ring

/-- Fermat's algorithm maps a rational Pythagorean `A`-triple `(a₀, b₀, c₀)` for a congruent
number `A` to another rational Pythagorean `A`-triple. -/
theorem fermatStep_isRatPythagoreanTriple {A : ℤ} (hA : IsCongruentNumber A)
    {a₀ b₀ c₀ : ℚ} (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    IsRatPythagoreanTriple A (fermatStep (a₀, b₀, c₀)).1
      (fermatStep (a₀, b₀, c₀)).2.1 (fermatStep (a₀, b₀, c₀)).2.2 := by
  have hd : 2 * c₀ * (a₀ ^ 2 - b₀ ^ 2) ≠ 0 := fermatStep_denom_ne_zero ht
  have hmul : (fermatStep (a₀, b₀, c₀)).1 * (fermatStep (a₀, b₀, c₀)).2.1 = a₀ * b₀ :=
    fermatStep_mul_eq ht
  have hab_ne : (fermatStep (a₀, b₀, c₀)).1 * (fermatStep (a₀, b₀, c₀)).2.1 ≠ 0 := by
    rw [hmul]
    exact mul_ne_zero ht.a_ne_zero ht.b_ne_zero
  rw [isRatPythagoreanTriple_iff]
  refine ⟨hA.pos, left_ne_zero_of_mul hab_ne, right_ne_zero_of_mul hab_ne, ?_, ?_, ?_⟩
  · simp only [snd_snd_fermatStep]
    exact div_ne_zero (pow_four_add_four_mul_sq_pos ht).ne' hd
  · simp only [fst_fermatStep, snd_fst_fermatStep, snd_snd_fermatStep]
    field_simp
    ring
  · rw [hmul]
    exact ht.abs_area_eq

/-- Fermat's algorithm preserves `IsRatPythagoreanTriple A`. -/
theorem IsRatPythagoreanTriple.fermatStep {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    IsRatPythagoreanTriple A (fermatStep (a₀, b₀, c₀)).1
      (fermatStep (a₀, b₀, c₀)).2.1 (fermatStep (a₀, b₀, c₀)).2.2 :=
  fermatStep_isRatPythagoreanTriple ht.isCongruentNumber ht

/-- Fermat's algorithm maps `pythagoreanAreaSet` into itself, preserving the signed integer area
`A`. -/
theorem fermatStep_mem_pythagoreanAreaSet {a₀ b₀ c₀ : ℚ} {A : ℤ}
    (hq : (a₀, b₀, c₀, A) ∈ pythagoreanAreaSet) :
    ((fermatStep (a₀, b₀, c₀)).1, (fermatStep (a₀, b₀, c₀)).2.1,
      (fermatStep (a₀, b₀, c₀)).2.2, A) ∈ pythagoreanAreaSet := by
  have ha : a₀ ≠ 0 := a_ne_zero_of_mem_pythagoreanAreaSet hq
  have hb : b₀ ≠ 0 := b_ne_zero_of_mem_pythagoreanAreaSet hq
  have hc : c₀ ≠ 0 := c_ne_zero_of_mem_pythagoreanAreaSet hq
  obtain ⟨hA, hpyth, hab⟩ := mem_pythagoreanAreaSet_iff.mp hq
  have ht : IsRatPythagoreanTriple |A| a₀ b₀ c₀ := by
    rw [isRatPythagoreanTriple_iff]
    refine ⟨abs_pos.mpr hA, ha, hb, hc, hpyth, ?_⟩
    have hdiv : a₀ * b₀ / 2 = (A : ℚ) := by linarith
    rw [hdiv, Int.cast_abs]
  rw [mem_pythagoreanAreaSet_iff]
  exact ⟨hA, ht.fermatStep.sq_add_sq, (fermatStep_mul_eq ht).trans hab⟩

/-! ### Iteration of Fermat's algorithm and 2-adic valuation descent -/

/-- Iterates Fermat's algorithm `n` times starting from a rational triple `t = (a₀, b₀, c₀)`. -/
def fermatIter (t : ℚ × ℚ × ℚ) : ℕ → ℚ × ℚ × ℚ
  | 0 => t
  | n + 1 => fermatStep (fermatIter t n)

/-- Definitional unfolding of `fermatIter`. -/
theorem fermatIter_def (t : ℚ × ℚ × ℚ) (n : ℕ) :
    fermatIter t n =
      match n with
      | 0 => t
      | m + 1 => fermatStep (fermatIter t m) := by
  cases n <;> rfl

/-- Zero iterations of `fermatIter` return the initial triple `t`. -/
@[simp, grind =]
theorem fermatIter_zero (t : ℚ × ℚ × ℚ) :
    fermatIter t 0 = t :=
  (rfl)

/-- Successor step of `fermatIter`. -/
@[simp, grind =]
theorem fermatIter_succ (t : ℚ × ℚ × ℚ) (n : ℕ) :
    fermatIter t (n + 1) = fermatStep (fermatIter t n) :=
  (rfl)

/-- `fermatIter t n` agrees with `fermatStep^[n] t`. -/
theorem fermatIter_eq_iterate (t : ℚ × ℚ × ℚ) (n : ℕ) :
    fermatIter t n = fermatStep^[n] t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fermatIter_succ, ih, Function.iterate_succ_apply']

/-- Every iterate `fermatIter (a₀, b₀, c₀) n` of a rational Pythagorean `A`-triple is a rational
Pythagorean `A`-triple. -/
nonrec theorem IsRatPythagoreanTriple.fermatIter {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) (n : ℕ) :
    IsRatPythagoreanTriple A (fermatIter (a₀, b₀, c₀) n).1
      (fermatIter (a₀, b₀, c₀) n).2.1 (fermatIter (a₀, b₀, c₀) n).2.2 := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    rw [fermatIter_succ]
    rcases h : fermatIter (a₀, b₀, c₀) n with ⟨aₙ, bₙ, cₙ⟩
    rw [h] at ih
    exact ih.fermatStep

/-- Every iterate `fermatIter (a₀, b₀, c₀) n` preserves the signed leg product `a₀ * b₀`. -/
theorem fermatIter_mul_eq {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) (n : ℕ) :
    (fermatIter (a₀, b₀, c₀) n).1 * (fermatIter (a₀, b₀, c₀) n).2.1 = a₀ * b₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have iht := ht.fermatIter n
    rw [fermatIter_succ]
    rcases h : fermatIter (a₀, b₀, c₀) n with ⟨aₙ, bₙ, cₙ⟩
    rw [h] at iht ih
    exact (fermatStep_mul_eq iht).trans ih

/-- Every iterate `fermatIter (a₀, b₀, c₀) n` preserves membership in `pythagoreanAreaSet`. -/
theorem fermatIter_mem_pythagoreanAreaSet {a₀ b₀ c₀ : ℚ} {A : ℤ}
    (hq : (a₀, b₀, c₀, A) ∈ pythagoreanAreaSet) (n : ℕ) :
    ((fermatIter (a₀, b₀, c₀) n).1, (fermatIter (a₀, b₀, c₀) n).2.1,
      (fermatIter (a₀, b₀, c₀) n).2.2, A) ∈ pythagoreanAreaSet := by
  induction n with
  | zero => exact hq
  | succ n ih =>
    rw [fermatIter_succ]
    rcases h : fermatIter (a₀, b₀, c₀) n with ⟨aₙ, bₙ, cₙ⟩
    rw [h] at ih
    exact fermatStep_mem_pythagoreanAreaSet ih

private theorem padicValRat_abs (p : ℕ) (q : ℚ) : padicValRat p |q| = padicValRat p q := by
  rcases abs_choice q with h | h <;> simp [h]

private theorem padicValRat_two_two : padicValRat 2 (2 : ℚ) = 1 := by
  simpa using padicValRat.self (p := 2) (by decide)

private theorem padicValRat_two_ne_of_sq_add_sq {a₀ b₀ c₀ : ℚ} (ha : a₀ ≠ 0) (hb : b₀ ≠ 0)
    (hpyth : a₀ ^ 2 + b₀ ^ 2 = c₀ ^ 2) :
    padicValRat 2 a₀ ≠ padicValRat 2 b₀ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hval
  let q : ℚ := b₀ / a₀
  let r : ℚ := c₀ / a₀
  have hq0 : q ≠ 0 := div_ne_zero hb ha
  have hq_val : padicValRat 2 q = 0 := by
    rw [padicValRat.div hb ha, hval, sub_self]
  have hnum_den := Rat.num_or_den_zero_padicVal q Nat.prime_two
  have hnum_zero : padicValInt 2 q.num = 0 := by
    rw [padicValRat_def] at hq_val
    omega
  have hden_zero : multiplicity 2 q.den = 0 := by
    rw [padicValRat_def] at hq_val
    omega
  have hu_ndvd : ¬ (2 : ℤ) ∣ q.num := by
    rcases padicValInt.eq_zero_iff.mp hnum_zero with h1 | h0 | hnd
    · omega
    · exact absurd h0 (Rat.num_ne_zero.mpr hq0)
    · exact hnd
  have hv_ndvd : ¬ (2 : ℤ) ∣ (q.den : ℤ) := by
    rcases Nat.multiplicity_eq_zero_iff.mp hden_zero with h1 | h0 | hnd
    · omega
    · exact absurd h0 q.den_nz
    · exact Int.ofNat_dvd.not.mpr hnd
  let u : ℤ := q.num
  let v : ℤ := q.den
  have hu : u = 2 * (u / 2) + 1 := by omega
  have hv : v = 2 * (v / 2) + 1 := by omega
  let K : ℤ := 2 * ((v / 2) ^ 2 + v / 2 + (u / 2) ^ 2 + u / 2) + 1
  have hK_ne : K ≠ 0 := by omega
  have hK_ndvd : ¬ (2 : ℤ) ∣ K := by omega
  have hK_val : padicValInt 2 K = 0 := padicValInt.eq_zero_of_not_dvd hK_ndvd
  have hN : v ^ 2 + u ^ 2 = 2 * K := by
    dsimp only [K]
    conv_lhs => rw [hv, hu]
    ring
  have hr_eq : (r * (v : ℚ)) ^ 2 = (2 : ℚ) * (K : ℚ) := by
    have hv0 : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hq_eq : q = (u : ℚ) / (v : ℚ) := by
      dsimp only [u, v]
      exact (Rat.num_div_den q).symm
    have hr2 : r ^ 2 = 1 + q ^ 2 := by
      dsimp only [r, q]
      field_simp
      linarith [hpyth]
    have hcast : (v : ℚ) ^ 2 + (u : ℚ) ^ 2 = (2 : ℚ) * (K : ℚ) := by exact_mod_cast hN
    calc
      (r * (v : ℚ)) ^ 2 = r ^ 2 * (v : ℚ) ^ 2 := by ring
      _ = (1 + ((u : ℚ) / (v : ℚ)) ^ 2) * (v : ℚ) ^ 2 := by rw [hr2, hq_eq]
      _ = (v : ℚ) ^ 2 + (u : ℚ) ^ 2 := by field_simp
      _ = (2 : ℚ) * (K : ℚ) := hcast
  have hval_lhs : padicValRat 2 ((r * (v : ℚ)) ^ 2) = 2 * padicValRat 2 (r * (v : ℚ)) := by
    simp
  have hval_rhs : padicValRat 2 ((2 : ℚ) * (K : ℚ)) = 1 := by
    rw [padicValRat.mul two_ne_zero (Int.cast_ne_zero.mpr hK_ne),
      padicValRat_two_two, padicValRat.of_int, hK_val]
    omega
  have hcongr := congrArg (padicValRat 2) hr_eq
  rw [hval_lhs, hval_rhs] at hcongr
  omega

/-- The two legs of a rational Pythagorean `A`-triple have distinct 2-adic valuations. -/
theorem padicValRat_two_legs_ne {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    padicValRat 2 a₀ ≠ padicValRat 2 b₀ :=
  padicValRat_two_ne_of_sq_add_sq ht.a_ne_zero ht.b_ne_zero ht.sq_add_sq

/-- For a rational Pythagorean `A`-triple `(a₀, b₀, c₀)`, the 2-adic valuation of the hypotenuse
`c₀` equals `min (padicValRat 2 a₀) (padicValRat 2 b₀)`. -/
theorem padicValRat_two_hypotenuse_eq_min {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    padicValRat 2 c₀ = min (padicValRat 2 a₀) (padicValRat 2 b₀) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : padicValRat 2 a₀ ≠ padicValRat 2 b₀ := padicValRat_two_legs_ne ht
  have ha2_ne : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ht.a_ne_zero
  have hb2_ne : b₀ ^ 2 ≠ 0 := pow_ne_zero 2 ht.b_ne_zero
  have hc2_ne : a₀ ^ 2 + b₀ ^ 2 ≠ 0 := by
    rw [ht.sq_add_sq]
    exact pow_ne_zero 2 ht.c_ne_zero
  have ha2_val : padicValRat 2 (a₀ ^ 2) = 2 * padicValRat 2 a₀ := by simp
  have hb2_val : padicValRat 2 (b₀ ^ 2) = 2 * padicValRat 2 b₀ := by simp
  have hc2_val : padicValRat 2 (c₀ ^ 2) = 2 * padicValRat 2 c₀ := by simp
  have hmin := padicValRat.add_eq_min (p := 2) hc2_ne ha2_ne hb2_ne (by omega)
  rw [ht.sq_add_sq, hc2_val, ha2_val, hb2_val] at hmin
  omega

/-- Each application of Fermat's algorithm decreases the 2-adic valuation of the hypotenuse by
exactly `1`: `padicValRat 2 c₁ = padicValRat 2 c₀ - 1`. -/
theorem padicValRat_two_fermatStep_hypotenuse {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    padicValRat 2 (fermatStep (a₀, b₀, c₀)).2.2 = padicValRat 2 c₀ - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha : a₀ ≠ 0 := ht.a_ne_zero
  have hb : b₀ ≠ 0 := ht.b_ne_zero
  have hc : c₀ ≠ 0 := ht.c_ne_zero
  have hne : padicValRat 2 a₀ ≠ padicValRat 2 b₀ := padicValRat_two_legs_ne ht
  have hvc : padicValRat 2 c₀ = min (padicValRat 2 a₀) (padicValRat 2 b₀) :=
    padicValRat_two_hypotenuse_eq_min ht
  have hsub_ne : a₀ ^ 2 + (-b₀ ^ 2) ≠ 0 := by
    simpa [sub_eq_add_neg] using ht.sq_sub_sq_ne_zero
  have ha2_ne : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hnb2_ne : -b₀ ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hb)
  have ha2_val : padicValRat 2 (a₀ ^ 2) = 2 * padicValRat 2 a₀ := by simp
  have hnb2_val : padicValRat 2 (-b₀ ^ 2) = 2 * padicValRat 2 b₀ := by simp
  have hsub_val : padicValRat 2 (a₀ ^ 2 - b₀ ^ 2) = 2 * padicValRat 2 c₀ := by
    rw [sub_eq_add_neg, padicValRat.add_eq_min hsub_ne ha2_ne hnb2_ne (by omega),
      ha2_val, hnb2_val]
    omega
  have hc4_ne : c₀ ^ 4 ≠ 0 := pow_ne_zero 4 hc
  have hc4_val : padicValRat 2 (c₀ ^ 4) = 4 * padicValRat 2 c₀ := by simp
  have h4_eq : (4 : ℚ) = (2 : ℚ) * 2 := by norm_num
  have h4_val : padicValRat 2 (4 : ℚ) = 2 := by
    rw [h4_eq, padicValRat.mul two_ne_zero two_ne_zero, padicValRat_two_two]
    omega
  have hterm_ne : 4 * a₀ ^ 2 * b₀ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) ha2_ne) (pow_ne_zero 2 hb)
  have hterm_val :
      padicValRat 2 (4 * a₀ ^ 2 * b₀ ^ 2) = 2 + 2 * padicValRat 2 a₀ + 2 * padicValRat 2 b₀ := by
    rw [padicValRat.mul (mul_ne_zero (by norm_num) ha2_ne) (pow_ne_zero 2 hb),
      padicValRat.mul (by norm_num) ha2_ne, h4_val, ha2_val]
    simp
  have hnum_ne : c₀ ^ 4 + 4 * a₀ ^ 2 * b₀ ^ 2 ≠ 0 := (pow_four_add_four_mul_sq_pos ht).ne'
  have hnum_val : padicValRat 2 (c₀ ^ 4 + 4 * a₀ ^ 2 * b₀ ^ 2) = 4 * padicValRat 2 c₀ := by
    rw [padicValRat.add_eq_of_lt hnum_ne hc4_ne hterm_ne (by omega), hc4_val]
  have hden_ne : 2 * c₀ * (a₀ ^ 2 - b₀ ^ 2) ≠ 0 := fermatStep_denom_ne_zero ht
  have hden_val : padicValRat 2 (2 * c₀ * (a₀ ^ 2 - b₀ ^ 2)) = 3 * padicValRat 2 c₀ + 1 := by
    rw [padicValRat.mul (mul_ne_zero two_ne_zero hc) ht.sq_sub_sq_ne_zero,
      padicValRat.mul two_ne_zero hc, padicValRat_two_two, hsub_val]
    omega
  simp only [snd_snd_fermatStep]
  rw [padicValRat.div hnum_ne hden_ne, hnum_val, hden_val]
  omega

/-- After `n` iterations of Fermat's algorithm on a rational Pythagorean `A`-triple `(a₀, b₀, c₀)`,
the 2-adic valuation of the hypotenuse `cₙ` equals `padicValRat 2 c₀ - n`. -/
theorem padicValRat_two_fermatIter_hypotenuse {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) (n : ℕ) :
    padicValRat 2 (fermatIter (a₀, b₀, c₀) n).2.2 = padicValRat 2 c₀ - (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have iht := ht.fermatIter n
    rw [fermatIter_succ]
    rcases h : fermatIter (a₀, b₀, c₀) n with ⟨aₙ, bₙ, cₙ⟩
    rw [h] at iht ih
    rw [padicValRat_two_fermatStep_hypotenuse iht, ih]
    push_cast
    ring

/-- The map `n ↦ |(fermatIter (a₀, b₀, c₀) n).2.2|` sending an iteration count `n` to the absolute
hypotenuse `|cₙ|` is injective. -/
theorem injective_abs_hypotenuse_fermatIter {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    Function.Injective (fun n : ℕ => |(fermatIter (a₀, b₀, c₀) n).2.2|) := by
  intro n n' heq
  have hval := congrArg (padicValRat 2) heq
  rw [padicValRat_abs, padicValRat_abs, padicValRat_two_fermatIter_hypotenuse ht n,
    padicValRat_two_fermatIter_hypotenuse ht n'] at hval
  omega

/-- Fermat's theorem on iterated rational Pythagorean `A`-triples: for a congruent number `A`, any
rational Pythagorean `A`-triple `(a₀, b₀, c₀)`, and any distinct `n, n' : ℕ`, the iterated
hypotenuses satisfy `|cₙ| ≠ |cₙ'|`. -/
theorem abs_hypotenuse_fermatIter_ne {A : ℤ} (hA : IsCongruentNumber A)
    {a₀ b₀ c₀ : ℚ} (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) {n n' : ℕ} (hnn' : n ≠ n') :
    |(fermatIter (a₀, b₀, c₀) n).2.2| ≠ |(fermatIter (a₀, b₀, c₀) n').2.2| := by
  have ht' : IsRatPythagoreanTriple A a₀ b₀ c₀ :=
    isRatPythagoreanTriple_iff.mpr
      ⟨hA.pos, ht.a_ne_zero, ht.b_ne_zero, ht.c_ne_zero, ht.sq_add_sq, ht.abs_area_eq⟩
  exact (injective_abs_hypotenuse_fermatIter ht').ne hnn'

/-- All triples `fermatIter (a₀, b₀, c₀) n` generated by iterating Fermat's algorithm on a rational
Pythagorean `A`-triple are pairwise distinct. -/
theorem injective_fermatIter {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    Function.Injective (fermatIter (a₀, b₀, c₀)) := by
  intro n n' heq
  have hhyp : |(fermatIter (a₀, b₀, c₀) n).2.2| = |(fermatIter (a₀, b₀, c₀) n').2.2| := by
    rw [heq]
  exact injective_abs_hypotenuse_fermatIter ht hhyp

/-! ### Radical reformulation of Fermat's algorithm -/

/-- The radical reformulation of Fermat's step sending `(a₀, b₀, c₀)` to
`(4 A c₀ / s, s / (2 c₀), (c₀^4 + 16 A^2) / (2 c₀ s))` where `s = |a₀^2 - b₀^2|`. -/
def fermatStepSqrt (A : ℤ) (t : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  let a₀ := t.1
  let b₀ := t.2.1
  let c₀ := t.2.2
  let s := |a₀ ^ 2 - b₀ ^ 2|
  (4 * (A : ℚ) * c₀ / s,
   s / (2 * c₀),
   (c₀ ^ 4 + 16 * (A : ℚ) ^ 2) / (2 * c₀ * s))

/-- Definitional unfolding of `fermatStepSqrt`. -/
theorem fermatStepSqrt_def (A : ℤ) (t : ℚ × ℚ × ℚ) :
    fermatStepSqrt A t =
      let a₀ := t.1
      let b₀ := t.2.1
      let c₀ := t.2.2
      let s := |a₀ ^ 2 - b₀ ^ 2|
      (4 * (A : ℚ) * c₀ / s,
       s / (2 * c₀),
       (c₀ ^ 4 + 16 * (A : ℚ) ^ 2) / (2 * c₀ * s)) :=
  (rfl)

/-- First coordinate of `fermatStepSqrt A t`. -/
@[simp, grind =]
theorem fst_fermatStepSqrt (A : ℤ) (t : ℚ × ℚ × ℚ) :
    (fermatStepSqrt A t).1 = 4 * (A : ℚ) * t.2.2 / |t.1 ^ 2 - t.2.1 ^ 2| :=
  (rfl)

/-- Second coordinate of `fermatStepSqrt A t`. -/
@[simp, grind =]
theorem snd_fst_fermatStepSqrt (A : ℤ) (t : ℚ × ℚ × ℚ) :
    (fermatStepSqrt A t).2.1 = |t.1 ^ 2 - t.2.1 ^ 2| / (2 * t.2.2) :=
  (rfl)

/-- Third (hypotenuse) coordinate of `fermatStepSqrt A t`. -/
@[simp, grind =]
theorem snd_snd_fermatStepSqrt (A : ℤ) (t : ℚ × ℚ × ℚ) :
    (fermatStepSqrt A t).2.2 =
      (t.2.2 ^ 4 + 16 * (A : ℚ) ^ 2) / (2 * t.2.2 * |t.1 ^ 2 - t.2.1 ^ 2|) :=
  (rfl)

/-- Over `ℝ`, the radicand `c₀^4 - 16 * A^2` is strictly positive for any rational Pythagorean
`A`-triple `(a₀, b₀, c₀)`. -/
theorem real_pow_four_sub_sixteen_mul_sq_pos {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    0 < (c₀ : ℝ) ^ 4 - 16 * (A : ℝ) ^ 2 := by
  exact_mod_cast pow_four_sub_sixteen_mul_sq_pos ht

/-- Over `ℝ`, `√(c₀^4 - 16 * A^2) = |a₀^2 - b₀^2|` for any rational Pythagorean `A`-triple
`(a₀, b₀, c₀)`. -/
theorem real_sqrt_pow_four_sub_sixteen_mul_sq {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    Real.sqrt ((c₀ : ℝ) ^ 4 - 16 * (A : ℝ) ^ 2) = |(a₀ : ℝ) ^ 2 - (b₀ : ℝ) ^ 2| := by
  have hsq : (c₀ : ℝ) ^ 4 - 16 * (A : ℝ) ^ 2 = ((a₀ : ℝ) ^ 2 - (b₀ : ℝ) ^ 2) ^ 2 := by
    exact_mod_cast pow_four_sub_sixteen_mul_sq_eq ht
  rw [hsq, Real.sqrt_sq_eq_abs]

/-- Real cast of the first coordinate of `fermatStepSqrt` in terms of `√(c₀^4 - 16 * A^2)`. -/
theorem coe_fst_fermatStepSqrt {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    ((fermatStepSqrt A (a₀, b₀, c₀)).1 : ℝ) =
      4 * (A : ℝ) * (c₀ : ℝ) / Real.sqrt ((c₀ : ℝ) ^ 4 - 16 * (A : ℝ) ^ 2) := by
  simp only [fst_fermatStepSqrt]
  push_cast
  rw [real_sqrt_pow_four_sub_sixteen_mul_sq ht]

/-- Real cast of the second coordinate of `fermatStepSqrt` in terms of `√(c₀^4 - 16 * A^2)`. -/
theorem coe_snd_fst_fermatStepSqrt {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    ((fermatStepSqrt A (a₀, b₀, c₀)).2.1 : ℝ) =
      Real.sqrt ((c₀ : ℝ) ^ 4 - 16 * (A : ℝ) ^ 2) / (2 * (c₀ : ℝ)) := by
  simp only [snd_fst_fermatStepSqrt]
  push_cast
  rw [real_sqrt_pow_four_sub_sixteen_mul_sq ht]

/-- Real cast of the hypotenuse coordinate of `fermatStepSqrt` in terms of `√(c₀^4 - 16 * A^2)`. -/
theorem coe_snd_snd_fermatStepSqrt {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    ((fermatStepSqrt A (a₀, b₀, c₀)).2.2 : ℝ) =
      ((c₀ : ℝ) ^ 4 + 16 * (A : ℝ) ^ 2) /
        (2 * (c₀ : ℝ) * Real.sqrt ((c₀ : ℝ) ^ 4 - 16 * (A : ℝ) ^ 2)) := by
  simp only [snd_snd_fermatStepSqrt]
  push_cast
  rw [real_sqrt_pow_four_sub_sixteen_mul_sq ht]

/-- Componentwise absolute values of `fermatStepSqrt A (a₀, b₀, c₀)` coincide with those of
`fermatStep (a₀, b₀, c₀)`. -/
theorem abs_fermatStepSqrt_eq_abs_fermatStep {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    (|(fermatStepSqrt A (a₀, b₀, c₀)).1|,
     |(fermatStepSqrt A (a₀, b₀, c₀)).2.1|,
     |(fermatStepSqrt A (a₀, b₀, c₀)).2.2|) =
      (|(fermatStep (a₀, b₀, c₀)).1|,
       |(fermatStep (a₀, b₀, c₀)).2.1|,
       |(fermatStep (a₀, b₀, c₀)).2.2|) := by
  have hc : |c₀| ≠ 0 := abs_ne_zero.mpr ht.c_ne_zero
  have hs_pos : 0 < |a₀ ^ 2 - b₀ ^ 2| := abs_pos.mpr ht.sq_sub_sq_ne_zero
  have hs_ne : |a₀ ^ 2 - b₀ ^ 2| ≠ 0 := hs_pos.ne'
  have hA_pos : (0 : ℚ) < (A : ℚ) := Int.cast_pos.mpr ht.pos
  have hab_abs : |a₀| * |b₀| = 2 * (A : ℚ) := by
    have hdiv := ht.abs_area_eq
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 2)] at hdiv
    linarith
  simp only [fst_fermatStepSqrt, snd_fst_fermatStepSqrt, snd_snd_fermatStepSqrt,
    fst_fermatStep, snd_fst_fermatStep, snd_snd_fermatStep]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 4),
      abs_of_pos hA_pos, abs_abs, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℚ) < 4), abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℚ) < 2)]
    rw [mul_assoc (4 * |c₀| ^ 2) |a₀| |b₀|, hab_abs]
    field_simp
  · rw [pow_four_sub_four_mul_sq_eq ht, abs_div, abs_div, abs_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℚ) < 2), abs_pow, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℚ) < 2)]
    field_simp
  · rw [← pow_four_add_sixteen_mul_sq_eq ht, abs_div, abs_div,
      abs_of_pos (pow_four_add_sixteen_mul_sq_pos ht), abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℚ) < 2), abs_abs, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℚ) < 2)]

/-- The product of the two legs produced by `fermatStepSqrt A (a₀, b₀, c₀)` equals `2 * A`. -/
theorem fermatStepSqrt_mul_eq {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    (fermatStepSqrt A (a₀, b₀, c₀)).1 * (fermatStepSqrt A (a₀, b₀, c₀)).2.1 = 2 * (A : ℚ) := by
  have hc : c₀ ≠ 0 := ht.c_ne_zero
  have hs : |a₀ ^ 2 - b₀ ^ 2| ≠ 0 := abs_ne_zero.mpr ht.sq_sub_sq_ne_zero
  simp only [fst_fermatStepSqrt, snd_fst_fermatStepSqrt]
  field_simp
  ring

/-- The radical reformulation `fermatStepSqrt A` maps a rational Pythagorean `A`-triple for a
congruent number `A` to a rational Pythagorean `A`-triple. -/
theorem fermatStepSqrt_isRatPythagoreanTriple {A : ℤ} (hA : IsCongruentNumber A)
    {a₀ b₀ c₀ : ℚ} (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    IsRatPythagoreanTriple A (fermatStepSqrt A (a₀, b₀, c₀)).1
      (fermatStepSqrt A (a₀, b₀, c₀)).2.1 (fermatStepSqrt A (a₀, b₀, c₀)).2.2 := by
  have habs := abs_fermatStepSqrt_eq_abs_fermatStep ht
  have ha_abs : |(fermatStepSqrt A (a₀, b₀, c₀)).1| = |(fermatStep (a₀, b₀, c₀)).1| :=
    congrArg Prod.fst habs
  have hb_abs : |(fermatStepSqrt A (a₀, b₀, c₀)).2.1| = |(fermatStep (a₀, b₀, c₀)).2.1| :=
    congrArg (fun t => t.2.1) habs
  have hc_abs : |(fermatStepSqrt A (a₀, b₀, c₀)).2.2| = |(fermatStep (a₀, b₀, c₀)).2.2| :=
    congrArg (fun t => t.2.2) habs
  have hstep := ht.fermatStep
  rw [isRatPythagoreanTriple_iff]
  refine ⟨hA.pos, ?_, ?_, ?_, ?_, ?_⟩
  · exact abs_ne_zero.mp (ha_abs.symm ▸ abs_ne_zero.mpr hstep.a_ne_zero)
  · exact abs_ne_zero.mp (hb_abs.symm ▸ abs_ne_zero.mpr hstep.b_ne_zero)
  · exact abs_ne_zero.mp (hc_abs.symm ▸ abs_ne_zero.mpr hstep.c_ne_zero)
  · calc
      (fermatStepSqrt A (a₀, b₀, c₀)).1 ^ 2 + (fermatStepSqrt A (a₀, b₀, c₀)).2.1 ^ 2 =
          |(fermatStepSqrt A (a₀, b₀, c₀)).1| ^ 2 + |(fermatStepSqrt A (a₀, b₀, c₀)).2.1| ^ 2 := by
        simp [sq_abs]
      _ = |(fermatStep (a₀, b₀, c₀)).1| ^ 2 + |(fermatStep (a₀, b₀, c₀)).2.1| ^ 2 := by
        rw [ha_abs, hb_abs]
      _ = (fermatStep (a₀, b₀, c₀)).1 ^ 2 + (fermatStep (a₀, b₀, c₀)).2.1 ^ 2 := by
        simp [sq_abs]
      _ = (fermatStep (a₀, b₀, c₀)).2.2 ^ 2 := hstep.sq_add_sq
      _ = |(fermatStep (a₀, b₀, c₀)).2.2| ^ 2 := (sq_abs _).symm
      _ = |(fermatStepSqrt A (a₀, b₀, c₀)).2.2| ^ 2 := by rw [← hc_abs]
      _ = (fermatStepSqrt A (a₀, b₀, c₀)).2.2 ^ 2 := sq_abs _
  · have hdiv : (fermatStepSqrt A (a₀, b₀, c₀)).1 * (fermatStepSqrt A (a₀, b₀, c₀)).2.1 / 2 =
        (A : ℚ) := by
      have hmul := fermatStepSqrt_mul_eq ht
      linarith
    rw [hdiv, abs_of_pos (Int.cast_pos.mpr hA.pos)]

/-- `fermatStepSqrt A` preserves `IsRatPythagoreanTriple A`. -/
theorem IsRatPythagoreanTriple.fermatStepSqrt {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    IsRatPythagoreanTriple A (fermatStepSqrt A (a₀, b₀, c₀)).1
      (fermatStepSqrt A (a₀, b₀, c₀)).2.1 (fermatStepSqrt A (a₀, b₀, c₀)).2.2 :=
  fermatStepSqrt_isRatPythagoreanTriple ht.isCongruentNumber ht

/-- Radical reformulation of Fermat's algorithm: for a congruent number `A` and a rational
Pythagorean `A`-triple `(a₀, b₀, c₀)`, the real expressions
`4 A c₀ / √(c₀^4 - 16 A^2)`, `√(c₀^4 - 16 A^2) / (2 c₀)`, and
`(c₀^4 + 16 A^2) / (2 c₀ √(c₀^4 - 16 A^2))` are rational numbers `(a₁, b₁, c₁)` forming a rational
Pythagorean `A`-triple. -/
theorem exists_ratPythagoreanTriple_eq_sqrt_formula {A : ℤ} (hA : IsCongruentNumber A)
    {a₀ b₀ c₀ : ℚ} (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    ∃ a₁ b₁ c₁ : ℚ,
      (a₁ : ℝ) = 4 * (A : ℝ) * (c₀ : ℝ) / Real.sqrt ((c₀ : ℝ) ^ 4 - 16 * (A : ℝ) ^ 2) ∧
      (b₁ : ℝ) = Real.sqrt ((c₀ : ℝ) ^ 4 - 16 * (A : ℝ) ^ 2) / (2 * (c₀ : ℝ)) ∧
      (c₁ : ℝ) =
        ((c₀ : ℝ) ^ 4 + 16 * (A : ℝ) ^ 2) /
          (2 * (c₀ : ℝ) * Real.sqrt ((c₀ : ℝ) ^ 4 - 16 * (A : ℝ) ^ 2)) ∧
      IsRatPythagoreanTriple A a₁ b₁ c₁ :=
  ⟨(fermatStepSqrt A (a₀, b₀, c₀)).1,
   (fermatStepSqrt A (a₀, b₀, c₀)).2.1,
   (fermatStepSqrt A (a₀, b₀, c₀)).2.2,
   coe_fst_fermatStepSqrt ht,
   coe_snd_fst_fermatStepSqrt ht,
   coe_snd_snd_fermatStepSqrt ht,
   fermatStepSqrt_isRatPythagoreanTriple hA ht⟩

/-! ### Concrete benchmark examples (`A = 6` and `A = 7`) -/

/-- Applying `fermatStep` to the classical `6`-triple `(3, 4, 5)` yields
`(-120 / 7, -7 / 10, -1201 / 70)`. -/
theorem fermatStep_three_four_five :
    fermatStep (3, 4, 5) = (-120 / 7, -7 / 10, -1201 / 70) := by
  rw [fermatStep_def]
  norm_num

/-- Applying `fermatStepSqrt 6` to `(3, 4, 5)` yields `(120 / 7, 7 / 10, 1201 / 70)`. -/
theorem fermatStepSqrt_six_three_four_five :
    fermatStepSqrt 6 (3, 4, 5) = (120 / 7, 7 / 10, 1201 / 70) := by
  rw [fermatStepSqrt_def]
  norm_num

/-- Iterating `fermatIter` on `(24 / 5, 35 / 12, 337 / 60)` produces infinitely many rational
Pythagorean `7`-triples with pairwise distinct absolute hypotenuses. -/
theorem infinite_hypotenuses_seven :
    Function.Injective (fun n : ℕ => |(fermatIter (24 / 5, 35 / 12, 337 / 60) n).2.2|) :=
  injective_abs_hypotenuse_fermatIter isRatPythagoreanTriple_seven_example

end Papers.arxiv_1803_09604
