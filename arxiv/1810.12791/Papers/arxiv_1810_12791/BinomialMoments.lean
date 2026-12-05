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

public import Papers.arxiv_1810_12791.StirlingMoments
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Central Moments of the Binomial Distribution

Formalizes the binomial central-moment bounds of Appendix B of Thomas F. Bloom and Olof Sisask,
*"Logarithmic bounds for Roth's theorem via almost-periodicity"* (`arXiv:1810.12791`,
Discrete Analysis 2019:4): the Kendall–Stuart recurrence (`binomialCentralMomentSum_recurrence`),
polynomial domination by `binomMomentBoundPoly`, uniform even-moment bounds for binomial laws,
and finite empirical Bernoulli average bounds (`expect_abs_empirical_bernoulli_sub_pow_two_mul_le`).

## Main declarations

- `Papers.arxiv_1810_12791.binomialCentralMomentSum`,
  `Papers.arxiv_1810_12791.integral_sub_pow_of_hasLaw_binomial`,
  `Papers.arxiv_1810_12791.centralMoment_of_hasLaw_binomial`,
  `Papers.arxiv_1810_12791.binomialCentralMomentSum_nonneg_of_le_half`,
  `Papers.arxiv_1810_12791.binomialCentralMomentSum_recurrence`.
- `Papers.arxiv_1810_12791.binomialCentralMomentSum_le_eval_binomMomentBoundPoly`,
  `Papers.arxiv_1810_12791.centralMoment_le_eval_binomMomentBoundPoly`.
- `Papers.arxiv_1810_12791.binomialCentralMomentSum_two_mul_le`,
  `Papers.arxiv_1810_12791.binomialCentralMomentSum_div_pow_two_mul_le`,
  `Papers.arxiv_1810_12791.integral_abs_sub_pow_two_mul_le_of_hasLaw_binomial`,
  `Papers.arxiv_1810_12791.integral_abs_div_sub_pow_two_mul_le_of_hasLaw_binomial`,
  `Papers.arxiv_1810_12791.expect_abs_empirical_bernoulli_sub_pow_two_mul_le`.

## Source correspondence

Source: `bloomsisask2019.tex` (`arXiv:1810.12791`, Appendix B):
- Equation (B.1) (`\eqref{eqn:mu_rec}`, lines 745–753): `binomialCentralMomentSum`,
  `binomialCentralMomentSum_nonneg_of_le_half`, `binomialCentralMomentSum_recurrence`.
- Proposition B.3 (`\label{prop:polymoments}`, lines 755–765):
  `binomialCentralMomentSum_le_eval_binomMomentBoundPoly`,
  `centralMoment_le_eval_binomMomentBoundPoly`.
- Lemma B.2 (`\label{lemma:binmoments}`, lines 725–731): `binomialCentralMomentSum_two_mul_le`,
  `binomialCentralMomentSum_div_pow_two_mul_le`,
  `integral_abs_sub_pow_two_mul_le_of_hasLaw_binomial`,
  `integral_abs_div_sub_pow_two_mul_le_of_hasLaw_binomial`.
- Lemma B.1 (`\label{lemma:probsampMeasureApp}`, lines 711–742):
  `expect_abs_empirical_bernoulli_sub_pow_two_mul_le`,
  `integral_pi_abs_bernoulli_avg_sub_pow_two_mul_le`, `integral_bernoulli_bounds`.

## Formalization notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_1810_12791

/-! ### Binomial central moments, Kendall–Stuart recurrence, and moment bounds -/

/-- The $r$-th central-moment sum of the binomial distribution with parameters $(n, p)$:
$\mu_r(n, p) = \sum_{j=0}^{n} \binom{n}{j} p^j (1 - p)^{n - j} (j - n p)^r$. -/
def binomialCentralMomentSum (n : ℕ) (p : ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) * ((j : ℝ) - (n : ℝ) * p) ^ r

/-- Definitional unfolding of `binomialCentralMomentSum`. -/
theorem binomialCentralMomentSum_def (n : ℕ) (p : ℝ) (r : ℕ) :
    binomialCentralMomentSum n p r = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) * ((j : ℝ) - (n : ℝ) * p) ^ r := rfl

private lemma sum_choose_pow_mul_one_sub_pow (n : ℕ) (p : ℝ) :
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) = 1 := by
  calc ∑ j ∈ range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)
      = ∑ j ∈ range (n + 1), p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
    _ = 1 := by simp

@[simp, grind =] theorem binomialCentralMomentSum_zero_right (n : ℕ) (p : ℝ) :
    binomialCentralMomentSum n p 0 = 1 := by
  simpa [binomialCentralMomentSum] using sum_choose_pow_mul_one_sub_pow n p

private lemma sum_mul_choose_pow_mul_one_sub_pow (n : ℕ) (p : ℝ) :
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) * (j : ℝ) = (n : ℝ) * p := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ' _ (m + 1)]; simp only [Nat.cast_zero, mul_zero, add_zero]
    have hterm : ∀ j ∈ range (m + 1),
        ((m + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m + 1 - (j + 1)) *
            ((j + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := fun j _ ↦ by
      have hch : ((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
      rw [Nat.succ_sub_succ_eq_sub, pow_succ]
      linarith [congrArg (· * (p * (p ^ j * (1 - p) ^ (m - j)))) hch]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_pow_mul_one_sub_pow, mul_one]

@[simp, grind =] theorem binomialCentralMomentSum_one_right (n : ℕ) (p : ℝ) :
    binomialCentralMomentSum n p 1 = 0 := by
  simp only [binomialCentralMomentSum, pow_one, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_mul_choose_pow_mul_one_sub_pow, sum_choose_pow_mul_one_sub_pow, one_mul, sub_self]

@[simp, grind =] theorem binomialCentralMomentSum_zero_left (p : ℝ) (r : ℕ) :
    binomialCentralMomentSum 0 p r = 0 ^ r := by simp [binomialCentralMomentSum]

/-- For any real random variable $X$ having law `Bin(ℝ, n, p)` under $P$,
$\int (X - n p)^r \,\mathrm{d}P$ equals `binomialCentralMomentSum n p r`. -/
theorem integral_sub_pow_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n : ℕ} {p : unitInterval} {X : Ω → ℝ} (hX : HasLaw X Bin(ℝ, n, p) P) (r : ℕ) :
    ∫ ω, (X ω - (n : ℝ) * (p : ℝ)) ^ r ∂P = binomialCentralMomentSum n (p : ℝ) r := by
  have hlaw := hX.integral_comp (f := fun x : ℝ ↦ (x - (n : ℝ) * (p : ℝ)) ^ r)
    (((measurable_id.sub measurable_const).pow_const r).aestronglyMeasurable)
  dsimp only [Function.comp_def] at hlaw
  rw [hlaw, integral_map_cast_binomial, ← n.range_succ_eq_Iic, binomialCentralMomentSum]
  simp only [smul_eq_mul]

/-- For any real random variable $X$ having law `Bin(ℝ, n, p)` under $P$, `centralMoment X r P`
equals `binomialCentralMomentSum n p r`. -/
theorem centralMoment_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n : ℕ} {p : unitInterval} {X : Ω → ℝ} (hX : HasLaw X Bin(ℝ, n, p) P) (r : ℕ) :
    centralMoment X r P = binomialCentralMomentSum n (p : ℝ) r := by
  rw [centralMoment, integral_of_hasLaw_binomial hX, mul_comm (p : ℝ) (n : ℝ)]
  exact integral_sub_pow_of_hasLaw_binomial hX r

private lemma binomialCentralMomentSum_succ_left (n : ℕ) (p : ℝ) (r : ℕ) :
    binomialCentralMomentSum (n + 1) p r =
      ∑ k ∈ range (r + 1), (r.choose k : ℝ) * binomialCentralMomentSum n p k *
        ((1 - p) * (-p) ^ (r - k) + p * (1 - p) ^ (r - k)) := by
  let w (j : ℕ) : ℝ := (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)
  let d (j : ℕ) : ℝ := (j : ℝ) - (n : ℝ) * p
  have hsplit : binomialCentralMomentSum (n + 1) p r =
      (1 - p) * (∑ j ∈ range (n + 1), w j * (d j + (-p)) ^ r) +
        p * ∑ j ∈ range (n + 1), w j * (d j + (1 - p)) ^ r := by
    rw [binomialCentralMomentSum, Finset.sum_range_succ' _ (n + 1)]
    have hsum_i : ∑ i ∈ range (n + 1), ((n + 1).choose (i + 1) : ℝ) * p ^ (i + 1) *
          (1 - p) ^ (n + 1 - (i + 1)) * (((i + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * p) ^ r =
        (∑ i ∈ range (n + 1), (n.choose (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (n - i) *
            (d (i + 1) + (-p)) ^ r) + p * ∑ i ∈ range (n + 1), w i * (d i + (1 - p)) ^ r := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [w, d]; rw [Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, Nat.cast_add, pow_succ]
      push_cast; ring
    have hfirst : (∑ i ∈ range (n + 1), (n.choose (i + 1) : ℝ) * p ^ (i + 1) *
          (1 - p) ^ (n - i) * (d (i + 1) + (-p)) ^ r) +
        ((n + 1).choose 0 : ℝ) * p ^ 0 * (1 - p) ^ (n + 1 - 0) *
          ((0 : ℕ) - ((n + 1 : ℕ) : ℝ) * p) ^ r =
        (1 - p) * ∑ j ∈ range (n + 1), w j * (d j + (-p)) ^ r := by
      rw [Finset.sum_range_succ _ n, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul,
        zero_mul, add_zero, Finset.mul_sum, Finset.sum_range_succ' _ n]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin := Finset.mem_range.mp hi
        dsimp [w]; rw [show n - i = (n - (i + 1)) + 1 by omega, pow_succ]; ring
      · dsimp [w, d]; simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
          Nat.cast_zero, pow_succ]; push_cast; ring
    linarith
  have hexpand (c : ℝ) : ∑ j ∈ range (n + 1), w j * (d j + c) ^ r =
      ∑ k ∈ range (r + 1), (r.choose k : ℝ) * binomialCentralMomentSum n p k * c ^ (r - k) := by
    have hterm : ∀ j ∈ range (n + 1), w j * (d j + c) ^ r =
        ∑ k ∈ range (r + 1), (r.choose k : ℝ) * (w j * d j ^ k) * c ^ (r - k) :=
      fun j _ ↦ by rw [add_pow, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, binomialCentralMomentSum, w, d]
  rw [hsplit, hexpand (-p), hexpand (1 - p), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bernoulli_central_moment_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (m : ℕ) :
    0 ≤ (1 - p) * (-p) ^ m + p * (1 - p) ^ m := by
  cases m with
  | zero => simp
  | succ d =>
    have hpow : (-p) ^ d ≤ (1 - p) ^ d := (le_abs_self _).trans <| by
      rw [abs_pow, abs_neg, abs_of_nonneg hp0]; exact pow_le_pow_left₀ hp0 (by linarith) d
    rw [show (1 - p) * (-p) ^ (d + 1) + p * (1 - p) ^ (d + 1) =
      p * (1 - p) * ((1 - p) ^ d - (-p) ^ d) by simp only [pow_succ]; ring]
    exact mul_nonneg (mul_nonneg hp0 (by linarith)) (sub_nonneg.mpr hpow)

/-- For $0 \le p \le 1 / 2$, every central moment $\mu_r(n, p)$ is nonnegative. -/
theorem binomialCentralMomentSum_nonneg_of_le_half {n r : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) : 0 ≤ binomialCentralMomentSum n p r := by
  induction n generalizing r with
  | zero => rw [binomialCentralMomentSum_zero_left]; positivity
  | succ n ih =>
    rw [binomialCentralMomentSum_succ_left]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (by positivity) (ih (r := k)))
      (bernoulli_central_moment_nonneg hp0 hp1 (r - k))

private lemma binomial_shift_sum_eq (n m : ℕ) (p : ℝ) :
    (1 - p) * (∑ k ∈ range (n + 1),
        (k : ℝ) * (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * ((k : ℝ) - (n : ℝ) * p) ^ m) =
      p * ∑ j ∈ range (n + 1), ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) *
        ((j : ℝ) + 1 - (n : ℝ) * p) ^ m := by
  cases n with
  | zero => simp
  | succ u =>
    rw [Finset.sum_range_succ' _ (u + 1)]; simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ (fun j ↦ ((u + 1 - j : ℕ) : ℝ) * ((u + 1).choose j : ℝ) *
      p ^ j * (1 - p) ^ (u + 1 - j) * ((j : ℝ) + 1 - ((u + 1 : ℕ) : ℝ) * p) ^ m) (u + 1)]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hju := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : ((j + 1 : ℕ) : ℝ) * ((u + 1).choose (j + 1) : ℝ) =
        ((u + 1 - j : ℕ) : ℝ) * ((u + 1).choose j : ℝ) := by
      have h := Nat.choose_succ_right_eq (u + 1) j
      exact_mod_cast (by linarith : (j + 1) * (u + 1).choose (j + 1) =
        (u + 1 - j) * (u + 1).choose j)
    rw [Nat.succ_sub_succ_eq_sub, show u + 1 - j = (u - j) + 1 by omega, pow_succ p j,
      pow_succ (1 - p) (u - j), show (((j + 1 : ℕ) : ℝ) - ((u + 1 : ℕ) : ℝ) * p) =
        (j : ℝ) + 1 - ((u + 1 : ℕ) : ℝ) * p by push_cast; ring]
    calc (1 - p) * (((j + 1 : ℕ) : ℝ) * ((u + 1).choose (j + 1) : ℝ) * (p ^ j * p) *
          (1 - p) ^ (u - j) * ((j : ℝ) + 1 - ((u + 1 : ℕ) : ℝ) * p) ^ m)
        = (((j + 1 : ℕ) : ℝ) * ((u + 1).choose (j + 1) : ℝ)) *
            (p * p ^ j * ((1 - p) ^ (u - j) * (1 - p)) *
              ((j : ℝ) + 1 - ((u + 1 : ℕ) : ℝ) * p) ^ m) := by ring
      _ = _ := by rw [hch, show (u - j + 1 : ℕ) = u + 1 - j by omega]; ring

private lemma binomialCentralMomentSum_add_two (n d : ℕ) (p : ℝ) :
    binomialCentralMomentSum n p (d + 2) =
      (n : ℝ) * p * (1 - p) *
          ∑ i ∈ range (d + 1), ((d + 1).choose i : ℝ) * binomialCentralMomentSum n p i -
        p * ∑ i ∈ range (d + 1), ((d + 1).choose i : ℝ) * binomialCentralMomentSum n p (i + 1) := by
  let μ := binomialCentralMomentSum n p
  let w (j : ℕ) : ℝ := (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)
  let s (j : ℕ) : ℝ := (j : ℝ) - (n : ℝ) * p
  have hshift := binomial_shift_sum_eq n (d + 1) p
  have hlhs : (1 - p) * (∑ k ∈ range (n + 1),
        (k : ℝ) * (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * s k ^ (d + 1)) =
      (1 - p) * μ (d + 2) + (n : ℝ) * p * (1 - p) * μ (d + 1) := by
    have hterm : ∀ k ∈ range (n + 1),
        (k : ℝ) * (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * s k ^ (d + 1) =
          w k * s k ^ (d + 2) + (n : ℝ) * p * (w k * s k ^ (d + 1)) := fun k _ ↦ by
      dsimp [w, s]; rw [pow_succ ((k : ℝ) - (n : ℝ) * p) (d + 1)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← binomialCentralMomentSum_def, ← binomialCentralMomentSum_def]; dsimp [μ]; ring
  have hrhs : p * (∑ j ∈ range (n + 1), ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) * p ^ j *
        (1 - p) ^ (n - j) * ((j : ℝ) + 1 - (n : ℝ) * p) ^ (d + 1)) =
      (n : ℝ) * p * (1 - p) * (∑ i ∈ range (d + 2), ((d + 1).choose i : ℝ) * μ i) -
        p * ∑ i ∈ range (d + 2), ((d + 1).choose i : ℝ) * μ (i + 1) := by
    have hterm : ∀ j ∈ range (n + 1),
        ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) *
            ((j : ℝ) + 1 - (n : ℝ) * p) ^ (d + 1) =
          ∑ i ∈ range (d + 2), ((n : ℝ) * (1 - p) * ((d + 1).choose i : ℝ) * (w j * s j ^ i) -
            ((d + 1).choose i : ℝ) * (w j * s j ^ (i + 1))) := fun j hj ↦ by
      have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); dsimp [w, s]
      rw [Nat.cast_sub hjn, show (j : ℝ) + 1 - (n : ℝ) * p = ((j : ℝ) - (n : ℝ) * p) + 1 by ring,
        add_pow ((j : ℝ) - (n : ℝ) * p) 1 (d + 1), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [one_pow, mul_one, pow_succ ((j : ℝ) - (n : ℝ) * p) i]; ring
    have hinner : ∀ i ∈ range (d + 2),
        (∑ j ∈ range (n + 1), ((n : ℝ) * (1 - p) * ((d + 1).choose i : ℝ) * (w j * s j ^ i) -
            ((d + 1).choose i : ℝ) * (w j * s j ^ (i + 1)))) =
          (n : ℝ) * (1 - p) * (((d + 1).choose i : ℝ) * μ i) -
            ((d + 1).choose i : ℝ) * μ (i + 1) := fun i _ ↦ by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← binomialCentralMomentSum_def, ← binomialCentralMomentSum_def]; dsimp [μ]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.sum_congr rfl hinner,
      Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [hlhs, hrhs, Finset.sum_range_succ _ (d + 1), Finset.sum_range_succ _ (d + 1),
    Nat.choose_self, Nat.cast_one, one_mul, one_mul] at hshift
  dsimp [μ] at hshift; linarith

/-- Kendall–Stuart recurrence for the central moments of the binomial distribution: for all
$r \ge 2$, $\mu_r = n p (1 - p) \sum_{j=0}^{r - 2} \binom{r - 1}{j} \mu_j -
p \sum_{j=0}^{r - 2} \binom{r - 1}{j} \mu_{j + 1}$. -/
theorem binomialCentralMomentSum_recurrence {n r : ℕ} (hr : 2 ≤ r) (p : ℝ) :
    binomialCentralMomentSum n p r =
      (n : ℝ) * p * (1 - p) *
          ∑ j ∈ Finset.range (r - 1), ((r - 1).choose j : ℝ) * binomialCentralMomentSum n p j -
        p * ∑ j ∈ Finset.range (r - 1),
          ((r - 1).choose j : ℝ) * binomialCentralMomentSum n p (j + 1) := by
  have h := binomialCentralMomentSum_add_two n (r - 2) p
  rwa [Nat.sub_add_cancel hr, show r - 2 + 1 = r - 1 by omega] at h

/-- Polynomial upper bound for the binomial central moments when $0 \le p \le 1 / 2$:
$\mu_r(n, p) \le \nu_r(n p (1 - p))$ for all $n, r \in \mathbb{N}$. -/
theorem binomialCentralMomentSum_le_eval_binomMomentBoundPoly {n r : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) :
    binomialCentralMomentSum n p r ≤ (binomMomentBoundPoly r).eval ((n : ℝ) * p * (1 - p)) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | d
    · simp
    · simp
    · rw [binomialCentralMomentSum_add_two, eval_binomMomentBoundPoly_add_two]
      have hsub := mul_nonneg hp0 (Finset.sum_nonneg fun j (_ : j ∈ range (d + 1)) ↦
        mul_nonneg (Nat.cast_nonneg ((d + 1).choose j))
          (binomialCentralMomentSum_nonneg_of_le_half (n := n) (r := j + 1) hp0 hp1))
      have hmain := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j (hj : j ∈ range (d + 1)) ↦
        mul_le_mul_of_nonneg_left (ih j (by have := Finset.mem_range.mp hj; omega))
          (Nat.cast_nonneg ((d + 1).choose j)))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hp0) (by linarith : 0 ≤ 1 - p))
      linarith

/-- For any real random variable $X$ having law `Bin(ℝ, n, p)` with $p \le 1 / 2$,
`centralMoment X r P ≤ (binomMomentBoundPoly r).eval (n * p * (1 - p))`. -/
theorem centralMoment_le_eval_binomMomentBoundPoly {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ} {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 2) {X : Ω → ℝ}
    (hX : HasLaw X Bin(ℝ, n, p) P) (r : ℕ) :
    centralMoment X r P ≤ (binomMomentBoundPoly r).eval ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  rw [centralMoment_of_hasLaw_binomial hX]
  exact binomialCentralMomentSum_le_eval_binomMomentBoundPoly p.2.1 hp

/-- Reflection identity $\mu_r(n, 1 - p) = (-1)^r \mu_r(n, p)$ for binomial central-moment sums. -/
theorem binomialCentralMomentSum_one_sub (n : ℕ) (p : ℝ) (r : ℕ) :
    binomialCentralMomentSum n (1 - p) r = (-1 : ℝ) ^ r * binomialCentralMomentSum n p r := by
  rw [binomialCentralMomentSum, ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel, binomialCentralMomentSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.choose_symm hjn, Nat.sub_sub_self hjn, Nat.cast_sub hjn, sub_sub_cancel,
    show ((n : ℝ) - (j : ℝ) - (n : ℝ) * (1 - p)) ^ r =
      (-1 : ℝ) ^ r * ((j : ℝ) - (n : ℝ) * p) ^ r by rw [← mul_pow]; congr 1; ring]; ring

/-- Even binomial central moments are invariant under $p \mapsto 1 - p$. -/
theorem binomialCentralMomentSum_one_sub_two_mul (n : ℕ) (p : ℝ) (m : ℕ) :
    binomialCentralMomentSum n (1 - p) (2 * m) = binomialCentralMomentSum n p (2 * m) := by
  rw [binomialCentralMomentSum_one_sub, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Uniform bound on even central-moment sums of the binomial distribution for all
$p \in [0, 1]$ and $m \ge 1$:
$\mu_{2m}(n, p) \le m \max\bigl(m^{2m - 1} n p (1 - p),\, e^{m - 1} (m n p (1 - p))^m\bigr)$. -/
theorem binomialCentralMomentSum_two_mul_le {n m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : binomialCentralMomentSum n p (2 * m) ≤
      (m : ℝ) * max ((m : ℝ) ^ (2 * m - 1) * ((n : ℝ) * p * (1 - p)))
        (Real.exp ((m : ℝ) - 1) * ((m : ℝ) * ((n : ℝ) * p * (1 - p))) ^ m) := by
  have hnpq : 0 ≤ (n : ℝ) * p * (1 - p) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hp0) (sub_nonneg.mpr hp1)
  rw [max_comm]
  rcases le_total p (1 / 2) with hp_half | hp_half
  · exact (binomialCentralMomentSum_le_eval_binomMomentBoundPoly hp0 hp_half).trans
      (eval_binomMomentBoundPoly_two_mul_le hm hnpq)
  · rw [← binomialCentralMomentSum_one_sub_two_mul]
    refine (binomialCentralMomentSum_le_eval_binomMomentBoundPoly
      (sub_nonneg.mpr hp1) (by linarith)).trans ?_
    rw [show (n : ℝ) * (1 - p) * (1 - (1 - p)) = (n : ℝ) * p * (1 - p) by ring]
    exact eval_binomMomentBoundPoly_two_mul_le hm hnpq

private lemma exp_one_le_rat : Real.exp 1 ≤ 256 / 81 := by
  have h4 : (3 / 4 : ℝ) ^ 4 ≤ (Real.exp (-1 / 4)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]) 4
  rw [← Real.exp_nat_mul, show (4 : ℕ) * (-1 / 4 : ℝ) = -1 by norm_num, Real.exp_neg] at h4
  have hpos := Real.exp_pos 1
  have := mul_le_mul_of_nonneg_right h4 hpos.le
  rw [inv_mul_cancel₀ hpos.ne'] at this
  linarith [show (3 / 4 : ℝ) ^ 4 = 81 / 256 by norm_num]

private lemma mul_rat_pow_sub_one_le_four_pow :
    ∀ m : ℕ, (m : ℝ) * (256 / 81 : ℝ) ^ (m - 1) ≤ (4 : ℝ) ^ m
  | 0 | 1 | 2 | 3 | 4 => by norm_num
  | k + 5 => by
    have ih : ((k + 4 : ℕ) : ℝ) * (256 / 81 : ℝ) ^ (k + 3) ≤ (4 : ℝ) ^ (k + 4) :=
      mul_rat_pow_sub_one_le_four_pow (k + 4)
    have hstep : ((k + 5 : ℕ) : ℝ) * (256 / 81 : ℝ) ≤ 4 * ((k + 4 : ℕ) : ℝ) := by
      push_cast; linarith
    change ((k + 5 : ℕ) : ℝ) * (256 / 81 : ℝ) ^ (k + 4) ≤ (4 : ℝ) ^ (k + 5)
    rw [pow_succ', ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hstep (by positivity)).trans ?_
    rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring)

private lemma mul_exp_sub_one_le_four_pow {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.exp ((m : ℝ) - 1) ≤ (4 : ℝ) ^ m := by
  have hexp : Real.exp ((m : ℝ) - 1) ≤ (256 / 81 : ℝ) ^ (m - 1) := by
    rw [show (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hm, Nat.cast_one],
      ← mul_one ((m - 1 : ℕ) : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_rat (m - 1)
  exact (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg m)).trans
    (mul_rat_pow_sub_one_le_four_pow m)

private lemma le_four_pow_two_mul_sub_one : ∀ m : ℕ, 1 ≤ m → m ≤ 4 ^ (2 * m - 1)
  | 0, hm => absurd hm (by decide)
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := le_four_pow_two_mul_sub_one (k + 1) (Nat.succ_pos k)
    have hpow : 4 ^ (2 * (k + 2) - 1) = 16 * 4 ^ (2 * (k + 1) - 1) := by
      rw [show 2 * (k + 2) - 1 = (2 * (k + 1) - 1) + 2 by omega, pow_add]; ring
    omega

/-- Normalized even binomial central-moment bound: for $n, m \ge 1$, $p \in [0, 1]$, $\delta > 0$,
and $n \ge 4 m / \delta$,
$\mu_{2m}(n, p) / n^{2m} \le \delta^m (p (1 - p))^m + \delta^{2m - 1} p (1 - p)$. -/
theorem binomialCentralMomentSum_div_pow_two_mul_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {δ : ℝ} (hδ : 0 < δ) (hnδ : 4 * (m : ℝ) / δ ≤ (n : ℝ)) :
    binomialCentralMomentSum n p (2 * m) / (n : ℝ) ^ (2 * m) ≤
      δ ^ m * (p * (1 - p)) ^ m + δ ^ (2 * m - 1) * (p * (1 - p)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h4m : 4 * (m : ℝ) ≤ δ * (n : ℝ) := by linarith [(div_le_iff₀ hδ).mp hnδ]
  have hpq : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  rw [div_le_iff₀ (pow_pos hn_pos (2 * m))]
  have hbase := binomialCentralMomentSum_two_mul_le (n := n) hm hp0 hp1
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg m), max_comm] at hbase
  refine (hbase.trans (max_le_add_of_nonneg (by positivity) (by positivity))).trans ?_
  rw [add_mul]; refine add_le_add ?_ ?_
  · have h1 : (m : ℝ) * Real.exp ((m : ℝ) - 1) * (m : ℝ) ^ m ≤ (δ * (n : ℝ)) ^ m := by
      refine (mul_le_mul_of_nonneg_right (mul_exp_sub_one_le_four_pow hm) (by positivity)).trans ?_
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h4m m
    rw [show (m : ℝ) * (Real.exp ((m : ℝ) - 1) * ((m : ℝ) * ((n : ℝ) * p * (1 - p))) ^ m) =
        ((m : ℝ) * Real.exp ((m : ℝ) - 1) * (m : ℝ) ^ m) * ((n : ℝ) ^ m * (p * (1 - p)) ^ m) by
      rw [mul_pow, show (n : ℝ) * p * (1 - p) = (n : ℝ) * (p * (1 - p)) by ring, mul_pow]; ring]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [mul_pow, show (n : ℝ) ^ (2 * m) = (n : ℝ) ^ m * (n : ℝ) ^ m by rw [← pow_add, two_mul]]
    ring
  · have hm4 : (m : ℝ) ≤ (4 : ℝ) ^ (2 * m - 1) := by
      exact_mod_cast le_four_pow_two_mul_sub_one m hm
    have h2 : (m : ℝ) * (m : ℝ) ^ (2 * m - 1) ≤ (δ * (n : ℝ)) ^ (2 * m - 1) := by
      refine (mul_le_mul_of_nonneg_right hm4 (by positivity)).trans ?_
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h4m (2 * m - 1)
    rw [show (m : ℝ) * ((m : ℝ) ^ (2 * m - 1) * ((n : ℝ) * p * (1 - p))) =
      ((m : ℝ) * (m : ℝ) ^ (2 * m - 1)) * ((n : ℝ) * (p * (1 - p))) by ring]
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
    rw [mul_pow, show (n : ℝ) ^ (2 * m) = (n : ℝ) ^ (2 * m - 1) * (n : ℝ) by
      rw [← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega]]; ring

/-- Even central-moment bound for a `Bin(ℝ, n, p)` random variable $X$: for $m \ge 1$,
$\mathbb{E}\lvert X - n p \rvert^{2m} \le
m \max\bigl(m^{2m - 1} n p (1 - p),\, e^{m - 1} (m n p (1 - p))^m\bigr)$. -/
theorem integral_abs_sub_pow_two_mul_le_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n m : ℕ} (hm : 1 ≤ m) {p : unitInterval} {X : Ω → ℝ}
    (hX : HasLaw X Bin(ℝ, n, p) P) :
    ∫ ω, |X ω - (n : ℝ) * (p : ℝ)| ^ (2 * m) ∂P ≤
      (m : ℝ) * max ((m : ℝ) ^ (2 * m - 1) * ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))))
        (Real.exp ((m : ℝ) - 1) * ((m : ℝ) * ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) ^ m) := by
  have habs : (fun ω ↦ |X ω - (n : ℝ) * (p : ℝ)| ^ (2 * m)) =
      fun ω ↦ (X ω - (n : ℝ) * (p : ℝ)) ^ (2 * m) := by ext ω; rw [pow_mul, pow_mul, sq_abs]
  rw [habs, integral_sub_pow_of_hasLaw_binomial hX]
  exact binomialCentralMomentSum_two_mul_le hm p.2.1 p.2.2

/-- Empirical-proportion even moment bound for a `Bin(ℝ, n, p)` random variable $X$: if
$n, m \ge 1$, $\delta > 0$, and $n \ge 4 m / \delta$, then
$\mathbb{E}\lvert X / n - p \rvert^{2m} \le \delta^m (p (1 - p))^m + \delta^{2m - 1} p (1 - p)$. -/
theorem integral_abs_div_sub_pow_two_mul_le_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {p : unitInterval} {δ : ℝ} (hδ : 0 < δ)
    (hnδ : 4 * (m : ℝ) / δ ≤ (n : ℝ)) {X : Ω → ℝ} (hX : HasLaw X Bin(ℝ, n, p) P) :
    ∫ ω, |X ω / (n : ℝ) - (p : ℝ)| ^ (2 * m) ∂P ≤
      δ ^ m * ((p : ℝ) * (1 - (p : ℝ))) ^ m + δ ^ (2 * m - 1) * ((p : ℝ) * (1 - (p : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrew : (fun ω ↦ |X ω / (n : ℝ) - (p : ℝ)| ^ (2 * m)) =
      fun ω ↦ ((n : ℝ) ^ (2 * m))⁻¹ * (X ω - (n : ℝ) * (p : ℝ)) ^ (2 * m) := by
    ext ω
    rw [show X ω / (n : ℝ) - (p : ℝ) = (X ω - (n : ℝ) * (p : ℝ)) / (n : ℝ) by
      field_simp [hn_pos.ne'], abs_div, abs_of_pos hn_pos, div_pow,
      pow_mul (|X ω - (n : ℝ) * (p : ℝ)|), sq_abs, ← pow_mul, div_eq_inv_mul]
  rw [hrew, integral_const_mul, integral_sub_pow_of_hasLaw_binomial hX, ← div_eq_inv_mul]
  exact binomialCentralMomentSum_div_pow_two_mul_le hn hm p.2.1 p.2.2 hδ hnδ

private lemma bernoulli_sub_pow_eq {g p : ℝ} (hg : g = 0 ∨ g = 1) (d : ℕ) :
    (g - p) ^ d = (1 - g) * (-p) ^ d + g * (1 - p) ^ d := by rcases hg with rfl | rfl <;> simp

private lemma zero_le_and_le_one_of_bernoulli {t : ℝ} (ht : t = 0 ∨ t = 1) : 0 ≤ t ∧ t ≤ 1 := by
  rcases ht with rfl | rfl <;> norm_num

private lemma integrable_pow_of_abs_le {β : Type*} [MeasurableSpace β] {μ : Measure β}
    [IsFiniteMeasure μ] {f : β → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) (m : ℕ) :
    Integrable (fun x ↦ f x ^ m) μ :=
  Integrable.of_mem_Icc (-(B ^ m)) (B ^ m) ((hf.pow_const m).aemeasurable)
    (Filter.Eventually.of_forall fun x ↦ abs_le.mp <|
      (abs_pow (f x) m).trans_le (pow_le_pow_left₀ (abs_nonneg _) (hB x) m))

/-- Integrability and $[0, 1]$ expectation bounds for a measurable $\{0, 1\}$-valued function
against a probability measure. -/
theorem integral_bernoulli_bounds {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {h : α → ℝ} (hh_meas : Measurable h)
    (hh01 : ∀ y, h y = 0 ∨ h y = 1) :
    Integrable h ν ∧ 0 ≤ ∫ y, h y ∂ν ∧ ∫ y, h y ∂ν ≤ 1 := by
  have hint : Integrable h ν := Integrable.of_mem_Icc 0 1 hh_meas.aemeasurable
    (Filter.Eventually.of_forall fun y ↦ zero_le_and_le_one_of_bernoulli (hh01 y))
  refine ⟨hint, integral_nonneg (f := h) fun y ↦ (zero_le_and_le_one_of_bernoulli (hh01 y)).1,
    (integral_mono hint (integrable_const 1) fun y ↦
      (zero_le_and_le_one_of_bernoulli (hh01 y)).2).trans_eq (by simp)⟩

private lemma integral_pi_bernoulli_moment_eq {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {h : α → ℝ} (hh_meas : Measurable h)
    (hh01 : ∀ y, h y = 0 ∨ h y = 1) (k r : ℕ) :
    ∫ a : Fin k → α, (∑ j : Fin k, h (a j) - (k : ℝ) * ∫ y, h y ∂ν) ^ r
        ∂Measure.pi (fun _ : Fin k ↦ ν) =
      binomialCentralMomentSum k (∫ y, h y ∂ν) r := by
  set p : ℝ := ∫ y, h y ∂ν
  obtain ⟨hh_int, hp0, hp1⟩ := integral_bernoulli_bounds ν hh_meas hh01
  have hp_abs : |p| ≤ 1 := abs_le.mpr ⟨by linarith, hp1⟩
  have hber_int (d : ℕ) : ∫ y, (h y - p) ^ d ∂ν = (1 - p) * (-p) ^ d + p * (1 - p) ^ d := by
    rw [show (fun y ↦ (h y - p) ^ d) = fun y ↦ (1 - h y) * (-p) ^ d + h y * (1 - p) ^ d from
        funext fun y ↦ bernoulli_sub_pow_eq (hh01 y) d,
      integral_add (f := fun y ↦ (1 - h y) * (-p) ^ d) (g := fun y ↦ h y * (1 - p) ^ d)
        (((integrable_const 1).sub hh_int).mul_const _) (hh_int.mul_const _),
      integral_mul_const, integral_mul_const,
      integral_sub (f := fun _ ↦ (1 : ℝ)) (integrable_const 1) hh_int, integral_const]; simp [p]
  induction k generalizing r with
  | zero =>
    rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ ν) (isEmptyElim : Fin 0 → α),
      binomialCentralMomentSum_zero_left, integral_dirac]; simp
  | succ n ih =>
    rw [binomialCentralMomentSum_succ_left]
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0).symm
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).symm
    rw [← hmp.integral_comp' (g := fun a : Fin (n + 1) → α ↦
      (∑ j : Fin (n + 1), h (a j) - ((n + 1 : ℕ) : ℝ) * p) ^ r)]
    have hexp_fn : (fun z : α × (Fin n → α) ↦
          (∑ j : Fin (n + 1), h (e z j) - ((n + 1 : ℕ) : ℝ) * p) ^ r) =
        fun z : α × (Fin n → α) ↦ ∑ i ∈ range (r + 1),
          ((r.choose i : ℝ) * (∑ j : Fin n, h (z.2 j) - (n : ℝ) * p) ^ i) *
            (h z.1 - p) ^ (r - i) := by
      ext ⟨y, b⟩
      rw [show ∑ j : Fin (n + 1), h (e (y, b) j) - ((n + 1 : ℕ) : ℝ) * p =
            (∑ j : Fin n, h (b j) - (n : ℝ) * p) + (h y - p) by
          rw [Fin.sum_univ_succ]
          simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
            Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]; push_cast; ring, add_pow]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_prod (i : ℕ) : Integrable (fun z : α × (Fin n → α) ↦
        ((r.choose i : ℝ) * (∑ j : Fin n, h (z.2 j) - (n : ℝ) * p) ^ i) * (h z.1 - p) ^ (r - i))
        (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) := by
      have h1 : Integrable (fun y ↦ (h y - p) ^ (r - i)) ν :=
        integrable_pow_of_abs_le (μ := ν) (f := fun y ↦ h y - p)
          (hh_meas.sub measurable_const) (B := 2) (fun y ↦ by
            have hhy := zero_le_and_le_one_of_bernoulli (hh01 y)
            linarith [abs_sub (h y) p, abs_of_nonneg hhy.1]) (r - i)
      have h2_meas : Measurable (fun b : Fin n → α ↦ ∑ j : Fin n, h (b j) - (n : ℝ) * p) :=
        (Finset.measurable_sum Finset.univ fun j _ ↦
          hh_meas.comp (measurable_pi_apply j)).sub measurable_const
      have h2 : Integrable
          (fun b : Fin n → α ↦ (r.choose i : ℝ) * (∑ j : Fin n, h (b j) - (n : ℝ) * p) ^ i)
          (Measure.pi fun _ : Fin n ↦ ν) :=
        (integrable_pow_of_abs_le (μ := Measure.pi fun _ : Fin n ↦ ν) h2_meas
          (B := 2 * (n : ℝ)) (fun b ↦ by
            have hsum_le : |∑ j : Fin n, h (b j)| ≤ (n : ℝ) :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun j _ ↦ by
                  have hbj := zero_le_and_le_one_of_bernoulli (hh01 (b j))
                  rw [abs_of_nonneg hbj.1]; exact hbj.2).trans_eq (by simp))
            have hnp_le : |(n : ℝ) * p| ≤ (n : ℝ) := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
              exact mul_le_of_le_one_right (Nat.cast_nonneg n) hp_abs
            linarith [abs_sub (∑ j : Fin n, h (b j)) ((n : ℝ) * p)]) i).const_mul (r.choose i : ℝ)
      simpa only [mul_comm] using Integrable.mul_prod h1 h2
    rw [hexp_fn, integral_finsetSum _ fun i _ ↦ hint_prod i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hprod_eq := integral_prod_mul (μ := ν) (ν := Measure.pi fun _ : Fin n ↦ ν)
      (fun y : α ↦ (h y - p) ^ (r - i))
      (fun b : Fin n → α ↦ (r.choose i : ℝ) * (∑ j : Fin n, h (b j) - (n : ℝ) * p) ^ i)
    simp only [mul_comm ((h _ - p) ^ (r - i))] at hprod_eq
    rw [hprod_eq, integral_const_mul, ih i, hber_int (r - i)]; ring

/-- Integrability and $2m$-th central-moment bound for the empirical mean of i.i.d.
$\{0, 1\}$-valued variables on a product probability space. -/
theorem integral_pi_abs_bernoulli_avg_sub_pow_two_mul_le
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {h : α → ℝ} (hh_meas : Measurable h) (hh01 : ∀ y, h y = 0 ∨ h y = 1)
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (hkδ : 4 * (m : ℝ) / δ ≤ (k : ℝ)) :
    Integrable (fun a : Fin k → α ↦
        |(1 / (k : ℝ)) * ∑ j : Fin k, h (a j) - ∫ y, h y ∂ν| ^ (2 * m))
      (Measure.pi fun _ : Fin k ↦ ν) ∧
    ∫ a : Fin k → α, |(1 / (k : ℝ)) * ∑ j : Fin k, h (a j) - ∫ y, h y ∂ν| ^ (2 * m)
        ∂Measure.pi (fun _ : Fin k ↦ ν) ≤
      δ ^ m * ((∫ y, h y ∂ν) * (1 - ∫ y, h y ∂ν)) ^ m +
        δ ^ (2 * m - 1) * ((∫ y, h y ∂ν) * (1 - ∫ y, h y ∂ν)) := by
  set p : ℝ := ∫ y, h y ∂ν
  obtain ⟨_, hp0, hp1⟩ := integral_bernoulli_bounds ν hh_meas hh01
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨integrable_pow_of_abs_le
      (f := fun a : Fin k → α ↦ |(1 / (k : ℝ)) * ∑ j : Fin k, h (a j) - p|)
      (continuous_abs.measurable.comp ((measurable_const.mul (Finset.measurable_sum Finset.univ
        fun j _ ↦ hh_meas.comp (measurable_pi_apply j))).sub measurable_const))
      (B := 2) (fun a ↦ ?_) (2 * m), ?_⟩
  · rw [abs_abs]
    have hemp0 : 0 ≤ (1 / (k : ℝ)) * ∑ j : Fin k, h (a j) := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ (zero_le_and_le_one_of_bernoulli (hh01 (a j))).1)
    have hemp1 : (1 / (k : ℝ)) * ∑ j : Fin k, h (a j) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hk_pos, mul_one]
      exact (Finset.sum_le_sum fun j _ ↦
        (zero_le_and_le_one_of_bernoulli (hh01 (a j))).2).trans_eq (by simp)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hfun : (fun a : Fin k → α ↦ |(1 / (k : ℝ)) * ∑ j : Fin k, h (a j) - p| ^ (2 * m)) =
        fun a ↦ ((k : ℝ) ^ (2 * m))⁻¹ * (∑ j : Fin k, h (a j) - (k : ℝ) * p) ^ (2 * m) := by
      ext a
      rw [show (1 / (k : ℝ)) * ∑ j : Fin k, h (a j) - p =
          (∑ j : Fin k, h (a j) - (k : ℝ) * p) / (k : ℝ) by field_simp [hk_pos.ne'],
        abs_div, abs_of_pos hk_pos, div_pow, pow_mul (|∑ j : Fin k, h (a j) - (k : ℝ) * p|),
        sq_abs, ← pow_mul, div_eq_inv_mul]
    rw [hfun, integral_const_mul, integral_pi_bernoulli_moment_eq ν hh_meas hh01 k (2 * m),
      ← div_eq_inv_mul]
    exact binomialCentralMomentSum_div_pow_two_mul_le hk hm hp0 hp1 hδ hkδ

/-- Finite empirical Bernoulli $2m$-th moment bound: for a nonempty finite type $\alpha$, a
$\{0, 1\}$-valued function $g : \alpha \to \mathbb{R}$, $k, m \ge 1$, $\delta > 0$, and
$k \ge 4 m / \delta$,
$\mathbb{E}_a \bigl\lvert \frac{1}{k} \sum_{j} g(a_j) - \bar g \bigr\rvert^{2m} \le
\delta^m (\bar g (1 - \bar g))^m + \delta^{2m - 1} \bar g (1 - \bar g)$ where
$\bar g = \mathbb{E}_s g(s)$. -/
theorem expect_abs_empirical_bernoulli_sub_pow_two_mul_le {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) (hg : ∀ a, g a = 0 ∨ g a = 1) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {δ : ℝ}
    (hδ : 0 < δ) (hkδ : 4 * (m : ℝ) / δ ≤ (k : ℝ)) :
    (𝔼 a : Fin k → α, |(1 / (k : ℝ)) * ∑ j : Fin k, g (a j) - 𝔼 s : α, g s| ^ (2 * m)) ≤
      δ ^ m * ((𝔼 s : α, g s) * (1 - 𝔼 s : α, g s)) ^ m +
        δ ^ (2 * m - 1) * ((𝔼 s : α, g s) * (1 - 𝔼 s : α, g s)) := by
  let _ : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let ν : Measure α := (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count
  have hcard_ne : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hprob : IsProbabilityMeasure ν := ⟨by
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
      smul_eq_mul, ENNReal.inv_mul_cancel hcard_ne (ENNReal.natCast_ne_top _)]⟩
  have hint_g : ∫ s, g s ∂ν = 𝔼 s : α, g s := by
    rw [integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  have hpi_eq (F : (Fin k → α) → ℝ) : ∫ a, F a ∂Measure.pi (fun _ : Fin k ↦ ν) = 𝔼 a, F a := by
    rw [integral_fintype Integrable.of_finite, Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [measureReal_def, Measure.pi_singleton]
    simp [ν, smul_eq_mul, ENNReal.toReal_pow, inv_pow]
  rw [← hpi_eq, ← hint_g]
  exact (integral_pi_abs_bernoulli_avg_sub_pow_two_mul_le ν
    Measurable.of_discrete hg hk hm hδ hkδ).2

end Papers.arxiv_1810_12791
