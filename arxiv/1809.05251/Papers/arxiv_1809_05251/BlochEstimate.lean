module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Papers.arxiv_1809_05251.GrowthDistortion

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bloch Constant Estimate for `arXiv:1809.05251v1`

Formalizes Section 2.5 (`Estimate of Bloch's constant`, Theorem 2.7,
lines 458--511) of B. K. Chinhara, P. Gochhayat, and S. Maharana, *"A subclass of harmonic
univalent mappings with a restricted analytic part"*, `arXiv:1809.05251v1`, under standard Lean
axioms:

1. **Bloch objective `blochObjectiveG` and quartic derivative numerator `blochQuarticPoly`:**
   defines `blochQuarticPoly δ α β : Polynomial ℝ` ($H(r)$) and `blochObjectiveG δ α β r`
   ($G(r)$), proving $G'(r) = H(r) / (1 + \beta r)^2$ (`hasDerivAt_blochObjectiveG`).
2. **Sign analysis, Descartes representation, and unique root (`blochCriticalPoint`):**
   proves $H(0) > 0$, $H(1) < 0$, and $H'(r) = L(\beta) < 0$ on $(0, 1)$ by verifying that
   `blochQuarticDerivInBeta δ α r` ($L(\beta) = a_0 + a_1 \beta$) satisfies $a_0 < 0$, $a_1 < 0$,
   and `signVariations = 0` (hence zero positive roots by Descartes' rule of signs), yielding
   a unique critical root `blochCriticalPoint δ α β ∈ Set.Ioo (0 : ℝ) 1` via the intermediate
   value theorem and strict antitonicity of $H$ on $[0, 1]$.
3. **Bloch constant upper bound (Theorem 2.7):** shows $G(r) \le G(r_0)$ for all
   $r \in [0, 1)$, and combines `harmonicBlochSeminorm_eq_sup_dilatation` with the analytic
   and dilatation distortion bounds to bound `harmonicBlochSeminorm f` (and establish
   `IsHarmonicBlochBoundedBy` / `IsHarmonicBlochMapping`).

## Main declarations

* `Papers.arxiv_1809_05251.blochQuarticPoly`,
  `Papers.arxiv_1809_05251.blochQuarticPoly_eval`,
  `Papers.arxiv_1809_05251.blochObjectiveG`,
  `Papers.arxiv_1809_05251.hasDerivAt_blochObjectiveG`: quartic critical polynomial $H(r)$ and
  radial Bloch objective $G(r)$.
* `Papers.arxiv_1809_05251.blochQuarticDerivInBeta`,
  `Papers.arxiv_1809_05251.blochQuarticDerivInBeta_coeffs_neg`,
  `Papers.arxiv_1809_05251.blochQuarticDerivInBeta_signVariations`,
  `Papers.arxiv_1809_05251.blochQuarticPoly_deriv_eval_neg`: derivative sign analysis via
  Descartes' rule of signs.
* `Papers.arxiv_1809_05251.existsUnique_root_blochQuarticPoly`,
  `Papers.arxiv_1809_05251.blochCriticalPoint`,
  `Papers.arxiv_1809_05251.blochCriticalPoint_spec`,
  `Papers.arxiv_1809_05251.blochObjectiveG_le_at_critical`: existence, uniqueness, and
  maximality of the critical root $r_0 \in (0, 1)$.
* `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic.harmonicBlochSeminorm_le`,
  `Papers.arxiv_1809_05251.existsUnique_root_and_harmonicBlochSeminorm_le`: Theorem 2.7.

## Source correspondence

* Section 2.5, Theorem 2.7 (lines 458--511): `blochQuarticPoly`,
  `blochObjectiveG`, `blochQuarticDerivInBeta`, `existsUnique_root_blochQuarticPoly`,
  `blochCriticalPoint`, `blochObjectiveG_le_at_critical`,
  `IsHarmonicRestrictedAnalytic.harmonicBlochSeminorm_le`,
  `existsUnique_root_and_harmonicBlochSeminorm_le`.

## Formalization Notes

None (the display of Theorem 2.7 at line 471 omits `= 0` which appears at line 490, and the
proof at line 496 states $\beta \in (0, 1)$ while the argument $a_0 < 0, a_1 < 0$ holds for
all $\beta \in [0, 1)$).
-/

public section

namespace Papers.arxiv_1809_05251

open Complex Metric Polynomial Real Set
open scoped ComplexConjugate

/-! ### 1. Quartic critical polynomial $H(r)$ and radial objective $G(r)$ -/

section PolynomialAndObjective

private lemma two_rpow_eq (δ : ℝ) : (2 : ℝ) ^ δ = 2 * (2 : ℝ) ^ (δ - 1) := by
  have h : (2 : ℝ) ^ δ = (2 : ℝ) ^ ((δ - 1) + 1) := by ring_nf
  rw [h, Real.rpow_add two_pos, Real.rpow_one]
  ring

/-- Quartic polynomial $H(r)$ occurring in the numerator of $G'(r)$ in Theorem 2.7
(lines 469--471 and 488--490). -/
noncomputable def blochQuarticPoly (δ α β : ℝ) : Polynomial ℝ :=
  C ((2 : ℝ) ^ (δ - 1) * (2 - α) * (1 - β) + (1 - α)) +
    C (-2 * ((2 : ℝ) ^ (δ - 1) * (2 - α) - (1 - α))) * X +
    C (-((2 : ℝ) ^ (δ - 1) * (2 - α) * (3 + β) + (1 - α) * (3 - β))) * X ^ 2 +
    C (-((2 : ℝ) ^ δ * (2 - α) * β + (1 - α) * (4 + 2 * β))) * X ^ 3 +
    C (-3 * (1 - α) * β) * X ^ 4

/-- Definitional unfolding of `blochQuarticPoly`. -/
lemma blochQuarticPoly_def (δ α β : ℝ) :
    blochQuarticPoly δ α β =
      C ((2 : ℝ) ^ (δ - 1) * (2 - α) * (1 - β) + (1 - α)) +
        C (-2 * ((2 : ℝ) ^ (δ - 1) * (2 - α) - (1 - α))) * X +
        C (-((2 : ℝ) ^ (δ - 1) * (2 - α) * (3 + β) + (1 - α) * (3 - β))) * X ^ 2 +
        C (-((2 : ℝ) ^ δ * (2 - α) * β + (1 - α) * (4 + 2 * β))) * X ^ 3 +
        C (-3 * (1 - α) * β) * X ^ 4 := by rfl

/-- Explicit polynomial evaluation formula for `blochQuarticPoly`. -/
@[simp, grind =]
theorem blochQuarticPoly_eval (δ α β r : ℝ) :
    (blochQuarticPoly δ α β).eval r =
      (2 : ℝ) ^ (δ - 1) * (2 - α) * (1 - β) + (1 - α) -
        2 * ((2 : ℝ) ^ (δ - 1) * (2 - α) - (1 - α)) * r -
        ((2 : ℝ) ^ (δ - 1) * (2 - α) * (3 + β) + (1 - α) * (3 - β)) * r ^ 2 -
        ((2 : ℝ) ^ δ * (2 - α) * β + (1 - α) * (4 + 2 * β)) * r ^ 3 -
        3 * (1 - α) * β * r ^ 4 := by
  rw [blochQuarticPoly_def]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

/-- Radial Bloch objective function $G(r)$ from line 485 of `main.tex`:
$G(r) = \frac{(1 + r - r^2 - r^3)((2 - \alpha)2^{\delta - 1} + (1 - \alpha)r)}{1 + \beta r}$. -/
noncomputable def blochObjectiveG (δ α β r : ℝ) : ℝ :=
  ((1 + r - r ^ 2 - r ^ 3) * ((2 - α) * (2 : ℝ) ^ (δ - 1) + (1 - α) * r)) / (1 + β * r)

/-- Definitional unfolding of `blochObjectiveG`. -/
lemma blochObjectiveG_def (δ α β : ℝ) :
    blochObjectiveG δ α β = fun r ↦
      ((1 + r - r ^ 2 - r ^ 3) * ((2 - α) * (2 : ℝ) ^ (δ - 1) + (1 - α) * r)) /
        (1 + β * r) := by rfl

/-- Pointwise evaluation of `blochObjectiveG`. -/
@[simp, grind =]
lemma blochObjectiveG_apply (δ α β r : ℝ) :
    blochObjectiveG δ α β r =
      ((1 + r - r ^ 2 - r ^ 3) * ((2 - α) * (2 : ℝ) ^ (δ - 1) + (1 - α) * r)) /
        (1 + β * r) := by rfl

/-- Algebraic factorization of the radial Bloch distortion bound in terms of
`blochObjectiveG` (line 482). -/
lemma distortion_product_eq_blochObjectiveG {δ α β r : ℝ} (hα : α < 2) (hβ0 : 0 ≤ β)
    (hr0 : 0 ≤ r) :
    (1 - r ^ 2) * (1 + (1 - α) * r / ((2 - α) * (2 : ℝ) ^ (δ - 1))) *
        (1 + (β + r) / (1 + β * r)) =
      ((1 + β) / ((2 - α) * (2 : ℝ) ^ (δ - 1))) * blochObjectiveG δ α β r := by
  have h2α : 2 - α ≠ 0 := by linarith
  have h2δ : (2 : ℝ) ^ (δ - 1) ≠ 0 := (rpow_pos_of_pos two_pos (δ - 1)).ne'
  have hden : 1 + β * r ≠ 0 := by nlinarith
  rw [blochObjectiveG_apply]
  field_simp [h2α, h2δ, hden]
  ring

/-- Derivative of `blochObjectiveG δ α β` away from `1 + β * r = 0`:
$G'(r) = H(r) / (1 + \beta r)^2$. -/
theorem hasDerivAt_blochObjectiveG {δ α β r : ℝ} (hr : 1 + β * r ≠ 0) :
    HasDerivAt (blochObjectiveG δ α β)
      ((blochQuarticPoly δ α β).eval r / (1 + β * r) ^ 2) r := by
  let A : ℝ := (2 - α) * (2 : ℝ) ^ (δ - 1)
  let B : ℝ := 1 - α
  let num : ℝ → ℝ := fun x ↦ (1 + x - x ^ 2 - x ^ 3) * (A + B * x)
  have hnum : HasDerivAt num
      ((1 - 2 * r - 3 * r ^ 2) * (A + B * r) + (1 + r - r ^ 2 - r ^ 3) * B) r := by
    have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x - x ^ 2 - x ^ 3) (1 - 2 * r - 3 * r ^ 2) r := by
      have h1 := ((hasDerivAt_id' r).const_add 1).sub (hasDerivAt_pow 2 r)
      have h2 := h1.sub (hasDerivAt_pow 3 r)
      refine h2.congr_deriv ?_
      ring
    have hlin : HasDerivAt (fun x : ℝ ↦ A + B * x) B r := by
      simpa using ((hasDerivAt_id' r).const_mul B).const_add A
    exact hpoly.mul hlin
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + β * x) β r := by
    simpa using ((hasDerivAt_id' r).const_mul β).const_add 1
  have hdiv : HasDerivAt (fun x : ℝ ↦ num x / (1 + β * x))
      ((((1 - 2 * r - 3 * r ^ 2) * (A + B * r) +
        (1 + r - r ^ 2 - r ^ 3) * B) * (1 + β * r) - num r * β) / (1 + β * r) ^ 2) r :=
    hnum.div hden hr
  have heq : (fun x : ℝ ↦ num x / (1 + β * x)) = blochObjectiveG δ α β := by
    funext x
    simp [num, A, B, blochObjectiveG_apply]
  rw [heq] at hdiv
  refine hdiv.congr_deriv ?_
  congr 1
  rw [blochQuarticPoly_eval, two_rpow_eq δ]
  dsimp only [num, A, B]
  ring

end PolynomialAndObjective

/-! ### 2. Sign analysis, Descartes representation, and unique critical root -/

section QuarticRootAnalysis

/-- Endpoint positivity $H(0) > 0$ for $\alpha < 1$ and $\beta < 1$ (line 493). -/
theorem blochQuarticPoly_eval_zero_pos {δ α β : ℝ} (hα1 : α < 1) (hβ1 : β < 1) :
    0 < (blochQuarticPoly δ α β).eval 0 := by
  rw [blochQuarticPoly_eval]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 - α := by linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h2δ : 0 < (2 : ℝ) ^ (δ - 1) := rpow_pos_of_pos two_pos (δ - 1)
  have hterm : 0 < (2 : ℝ) ^ (δ - 1) * (2 - α) * (1 - β) := mul_pos (mul_pos h2δ h2α) h1β
  linarith

/-- Closed form for $H(1)$ (line 495). -/
theorem blochQuarticPoly_eval_one (δ α β : ℝ) :
    (blochQuarticPoly δ α β).eval 1 =
      -4 * (1 + β) * ((2 : ℝ) ^ (δ - 1) * (2 - α) + (1 - α)) := by
  rw [blochQuarticPoly_eval, two_rpow_eq δ]
  ring

/-- Endpoint negativity $H(1) < 0$ for $\alpha < 1$ and $0 \le \beta$ (line 495). -/
theorem blochQuarticPoly_eval_one_neg {δ α β : ℝ} (hα1 : α < 1) (hβ0 : 0 ≤ β) :
    (blochQuarticPoly δ α β).eval 1 < 0 := by
  rw [blochQuarticPoly_eval_one]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 - α := by linarith
  have h2δ : 0 < (2 : ℝ) ^ (δ - 1) := rpow_pos_of_pos two_pos (δ - 1)
  have h1β : 0 < 1 + β := by linarith
  have hsum : 0 < (2 : ℝ) ^ (δ - 1) * (2 - α) + (1 - α) := add_pos (mul_pos h2δ h2α) h1α
  have hprod : 0 < 4 * (1 + β) * ((2 : ℝ) ^ (δ - 1) * (2 - α) + (1 - α)) :=
    mul_pos (mul_pos (by norm_num) h1β) hsum
  linarith

/-- Explicit factorization of $H'(r)$ (line 497). -/
theorem blochQuarticPoly_deriv_eval_eq (δ α β r : ℝ) :
    (blochQuarticPoly δ α β).derivative.eval r =
      (1 + β * r) *
        (2 * (1 - α) * (1 - 3 * r - 6 * r ^ 2) - (2 : ℝ) ^ δ * (2 - α) * (1 + 3 * r)) := by
  rw [blochQuarticPoly_def]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_pow,
    zero_mul, zero_add, mul_one, Nat.cast_ofNat]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  rw [two_rpow_eq δ]
  ring

/-- Linear polynomial $L(\beta) = a_0 + a_1 \beta$ representing $H'(r)$ as a polynomial in
$\beta$ for fixed $\delta, \alpha, r$ (lines 497 and 503--506). -/
noncomputable def blochQuarticDerivInBeta (δ α r : ℝ) : Polynomial ℝ :=
  C (2 * (1 - α) * (1 - 3 * r - 6 * r ^ 2) - (2 : ℝ) ^ δ * (2 - α) * (1 + 3 * r)) +
    C (-((2 : ℝ) ^ δ * (2 - α) * (1 + 3 * r) * r) +
      2 * (1 - α) * (1 - 3 * r - 6 * r ^ 2) * r) * X

/-- Definitional unfolding of `blochQuarticDerivInBeta`. -/
lemma blochQuarticDerivInBeta_def (δ α r : ℝ) :
    blochQuarticDerivInBeta δ α r =
      C (2 * (1 - α) * (1 - 3 * r - 6 * r ^ 2) - (2 : ℝ) ^ δ * (2 - α) * (1 + 3 * r)) +
        C (-((2 : ℝ) ^ δ * (2 - α) * (1 + 3 * r) * r) +
          2 * (1 - α) * (1 - 3 * r - 6 * r ^ 2) * r) * X := by rfl

/-- Evaluation formula for `blochQuarticDerivInBeta`. -/
@[simp, grind =]
lemma blochQuarticDerivInBeta_eval (δ α r β : ℝ) :
    (blochQuarticDerivInBeta δ α r).eval β =
      2 * (1 - α) * (1 - 3 * r - 6 * r ^ 2) - (2 : ℝ) ^ δ * (2 - α) * (1 + 3 * r) +
        (-((2 : ℝ) ^ δ * (2 - α) * (1 + 3 * r) * r) +
          2 * (1 - α) * (1 - 3 * r - 6 * r ^ 2) * r) * β := by
  rw [blochQuarticDerivInBeta_def]
  simp only [eval_add, eval_mul, eval_C, eval_X]

/-- Identity $L(\beta) = H'(r)$ connecting `blochQuarticDerivInBeta` and the derivative of
`blochQuarticPoly`. -/
theorem blochQuarticDerivInBeta_eval_eq_deriv (δ α r β : ℝ) :
    (blochQuarticDerivInBeta δ α r).eval β = (blochQuarticPoly δ α β).derivative.eval r := by
  rw [blochQuarticDerivInBeta_eval, blochQuarticPoly_deriv_eval_eq]
  ring

private lemma blochQuarticDerivInBeta_a0_neg {δ α r : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hr : 0 < r) :
    2 * (1 - α) * (1 - 3 * r - 6 * r ^ 2) - (2 : ℝ) ^ δ * (2 - α) * (1 + 3 * r) < 0 := by
  have h2δ : (1 : ℝ) ≤ (2 : ℝ) ^ δ := one_le_rpow one_le_two hδ
  have h2α : 0 < 2 - α := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hcoeff : 2 * (1 - α) ≤ (2 : ℝ) ^ δ * (2 - α) := by
    have hle1 : 2 * (1 - α) ≤ 2 - α := by linarith
    have hle2 : 2 - α ≤ (2 : ℝ) ^ δ * (2 - α) := le_mul_of_one_le_left h2α.le h2δ
    exact hle1.trans hle2
  have hid :
      2 * (1 - α) * (1 - 3 * r - 6 * r ^ 2) - (2 : ℝ) ^ δ * (2 - α) * (1 + 3 * r) =
        (2 * (1 - α) - (2 : ℝ) ^ δ * (2 - α)) * (1 + 3 * r) -
          12 * (1 - α) * (r + r ^ 2) := by ring
  rw [hid]
  have hterm1 : (2 * (1 - α) - (2 : ℝ) ^ δ * (2 - α)) * (1 + 3 * r) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcoeff) (by linarith)
  have hterm2 : 0 < 12 * (1 - α) * (r + r ^ 2) := by positivity
  linarith

/-- Both coefficients $a_0$ and $a_1$ of $L(\beta) = a_0 + a_1 \beta$ are strictly negative for
`0 ≤ δ`, `0 ≤ α < 1`, and `r ∈ Ioo (0 : ℝ) 1` (lines 504--506). -/
theorem blochQuarticDerivInBeta_coeffs_neg {δ α r : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (blochQuarticDerivInBeta δ α r).coeff 0 < 0 ∧
      (blochQuarticDerivInBeta δ α r).coeff 1 < 0 := by
  have ha0 := blochQuarticDerivInBeta_a0_neg hδ hα0 hα1 hr.1
  have hc0 : (blochQuarticDerivInBeta δ α r).coeff 0 =
      2 * (1 - α) * (1 - 3 * r - 6 * r ^ 2) - (2 : ℝ) ^ δ * (2 - α) * (1 + 3 * r) := by
    rw [blochQuarticDerivInBeta_def, coeff_add, coeff_C_zero, coeff_C_mul_X,
      ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]
  have hc1 : (blochQuarticDerivInBeta δ α r).coeff 1 =
      r * (2 * (1 - α) * (1 - 3 * r - 6 * r ^ 2) - (2 : ℝ) ^ δ * (2 - α) * (1 + 3 * r)) := by
    rw [blochQuarticDerivInBeta_def, coeff_add, coeff_C,
      ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add, coeff_C_mul_X,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    ring
  refine ⟨hc0.symm ▸ ha0, ?_⟩
  rw [hc1]
  exact mul_neg_of_pos_of_neg hr.1 ha0

/-- Descartes' rule of signs on $L(\beta)$: `signVariations = 0` and hence zero positive roots
for every `0 ≤ δ`, `0 ≤ α < 1`, and `r ∈ Ioo (0 : ℝ) 1` (lines 507--510). -/
theorem blochQuarticDerivInBeta_signVariations {δ α r : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (blochQuarticDerivInBeta δ α r).signVariations = 0 ∧
      (blochQuarticDerivInBeta δ α r).roots.countP (0 < ·) = 0 := by
  obtain ⟨hc0, hc1⟩ := blochQuarticDerivInBeta_coeffs_neg hδ hα0 hα1 hr
  let P := blochQuarticDerivInBeta δ α r
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have : P.coeff 1 = 0 := by simp [h0]
    linarith
  have hP_above : ∀ m, 1 < m → P.coeff m = 0 := fun m hm ↦ by
    dsimp only [P]
    rw [blochQuarticDerivInBeta_def, coeff_add, coeff_C,
      ite_eq_right_iff.mpr (fun h ↦ by omega), coeff_C_mul_X,
      ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]
  have hP_deg : P.natDegree = 1 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr hP_above) hc1.ne
  have hsv : P.signVariations = 0 := by
    rw [Polynomial.signVariations, Polynomial.coeffList_of_ne_zero hP_ne, hP_deg]
    change ([P.coeff 1, P.coeff 0] : List ℝ).signVariations = 0
    rw [List.signVariations_cons_cons_of_ne_zero [] hc1.ne hc0.ne,
      List.signVariations_singleton]
    simp [sign_neg hc1, sign_neg hc0]
  have hdescartes := P.roots_countP_pos_le_signVariations
  rw [hsv] at hdescartes
  exact ⟨hsv, Nat.eq_zero_of_le_zero hdescartes⟩

/-- Negativity $L(\beta) < 0$ for all `0 ≤ β` when `0 ≤ δ`, `0 ≤ α < 1`, and `r ∈ Ioo 0 1`. -/
theorem blochQuarticDerivInBeta_eval_neg {δ α r β : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hβ0 : 0 ≤ β) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (blochQuarticDerivInBeta δ α r).eval β < 0 := by
  have ha0 := blochQuarticDerivInBeta_a0_neg hδ hα0 hα1 hr.1
  rw [blochQuarticDerivInBeta_eval]
  have hid :
      2 * (1 - α) * (1 - 3 * r - 6 * r ^ 2) - (2 : ℝ) ^ δ * (2 - α) * (1 + 3 * r) +
        (-((2 : ℝ) ^ δ * (2 - α) * (1 + 3 * r) * r) +
          2 * (1 - α) * (1 - 3 * r - 6 * r ^ 2) * r) * β =
        (1 + β * r) *
          (2 * (1 - α) * (1 - 3 * r - 6 * r ^ 2) - (2 : ℝ) ^ δ * (2 - α) * (1 + 3 * r)) := by
    ring
  rw [hid]
  exact mul_neg_of_pos_of_neg (by nlinarith [hr.1]) ha0

/-- Strict negativity $H'(r) < 0$ for all $r \in (0, 1)$ when $0 \le \delta$, $0 \le \alpha < 1$,
and $0 \le \beta$ (line 510). -/
theorem blochQuarticPoly_deriv_eval_neg {δ α β : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (blochQuarticPoly δ α β).derivative.eval r < 0 := by
  rw [← blochQuarticDerivInBeta_eval_eq_deriv]
  exact blochQuarticDerivInBeta_eval_neg hδ hα0 hα1 hβ0 hr

/-- Strict antitonicity of $r \mapsto H(r)$ on $[0, 1]$ for $0 \le \delta$, $0 \le \alpha < 1$,
and $0 \le \beta$. -/
theorem blochQuarticPoly_strictAntiOn {δ α β : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) :
    StrictAntiOn (fun r ↦ (blochQuarticPoly δ α β).eval r) (Set.Icc (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) 1)
    (blochQuarticPoly δ α β).continuous.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [((blochQuarticPoly δ α β).hasDerivAt x).deriv]
  exact blochQuarticPoly_deriv_eval_neg hδ hα0 hα1 hβ0 hx

/-- **Existence and uniqueness of the quartic root:** for $0 \le \delta$, $0 \le \alpha < 1$,
and $0 \le \beta < 1$, there exists a unique $r_0 \in (0, 1)$ with $H(r_0) = 0$. -/
theorem existsUnique_root_blochQuarticPoly {δ α β : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃! r₀ ∈ Set.Ioo (0 : ℝ) 1, (blochQuarticPoly δ α β).eval r₀ = 0 := by
  have h0_pos : 0 < (blochQuarticPoly δ α β).eval 0 := blochQuarticPoly_eval_zero_pos hα1 hβ1
  have h1_neg : (blochQuarticPoly δ α β).eval 1 < 0 := blochQuarticPoly_eval_one_neg hα1 hβ0
  have hivt := intermediate_value_Icc' zero_le_one
    (blochQuarticPoly δ α β).continuous.continuousOn
    (⟨h1_neg.le, h0_pos.le⟩ : (0 : ℝ) ∈ Set.Icc ((blochQuarticPoly δ α β).eval 1)
      ((blochQuarticPoly δ α β).eval 0))
  obtain ⟨r₀, hr₀_icc, hr₀_eq⟩ := hivt
  have hr₀_ne0 : r₀ ≠ 0 := fun h ↦ by rw [h] at hr₀_eq; linarith
  have hr₀_ne1 : r₀ ≠ 1 := fun h ↦ by rw [h] at hr₀_eq; linarith
  have hr₀_ioo : r₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hr₀_icc.1 hr₀_ne0.symm, lt_of_le_of_ne hr₀_icc.2 hr₀_ne1⟩
  have hanti := blochQuarticPoly_strictAntiOn (β := β) hδ hα0 hα1 hβ0
  refine ⟨r₀, ⟨hr₀_ioo, hr₀_eq⟩, fun r₁ ⟨hr₁_ioo, hr₁_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy r₁ r₀ with hlt | rfl | hgt
  · have := hanti (Ioo_subset_Icc_self hr₁_ioo) (Ioo_subset_Icc_self hr₀_ioo) hlt
    linarith
  · rfl
  · have := hanti (Ioo_subset_Icc_self hr₀_ioo) (Ioo_subset_Icc_self hr₁_ioo) hgt
    linarith

/-- Unique root $r_0 \in (0, 1)$ of `blochQuarticPoly δ α β` when $0 \le \delta$,
$0 \le \alpha < 1$, and $0 \le \beta < 1$ (returning `0` outside the parameter domain). -/
noncomputable def blochCriticalPoint (δ α β : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ δ ∧ 0 ≤ α ∧ α < 1 ∧ 0 ≤ β ∧ β < 1 then
    (existsUnique_root_blochQuarticPoly h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists.choose
  else 0

/-- Specification of `blochCriticalPoint`: `blochCriticalPoint δ α β ∈ Set.Ioo (0 : ℝ) 1` and
`(blochQuarticPoly δ α β).eval (blochCriticalPoint δ α β) = 0`. -/
theorem blochCriticalPoint_spec {δ α β : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    blochCriticalPoint δ α β ∈ Set.Ioo (0 : ℝ) 1 ∧
      (blochQuarticPoly δ α β).eval (blochCriticalPoint δ α β) = 0 := by
  classical
  dsimp only [blochCriticalPoint]
  split_ifs with hc
  · exact (existsUnique_root_blochQuarticPoly hδ hα0 hα1 hβ0 hβ1).exists.choose_spec
  · exact (hc ⟨hδ, hα0, hα1, hβ0, hβ1⟩).elim

/-- Uniqueness characterization of `blochCriticalPoint`. -/
theorem blochCriticalPoint_eq_of_eval_eq_zero {δ α β r : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (heval : (blochQuarticPoly δ α β).eval r = 0) :
    blochCriticalPoint δ α β = r :=
  ((existsUnique_root_blochQuarticPoly hδ hα0 hα1 hβ0 hβ1).unique
    (blochCriticalPoint_spec hδ hα0 hα1 hβ0 hβ1) ⟨hr, heval⟩)

end QuarticRootAnalysis

/-! ### 3. Global maximization of $G(r)$ and Theorem 2.7 -/

section BlochTheorem

/-- Global maximum of `blochObjectiveG δ α β` on `[0, 1)` is attained at
`blochCriticalPoint δ α β`. -/
theorem blochObjectiveG_le_at_critical {δ α β : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    blochObjectiveG δ α β r ≤ blochObjectiveG δ α β (blochCriticalPoint δ α β) := by
  set r₀ := blochCriticalPoint δ α β
  obtain ⟨hr₀_ioo, hr₀_eq⟩ := blochCriticalPoint_spec hδ hα0 hα1 hβ0 hβ1
  have hanti := blochQuarticPoly_strictAntiOn (β := β) hδ hα0 hα1 hβ0
  have hden_ne : ∀ x : ℝ, 0 ≤ x → 1 + β * x ≠ 0 := fun x hx ↦ by nlinarith
  rcases le_total r r₀ with hle | hge
  · have hmono : MonotoneOn (blochObjectiveG δ α β) (Set.Icc (0 : ℝ) r₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) r₀)
        (fun x hx ↦
          (hasDerivAt_blochObjectiveG (hden_ne x hx.1)).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact (hasDerivAt_blochObjectiveG
            (hden_ne x hx.1.le)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          rw [(hasDerivAt_blochObjectiveG (hden_ne x hx.1.le)).deriv]
          have hHx : 0 ≤ (blochQuarticPoly δ α β).eval x := by
            have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans hr₀_ioo.2.le⟩
            have hlt := hanti hx_icc (Ioo_subset_Icc_self hr₀_ioo) hx.2
            linarith
          exact div_nonneg hHx (sq_nonneg _))
    exact hmono ⟨hr.1, hle⟩ ⟨hr₀_ioo.1.le, le_rfl⟩ hle
  · have hanti_G : AntitoneOn (blochObjectiveG δ α β) (Set.Ico r₀ 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ico r₀ 1)
        (fun x hx ↦ (hasDerivAt_blochObjectiveG
          (hden_ne x (hr₀_ioo.1.le.trans hx.1))).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Ico] at hx
          exact (hasDerivAt_blochObjectiveG
            (hden_ne x (hr₀_ioo.1.le.trans hx.1.le))).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Ico] at hx
          rw [(hasDerivAt_blochObjectiveG (hden_ne x (hr₀_ioo.1.le.trans hx.1.le))).deriv]
          have hHx : (blochQuarticPoly δ α β).eval x ≤ 0 := by
            have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hr₀_ioo.1.le.trans hx.1.le, hx.2.le⟩
            have hlt := hanti (Ioo_subset_Icc_self hr₀_ioo) hx_icc hx.1
            linarith
          exact div_nonpos_of_nonpos_of_nonneg hHx (sq_nonneg _))
    exact hanti_G ⟨le_rfl, hr₀_ioo.2⟩ ⟨hge, hr.2⟩ hge

private lemma isHarmonicRestrictedAnalytic_pointwise_bloch_bound {δ α β : ℝ} (hδ : 0 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv (harmonicAnalyticPart f) z‖ * (1 + ‖secondDilatation f z‖) ≤
      ((1 + β) / ((2 - α) * (2 : ℝ) ^ (δ - 1))) *
        blochObjectiveG δ α β (blochCriticalPoint δ α β) := by
  obtain ⟨hα0, hα1, hβ0, hβ1, _, _, _⟩ := isHarmonicRestrictedAnalytic_iff.mp hf
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1r2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith
  have hd_le := (hf.norm_deriv_analyticPart_bounds hδ hz).2
  have hw_le := hf.norm_secondDilatation_le hz
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have h2α : 0 < 2 - α := by linarith
  have h2δ : 0 < (2 : ℝ) ^ (δ - 1) := rpow_pos_of_pos two_pos (δ - 1)
  have hfac1_nn : 0 ≤ 1 + (1 - α) * ‖z‖ / ((2 - α) * (2 : ℝ) ^ (δ - 1)) := by positivity
  have hfac2_nn : 0 ≤ 1 + ‖secondDilatation f z‖ := by positivity
  have hprod_le :
      (1 - ‖z‖ ^ 2) * ‖deriv (harmonicAnalyticPart f) z‖ * (1 + ‖secondDilatation f z‖) ≤
        (1 - ‖z‖ ^ 2) * (1 + (1 - α) * ‖z‖ / ((2 - α) * (2 : ℝ) ^ (δ - 1))) *
          (1 + (β + ‖z‖) / (1 + β * ‖z‖)) := by
    refine mul_le_mul ?_ (add_le_add_right hw_le 1) hfac2_nn (mul_nonneg h1r2 hfac1_nn)
    exact mul_le_mul_of_nonneg_left hd_le h1r2
  rw [distortion_product_eq_blochObjectiveG (by linarith : α < 2) hβ0 hz_nn] at hprod_le
  have hconst_nn : 0 ≤ (1 + β) / ((2 - α) * (2 : ℝ) ^ (δ - 1)) := by positivity
  have hG_le := blochObjectiveG_le_at_critical hδ hα0 hα1 hβ0 hβ1 ⟨hz_nn, hz_lt⟩
  exact hprod_le.trans (mul_le_mul_of_nonneg_left hG_le hconst_nn)

/-- **Theorem 2.7 (lines 462--475):** upper bound on the harmonic Bloch
constant `harmonicBlochSeminorm f` for `f ∈ IsHarmonicRestrictedAnalytic δ α β` with `0 ≤ δ`,
evaluated at `r₀ = blochCriticalPoint δ α β`. -/
theorem IsHarmonicRestrictedAnalytic.harmonicBlochSeminorm_le {δ α β : ℝ} (hδ : 0 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    let r₀ := blochCriticalPoint δ α β
    harmonicBlochSeminorm f ≤
      ((1 + β) / ((2 - α) * (2 : ℝ) ^ (δ - 1))) *
        (((1 + r₀ - r₀ ^ 2 - r₀ ^ 3) *
          ((2 - α) * (2 : ℝ) ^ (δ - 1) + (1 - α) * r₀)) / (1 + β * r₀)) := by
  intro r₀
  obtain ⟨_, _, _, _, hf_sp, _, _⟩ := isHarmonicRestrictedAnalytic_iff.mp hf
  rw [harmonicBlochSeminorm_eq_sup_dilatation hf_sp]
  have hne : ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖deriv (harmonicAnalyticPart f) z‖ *
      (1 + ‖secondDilatation f z‖)) '' Metric.ball (0 : ℂ) 1).Nonempty :=
    ⟨_, 0, Metric.mem_ball_self one_pos, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨z, hz, rfl⟩
  simpa only [blochObjectiveG_apply] using
    isHarmonicRestrictedAnalytic_pointwise_bloch_bound hδ hf hz

/-- Pointwise harmonic Bloch bound `IsHarmonicBlochBoundedBy` for
`f ∈ IsHarmonicRestrictedAnalytic δ α β` with `0 ≤ δ`. -/
theorem IsHarmonicRestrictedAnalytic.isHarmonicBlochBoundedBy {δ α β : ℝ} (hδ : 0 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    let r₀ := blochCriticalPoint δ α β
    IsHarmonicBlochBoundedBy f
      (((1 + β) / ((2 - α) * (2 : ℝ) ^ (δ - 1))) * blochObjectiveG δ α β r₀) := by
  intro r₀
  obtain ⟨_, _, _, _, hf_sp, _, _⟩ := isHarmonicRestrictedAnalytic_iff.mp hf
  obtain ⟨hh_an, hg_an, _, hdecomp⟩ := harmonicAnalyticPart_spec hf_sp.1
  obtain ⟨_, _, _, hg_eq⟩ := hf_sp.secondDilatation_spec
  have hstretch : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) * maxDirectionalStretch f z =
        (1 - ‖z‖ ^ 2) * ‖deriv (harmonicAnalyticPart f) z‖ *
          (1 + ‖secondDilatation f z‖) := fun z hz ↦ by
    have hev : f =ᶠ[nhds z]
        fun w ↦ harmonicAnalyticPart f w + conj (harmonicCoanalyticPart f w) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦ hdecomp w hw
    rw [maxDirectionalStretch_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
      ← maxDirectionalStretch_apply,
      maxDirectionalStretch_add_conj (hh_an z hz).differentiableAt (hg_an z hz).differentiableAt,
      hg_eq z hz, norm_mul]
    ring
  dsimp only [r₀]
  refine isHarmonicBlochBoundedBy_iff_bddAbove_and_le.mpr
    ⟨⟨((1 + β) / ((2 - α) * (2 : ℝ) ^ (δ - 1))) *
        blochObjectiveG δ α β (blochCriticalPoint δ α β), ?_⟩, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [hstretch z hz]
    exact isHarmonicRestrictedAnalytic_pointwise_bloch_bound hδ hf hz
  · simpa only [blochObjectiveG_apply] using hf.harmonicBlochSeminorm_le hδ

/-- Every `f ∈ IsHarmonicRestrictedAnalytic δ α β` with `0 ≤ δ` is a harmonic Bloch mapping
(`IsHarmonicBlochMapping f`). -/
theorem IsHarmonicRestrictedAnalytic.isHarmonicBlochMapping {δ α β : ℝ} (hδ : 0 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    IsHarmonicBlochMapping f :=
  isHarmonicBlochMapping_iff_exists_isHarmonicBlochBoundedBy.mpr
    ⟨(isHarmonicRestrictedAnalytic_iff.mp hf).2.2.2.2.1.1,
      ((1 + β) / ((2 - α) * (2 : ℝ) ^ (δ - 1))) *
        blochObjectiveG δ α β (blochCriticalPoint δ α β),
      hf.isHarmonicBlochBoundedBy hδ⟩

/-- **Theorem 2.7 (bundled `main.tex:462-475` statement):** for
`f ∈ IsHarmonicRestrictedAnalytic δ α β` with `0 ≤ δ`, there exists a unique root
`r₀ ∈ Set.Ioo (0 : ℝ) 1` of the quartic equation satisfying the Bloch constant bound. -/
theorem existsUnique_root_and_harmonicBlochSeminorm_le {δ α β : ℝ} (hδ : 0 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    ∃! r₀ ∈ Set.Ioo (0 : ℝ) 1,
      ((2 : ℝ) ^ (δ - 1) * (2 - α) * (1 - β) + (1 - α) -
        2 * ((2 : ℝ) ^ (δ - 1) * (2 - α) - (1 - α)) * r₀ -
        ((2 : ℝ) ^ (δ - 1) * (2 - α) * (3 + β) + (1 - α) * (3 - β)) * r₀ ^ 2 -
        ((2 : ℝ) ^ δ * (2 - α) * β + (1 - α) * (4 + 2 * β)) * r₀ ^ 3 -
        3 * (1 - α) * β * r₀ ^ 4 = 0) ∧
      harmonicBlochSeminorm f ≤
        ((1 + β) / ((2 - α) * (2 : ℝ) ^ (δ - 1))) *
          (((1 + r₀ - r₀ ^ 2 - r₀ ^ 3) *
            ((2 - α) * (2 : ℝ) ^ (δ - 1) + (1 - α) * r₀)) / (1 + β * r₀)) := by
  obtain ⟨hα0, hα1, hβ0, hβ1, _, _, _⟩ := isHarmonicRestrictedAnalytic_iff.mp hf
  obtain ⟨hr₀_ioo, hr₀_eq⟩ := blochCriticalPoint_spec hδ hα0 hα1 hβ0 hβ1
  refine ⟨blochCriticalPoint δ α β,
    ⟨hr₀_ioo, (blochQuarticPoly_eval δ α β _).symm.trans hr₀_eq, hf.harmonicBlochSeminorm_le hδ⟩,
    ?_⟩
  rintro r₁ ⟨hr₁_ioo, hr₁_eq, _⟩
  exact (blochCriticalPoint_eq_of_eval_eq_zero hδ hα0 hα1 hβ0 hβ1 hr₁_ioo
    ((blochQuarticPoly_eval δ α β r₁).trans hr₁_eq)).symm

end BlochTheorem

end Papers.arxiv_1809_05251
