module

public import Papers.arxiv_1809_05251.CoeffBounds

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Growth and Distortion Estimates for `arXiv:1809.05251v1`

Formalizes Section 2.2 (Theorem 2.2 and Theorem 2.3 upper
bound) together with the analytic and co-analytic growth bounds from Section 2.4 (Eq. (2.23),
Eq. (2.19)) of B. K. Chinhara, P. Gochhayat, and S. Maharana, *"A subclass of harmonic
univalent mappings with a restricted analytic part"*, `arXiv:1809.05251v1`:

1. **Kumar series distortion and analytic growth (Eq. (2.12), Eq. (2.13),
   Eq. (2.23))**: summability and bounds for $\sum_{n=2}^\infty n^\delta |a_n|$,
   $\sum_{n=2}^\infty n |a_n|$, and $\sum_{n=2}^\infty |a_n|$, yielding Eq. (2.23) and
   analytic derivative distortion Eq. (2.6).
2. **Dilatation Schwarz--Pick bounds (Eq. (2.8), Eq. (2.10), extremal witness)**:
   hyperbolic disc containment Eq. (2.8), equality for
   $w_{\mathrm{ext}}(z) = e^{i\mu}\frac{e^{i\phi} z + \beta}{1 + \beta e^{i\phi} z}$ (line 261),
   the upper and repaired lower bounds of Eq. (2.10), and a counterexample to the unrestricted
   $|\beta - r|$ lower bound for $\beta < r < 1$.
3. **Analytic and co-analytic distortion (Theorem 2.2, Eq. (2.6),
   Eq. (2.7))**: derivative distortion bounds for `harmonicAnalyticPart f` and
   `harmonicCoanalyticPart f`.
4. **Co-analytic and full upper growth (Theorem 2.3 upper bound, Eq. (2.19))**:
   defines `coanalyticUpperIntegrand`, `coanalyticUpperE`, and `coanalyticLowerF`, proves the
   explicit integral antiderivatives for `coanalyticUpperE` and `coanalyticLowerF`
   (lines 334--337), and establishes upper growth estimates for `harmonicCoanalyticPart f`, `f`,
   and uniform boundedness on `Metric.ball (0 : ℂ) 1` (line 445).

## Main declarations

* `IsKumarStarlike.tsum_rpow_mul_norm_taylorCoeffZero_le`,
  `IsKumarStarlike.tsum_nat_mul_norm_taylorCoeffZero_le`,
  `IsKumarStarlike.norm_le`, `IsKumarStarlike.norm_deriv_sub_one_le`,
  `IsKumarStarlike.norm_deriv_bounds`
* `IsHarmonicRestrictedAnalytic.norm_exp_neg_mul_secondDilatation_sub_le`,
  `extremalDilatation`, `norm_exp_neg_mul_extremalDilatation_sub_eq`,
  `IsHarmonicRestrictedAnalytic.norm_secondDilatation_le`,
  `IsHarmonicRestrictedAnalytic.max_zero_sub_div_le_norm_secondDilatation`,
  `IsHarmonicRestrictedAnalytic.abs_sub_div_le_norm_secondDilatation_of_norm_le`,
  `exists_isHarmonicRestrictedAnalytic_secondDilatation_eq_zero`
* `IsHarmonicRestrictedAnalytic.norm_deriv_analyticPart_bounds`,
  `IsHarmonicRestrictedAnalytic.norm_deriv_coanalyticPart_le`,
  `IsHarmonicRestrictedAnalytic.max_zero_le_norm_deriv_coanalyticPart`,
  `IsHarmonicRestrictedAnalytic.abs_le_norm_deriv_coanalyticPart_of_norm_le`
* `coanalyticUpperIntegrand`, `coanalyticUpperE`, `coanalyticLowerF`,
  `integral_coanalyticUpperIntegrand_eq_E`, `integral_coanalyticLowerIntegrand_eq_neg_F`,
  `IsHarmonicRestrictedAnalytic.norm_coanalyticPart_le_integral`,
  `IsHarmonicRestrictedAnalytic.norm_coanalyticPart_le_E`,
  `IsHarmonicRestrictedAnalytic.norm_le_integral`,
  `IsHarmonicRestrictedAnalytic.norm_le_uniform`

## Source correspondence

* Eq. (2.8) (lines 256--262):
  `IsHarmonicRestrictedAnalytic.norm_exp_neg_mul_secondDilatation_sub_le`,
  `extremalDilatation`, `norm_exp_neg_mul_extremalDilatation_sub_eq`.
* Eq. (2.10) (lines 263--265):
  `IsHarmonicRestrictedAnalytic.norm_secondDilatation_le`,
  `IsHarmonicRestrictedAnalytic.sub_div_le_norm_secondDilatation`,
  `IsHarmonicRestrictedAnalytic.max_zero_sub_div_le_norm_secondDilatation`,
  `IsHarmonicRestrictedAnalytic.abs_sub_div_le_norm_secondDilatation_of_norm_le`.
* Eq. (2.12) (line 278): `IsKumarStarlike.tsum_rpow_mul_norm_taylorCoeffZero_le`.
* Eq. (2.13) (line 289): `IsKumarStarlike.tsum_nat_mul_norm_taylorCoeffZero_le`.
* Theorem 2.2, Eq. (2.6), Eq. (2.7) (lines 234--244, 292--317):
  `IsHarmonicRestrictedAnalytic.norm_deriv_analyticPart_bounds`,
  `IsHarmonicRestrictedAnalytic.norm_deriv_coanalyticPart_le`,
  `IsHarmonicRestrictedAnalytic.max_zero_le_norm_deriv_coanalyticPart`,
  `IsHarmonicRestrictedAnalytic.abs_le_norm_deriv_coanalyticPart_of_norm_le`.
* Theorem 2.3 (lines 321--357):
  `coanalyticUpperIntegrand`, `coanalyticUpperE`, `coanalyticLowerF`,
  `integral_coanalyticUpperIntegrand_eq_E`, `integral_coanalyticUpperIntegrand_zero`,
  `integral_coanalyticLowerIntegrand_eq_neg_F`,
  `IsHarmonicRestrictedAnalytic.norm_coanalyticPart_le_integral`,
  `IsHarmonicRestrictedAnalytic.norm_coanalyticPart_le_E`,
  `IsHarmonicRestrictedAnalytic.norm_coanalyticPart_le_zero`.
* Eq. (2.23) (line 432): `IsKumarStarlike.norm_le`.
* Eq. (2.19) (lines 398--401, 427--435):
  `IsHarmonicRestrictedAnalytic.norm_le_integral`, `IsHarmonicRestrictedAnalytic.norm_le_E`,
  `IsHarmonicRestrictedAnalytic.norm_le_zero`.

## Formalization Notes

* In Eq. (2.10) (line 265) and Eq. (2.7) (lines 241, 314), the lower bounds
  $|\beta - r| / (1 - \beta r) \le |w(z)|$ and
  $(|\beta - r| / (1 - \beta r))(1 - (1-\alpha)r/((2-\alpha)2^{\delta-1})) \le |g'(z)|$ hold
  when $|z| = r \le \beta$, but fail for $\beta < r < 1$ (take $h(z) = z$ and
  $g'(z) = (\beta - (\beta/r)z)/(1 - \beta(\beta/r)z)$, giving $w(r) = g'(r) = 0$).
  The unconditional sharp lower bound on $|w(z)|$ is $\max(0, (\beta - r)/(1 - \beta r))$.
  (Line 314 also omits absolute value bars around $h'(z)$, which appear in line 241.)
* In Theorem 2.3 (lines 321--357), the upper bound holds unconditionally; the explicit
  integral formula for `coanalyticLowerF` is proved here, while the lower bound holds only under
  additional path-regularity and sign hypotheses.
-/

@[expose] public section

namespace Papers.arxiv_1809_05251

open Complex Filter Metric Real Set
open scoped ComplexConjugate Topology

/-! ### 1. Kumar series distortion, analytic growth, and derivative distortion -/

section KumarGrowthAndDistortion

private lemma norm_tsum_pow_add_two_le {c : ℕ → ℂ} {s : ℂ} {z : ℂ} (hz1 : ‖z‖ < 1)
    (hsum : Summable (fun m : ℕ ↦ ‖c m‖))
    (hhas : HasSum (fun m : ℕ ↦ c m * z ^ (m + 2)) s) :
    ‖s‖ ≤ ‖z‖ ^ 2 * ∑' m : ℕ, ‖c m‖ := by
  have hterm : ∀ m : ℕ, ‖c m * z ^ (m + 2)‖ ≤ ‖z‖ ^ 2 * ‖c m‖ := fun m ↦ by
    rw [norm_mul, norm_pow, pow_add]
    have hpow : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1.le
    calc ‖c m‖ * (‖z‖ ^ m * ‖z‖ ^ 2) ≤ ‖c m‖ * (1 * ‖z‖ ^ 2) := by gcongr
      _ = ‖z‖ ^ 2 * ‖c m‖ := by ring
  have hns : Summable (fun m : ℕ ↦ ‖c m * z ^ (m + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hsum.mul_left (‖z‖ ^ 2))
  have h1 := norm_tsum_le_tsum_norm hns
  rw [hhas.tsum_eq] at h1
  refine h1.trans ?_
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum hterm hns (hsum.mul_left (‖z‖ ^ 2))

private lemma kumar_rpow_term_le {δ α : ℝ} (hα1 : α < 1) {h : ℂ → ℂ} (m : ℕ) :
    ((m + 2 : ℕ) : ℝ) ^ δ * ‖taylorCoeffZero h (m + 2)‖ ≤
      ((1 - α) / (2 - α)) * (kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 - α := by linarith
  have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
  have hm_pos : 0 < ((m + 2 : ℕ) : ℝ) := by linarith
  have hsub : 2 - α ≤ ((m + 2 : ℕ) : ℝ) - α := by linarith
  have hmul : ((m + 2 : ℕ) : ℝ) ^ δ * ‖taylorCoeffZero h (m + 2)‖ * (2 - α) ≤
      ((m + 2 : ℕ) : ℝ) ^ δ * (((m + 2 : ℕ) : ℝ) - α) * ‖taylorCoeffZero h (m + 2)‖ := by
    calc ((m + 2 : ℕ) : ℝ) ^ δ * ‖taylorCoeffZero h (m + 2)‖ * (2 - α)
        = ((m + 2 : ℕ) : ℝ) ^ δ * (2 - α) * ‖taylorCoeffZero h (m + 2)‖ := by ring
      _ ≤ ((m + 2 : ℕ) : ℝ) ^ δ * (((m + 2 : ℕ) : ℝ) - α) * ‖taylorCoeffZero h (m + 2)‖ := by
          gcongr
  refine ((le_div_iff₀ h2α).mpr hmul).trans_eq ?_
  rw [kumarStarlikeWeight_apply]
  field_simp [h1α.ne', h2α.ne']

/-- Summability of the weighted series $\sum_{m=0}^\infty (m+2)^\delta |a_{m+2}|$ for
`h ∈ IsKumarStarlike δ α`. -/
theorem IsKumarStarlike.summable_rpow_mul_norm_taylorCoeffZero {δ α : ℝ} {h : ℂ → ℂ}
    (hh : IsKumarStarlike δ α h) :
    Summable (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ δ * ‖taylorCoeffZero h (m + 2)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun m ↦ kumar_rpow_term_le hh.alpha_lt_one m)
    (hh.summable.mul_left ((1 - α) / (2 - α)))

/-- Upper bound on $\sum_{m=0}^\infty (m + 2)^\delta |a_{m+2}|$ for
`h ∈ IsKumarStarlike δ α`. -/
theorem IsKumarStarlike.tsum_rpow_mul_norm_taylorCoeffZero_le {δ α : ℝ} {h : ℂ → ℂ}
    (hh : IsKumarStarlike δ α h) :
    (∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ δ * ‖taylorCoeffZero h (m + 2)‖) ≤ (1 - α) / (2 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hh.alpha_lt_one
  have h2α : 0 < 2 - α := by linarith
  have hts : (∑' m : ℕ, ((1 - α) / (2 - α)) *
      (kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖)) =
      ((1 - α) / (2 - α)) *
        ∑' m : ℕ, kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖ := tsum_mul_left
  calc (∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ δ * ‖taylorCoeffZero h (m + 2)‖)
      ≤ ∑' m : ℕ, ((1 - α) / (2 - α)) *
          (kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖) :=
        Summable.tsum_le_tsum (kumar_rpow_term_le hh.alpha_lt_one)
          hh.summable_rpow_mul_norm_taylorCoeffZero (hh.summable.mul_left ((1 - α) / (2 - α)))
    _ = ((1 - α) / (2 - α)) *
          ∑' m : ℕ, kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖ := hts
    _ ≤ ((1 - α) / (2 - α)) * 1 := mul_le_mul_of_nonneg_left hh.tsum_le_one (div_pos h1α h2α).le
    _ = (1 - α) / (2 - α) := mul_one _

private lemma kumar_nat_term_le {δ α : ℝ} (hδ : 0 ≤ δ) (hα1 : α < 1) {h : ℂ → ℂ} (m : ℕ) :
    (2 : ℝ) ^ δ * (((m + 2 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖) ≤
      (1 - α) * (kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖) +
        α * (((m + 2 : ℕ) : ℝ) ^ δ * ‖taylorCoeffZero h (m + 2)‖) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
  have hmul : (2 : ℝ) ^ δ * (((m + 2 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖) ≤
      ((m + 2 : ℕ) : ℝ) ^ δ * (((m + 2 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖) :=
    mul_le_mul_of_nonneg_right (rpow_le_rpow two_pos.le hm2 hδ) (by positivity)
  refine hmul.trans_eq ?_
  rw [kumarStarlikeWeight_apply]
  field_simp [h1α.ne']
  ring

/-- Summability of $\sum_{m=0}^\infty (m+2)|a_{m+2}|$ for `h ∈ IsKumarStarlike δ α` with
`0 ≤ δ`. -/
theorem IsKumarStarlike.summable_nat_mul_norm_taylorCoeffZero {δ α : ℝ} (hδ : 0 ≤ δ)
    {h : ℂ → ℂ} (hh : IsKumarStarlike δ α h) :
    Summable (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖) := by
  have h2δ : 0 < (2 : ℝ) ^ δ := rpow_pos_of_pos two_pos δ
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    (((hh.summable.mul_left (1 - α)).add
      (hh.summable_rpow_mul_norm_taylorCoeffZero.mul_left α)).div_const ((2 : ℝ) ^ δ))
  rw [le_div_iff₀' h2δ]
  exact kumar_nat_term_le hδ hh.alpha_lt_one m

/-- Upper bound on $\sum_{m=0}^\infty (m + 2) |a_{m+2}|$ for `h ∈ IsKumarStarlike δ α` with
`0 ≤ δ`. -/
theorem IsKumarStarlike.tsum_nat_mul_norm_taylorCoeffZero_le {δ α : ℝ} (hδ : 0 ≤ δ)
    {h : ℂ → ℂ} (hh : IsKumarStarlike δ α h) :
    (∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖) ≤
      (1 - α) / ((2 - α) * (2 : ℝ) ^ (δ - 1)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hh.alpha_lt_one
  have h2α : 0 < 2 - α := by linarith
  have h2δ : 0 < (2 : ℝ) ^ δ := rpow_pos_of_pos two_pos δ
  have hsum1 := hh.summable.mul_left (1 - α)
  have hsum2 := hh.summable_rpow_mul_norm_taylorCoeffZero.mul_left α
  have h1 := Summable.tsum_le_tsum (kumar_nat_term_le hδ hh.alpha_lt_one)
    ((hh.summable_nat_mul_norm_taylorCoeffZero hδ).mul_left ((2 : ℝ) ^ δ)) (hsum1.add hsum2)
  have hts0 : (∑' m : ℕ, (2 : ℝ) ^ δ * (((m + 2 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖)) =
      (2 : ℝ) ^ δ * ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖ := tsum_mul_left
  have hts1 : (∑' m : ℕ, (1 - α) * (kumarStarlikeWeight δ α (m + 2) *
      ‖taylorCoeffZero h (m + 2)‖)) =
      (1 - α) * ∑' m : ℕ, kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖ :=
    tsum_mul_left
  have hts2 : (∑' m : ℕ, α * (((m + 2 : ℕ) : ℝ) ^ δ * ‖taylorCoeffZero h (m + 2)‖)) =
      α * ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ δ * ‖taylorCoeffZero h (m + 2)‖ := tsum_mul_left
  rw [hts0, hsum1.tsum_add hsum2, hts1, hts2] at h1
  have hcomb : (2 : ℝ) ^ δ * ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖ ≤
      (1 - α) * 1 + α * ((1 - α) / (2 - α)) :=
    h1.trans (add_le_add (mul_le_mul_of_nonneg_left hh.tsum_le_one h1α.le)
      (mul_le_mul_of_nonneg_left hh.tsum_rpow_mul_norm_taylorCoeffZero_le hh.alpha_nonneg))
  refine ((le_div_iff₀' h2δ).mpr hcomb).trans_eq ?_
  rw [rpow_sub two_pos δ 1, rpow_one]
  field_simp [h2δ.ne', h2α.ne']
  ring

/-- Summability of $\sum_{m=0}^\infty |a_{m+2}|$ for `h ∈ IsKumarStarlike δ α` with `0 ≤ δ`. -/
theorem IsKumarStarlike.summable_norm_taylorCoeffZero {δ α : ℝ} (hδ : 0 ≤ δ) {h : ℂ → ℂ}
    (hh : IsKumarStarlike δ α h) :
    Summable (fun m : ℕ ↦ ‖taylorCoeffZero h (m + 2)‖) := by
  have h2δ : 0 < (2 : ℝ) ^ δ := rpow_pos_of_pos two_pos δ
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (hh.summable_rpow_mul_norm_taylorCoeffZero.div_const ((2 : ℝ) ^ δ))
  have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
  rw [le_div_iff₀' h2δ]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow two_pos.le hm2 hδ)
    (norm_nonneg (taylorCoeffZero h (m + 2)))

/-- Bound $\sum_{m=0}^\infty |a_{m+2}| \le \frac{1 - \alpha}{2^\delta(2 - \alpha)}$ for
`h ∈ IsKumarStarlike δ α` with `0 ≤ δ`. -/
theorem IsKumarStarlike.tsum_norm_taylorCoeffZero_le {δ α : ℝ} (hδ : 0 ≤ δ) {h : ℂ → ℂ}
    (hh : IsKumarStarlike δ α h) :
    (∑' m : ℕ, ‖taylorCoeffZero h (m + 2)‖) ≤ (1 - α) / ((2 : ℝ) ^ δ * (2 - α)) := by
  have h2δ : 0 < (2 : ℝ) ^ δ := rpow_pos_of_pos two_pos δ
  have h2α : 0 < 2 - α := by linarith [hh.alpha_lt_one]
  have hle : ∀ m : ℕ, (2 : ℝ) ^ δ * ‖taylorCoeffZero h (m + 2)‖ ≤
      ((m + 2 : ℕ) : ℝ) ^ δ * ‖taylorCoeffZero h (m + 2)‖ := fun m ↦ by
    have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow two_pos.le hm2 hδ) (norm_nonneg _)
  have hmul : (2 : ℝ) ^ δ * (∑' m : ℕ, ‖taylorCoeffZero h (m + 2)‖) ≤ (1 - α) / (2 - α) := by
    rw [← tsum_mul_left]
    exact (Summable.tsum_le_tsum hle
      ((hh.summable_norm_taylorCoeffZero hδ).mul_left ((2 : ℝ) ^ δ))
      hh.summable_rpow_mul_norm_taylorCoeffZero).trans hh.tsum_rpow_mul_norm_taylorCoeffZero_le
  refine ((le_div_iff₀' h2δ).mpr hmul).trans_eq ?_
  field_simp [h2δ.ne', h2α.ne']

/-- Deviation from the identity for `h ∈ IsKumarStarlike δ α` with `0 ≤ δ` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsKumarStarlike.norm_sub_id_le {δ α : ℝ} (hδ : 0 ≤ δ) {h : ℂ → ℂ}
    (hh : IsKumarStarlike δ α h) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖h z - z‖ ≤ ‖z‖ ^ 2 * (1 - α) / ((2 : ℝ) ^ δ * (2 - α)) := by
  obtain ⟨hsum_hz, _⟩ :=
    hasSum_sub_id_and_mul_deriv_of_isNormalizedAnalytic hh.isNormalizedAnalytic hz
  have hle := norm_tsum_pow_add_two_le (mem_ball_zero_iff.mp hz)
    (hh.summable_norm_taylorCoeffZero hδ) hsum_hz
  calc ‖h z - z‖ ≤ ‖z‖ ^ 2 * ∑' m : ℕ, ‖taylorCoeffZero h (m + 2)‖ := hle
    _ ≤ ‖z‖ ^ 2 * ((1 - α) / ((2 : ℝ) ^ δ * (2 - α))) :=
        mul_le_mul_of_nonneg_left (hh.tsum_norm_taylorCoeffZero_le hδ) (sq_nonneg _)
    _ = ‖z‖ ^ 2 * (1 - α) / ((2 : ℝ) ^ δ * (2 - α)) := by ring

/-- Growth estimate on `Metric.ball (0 : ℂ) 1` for `h ∈ IsKumarStarlike δ α` with `0 ≤ δ`. -/
theorem IsKumarStarlike.norm_le {δ α : ℝ} (hδ : 0 ≤ δ) {h : ℂ → ℂ}
    (hh : IsKumarStarlike δ α h) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖h z‖ ≤ ‖z‖ + ‖z‖ ^ 2 * (1 - α) / ((2 : ℝ) ^ δ * (2 - α)) := by
  have htri : ‖h z‖ ≤ ‖z‖ + ‖h z - z‖ := by
    calc ‖h z‖ = ‖z + (h z - z)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖h z - z‖ := norm_add_le _ _
  linarith [hh.norm_sub_id_le hδ hz]

/-- Strict positivity of $1 - \frac{(1 - \alpha)r}{(2 - \alpha) 2^{\delta - 1}}$ for `0 ≤ δ`,
`0 ≤ α < 1`, and `r < 1`. -/
lemma one_sub_kumarDistort_pos {δ α r : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hr : r < 1) :
    0 < 1 - (1 - α) * r / ((2 - α) * (2 : ℝ) ^ (δ - 1)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 - α := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (δ - 1) := by
    have hp := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : (-1 : ℝ) ≤ δ - 1)
    rw [rpow_neg two_pos.le, rpow_one] at hp
    linarith
  have hden_pos : 0 < (2 - α) * (2 : ℝ) ^ (δ - 1) := mul_pos h2α (rpow_pos_of_pos two_pos _)
  have hle_den : 1 - α ≤ (2 - α) * (2 : ℝ) ^ (δ - 1) :=
    (show 1 - α ≤ (2 - α) * (1 / 2 : ℝ) by linarith).trans
      (mul_le_mul_of_nonneg_left hhalf h2α.le)
  exact sub_pos.mpr ((div_lt_one hden_pos).mpr
    ((mul_lt_mul_of_pos_left hr h1α).trans_le (by simpa using hle_den)))

/-- Derivative deviation from `1` for `h ∈ IsKumarStarlike δ α` with `0 ≤ δ` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsKumarStarlike.norm_deriv_sub_one_le {δ α : ℝ} (hδ : 0 ≤ δ) {h : ℂ → ℂ}
    (hh : IsKumarStarlike δ α h) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv h z - 1‖ ≤ (1 - α) * ‖z‖ / ((2 - α) * (2 : ℝ) ^ (δ - 1)) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hh.isNormalizedAnalytic.deriv_zero]
  · obtain ⟨_, hsum_zhd⟩ :=
      hasSum_sub_id_and_mul_deriv_of_isNormalizedAnalytic hh.isNormalizedAnalytic hz
    have hnorm_m : ∀ m : ℕ, ‖((m + 2 : ℕ) : ℂ) * taylorCoeffZero h (m + 2)‖ =
        ((m + 2 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖ := fun m ↦ by
      rw [norm_mul, Complex.norm_natCast]
    have hsum_coeff : Summable (fun m : ℕ ↦ ‖((m + 2 : ℕ) : ℂ) * taylorCoeffZero h (m + 2)‖) :=
      (hh.summable_nat_mul_norm_taylorCoeffZero hδ).congr fun m ↦ (hnorm_m m).symm
    have hhas : HasSum (fun m : ℕ ↦ (((m + 2 : ℕ) : ℂ) * taylorCoeffZero h (m + 2)) * z ^ (m + 2))
        (z * (deriv h z - 1)) := by simpa [mul_assoc, mul_sub] using hsum_zhd
    have hle := norm_tsum_pow_add_two_le (mem_ball_zero_iff.mp hz) hsum_coeff hhas
    rw [norm_mul] at hle
    have hmul_le : ‖z‖ * ‖deriv h z - 1‖ ≤
        ‖z‖ * ((1 - α) * ‖z‖ / ((2 - α) * (2 : ℝ) ^ (δ - 1))) := by
      refine hle.trans ?_
      rw [tsum_congr hnorm_m]
      calc ‖z‖ ^ 2 * (∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖)
          ≤ ‖z‖ ^ 2 * ((1 - α) / ((2 - α) * (2 : ℝ) ^ (δ - 1))) :=
            mul_le_mul_of_nonneg_left (hh.tsum_nat_mul_norm_taylorCoeffZero_le hδ) (sq_nonneg _)
        _ = ‖z‖ * ((1 - α) * ‖z‖ / ((2 - α) * (2 : ℝ) ^ (δ - 1))) := by ring
    exact le_of_mul_le_mul_left hmul_le (norm_pos_iff.mpr hz0)

/-- Analytic derivative distortion bounds on `Metric.ball (0 : ℂ) 1` for
`h ∈ IsKumarStarlike δ α` with `0 ≤ δ`. -/
theorem IsKumarStarlike.norm_deriv_bounds {δ α : ℝ} (hδ : 0 ≤ δ) {h : ℂ → ℂ}
    (hh : IsKumarStarlike δ α h) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - (1 - α) * ‖z‖ / ((2 - α) * (2 : ℝ) ^ (δ - 1)) ≤ ‖deriv h z‖ ∧
      ‖deriv h z‖ ≤ 1 + (1 - α) * ‖z‖ / ((2 - α) * (2 : ℝ) ^ (δ - 1)) := by
  have hdev := hh.norm_deriv_sub_one_le hδ hz
  have hlo : 1 - ‖deriv h z‖ ≤ ‖deriv h z - 1‖ := by
    simpa [norm_sub_rev] using norm_sub_norm_le (1 : ℂ) (deriv h z)
  have hhi : ‖deriv h z‖ ≤ 1 + ‖deriv h z - 1‖ := by
    calc ‖deriv h z‖ = ‖(1 : ℂ) + (deriv h z - 1)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖deriv h z - 1‖ := norm_add_le _ _
      _ = 1 + ‖deriv h z - 1‖ := by rw [norm_one]
  exact ⟨by linarith, by linarith⟩

end KumarGrowthAndDistortion

/-! ### 2. Dilatation Schwarz--Pick bounds and extremal witness -/

section DilatationSchwarzPick

private lemma norm_sub_sq_identity {β r : ℝ} (hden : 1 - β ^ 2 * r ^ 2 ≠ 0) (u : ℂ) :
    (1 - β ^ 2 * r ^ 2) ^ 2 *
        ‖u - ((β * (1 - r ^ 2) / (1 - β ^ 2 * r ^ 2) : ℝ) : ℂ)‖ ^ 2 -
      r ^ 2 * (1 - β ^ 2) ^ 2 =
    (1 - β ^ 2 * r ^ 2) * (‖u - (β : ℂ)‖ ^ 2 - r ^ 2 * ‖1 - (β : ℂ) * u‖ ^ 2) := by
  have hcast : ((1 - β ^ 2 * r ^ 2 : ℝ) : ℂ) *
        (u - ((β * (1 - r ^ 2) / (1 - β ^ 2 * r ^ 2) : ℝ) : ℂ)) =
      ((1 - β ^ 2 * r ^ 2 : ℝ) : ℂ) * u - ((β * (1 - r ^ 2) : ℝ) : ℂ) := by
    push_cast
    have hne : (1 : ℂ) - (β : ℂ) ^ 2 * (r : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden
    field_simp [hne]
  have hscale : (1 - β ^ 2 * r ^ 2) ^ 2 *
      ‖u - ((β * (1 - r ^ 2) / (1 - β ^ 2 * r ^ 2) : ℝ) : ℂ)‖ ^ 2 =
      ‖((1 - β ^ 2 * r ^ 2 : ℝ) : ℂ) * u - ((β * (1 - r ^ 2) : ℝ) : ℂ)‖ ^ 2 := by
    rw [← hcast, norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs]
  rw [hscale]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im,
    ofReal_re, ofReal_im, one_re, one_im, zero_mul, sub_zero, add_zero]
  ring

private lemma disc_bound_of_schwarz_ineq {β r : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {u : ℂ} (hsch : ‖u - (β : ℂ)‖ ≤ r * ‖1 - (β : ℂ) * u‖) :
    ‖u - ((β * (1 - r ^ 2) / (1 - β ^ 2 * r ^ 2) : ℝ) : ℂ)‖ ≤
      r * (1 - β ^ 2) / (1 - β ^ 2 * r ^ 2) := by
  have hden_pos : 0 < 1 - β ^ 2 * r ^ 2 := by
    have hβ2 : β ^ 2 < 1 := by nlinarith
    have hr2 : r ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg β, sq_nonneg r]
  have hsq : ‖u - (β : ℂ)‖ ^ 2 - r ^ 2 * ‖1 - (β : ℂ) * u‖ ^ 2 ≤ 0 := by
    nlinarith [norm_nonneg (u - (β : ℂ)), norm_nonneg (1 - (β : ℂ) * u)]
  have hid := norm_sub_sq_identity hden_pos.ne' u
  have hrhs_nn : 0 ≤ r * (1 - β ^ 2) / (1 - β ^ 2 * r ^ 2) := by
    have h1β2 : 0 ≤ 1 - β ^ 2 := by nlinarith
    positivity
  have hlhs_sq : ‖u - ((β * (1 - r ^ 2) / (1 - β ^ 2 * r ^ 2) : ℝ) : ℂ)‖ ^ 2 ≤
      (r * (1 - β ^ 2) / (1 - β ^ 2 * r ^ 2)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hden_pos)]
    nlinarith [hid, hsq, hden_pos, show (r * (1 - β ^ 2)) ^ 2 = r ^ 2 * (1 - β ^ 2) ^ 2 by ring]
  exact (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp hlhs_sq

/-- Hyperbolic disc containment for the second complex dilatation of any
`f ∈ IsHarmonicRestrictedAnalytic δ α β` with `deriv (harmonicCoanalyticPart f) 0 =
β * exp (I * μ)`. -/
theorem IsHarmonicRestrictedAnalytic.norm_exp_neg_mul_secondDilatation_sub_le {δ α β : ℝ}
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) {μ : ℝ}
    (hμ : deriv (harmonicCoanalyticPart f) 0 = (β : ℂ) * exp (I * (μ : ℂ)))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖exp (-I * (μ : ℂ)) * secondDilatation f z -
        ((β * (1 - ‖z‖ ^ 2) / (1 - β ^ 2 * ‖z‖ ^ 2) : ℝ) : ℂ)‖ ≤
      ‖z‖ * (1 - β ^ 2) / (1 - β ^ 2 * ‖z‖ ^ 2) := by
  have hβ0 : 0 ≤ β := hf.2.2.1
  have hβ1 : β < 1 := hf.2.2.2.1
  obtain ⟨_, _, _, _, hhd0, _, _, _, _, _⟩ := hf.canonical_parts
  obtain ⟨hw_diff, _, hw_lt, _⟩ := hf.2.2.2.2.1.secondDilatation_spec
  let w₁ : ℂ → ℂ := fun ζ ↦ exp (-I * (μ : ℂ)) * secondDilatation f ζ
  have hw₁_maps : MapsTo w₁ (ball 0 1) (ball 0 1) := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff]
    have hnorm_e : ‖exp (-I * (μ : ℂ))‖ = 1 := by
      rw [show -I * (μ : ℂ) = ((-μ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
    dsimp only [w₁]
    rw [norm_mul, hnorm_e, one_mul]
    exact hw_lt ζ hζ
  have hw₁_0 : exp (-I * (μ : ℂ)) * secondDilatation f 0 = (β : ℂ) := by
    rw [secondDilatation_apply, hhd0, div_one, hμ]
    calc exp (-I * (μ : ℂ)) * ((β : ℂ) * exp (I * (μ : ℂ)))
        = (β : ℂ) * (exp (-I * (μ : ℂ)) * exp (I * (μ : ℂ))) := by ring
      _ = (β : ℂ) := by rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  have hschwarz := TauCeti.pseudoHyperbolicExpr_map_le (hw_diff.const_mul _)
    hw₁_maps hz (mem_ball_self one_pos)
  rw [TauCeti.pseudoHyperbolicExpr_zero_right, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
    hw₁_0, Complex.conj_ofReal] at hschwarz
  have hβ_lt : ‖(β : ℂ)‖ < 1 := by rwa [norm_real, Real.norm_of_nonneg hβ0]
  have hden1_pos : 0 < ‖1 - (β : ℂ) * w₁ z‖ := by
    have hp := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp (hw₁_maps hz)).le hβ_lt
    rwa [Complex.conj_ofReal] at hp
  exact disc_bound_of_schwarz_ineq hβ0 hβ1 (norm_nonneg z) (mem_ball_zero_iff.mp hz)
    ((div_le_iff₀ hden1_pos).mp hschwarz)

/-- Existence of a real phase `μ : ℝ` such that `deriv (harmonicCoanalyticPart f) 0 =
β * exp (I * μ)` for any `f ∈ IsHarmonicRestrictedAnalytic δ α β`. -/
theorem IsHarmonicRestrictedAnalytic.exists_phase_deriv_coanalyticPart_zero {δ α β : ℝ}
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    ∃ μ : ℝ, deriv (harmonicCoanalyticPart f) 0 = (β : ℂ) * exp (I * (μ : ℂ)) := by
  obtain ⟨_, _, _, _, _, hb1, _, _, _, _⟩ := hf.canonical_parts
  refine ⟨arg (deriv (harmonicCoanalyticPart f) 0), ?_⟩
  have hpol := norm_mul_exp_arg_mul_I (deriv (harmonicCoanalyticPart f) 0)
  rw [hb1, mul_comm (arg (deriv (harmonicCoanalyticPart f) 0) : ℂ) I] at hpol
  exact hpol.symm

/-- Extremal Möbius dilatation $w_{\mathrm{ext}}(z) = e^{i\mu} \frac{e^{i\phi} z + \beta}{1 +
\beta e^{i\phi} z}$ achieving equality in the hyperbolic disc containment. -/
noncomputable def extremalDilatation (β μ φ : ℝ) (z : ℂ) : ℂ :=
  exp (I * (μ : ℂ)) *
    ((exp (I * (φ : ℂ)) * z + (β : ℂ)) / (1 + (β : ℂ) * exp (I * (φ : ℂ)) * z))

/-- Unfolding lemma for `extremalDilatation`. -/
lemma extremalDilatation_def (β μ φ : ℝ) :
    extremalDilatation β μ φ = fun z ↦
      exp (I * (μ : ℂ)) *
        ((exp (I * (φ : ℂ)) * z + (β : ℂ)) / (1 + (β : ℂ) * exp (I * (φ : ℂ)) * z)) := rfl

/-- Pointwise evaluation of `extremalDilatation`. -/
@[simp, grind =]
lemma extremalDilatation_apply (β μ φ : ℝ) (z : ℂ) :
    extremalDilatation β μ φ z =
      exp (I * (μ : ℂ)) *
        ((exp (I * (φ : ℂ)) * z + (β : ℂ)) / (1 + (β : ℂ) * exp (I * (φ : ℂ)) * z)) := rfl

/-- Value at `0` of `extremalDilatation β μ φ`. -/
lemma extremalDilatation_zero (β μ φ : ℝ) :
    extremalDilatation β μ φ 0 = (β : ℂ) * exp (I * (μ : ℂ)) := by
  simp [extremalDilatation_apply, mul_comm]

/-- For `0 ≤ β < 1`, `extremalDilatation β μ φ` maps `Metric.ball (0 : ℂ) 1` holomorphically
into `Metric.ball (0 : ℂ) 1` and belongs to `Complex.IsDiskSchur`. -/
theorem isDiskSchur_extremalDilatation {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ φ : ℝ) :
    IsDiskSchur (extremalDilatation β μ φ) ∧
      MapsTo (extremalDilatation β μ φ) (ball 0 1) (ball 0 1) := by
  have hmaps_moeb := mapsTo_ball_diskMoebiusAdd (a := β) ⟨by linarith, hβ1⟩
  have hmaps : MapsTo (extremalDilatation β μ φ) (ball 0 1) (ball 0 1) := fun z hz ↦ by
    have heq : extremalDilatation β μ φ z =
        exp (I * (μ : ℂ)) * diskMoebiusAdd β (exp (I * (φ : ℂ)) * z) := by
      rw [extremalDilatation_apply, diskMoebiusAdd_apply]; ring_nf
    rw [heq, mem_ball_zero_iff, norm_mul,
      show ‖exp (I * (μ : ℂ))‖ = 1 by rw [mul_comm I, norm_exp_ofReal_mul_I], one_mul]
    refine mem_ball_zero_iff.mp (hmaps_moeb ?_)
    rw [mem_ball_zero_iff, norm_mul,
      show ‖exp (I * (φ : ℂ))‖ = 1 by rw [mul_comm I, norm_exp_ofReal_mul_I], one_mul]
    exact mem_ball_zero_iff.mp hz
  have hdiff : DifferentiableOn ℂ (extremalDilatation β μ φ) (ball 0 1) :=
    (differentiableOn_const _).mul
      (((differentiableOn_const _ |>.mul differentiableOn_id).add (differentiableOn_const _)).div
        ((differentiableOn_const _).add
          (((differentiableOn_const _).mul (differentiableOn_const _)).mul differentiableOn_id))
        fun z hz ↦ by
          have hlt : ‖-((β : ℂ) * exp (I * (φ : ℂ)) * z)‖ < 1 := by
            rw [norm_neg, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hβ0,
              show ‖exp (I * (φ : ℂ))‖ = 1 by rw [mul_comm I, norm_exp_ofReal_mul_I], mul_one]
            exact (mul_le_of_le_one_left (norm_nonneg z) hβ1.le).trans_lt
              (mem_ball_zero_iff.mp hz)
          simpa [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one hlt).ne_zero)
  exact ⟨isDiskSchur_iff.mpr ⟨hdiff, fun z hz ↦ (mem_ball_zero_iff.mp (hmaps hz)).le⟩, hmaps⟩

/-- Exact equality in the hyperbolic disc inequality on `Metric.ball (0 : ℂ) 1` for
`extremalDilatation β μ φ` when `0 ≤ β < 1`. -/
theorem norm_exp_neg_mul_extremalDilatation_sub_eq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (μ φ : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖exp (-I * (μ : ℂ)) * extremalDilatation β μ φ z -
        ((β * (1 - ‖z‖ ^ 2) / (1 - β ^ 2 * ‖z‖ ^ 2) : ℝ) : ℂ)‖ =
      ‖z‖ * (1 - β ^ 2) / (1 - β ^ 2 * ‖z‖ ^ 2) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let u : ℂ := exp (-I * (μ : ℂ)) * extremalDilatation β μ φ z
  have hu_eq : u = (exp (I * (φ : ℂ)) * z + (β : ℂ)) /
      (1 + (β : ℂ) * exp (I * (φ : ℂ)) * z) := by
    dsimp only [u]
    rw [extremalDilatation_apply, ← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel,
      Complex.exp_zero, one_mul]
  have hden1 : 1 + (β : ℂ) * exp (I * (φ : ℂ)) * z ≠ 0 := by
    have hlt : ‖-((β : ℂ) * exp (I * (φ : ℂ)) * z)‖ < 1 := by
      rw [norm_neg, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hβ0,
        show ‖exp (I * (φ : ℂ))‖ = 1 by rw [mul_comm I, norm_exp_ofReal_mul_I], mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg z) hβ1.le).trans_lt hz1
    simpa [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
  have hmob_eq : u - (β : ℂ) = (exp (I * (φ : ℂ)) * z) * (1 - (β : ℂ) * u) := by
    rw [hu_eq, div_sub' hden1, mul_div_assoc', one_sub_div hden1, mul_div_assoc']; congr 1; ring
  have hnorm_eq : ‖u - (β : ℂ)‖ = ‖z‖ * ‖1 - (β : ℂ) * u‖ := by
    rw [hmob_eq, norm_mul, norm_mul,
      show ‖exp (I * (φ : ℂ))‖ = 1 by rw [mul_comm I, norm_exp_ofReal_mul_I], one_mul]
  have hden2_pos : 0 < 1 - β ^ 2 * ‖z‖ ^ 2 := by
    have hβ2 : β ^ 2 < 1 := by nlinarith
    have hr2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    nlinarith [sq_nonneg β, sq_nonneg ‖z‖]
  have hid := norm_sub_sq_identity hden2_pos.ne' u
  have hzero : ‖u - (β : ℂ)‖ ^ 2 - ‖z‖ ^ 2 * ‖1 - (β : ℂ) * u‖ ^ 2 = 0 := by rw [hnorm_eq]; ring
  rw [hzero, mul_zero] at hid
  have hrhs_nn : 0 ≤ ‖z‖ * (1 - β ^ 2) / (1 - β ^ 2 * ‖z‖ ^ 2) := by
    have h1β2 : 0 ≤ 1 - β ^ 2 := by nlinarith
    positivity
  have hsq : ‖u - ((β * (1 - ‖z‖ ^ 2) / (1 - β ^ 2 * ‖z‖ ^ 2) : ℝ) : ℂ)‖ ^ 2 =
      (‖z‖ * (1 - β ^ 2) / (1 - β ^ 2 * ‖z‖ ^ 2)) ^ 2 := by
    rw [div_pow, eq_div_iff (sq_pos_of_pos hden2_pos).ne']
    linarith [hid, show (‖z‖ * (1 - β ^ 2)) ^ 2 = ‖z‖ ^ 2 * (1 - β ^ 2) ^ 2 by ring]
  exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nn).mp hsq

/-- Upper bound on `‖secondDilatation f z‖` on `Metric.ball (0 : ℂ) 1` for
`f ∈ IsHarmonicRestrictedAnalytic δ α β`. -/
theorem IsHarmonicRestrictedAnalytic.norm_secondDilatation_le {δ α β : ℝ} {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ α β f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖secondDilatation f z‖ ≤ (β + ‖z‖) / (1 + β * ‖z‖) := by
  have hschur := hf.isDiskSchur_secondDilatation.norm_le_add_div_one_add_mul hz
  obtain ⟨_, _, _, _, _, _, _, hdil0, _, _⟩ := hf.canonical_parts
  rwa [hdil0] at hschur

/-- Signed unconditional lower bound on `‖secondDilatation f z‖` on `Metric.ball (0 : ℂ) 1` for
`f ∈ IsHarmonicRestrictedAnalytic δ α β`. -/
theorem IsHarmonicRestrictedAnalytic.sub_div_le_norm_secondDilatation {δ α β : ℝ} {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ α β f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (β - ‖z‖) / (1 - β * ‖z‖) ≤ ‖secondDilatation f z‖ := by
  obtain ⟨μ, hμ⟩ := hf.exists_phase_deriv_coanalyticPart_zero
  have hdisc := hf.norm_exp_neg_mul_secondDilatation_sub_le hμ hz
  have hβ0 : 0 ≤ β := hf.2.2.1
  have hβ1 : β < 1 := hf.2.2.2.1
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden1 : 0 < 1 - β * ‖z‖ := by nlinarith [norm_nonneg z]
  have hden2 : 0 < 1 + β * ‖z‖ := by positivity
  have hden_eq : (1 - β ^ 2 * ‖z‖ ^ 2) = (1 - β * ‖z‖) * (1 + β * ‖z‖) := by ring
  let c : ℝ := β * (1 - ‖z‖ ^ 2) / (1 - β ^ 2 * ‖z‖ ^ 2)
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg hβ0 (by nlinarith [norm_nonneg z]))
    (by rw [hden_eq]; exact (mul_pos hden1 hden2).le)
  have hnorm_u : ‖exp (-I * (μ : ℂ)) * secondDilatation f z‖ = ‖secondDilatation f z‖ := by
    rw [norm_mul,
      show -I * (μ : ℂ) = ((-μ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, one_mul]
  have htri : c - ‖secondDilatation f z‖ ≤
      ‖exp (-I * (μ : ℂ)) * secondDilatation f z - (c : ℂ)‖ := by
    have := norm_sub_norm_le (c : ℂ) (exp (-I * (μ : ℂ)) * secondDilatation f z)
    rwa [norm_real, Real.norm_of_nonneg hc_nn, hnorm_u, norm_sub_rev] at this
  have hdiff : c - ‖z‖ * (1 - β ^ 2) / (1 - β ^ 2 * ‖z‖ ^ 2) = (β - ‖z‖) / (1 - β * ‖z‖) := by
    dsimp only [c]; rw [hden_eq]; field_simp [hden1.ne', hden2.ne']; ring
  linarith

/-- Sharp unconditional lower bound on `‖secondDilatation f z‖` on `Metric.ball (0 : ℂ) 1` for
`f ∈ IsHarmonicRestrictedAnalytic δ α β`. -/
theorem IsHarmonicRestrictedAnalytic.max_zero_sub_div_le_norm_secondDilatation {δ α β : ℝ}
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    max 0 ((β - ‖z‖) / (1 - β * ‖z‖)) ≤ ‖secondDilatation f z‖ :=
  max_le (norm_nonneg _) (hf.sub_div_le_norm_secondDilatation hz)

/-- Restricted lower bound `|β - ‖z‖| / (1 - β * ‖z‖) ≤ ‖secondDilatation f z‖` when
`‖z‖ ≤ β`. -/
theorem IsHarmonicRestrictedAnalytic.abs_sub_div_le_norm_secondDilatation_of_norm_le {δ α β : ℝ}
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hzβ : ‖z‖ ≤ β) :
    |β - ‖z‖| / (1 - β * ‖z‖) ≤ ‖secondDilatation f z‖ := by
  rw [abs_of_nonneg (sub_nonneg.mpr hzβ)]
  exact hf.sub_div_le_norm_secondDilatation hz

/-- Counterexample showing that for every `0 ≤ α < 1` and `0 ≤ β < r < 1`, there exists
`f ∈ IsHarmonicRestrictedAnalytic δ α β` with `secondDilatation f r = 0` and
`deriv (harmonicCoanalyticPart f) r = 0`, whereas `|β - r| / (1 - β * r) > 0`. -/
theorem exists_isHarmonicRestrictedAnalytic_secondDilatation_eq_zero {δ α β r : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβr : β < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, IsHarmonicRestrictedAnalytic δ α β f ∧
      secondDilatation f (r : ℂ) = 0 ∧ deriv (harmonicCoanalyticPart f) (r : ℂ) = 0 ∧
      ‖secondDilatation f (r : ℂ)‖ < |β - ‖(r : ℂ)‖| / (1 - β * ‖(r : ℂ)‖) := by
  have hβ1 : β < 1 := hβr.trans hr1
  have hr_pos : 0 < r := hβ0.trans_lt hβr
  have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr_pos.le]
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_of_nonneg hr_pos.le]
  have hgap_pos : 0 < |β - ‖(r : ℂ)‖| / (1 - β * ‖(r : ℂ)‖) := by
    rw [hnorm_r, abs_of_neg (sub_neg.mpr hβr)]
    exact div_pos (by linarith) (by nlinarith)
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · refine ⟨id, isHarmonicRestrictedAnalytic_of_add_conj le_rfl hβ1
      (isKumarStarlike_id δ hα0 hα1) (differentiableOn_const 0) rfl (by simp)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp), ?_⟩
    obtain ⟨_, hg_eq⟩ := harmonicAnalyticPart_eqOn_of_add_conj differentiableOn_id
      (differentiableOn_const 0) rfl (f := id) (fun _ _ ↦ by simp)
    have hdg : deriv (harmonicCoanalyticPart id) (r : ℂ) = 0 := by
      simpa using (hg_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hr_mem)).deriv_eq
    have hdil : secondDilatation id (r : ℂ) = 0 := by rw [secondDilatation_apply, hdg, zero_div]
    exact ⟨hdil, hdg, by rwa [hdil, norm_zero]⟩
  · let c : ℝ := β / r
    have hc_pos : 0 < c := div_pos hβ_pos hr_pos
    have hc_lt : c < 1 := (div_lt_one hr_pos).mpr hβr
    have hslit : ∀ z ∈ ball (0 : ℂ) 1, 1 - ((β * c : ℝ) : ℂ) * z ∈ slitPlane := fun z hz ↦ by
      rw [Complex.mem_slitPlane_iff]; left
      have hre_le : (((β * c : ℝ) : ℂ) * z).re ≤ ‖((β * c : ℝ) : ℂ) * z‖ := re_le_norm _
      have hnorm : ‖((β * c : ℝ) : ℂ) * z‖ < 1 := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg (mul_pos hβ_pos hc_pos).le]
        exact (mul_le_of_le_one_left (norm_nonneg z) (by nlinarith)).trans_lt
          (mem_ball_zero_iff.mp hz)
      simp only [sub_re, one_re]; linarith
    let g : ℂ → ℂ := fun z ↦
      z / (β : ℂ) + (((1 - β ^ 2) / (β ^ 2 * c) : ℝ) : ℂ) *
        Complex.log (1 - ((β * c : ℝ) : ℂ) * z)
    have hg_deriv : ∀ z ∈ ball (0 : ℂ) 1,
        HasDerivAt g (((β : ℂ) - (c : ℂ) * z) / (1 - (β : ℂ) * (c : ℂ) * z)) z := fun z hz ↦ by
      have hlin : HasDerivAt (fun w : ℂ ↦ 1 - ((β * c : ℝ) : ℂ) * w)
          (-((β * c : ℝ) : ℂ)) z := by
        simpa using ((hasDerivAt_id' z).const_mul ((β * c : ℝ) : ℂ)).const_sub 1
      have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - ((β * c : ℝ) : ℂ) * w))
          ((1 - ((β * c : ℝ) : ℂ) * z)⁻¹ * (-((β * c : ℝ) : ℂ))) z := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_log (hslit z hz)).comp z hlin
      have h1 : HasDerivAt (fun w : ℂ ↦ w / (β : ℂ)) (1 / (β : ℂ)) z := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id' z).div_const (β : ℂ)
      refine (h1.fun_add (hlog.const_mul (((1 - β ^ 2) / (β ^ 2 * c) : ℝ) : ℂ))).congr_deriv ?_
      have hden_ne : 1 - (β : ℂ) * (c : ℂ) * z ≠ 0 := by
        simpa [mul_assoc] using slitPlane_ne_zero (hslit z hz)
      push_cast
      field_simp [hden_ne, (by exact_mod_cast hβ_pos.ne' : (β : ℂ) ≠ 0),
        (by exact_mod_cast hc_pos.ne' : (c : ℂ) ≠ 0)]
      ring
    have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
      fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt
    have hg_d0 : ‖deriv g 0‖ = β := by
      rw [(hg_deriv 0 (mem_ball_self one_pos)).deriv]; simp [norm_real, Real.norm_of_nonneg hβ0]
    have hg_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv (id : ℂ → ℂ) z‖ := fun z hz ↦ by
      rw [deriv_id, norm_one, (hg_deriv z hz).deriv]
      have hcz : ‖(c : ℂ) * z‖ < 1 := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hc_pos.le]
        exact (mul_le_of_le_one_left (norm_nonneg z) hc_lt.le).trans_lt (mem_ball_zero_iff.mp hz)
      have hpe := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hcz
        (by rwa [norm_real, Real.norm_of_nonneg hβ0])
      rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, Complex.conj_ofReal, ← norm_neg, neg_sub]
        at hpe
      simpa [mul_assoc] using hpe
    let f : ℂ → ℂ := fun z ↦ z + conj (g z)
    refine ⟨f, isHarmonicRestrictedAnalytic_of_add_conj hβ0 hβ1 (isKumarStarlike_id δ hα0 hα1)
      hg_diff (by simp [g]) hg_d0 hg_lt (fun _ _ ↦ rfl), ?_⟩
    obtain ⟨_, hg_eq⟩ := harmonicAnalyticPart_eqOn_of_add_conj differentiableOn_id hg_diff
      (by simp [g]) (f := f) (fun _ _ ↦ rfl)
    have hderiv_gr : deriv (harmonicCoanalyticPart f) (r : ℂ) = 0 := by
      rw [(hg_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hr_mem)).deriv_eq,
        (hg_deriv (r : ℂ) hr_mem).deriv]
      have hcr : (c : ℂ) * (r : ℂ) = (β : ℂ) := by dsimp [c]; push_cast; field_simp [hr_pos.ne']
      rw [hcr, sub_self, zero_div]
    have hdil : secondDilatation f (r : ℂ) = 0 := by
      rw [secondDilatation_apply, hderiv_gr, zero_div]
    exact ⟨hdil, hderiv_gr, by rwa [hdil, norm_zero]⟩

end DilatationSchwarzPick

/-! ### 3. Analytic and co-analytic distortion estimates -/

section AnalyticAndCoanalyticDistortion

/-- Derivative bounds on `harmonicAnalyticPart f` on `Metric.ball (0 : ℂ) 1` for
`f ∈ IsHarmonicRestrictedAnalytic δ α β` with `0 ≤ δ`. -/
theorem IsHarmonicRestrictedAnalytic.norm_deriv_analyticPart_bounds {δ α β : ℝ} (hδ : 0 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - (1 - α) * ‖z‖ / ((2 - α) * (2 : ℝ) ^ (δ - 1)) ≤
        ‖deriv (harmonicAnalyticPart f) z‖ ∧
      ‖deriv (harmonicAnalyticPart f) z‖ ≤
        1 + (1 - α) * ‖z‖ / ((2 - α) * (2 : ℝ) ^ (δ - 1)) :=
  hf.2.2.2.2.2.1.norm_deriv_bounds hδ hz

/-- Co-analytic derivative upper bound on `Metric.ball (0 : ℂ) 1` for
`f ∈ IsHarmonicRestrictedAnalytic δ α β` with `0 ≤ δ`. -/
theorem IsHarmonicRestrictedAnalytic.norm_deriv_coanalyticPart_le {δ α β : ℝ} (hδ : 0 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (harmonicCoanalyticPart f) z‖ ≤
      ((β + ‖z‖) / (1 + β * ‖z‖)) *
        (1 + (1 - α) * ‖z‖ / ((2 - α) * (2 : ℝ) ^ (δ - 1))) := by
  obtain ⟨_, _, _, hmul⟩ := hf.2.2.2.2.1.secondDilatation_spec
  rw [hmul z hz, norm_mul]
  have hβ0 : 0 ≤ β := hf.2.2.1
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hf.2.1.le
  have h2α : 0 < 2 - α := by linarith [hf.2.1]
  have hpow : 0 < (2 : ℝ) ^ (δ - 1) := rpow_pos_of_pos two_pos _
  exact mul_le_mul (hf.norm_secondDilatation_le hz)
    (hf.norm_deriv_analyticPart_bounds hδ hz).2 (norm_nonneg _) (by positivity)

/-- Unconditional co-analytic derivative lower bound on `Metric.ball (0 : ℂ) 1` for
`f ∈ IsHarmonicRestrictedAnalytic δ α β` with `0 ≤ δ`. -/
theorem IsHarmonicRestrictedAnalytic.max_zero_le_norm_deriv_coanalyticPart {δ α β : ℝ}
    (hδ : 0 ≤ δ) {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    max 0 ((β - ‖z‖) / (1 - β * ‖z‖)) *
        (1 - (1 - α) * ‖z‖ / ((2 - α) * (2 : ℝ) ^ (δ - 1))) ≤
      ‖deriv (harmonicCoanalyticPart f) z‖ := by
  obtain ⟨_, _, _, hmul⟩ := hf.2.2.2.2.1.secondDilatation_spec
  rw [hmul z hz, norm_mul]
  have hpos := one_sub_kumarDistort_pos hδ hf.1 hf.2.1 (mem_ball_zero_iff.mp hz)
  exact mul_le_mul (hf.max_zero_sub_div_le_norm_secondDilatation hz)
    (hf.norm_deriv_analyticPart_bounds hδ hz).1 hpos.le (norm_nonneg _)

/-- Signed unconditional co-analytic derivative lower bound on `Metric.ball (0 : ℂ) 1` for
`f ∈ IsHarmonicRestrictedAnalytic δ α β` with `0 ≤ δ`. -/
theorem IsHarmonicRestrictedAnalytic.le_norm_deriv_coanalyticPart {δ α β : ℝ} (hδ : 0 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ((β - ‖z‖) / (1 - β * ‖z‖)) *
        (1 - (1 - α) * ‖z‖ / ((2 - α) * (2 : ℝ) ^ (δ - 1))) ≤
      ‖deriv (harmonicCoanalyticPart f) z‖ := by
  have hpos := one_sub_kumarDistort_pos hδ hf.1 hf.2.1 (mem_ball_zero_iff.mp hz)
  exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le).trans
    (hf.max_zero_le_norm_deriv_coanalyticPart hδ hz)

/-- Restricted co-analytic derivative lower bound when `‖z‖ ≤ β`. -/
theorem IsHarmonicRestrictedAnalytic.abs_le_norm_deriv_coanalyticPart_of_norm_le {δ α β : ℝ}
    (hδ : 0 ≤ δ) {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hzβ : ‖z‖ ≤ β) :
    (|β - ‖z‖| / (1 - β * ‖z‖)) *
        (1 - (1 - α) * ‖z‖ / ((2 - α) * (2 : ℝ) ^ (δ - 1))) ≤
      ‖deriv (harmonicCoanalyticPart f) z‖ := by
  rw [abs_of_nonneg (sub_nonneg.mpr hzβ)]
  exact hf.le_norm_deriv_coanalyticPart hδ hz

end AnalyticAndCoanalyticDistortion

/-! ### 4. Co-analytic and full upper growth estimates and explicit integrals -/

section UpperGrowthAndIntegrals

/-- Radial upper-bound integrand for the co-analytic part:
$\frac{\beta + \xi}{1 + \beta \xi}
\left(1 + \frac{(1 - \alpha)\xi}{(2 - \alpha)2^{\delta - 1}}\right)$. -/
noncomputable def coanalyticUpperIntegrand (δ α β ξ : ℝ) : ℝ :=
  ((β + ξ) / (1 + β * ξ)) * (1 + (1 - α) * ξ / ((2 - α) * (2 : ℝ) ^ (δ - 1)))

/-- Unfolding lemma for `coanalyticUpperIntegrand`. -/
lemma coanalyticUpperIntegrand_def (δ α β : ℝ) :
    coanalyticUpperIntegrand δ α β = fun ξ ↦
      ((β + ξ) / (1 + β * ξ)) * (1 + (1 - α) * ξ / ((2 - α) * (2 : ℝ) ^ (δ - 1))) := rfl

/-- Pointwise evaluation of `coanalyticUpperIntegrand`. -/
@[simp, grind =]
lemma coanalyticUpperIntegrand_apply (δ α β ξ : ℝ) :
    coanalyticUpperIntegrand δ α β ξ =
      ((β + ξ) / (1 + β * ξ)) * (1 + (1 - α) * ξ / ((2 - α) * (2 : ℝ) ^ (δ - 1))) := rfl

/-- Closed-form numerator $E(\delta, \alpha, \beta, r)$ for the co-analytic upper growth integral:
$r\beta (2^\delta(2-\alpha)\beta - (1-\alpha)(2 - (r + 2\beta)\beta)) +
(2 - 2\alpha - 2^\delta(2-\alpha)\beta)(1 - \beta^2)\log(1 + r\beta)$. -/
noncomputable def coanalyticUpperE (δ α β r : ℝ) : ℝ :=
  r * β * ((2 : ℝ) ^ δ * (2 - α) * β - (1 - α) * (2 - (r + 2 * β) * β)) +
    (2 - 2 * α - (2 : ℝ) ^ δ * (2 - α) * β) * (1 - β ^ 2) * Real.log (1 + r * β)

/-- Unfolding lemma for `coanalyticUpperE`. -/
lemma coanalyticUpperE_def (δ α β : ℝ) :
    coanalyticUpperE δ α β = fun r ↦
      r * β * ((2 : ℝ) ^ δ * (2 - α) * β - (1 - α) * (2 - (r + 2 * β) * β)) +
        (2 - 2 * α - (2 : ℝ) ^ δ * (2 - α) * β) * (1 - β ^ 2) * Real.log (1 + r * β) := rfl

/-- Pointwise evaluation of `coanalyticUpperE`. -/
@[simp, grind =]
lemma coanalyticUpperE_apply (δ α β r : ℝ) :
    coanalyticUpperE δ α β r =
      r * β * ((2 : ℝ) ^ δ * (2 - α) * β - (1 - α) * (2 - (r + 2 * β) * β)) +
        (2 - 2 * α - (2 : ℝ) ^ δ * (2 - α) * β) * (1 - β ^ 2) * Real.log (1 + r * β) := rfl

/-- Closed-form numerator $F(\delta, \alpha, \beta, r)$ for the signed co-analytic lower growth
integral:
$r\beta (-2^\delta(2-\alpha)\beta + (1-\alpha)(2 + (r - 2\beta)\beta)) +
(2 - 2\alpha - 2^\delta(2-\alpha)\beta)(1 - \beta^2)\log(1 - r\beta)$. -/
noncomputable def coanalyticLowerF (δ α β r : ℝ) : ℝ :=
  r * β * (-(2 : ℝ) ^ δ * (2 - α) * β + (1 - α) * (2 + (r - 2 * β) * β)) +
    (2 - 2 * α - (2 : ℝ) ^ δ * (2 - α) * β) * (1 - β ^ 2) * Real.log (1 - r * β)

/-- Unfolding lemma for `coanalyticLowerF`. -/
lemma coanalyticLowerF_def (δ α β : ℝ) :
    coanalyticLowerF δ α β = fun r ↦
      r * β * (-(2 : ℝ) ^ δ * (2 - α) * β + (1 - α) * (2 + (r - 2 * β) * β)) +
        (2 - 2 * α - (2 : ℝ) ^ δ * (2 - α) * β) * (1 - β ^ 2) * Real.log (1 - r * β) := rfl

/-- Pointwise evaluation of `coanalyticLowerF`. -/
@[simp, grind =]
lemma coanalyticLowerF_apply (δ α β r : ℝ) :
    coanalyticLowerF δ α β r =
      r * β * (-(2 : ℝ) ^ δ * (2 - α) * β + (1 - α) * (2 + (r - 2 * β) * β)) +
        (2 - 2 * α - (2 : ℝ) ^ δ * (2 - α) * β) * (1 - β ^ 2) * Real.log (1 - r * β) := rfl

/-- Continuity of `coanalyticUpperIntegrand δ α β` on `[0, r]` when `0 ≤ β` and `0 ≤ r`. -/
lemma continuousOn_coanalyticUpperIntegrand {δ α β r : ℝ} (hβ : 0 ≤ β) (_hr : 0 ≤ r) :
    ContinuousOn (coanalyticUpperIntegrand δ α β) (Icc 0 r) :=
  ((continuousOn_const.add continuousOn_id).div
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    fun ξ hξ ↦ by dsimp; linarith [mul_nonneg hβ hξ.1]).mul
    (continuousOn_const.add ((continuousOn_const.mul continuousOn_id).div_const _))

/-- Nonnegativity of `coanalyticUpperIntegrand δ α β ξ` for `α ≤ 1`, `0 ≤ β`, and `0 ≤ ξ`. -/
lemma coanalyticUpperIntegrand_nonneg {δ α β ξ : ℝ} (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hξ : 0 ≤ ξ) :
    0 ≤ coanalyticUpperIntegrand δ α β ξ := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have h2α : 0 < 2 - α := by linarith
  have hpow : 0 < (2 : ℝ) ^ (δ - 1) := rpow_pos_of_pos two_pos _
  have hden : 0 < 1 + β * ξ := by nlinarith
  exact mul_nonneg (div_nonneg (add_nonneg hβ hξ) hden.le) (by positivity)

/-- Explicit antiderivative evaluation for `coanalyticUpperIntegrand` in terms of
`coanalyticUpperE` when `α < 2`, `0 < β`, and `0 ≤ r`. -/
theorem integral_coanalyticUpperIntegrand_eq_E {δ α β r : ℝ} (hα : α < 2) (hβ : 0 < β)
    (hr : 0 ≤ r) :
    ∫ ξ in (0 : ℝ)..r, coanalyticUpperIntegrand δ α β ξ =
      coanalyticUpperE δ α β r / ((2 : ℝ) ^ δ * (2 - α) * β ^ 3) := by
  have h2α : 0 < 2 - α := sub_pos.mpr hα
  have h2δ : 0 < (2 : ℝ) ^ δ := rpow_pos_of_pos two_pos δ
  let c₀ : ℝ := β * ((2 : ℝ) ^ δ * (2 - α) * β - (1 - α) * (2 - 2 * β ^ 2))
  let c₁ : ℝ := (1 - α) * β ^ 2
  let cL : ℝ := (2 - 2 * α - (2 : ℝ) ^ δ * (2 - α) * β) * (1 - β ^ 2)
  let G : ℝ → ℝ := fun x ↦ (x * c₀ + x ^ 2 * c₁ + cL * Real.log (1 + x * β)) /
    ((2 : ℝ) ^ δ * (2 - α) * β ^ 3)
  have hG_eq : ∀ x : ℝ, G x = coanalyticUpperE δ α β x / ((2 : ℝ) ^ δ * (2 - α) * β ^ 3) :=
    fun x ↦ by dsimp only [G, c₀, c₁, cL]; rw [coanalyticUpperE_apply]; ring_nf
  have hderiv : ∀ x ∈ uIcc 0 r, HasDerivAt G (coanalyticUpperIntegrand δ α β x) x := fun x hx ↦ by
    rw [uIcc_of_le hr] at hx
    have hlog_arg : 1 + x * β ≠ 0 := by nlinarith [hx.1]
    have hlog := (Real.hasDerivAt_log hlog_arg).comp x
      (((hasDerivAt_id' x).mul_const β).const_add 1)
    have hpoly := ((hasDerivAt_id' x).mul_const c₀).fun_add ((hasDerivAt_pow 2 x).mul_const c₁)
    refine ((hpoly.fun_add (hlog.const_mul cL)).div_const _).congr_deriv ?_
    rw [coanalyticUpperIntegrand_apply, rpow_sub two_pos δ 1, rpow_one]
    dsimp only [c₀, c₁, cL]
    field_simp [h2δ.ne', h2α.ne', hβ.ne', hlog_arg, show 1 + β * x ≠ 0 by nlinarith [hx.1]]
    ring
  have hint : IntervalIntegrable (coanalyticUpperIntegrand δ α β) MeasureTheory.volume 0 r :=
    (continuousOn_coanalyticUpperIntegrand hβ.le hr).intervalIntegrable_of_Icc hr
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hG_eq r, hG_eq 0]; simp

/-- Closed form at `β = 0` for the upper growth integral. -/
theorem integral_coanalyticUpperIntegrand_zero {δ α : ℝ} (hα : α < 2) (r : ℝ) :
    ∫ ξ in (0 : ℝ)..r, coanalyticUpperIntegrand δ α 0 ξ =
      r ^ 2 / 2 + (1 - α) * r ^ 3 / (3 * (2 - α) * (2 : ℝ) ^ (δ - 1)) := by
  have h2α : 0 < 2 - α := sub_pos.mpr hα
  have hpow : 0 < (2 : ℝ) ^ (δ - 1) := rpow_pos_of_pos two_pos _
  let G : ℝ → ℝ := fun x ↦ x ^ 2 / 2 + (1 - α) * x ^ 3 / (3 * (2 - α) * (2 : ℝ) ^ (δ - 1))
  have hderiv : ∀ x ∈ uIcc 0 r, HasDerivAt G (coanalyticUpperIntegrand δ α 0 x) x := fun x _ ↦ by
    refine (((hasDerivAt_pow 2 x).div_const 2).fun_add
      (((hasDerivAt_pow 3 x).const_mul (1 - α)).div_const _)).congr_deriv ?_
    rw [coanalyticUpperIntegrand_apply]; field_simp [h2α.ne', hpow.ne']; ring
  have hcont : Continuous (coanalyticUpperIntegrand δ α 0) := by
    have heq : coanalyticUpperIntegrand δ α 0 = fun ξ ↦
        ξ * (1 + (1 - α) * ξ / ((2 - α) * (2 : ℝ) ^ (δ - 1))) := by
      ext ξ; simp [coanalyticUpperIntegrand_apply]
    rw [heq]
    exact continuous_id.mul
      (continuous_const.add ((continuous_const.mul continuous_id).div_const _))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 r)]
  simp [G]

/-- Explicit antiderivative identity for `coanalyticLowerF` when `α < 2`, `0 < β < 1`, and
`0 ≤ r < 1`. -/
theorem integral_coanalyticLowerIntegrand_eq_neg_F {δ α β r : ℝ} (hα : α < 2)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ ξ in (0 : ℝ)..r,
        ((β - ξ) / (1 - β * ξ)) * (1 - (1 - α) * ξ / ((2 - α) * (2 : ℝ) ^ (δ - 1))) =
      -coanalyticLowerF δ α β r / ((2 : ℝ) ^ δ * (2 - α) * β ^ 3) := by
  have h2α : 0 < 2 - α := sub_pos.mpr hα
  have h2δ : 0 < (2 : ℝ) ^ δ := rpow_pos_of_pos two_pos δ
  let c₀ : ℝ := β * (-(2 : ℝ) ^ δ * (2 - α) * β + (1 - α) * (2 - 2 * β ^ 2))
  let c₁ : ℝ := (1 - α) * β ^ 2
  let cL : ℝ := (2 - 2 * α - (2 : ℝ) ^ δ * (2 - α) * β) * (1 - β ^ 2)
  let G : ℝ → ℝ := fun x ↦ -(x * c₀ + x ^ 2 * c₁ + cL * Real.log (1 - x * β)) /
    ((2 : ℝ) ^ δ * (2 - α) * β ^ 3)
  have hG_eq : ∀ x : ℝ, G x = -coanalyticLowerF δ α β x / ((2 : ℝ) ^ δ * (2 - α) * β ^ 3) :=
    fun x ↦ by dsimp only [G, c₀, c₁, cL]; rw [coanalyticLowerF_apply]; ring_nf
  have hden_pos : ∀ x ∈ Icc (0 : ℝ) r, 0 < 1 - x * β := fun x hx ↦ by
    have : x * β < 1 := by nlinarith [hx.1, hx.2]
    linarith
  have hderiv : ∀ x ∈ uIcc 0 r,
      HasDerivAt G
        (((β - x) / (1 - β * x)) * (1 - (1 - α) * x / ((2 - α) * (2 : ℝ) ^ (δ - 1)))) x :=
    fun x hx ↦ by
      rw [uIcc_of_le hr0] at hx
      have hlog_arg : 1 - x * β ≠ 0 := (hden_pos x hx).ne'
      have hlog := (Real.hasDerivAt_log hlog_arg).comp x
        (((hasDerivAt_id' x).mul_const β).const_sub 1)
      have hpoly := ((hasDerivAt_id' x).mul_const c₀).fun_add ((hasDerivAt_pow 2 x).mul_const c₁)
      refine (((hpoly.fun_add (hlog.const_mul cL)).fun_neg).div_const _).congr_deriv ?_
      rw [rpow_sub two_pos δ 1, rpow_one]
      dsimp only [c₀, c₁, cL]
      field_simp [h2δ.ne', h2α.ne', hβ0.ne', hlog_arg,
        show 1 - β * x ≠ 0 by nlinarith [hden_pos x hx]]
      ring
  have hcont : ContinuousOn (fun ξ : ℝ ↦
      ((β - ξ) / (1 - β * ξ)) * (1 - (1 - α) * ξ / ((2 - α) * (2 : ℝ) ^ (δ - 1)))) (Icc 0 r) :=
    ((continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun ξ hξ ↦ by dsimp; nlinarith [hden_pos ξ hξ]).mul
      (continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).div_const _))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hr0),
    hG_eq r, hG_eq 0]; simp

/-- Integral upper bound on `‖harmonicCoanalyticPart f z‖` on `Metric.ball (0 : ℂ) 1` for
`f ∈ IsHarmonicRestrictedAnalytic δ α β` with `0 ≤ δ`. -/
theorem IsHarmonicRestrictedAnalytic.norm_coanalyticPart_le_integral {δ α β : ℝ} (hδ : 0 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖harmonicCoanalyticPart f z‖ ≤ ∫ ξ in (0 : ℝ)..‖z‖, coanalyticUpperIntegrand δ α β ξ := by
  obtain ⟨_, hg_diff, _, hg0, _, _, _, _, _, _⟩ := hf.canonical_parts
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hg0]
  · let r : ℝ := ‖z‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hz0
    have hr1 : r < 1 := mem_ball_zero_iff.mp hz
    let u : ℂ := z / (r : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_div, norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
    let γ : ℝ → ℂ := fun t ↦ (t : ℂ) * u
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) r, γ t ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
      rw [mem_ball_zero_iff]; dsimp only [γ]
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1, hu_norm, mul_one]
      exact ht.2.trans_lt hr1
    have hderiv : ∀ t ∈ uIcc 0 r,
        HasDerivAt (fun s : ℝ ↦ harmonicCoanalyticPart f (γ s))
          (deriv (harmonicCoanalyticPart f) (γ t) * u) t := fun t ht ↦ by
      rw [uIcc_of_le hr_pos.le] at ht
      have hg_at := (hg_diff.differentiableAt (isOpen_ball.mem_nhds (hγ_mem t ht))).hasDerivAt
      have hmul : HasDerivAt (fun w : ℂ ↦ w * u) u (t : ℂ) := by
        simpa using (hasDerivAt_id' (t : ℂ)).mul_const u
      exact (hg_at.comp (t : ℂ) hmul).comp_ofReal
    have hint_deriv : IntervalIntegrable
        (fun t : ℝ ↦ deriv (harmonicCoanalyticPart f) (γ t) * u) MeasureTheory.volume 0 r :=
      (((hg_diff.deriv isOpen_ball).continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ hγ_mem t ht).mul continuousOn_const).intervalIntegrable_of_Icc hr_pos.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_deriv
    have hγr : γ r = z := by
      dsimp only [γ, u]; field_simp [(by exact_mod_cast hr_pos.ne' : (r : ℂ) ≠ 0)]
    rw [hγr, show γ 0 = 0 by simp [γ], hg0, sub_zero] at hftc
    have hnorm_int : ‖harmonicCoanalyticPart f z‖ ≤
        ∫ t in (0 : ℝ)..r, ‖deriv (harmonicCoanalyticPart f) (γ t) * u‖ := by
      rw [← hftc]; exact intervalIntegral.norm_integral_le_integral_norm hr_pos.le
    refine hnorm_int.trans (intervalIntegral.integral_mono_on hr_pos.le hint_deriv.norm
      ((continuousOn_coanalyticUpperIntegrand hf.2.2.1 hr_pos.le).intervalIntegrable_of_Icc
        hr_pos.le) fun t ht ↦ ?_)
    have hnorm_γ : ‖γ t‖ = t := by
      dsimp only [γ]; rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1, hu_norm, mul_one]
    rw [norm_mul, hu_norm, mul_one]
    simpa [coanalyticUpperIntegrand_apply, hnorm_γ] using
      hf.norm_deriv_coanalyticPart_le hδ (hγ_mem t ht)

/-- Closed-form co-analytic upper bound via `coanalyticUpperE` when `0 < β`. -/
theorem IsHarmonicRestrictedAnalytic.norm_coanalyticPart_le_E {δ α β : ℝ} (hδ : 0 ≤ δ)
    (hβ : 0 < β) {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖harmonicCoanalyticPart f z‖ ≤
      coanalyticUpperE δ α β ‖z‖ / ((2 : ℝ) ^ δ * (2 - α) * β ^ 3) :=
  (hf.norm_coanalyticPart_le_integral hδ hz).trans_eq
    (integral_coanalyticUpperIntegrand_eq_E (by linarith [hf.2.1]) hβ (norm_nonneg z))

/-- Closed-form co-analytic upper bound when `β = 0`. -/
theorem IsHarmonicRestrictedAnalytic.norm_coanalyticPart_le_zero {δ α : ℝ} (hδ : 0 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α 0 f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖harmonicCoanalyticPart f z‖ ≤
      ‖z‖ ^ 2 / 2 + (1 - α) * ‖z‖ ^ 3 / (3 * (2 - α) * (2 : ℝ) ^ (δ - 1)) :=
  (hf.norm_coanalyticPart_le_integral hδ hz).trans_eq
    (integral_coanalyticUpperIntegrand_zero (by linarith [hf.2.1]) ‖z‖)

/-- Integral upper growth bound for `f ∈ IsHarmonicRestrictedAnalytic δ α β` with `0 ≤ δ` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsHarmonicRestrictedAnalytic.norm_le_integral {δ α β : ℝ} (hδ : 0 ≤ δ) {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ α β f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ‖z‖ + ‖z‖ ^ 2 * (1 - α) / ((2 : ℝ) ^ δ * (2 - α)) +
      ∫ ξ in (0 : ℝ)..‖z‖, coanalyticUpperIntegrand δ α β ξ := by
  obtain ⟨hh_kumar, _, _, _, _, _, _, _, hdecomp, _⟩ := hf.canonical_parts
  rw [hdecomp z hz]
  have htri : ‖harmonicAnalyticPart f z + conj (harmonicCoanalyticPart f z)‖ ≤
      ‖harmonicAnalyticPart f z‖ + ‖harmonicCoanalyticPart f z‖ :=
    (norm_add_le _ _).trans_eq (by rw [Complex.norm_conj])
  exact htri.trans
    (add_le_add (hh_kumar.norm_le hδ hz) (hf.norm_coanalyticPart_le_integral hδ hz))

/-- Closed-form upper growth bound via `coanalyticUpperE` when `0 < β`. -/
theorem IsHarmonicRestrictedAnalytic.norm_le_E {δ α β : ℝ} (hδ : 0 ≤ δ) (hβ : 0 < β)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ‖z‖ + ‖z‖ ^ 2 * (1 - α) / ((2 : ℝ) ^ δ * (2 - α)) +
      coanalyticUpperE δ α β ‖z‖ / ((2 : ℝ) ^ δ * (2 - α) * β ^ 3) := by
  refine (hf.norm_le_integral hδ hz).trans_eq ?_
  rw [integral_coanalyticUpperIntegrand_eq_E (by linarith [hf.2.1]) hβ (norm_nonneg z)]

/-- Closed-form upper growth bound when `β = 0`. -/
theorem IsHarmonicRestrictedAnalytic.norm_le_zero {δ α : ℝ} (hδ : 0 ≤ δ) {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ α 0 f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ‖z‖ + ‖z‖ ^ 2 * (1 - α) / ((2 : ℝ) ^ δ * (2 - α)) +
      ‖z‖ ^ 2 / 2 + (1 - α) * ‖z‖ ^ 3 / (3 * (2 - α) * (2 : ℝ) ^ (δ - 1)) := by
  have h := (hf.norm_le_integral hδ hz).trans_eq (by
    rw [integral_coanalyticUpperIntegrand_zero (by linarith [hf.2.1]) ‖z‖])
  linarith

/-- Uniform upper bound on `Metric.ball (0 : ℂ) 1` for every
`f ∈ IsHarmonicRestrictedAnalytic δ α β` with `0 ≤ δ`. -/
theorem IsHarmonicRestrictedAnalytic.norm_le_uniform {δ α β : ℝ} (hδ : 0 ≤ δ) {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ α β f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ 1 + (1 - α) / ((2 : ℝ) ^ δ * (2 - α)) +
      ∫ ξ in (0 : ℝ)..1, coanalyticUpperIntegrand δ α β ξ := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hf.2.1.le
  have h2α : 0 < 2 - α := by linarith [hf.2.1]
  have h2δ : 0 < (2 : ℝ) ^ δ := rpow_pos_of_pos two_pos δ
  have hr2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have hterm2 : ‖z‖ ^ 2 * (1 - α) / ((2 : ℝ) ^ δ * (2 - α)) ≤
      (1 - α) / ((2 : ℝ) ^ δ * (2 - α)) :=
    div_le_div_of_nonneg_right (by nlinarith) (mul_pos h2δ h2α).le
  have hint1 : IntervalIntegrable (coanalyticUpperIntegrand δ α β) MeasureTheory.volume 0 1 :=
    (continuousOn_coanalyticUpperIntegrand hf.2.2.1 zero_le_one).intervalIntegrable_of_Icc
      zero_le_one
  have hz_uIcc : ‖z‖ ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact ⟨norm_nonneg z, hz1.le⟩
  have hint_split := intervalIntegral.integral_add_adjacent_intervals
    (hint1.mono_set (uIcc_subset_uIcc_left hz_uIcc))
    (hint1.mono_set (uIcc_subset_uIcc_right hz_uIcc))
  have hint_tail : 0 ≤ ∫ ξ in ‖z‖..1, coanalyticUpperIntegrand δ α β ξ :=
    intervalIntegral.integral_nonneg hz1.le fun ξ hξ ↦
      coanalyticUpperIntegrand_nonneg hf.2.1.le hf.2.2.1 ((norm_nonneg z).trans hξ.1)
  linarith [hf.norm_le_integral hδ hz, hz1, hterm2, hint_split, hint_tail]

end UpperGrowthAndIntegrals

end Papers.arxiv_1809_05251
