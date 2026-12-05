module

public import Papers.arxiv_1809_05251.GrowthDistortion

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Area Estimation for Harmonic Mappings with Restricted Analytic Part

Formalizes Section 2.3 (`Area Estimation`, Theorem 2.4, Eq. (2.17),
lines 359--387) of B. K. Chinhara, P. Gochhayat, and S. Maharana, *"A subclass of harmonic
univalent mappings with a restricted analytic part"*, `arXiv:1809.05251v1`:

1. **Polar area integrands and algebraic identities**: defines `areaLowerIntegrand`,
   `areaUpperIntegrandUncond`, and `areaUpperIntegrandCond`, together with their definitional API,
   continuity on `[0, 1]`, and the algebraic simplifications matching `(1 ∓ (1 - α) r /
   ((2 - α) 2^(δ - 1)))^2` and `1 - ((β ± r) / (1 ± β r))^2`.
2. **Integrability and polar representation of the area integral**: proves that for every
   `f ∈ IsHarmonicRestrictedAnalytic δ α β` with `0 ≤ δ`, `Complex.complexJacobian f` is
   continuous, bounded, and integrable on `Metric.ball (0 : ℂ) 1`, and equals the polar integral
   `∫ r in Ioo 0 1, r * ∫ θ in -π..π, complexJacobian f (circleMap 0 r θ)` via
   `Complex.setIntegral_complexJacobian_ball`.
3. **Repaired area estimates (Theorem 2.4, Eq. (2.17))**: establishes the sharp
   unconditional lower bound `area_lower_bound`, the sharp unconditional upper bound
   `area_upper_bound_uncond` (along with `area_upper_bound_split` separating `[0, β]` and
   `[β, 1]`), and the conditional upper bound `area_upper_bound_of_dilatation_lower` under the
   additional dilatation hypothesis `|β - ‖z‖| / (1 - β * ‖z‖) ≤ ‖secondDilatation f z‖`.

## Main declarations

* `Papers.arxiv_1809_05251.areaLowerIntegrand`,
  `Papers.arxiv_1809_05251.areaUpperIntegrandUncond`,
  `Papers.arxiv_1809_05251.areaUpperIntegrandCond`: radial area integrands.
* `Papers.arxiv_1809_05251.one_sub_kumarDistort_sq`,
  `Papers.arxiv_1809_05251.one_add_kumarDistort_sq`,
  `Papers.arxiv_1809_05251.one_sub_add_div_one_add_mul_sq`,
  `Papers.arxiv_1809_05251.one_sub_sub_div_one_sub_mul_sq`: algebraic identities.
* `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic.integrableOn_complexJacobian`,
  `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic.area_eq_polar`: Jacobian integrability
  and polar representation.
* `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic.area_lower_bound`,
  `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic.area_upper_bound_uncond`,
  `Papers.arxiv_1809_05251.area_upper_bound_split`,
  `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic.area_upper_bound_of_dilatation_lower`:
  repaired unconditional and conditional bounds for Theorem 2.4.

## Source correspondence

* Theorem 2.4, Eq. (2.17) (lines 359--387): `areaLowerIntegrand`,
  `areaUpperIntegrandUncond`, `areaUpperIntegrandCond`, `integrableOn_complexJacobian`,
  `area_eq_polar`, `area_lower_bound`, `area_upper_bound_uncond`, `area_upper_bound_split`,
  `area_upper_bound_of_dilatation_lower`.

## Formalization Notes

* Lines 364--367 (Eq. (2.17)), 378, and 384 erroneously square `(2 - α) * 2^(δ - 1)`
  inside the numerator factor `((2 - α)^2 * 2^(2(δ - 1)) ∓ r(1 - α))^2` when clearing
  denominators from `(1 ∓ (1 - α) r / ((2 - α) * 2^(δ - 1)))^2`; the repaired numerator factor is
  `((2 - α) * 2^(δ - 1) ∓ r * (1 - α))^2`.
* Line 383 applies `|β - r| / (1 - β r) ≤ |w(z)|` across all `r ∈ (0, 1)`, which fails when
  `r > β`; the unconditional lower bound on `|w(z)|` is `max 0 ((β - r) / (1 - β r))`, yielding
  `area_upper_bound_uncond` (matching `areaUpperIntegrandCond` on `[0, β]` and having factor `1`
  in place of `(1 - β^2)(1 - r^2)/(1 - β r)^2` on `[β, 1]`).
-/

public section

namespace Papers.arxiv_1809_05251

open Complex Filter MeasureTheory Metric Real Set
open scoped ComplexConjugate Topology

/-! ### 1. Polar area integrands and algebraic identities -/

section Integrands

/-- Repaired lower integrand in Theorem 2.4 (Eq. (2.17)):
`r * (((2 - α) * 2^(δ - 1) - r * (1 - α))^2 / ((2 - α)^2 * 2^(2 * (δ - 1)))) *
  (((1 - β^2) * (1 - r^2)) / (1 + β * r)^2)`. -/
noncomputable def areaLowerIntegrand (δ α β r : ℝ) : ℝ :=
  r * ((((2 - α) * (2 : ℝ) ^ (δ - 1) - r * (1 - α)) ^ 2) /
      ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) *
    (((1 - β ^ 2) * (1 - r ^ 2)) / (1 + β * r) ^ 2)

/-- Function-level unfolding lemma for `areaLowerIntegrand`. -/
lemma areaLowerIntegrand_def (δ α β : ℝ) :
    areaLowerIntegrand δ α β = fun r ↦
      r * ((((2 - α) * (2 : ℝ) ^ (δ - 1) - r * (1 - α)) ^ 2) /
          ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) *
        (((1 - β ^ 2) * (1 - r ^ 2)) / (1 + β * r) ^ 2) := by rfl

/-- Pointwise evaluation lemma for `areaLowerIntegrand`. -/
@[simp, grind =]
lemma areaLowerIntegrand_apply (δ α β r : ℝ) :
    areaLowerIntegrand δ α β r =
      r * ((((2 - α) * (2 : ℝ) ^ (δ - 1) - r * (1 - α)) ^ 2) /
          ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) *
        (((1 - β ^ 2) * (1 - r ^ 2)) / (1 + β * r) ^ 2) := by rfl

/-- Sharp unconditional upper integrand in Theorem 2.4 (Eq. (2.17)), incorporating the sharp
dilatation lower bound `max 0 ((β - r) / (1 - β * r))`. -/
noncomputable def areaUpperIntegrandUncond (δ α β r : ℝ) : ℝ :=
  r * ((((2 - α) * (2 : ℝ) ^ (δ - 1) + r * (1 - α)) ^ 2) /
      ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) *
    (1 - (max 0 ((β - r) / (1 - β * r))) ^ 2)

/-- Function-level unfolding lemma for `areaUpperIntegrandUncond`. -/
lemma areaUpperIntegrandUncond_def (δ α β : ℝ) :
    areaUpperIntegrandUncond δ α β = fun r ↦
      r * ((((2 - α) * (2 : ℝ) ^ (δ - 1) + r * (1 - α)) ^ 2) /
          ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) *
        (1 - (max 0 ((β - r) / (1 - β * r))) ^ 2) := by rfl

/-- Pointwise evaluation lemma for `areaUpperIntegrandUncond`. -/
@[simp, grind =]
lemma areaUpperIntegrandUncond_apply (δ α β r : ℝ) :
    areaUpperIntegrandUncond δ α β r =
      r * ((((2 - α) * (2 : ℝ) ^ (δ - 1) + r * (1 - α)) ^ 2) /
          ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) *
        (1 - (max 0 ((β - r) / (1 - β * r))) ^ 2) := by rfl

/-- Repaired conditional upper integrand in Theorem 2.4 (Eq. (2.17)):
`r * (((2 - α) * 2^(δ - 1) + r * (1 - α))^2 / ((2 - α)^2 * 2^(2 * (δ - 1)))) *
  (((1 - β^2) * (1 - r^2)) / (1 - β * r)^2)`. -/
noncomputable def areaUpperIntegrandCond (δ α β r : ℝ) : ℝ :=
  r * ((((2 - α) * (2 : ℝ) ^ (δ - 1) + r * (1 - α)) ^ 2) /
      ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) *
    (((1 - β ^ 2) * (1 - r ^ 2)) / (1 - β * r) ^ 2)

/-- Function-level unfolding lemma for `areaUpperIntegrandCond`. -/
lemma areaUpperIntegrandCond_def (δ α β : ℝ) :
    areaUpperIntegrandCond δ α β = fun r ↦
      r * ((((2 - α) * (2 : ℝ) ^ (δ - 1) + r * (1 - α)) ^ 2) /
          ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) *
        (((1 - β ^ 2) * (1 - r ^ 2)) / (1 - β * r) ^ 2) := by rfl

/-- Pointwise evaluation lemma for `areaUpperIntegrandCond`. -/
@[simp, grind =]
lemma areaUpperIntegrandCond_apply (δ α β r : ℝ) :
    areaUpperIntegrandCond δ α β r =
      r * ((((2 - α) * (2 : ℝ) ^ (δ - 1) + r * (1 - α)) ^ 2) /
          ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) *
        (((1 - β ^ 2) * (1 - r ^ 2)) / (1 - β * r) ^ 2) := by rfl

private lemma two_rpow_sq_eq (δ : ℝ) :
    ((2 : ℝ) ^ (δ - 1)) ^ 2 = (2 : ℝ) ^ (2 * (δ - 1)) := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (δ - 1)) 2, ← Real.rpow_mul two_pos.le]
  push_cast
  rw [mul_comm]

/-- Algebraic rewrite for `(1 - (1 - α) * r / ((2 - α) * 2^(δ - 1)))^2`. -/
theorem one_sub_kumarDistort_sq {δ α r : ℝ} (hα : α ≠ 2) :
    (1 - (1 - α) * r / ((2 - α) * (2 : ℝ) ^ (δ - 1))) ^ 2 =
      (((2 - α) * (2 : ℝ) ^ (δ - 1) - r * (1 - α)) ^ 2) /
        ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1))) := by
  have h2α : 2 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hpow : (2 : ℝ) ^ (δ - 1) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  rw [← two_rpow_sq_eq]
  field_simp [h2α, hpow]

/-- Algebraic rewrite for `(1 + (1 - α) * r / ((2 - α) * 2^(δ - 1)))^2`. -/
theorem one_add_kumarDistort_sq {δ α r : ℝ} (hα : α ≠ 2) :
    (1 + (1 - α) * r / ((2 - α) * (2 : ℝ) ^ (δ - 1))) ^ 2 =
      (((2 - α) * (2 : ℝ) ^ (δ - 1) + r * (1 - α)) ^ 2) /
        ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1))) := by
  have h2α : 2 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hpow : (2 : ℝ) ^ (δ - 1) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  rw [← two_rpow_sq_eq]
  field_simp [h2α, hpow]

/-- Algebraic identity `1 - ((β + r) / (1 + β * r))^2 = ((1 - β^2) * (1 - r^2)) / (1 + β * r)^2`
whenever `1 + β * r ≠ 0`. -/
theorem one_sub_add_div_one_add_mul_sq {β r : ℝ} (hden : 1 + β * r ≠ 0) :
    1 - ((β + r) / (1 + β * r)) ^ 2 = ((1 - β ^ 2) * (1 - r ^ 2)) / (1 + β * r) ^ 2 := by
  field_simp [hden]
  ring

/-- Algebraic identity `1 - ((β - r) / (1 - β * r))^2 = ((1 - β^2) * (1 - r^2)) / (1 - β * r)^2`
whenever `1 - β * r ≠ 0`. -/
theorem one_sub_sub_div_one_sub_mul_sq {β r : ℝ} (hden : 1 - β * r ≠ 0) :
    1 - ((β - r) / (1 - β * r)) ^ 2 = ((1 - β ^ 2) * (1 - r ^ 2)) / (1 - β * r) ^ 2 := by
  field_simp [hden]
  ring

/-- Continuity of `areaLowerIntegrand δ α β` on `[0, 1]` when `0 ≤ β`. -/
lemma continuousOn_areaLowerIntegrand {δ α β : ℝ} (hβ0 : 0 ≤ β) :
    ContinuousOn (areaLowerIntegrand δ α β) (Icc 0 1) := by
  rw [areaLowerIntegrand_def]
  have hc1 : ContinuousOn (fun r : ℝ ↦
      r * ((((2 - α) * (2 : ℝ) ^ (δ - 1) - r * (1 - α)) ^ 2) /
        ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1))))) (Icc 0 1) :=
    continuousOn_id.mul
      ((((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).pow 2).div_const _))
  have hc2 : ContinuousOn (fun r : ℝ ↦ ((1 - β ^ 2) * (1 - r ^ 2)) / (1 + β * r) ^ 2)
      (Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2))).div
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
      fun r hr ↦ pow_ne_zero 2 (by nlinarith [hr.1])
  exact hc1.mul hc2

/-- Continuity of `areaUpperIntegrandUncond δ α β` on `[0, 1]` when `β < 1`. -/
lemma continuousOn_areaUpperIntegrandUncond {δ α β : ℝ} (hβ1 : β < 1) :
    ContinuousOn (areaUpperIntegrandUncond δ α β) (Icc 0 1) := by
  rw [areaUpperIntegrandUncond_def]
  have hc1 : ContinuousOn (fun r : ℝ ↦
      r * ((((2 - α) * (2 : ℝ) ^ (δ - 1) + r * (1 - α)) ^ 2) /
        ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1))))) (Icc 0 1) :=
    continuousOn_id.mul
      ((((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).pow 2).div_const _))
  have hquot : ContinuousOn (fun r : ℝ ↦ (β - r) / (1 - β * r)) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun r hr ↦ by
        rcases eq_or_lt_of_le hr.1 with rfl | hr0 <;> nlinarith [hβ1, hr.2]
  have hc2 : ContinuousOn (fun r : ℝ ↦ 1 - (max 0 ((β - r) / (1 - β * r))) ^ 2) (Icc 0 1) :=
    continuousOn_const.sub ((continuousOn_const.sup hquot).pow 2)
  exact hc1.mul hc2

/-- Continuity of `areaUpperIntegrandCond δ α β` on `[0, 1]` when `β < 1`. -/
lemma continuousOn_areaUpperIntegrandCond {δ α β : ℝ} (hβ1 : β < 1) :
    ContinuousOn (areaUpperIntegrandCond δ α β) (Icc 0 1) := by
  rw [areaUpperIntegrandCond_def]
  have hc1 : ContinuousOn (fun r : ℝ ↦
      r * ((((2 - α) * (2 : ℝ) ^ (δ - 1) + r * (1 - α)) ^ 2) /
        ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1))))) (Icc 0 1) :=
    continuousOn_id.mul
      ((((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).pow 2).div_const _))
  have hc2 : ContinuousOn (fun r : ℝ ↦ ((1 - β ^ 2) * (1 - r ^ 2)) / (1 - β * r) ^ 2)
      (Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2))).div
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2)
      fun r hr ↦ pow_ne_zero 2 (by
        rcases eq_or_lt_of_le hr.1 with rfl | hr0 <;> nlinarith [hβ1, hr.2])
  exact hc1.mul hc2

end Integrands

/-! ### 2. Jacobian decomposition, integrability, and polar representation -/

section PolarIntegrability

/-- On `Metric.ball (0 : ℂ) 1`, the complex Jacobian of `f ∈ IsHarmonicRestrictedAnalytic δ α β`
equals `‖deriv (harmonicAnalyticPart f) z‖^2 - ‖deriv (harmonicCoanalyticPart f) z‖^2`. -/
theorem IsHarmonicRestrictedAnalytic.complexJacobian_eq_sub {δ α β : ℝ} {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ α β f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.complexJacobian f z =
      ‖deriv (harmonicAnalyticPart f) z‖ ^ 2 - ‖deriv (harmonicCoanalyticPart f) z‖ ^ 2 := by
  obtain ⟨hh_kumar, hg_diff, _, _, _, _, _, _, hdecomp, _⟩ := hf.canonical_parts
  have hh_at : DifferentiableAt ℂ (harmonicAnalyticPart f) z :=
    hh_kumar.isNormalizedAnalytic.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
  have hg_at : DifferentiableAt ℂ (harmonicCoanalyticPart f) z :=
    hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have hev : f =ᶠ[𝓝 z] fun w ↦ harmonicAnalyticPart f w + conj (harmonicCoanalyticPart f w) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hdecomp w hw
  rw [complexJacobian_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
    ← complexJacobian_apply, complexJacobian_add_conj hh_at hg_at]

/-- On `Metric.ball (0 : ℂ) 1`, the complex Jacobian of `f ∈ IsHarmonicRestrictedAnalytic δ α β`
factors as `‖deriv (harmonicAnalyticPart f) z‖^2 * (1 - ‖secondDilatation f z‖^2)`. -/
theorem IsHarmonicRestrictedAnalytic.complexJacobian_eq_mul_one_sub {δ α β : ℝ} {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ α β f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.complexJacobian f z =
      ‖deriv (harmonicAnalyticPart f) z‖ ^ 2 * (1 - ‖secondDilatation f z‖ ^ 2) := by
  obtain ⟨_, _, _, hmul⟩ := hf.2.2.2.2.1.secondDilatation_spec
  rw [hf.complexJacobian_eq_sub hz, hmul z hz, norm_mul]
  ring

/-- Continuity of `Complex.complexJacobian f` on `Metric.ball (0 : ℂ) 1` for
`f ∈ IsHarmonicRestrictedAnalytic δ α β`. -/
theorem IsHarmonicRestrictedAnalytic.continuousOn_complexJacobian {δ α β : ℝ} {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    ContinuousOn (Complex.complexJacobian f) (ball (0 : ℂ) 1) := by
  obtain ⟨hh_kumar, hg_diff, _, _, _, _, _, _, _, _⟩ := hf.canonical_parts
  have hc_h : ContinuousOn (fun z : ℂ ↦ ‖deriv (harmonicAnalyticPart f) z‖ ^ 2)
      (ball (0 : ℂ) 1) :=
    ((hh_kumar.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).continuousOn.norm).pow 2
  have hc_g : ContinuousOn (fun z : ℂ ↦ ‖deriv (harmonicCoanalyticPart f) z‖ ^ 2)
      (ball (0 : ℂ) 1) :=
    ((hg_diff.deriv isOpen_ball).continuousOn.norm).pow 2
  exact (hc_h.sub hc_g).congr fun z hz ↦ hf.complexJacobian_eq_sub hz

/-- Integrability of `Complex.complexJacobian f` on `Metric.ball (0 : ℂ) 1` for
`f ∈ IsHarmonicRestrictedAnalytic δ α β` with `0 ≤ δ`. -/
theorem IsHarmonicRestrictedAnalytic.integrableOn_complexJacobian {δ α β : ℝ} (hδ : 0 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    MeasureTheory.IntegrableOn (Complex.complexJacobian f) (Metric.ball (0 : ℂ) 1) := by
  let C : ℝ := (1 + (1 - α) / ((2 - α) * (2 : ℝ) ^ (δ - 1))) ^ 2
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hf.2.1.le
  have h2α : 0 < 2 - α := by linarith [hf.2.1]
  have hpow : 0 < (2 : ℝ) ^ (δ - 1) := rpow_pos_of_pos two_pos _
  have hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖Complex.complexJacobian f z‖ ≤ C := fun z hz ↦ by
    have hpos : 0 < Complex.complexJacobian f z :=
      isSensePreservingOn_iff_complexJacobian_pos.mp hf.2.2.2.2.1.2 z hz
    rw [Real.norm_of_nonneg hpos.le, hf.complexJacobian_eq_sub hz]
    have hle_h : ‖deriv (harmonicAnalyticPart f) z‖ ≤
        1 + (1 - α) / ((2 - α) * (2 : ℝ) ^ (δ - 1)) := by
      have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
      have hnum : (1 - α) * ‖z‖ ≤ 1 - α := by nlinarith
      have hdiv : (1 - α) * ‖z‖ / ((2 - α) * (2 : ℝ) ^ (δ - 1)) ≤
          (1 - α) / ((2 - α) * (2 : ℝ) ^ (δ - 1)) :=
        div_le_div_of_nonneg_right hnum (mul_pos h2α hpow).le
      exact (hf.norm_deriv_analyticPart_bounds hδ hz).2.trans (by linarith)
    have hsq : ‖deriv (harmonicAnalyticPart f) z‖ ^ 2 ≤ C := by
      dsimp only [C]
      exact pow_le_pow_left₀ (norm_nonneg _) hle_h 2
    linarith [sq_nonneg ‖deriv (harmonicCoanalyticPart f) z‖]
  refine IntegrableOn.of_bound measure_ball_lt_top
    (hf.continuousOn_complexJacobian.aestronglyMeasurable measurableSet_ball) C ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact hbound z hz

/-- Polar representation of the area integral on `Metric.ball (0 : ℂ) 1` for
`f ∈ IsHarmonicRestrictedAnalytic δ α β` with `0 ≤ δ`. -/
theorem IsHarmonicRestrictedAnalytic.area_eq_polar {δ α β : ℝ} (hδ : 0 ≤ δ) {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    (∫ z in Metric.ball (0 : ℂ) 1, Complex.complexJacobian f z) =
      ∫ r in Set.Ioo (0 : ℝ) 1, r * ∫ θ in -Real.pi..Real.pi,
        Complex.complexJacobian f (circleMap 0 r θ) :=
  Complex.setIntegral_complexJacobian_ball one_pos (hf.integrableOn_complexJacobian hδ)

private lemma integrableOn_polar_circleMap {δ α β : ℝ} (hδ : 0 ≤ δ) {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    IntegrableOn (fun r : ℝ ↦ r * ∫ θ in -π..π, Complex.complexJacobian f (circleMap 0 r θ))
      (Ioo (0 : ℝ) 1) := by
  let g : ℂ → ℝ := (ball (0 : ℂ) 1).indicator (Complex.complexJacobian f)
  have hg_int : Integrable g volume :=
    (hf.integrableOn_complexJacobian hδ).integrable_indicator measurableSet_ball
  have hp := hg_int.comp_complexPolarCoord_symm
  rw [_root_.polarCoord_target] at hp
  have hp_sub : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • g (Complex.polarCoord.symm p))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π) (volume.prod volume) :=
    hp.mono_set (prod_mono (fun _ hr ↦ hr.1) Subset.rfl)
  rw [IntegrableOn, ← Measure.prod_restrict] at hp_sub
  have hleft : IntegrableOn
      (fun r : ℝ ↦ ∫ θ in Ioo (-π) π, r • g (Complex.polarCoord.symm (r, θ)))
      (Ioo (0 : ℝ) 1) :=
    hp_sub.integral_prod_left
  refine hleft.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
  have hθ_eq : EqOn (fun θ : ℝ ↦ r • g (Complex.polarCoord.symm (r, θ)))
      (fun θ : ℝ ↦ r * Complex.complexJacobian f (circleMap 0 r θ)) (Ioo (-π) π) := fun θ _ ↦ by
    have hcm : Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
      simpa using TauCeti.add_polarCoord_symm_eq_circleMap 0 (r, θ)
    have hmem : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]
      exact hr.2
    dsimp only [g]
    rw [hcm, indicator_of_mem hmem, smul_eq_mul]
  dsimp only
  rw [setIntegral_congr_fun measurableSet_Ioo hθ_eq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
    intervalIntegral.integral_const_mul]

private lemma intervalIntegrable_complexJacobian_circleMap {δ α β : ℝ}
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun θ : ℝ ↦ Complex.complexJacobian f (circleMap 0 r θ)) volume (-π) π :=
  (hf.continuousOn_complexJacobian.comp (continuous_circleMap 0 r).continuousOn fun θ _ ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]
    exact hr.2).intervalIntegrable

private lemma area_le_of_circleMap_le {δ α β : ℝ} (hδ : 0 ≤ δ) {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ α β f) {H F : ℝ → ℝ}
    (hF_eq : ∀ r ∈ Ioo (0 : ℝ) 1, F r = r * H r)
    (hF_cont : ContinuousOn F (Icc (0 : ℝ) 1))
    (hpt : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      Complex.complexJacobian f (circleMap 0 r θ) ≤ H r) :
    (∫ z in Metric.ball (0 : ℂ) 1, Complex.complexJacobian f z) ≤
      2 * Real.pi * ∫ r in (0 : ℝ)..1, F r := by
  have hle_r : ∀ r ∈ Ioo (0 : ℝ) 1,
      r * ∫ θ in -π..π, Complex.complexJacobian f (circleMap 0 r θ) ≤ 2 * π * F r := fun r hr ↦ by
    have hθ_int := intervalIntegrable_complexJacobian_circleMap hf hr
    have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ H r) volume (-π) π :=
      intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos] : -π ≤ π)
      hθ_int hconst_int fun θ _ ↦ hpt r hr θ
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show π - -π = 2 * π by ring] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono hr.1.le
    rw [hF_eq r hr]
    linarith
  have hF_int_Ioo : IntegrableOn F (Ioo (0 : ℝ) 1) :=
    hF_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hmono_r := setIntegral_mono_on (integrableOn_polar_circleMap hδ hf)
    (hF_int_Ioo.const_mul (2 * π)) measurableSet_Ioo hle_r
  rw [hf.area_eq_polar hδ]
  refine hmono_r.trans_eq ?_
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma le_area_of_le_circleMap {δ α β : ℝ} (hδ : 0 ≤ δ) {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ α β f) {H F : ℝ → ℝ}
    (hF_eq : ∀ r ∈ Ioo (0 : ℝ) 1, F r = r * H r)
    (hF_cont : ContinuousOn F (Icc (0 : ℝ) 1))
    (hpt : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      H r ≤ Complex.complexJacobian f (circleMap 0 r θ)) :
    2 * Real.pi * ∫ r in (0 : ℝ)..1, F r ≤
      ∫ z in Metric.ball (0 : ℂ) 1, Complex.complexJacobian f z := by
  have hle_r : ∀ r ∈ Ioo (0 : ℝ) 1,
      2 * π * F r ≤ r * ∫ θ in -π..π, Complex.complexJacobian f (circleMap 0 r θ) := fun r hr ↦ by
    have hθ_int := intervalIntegrable_complexJacobian_circleMap hf hr
    have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ H r) volume (-π) π :=
      intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos] : -π ≤ π)
      hconst_int hθ_int fun θ _ ↦ hpt r hr θ
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show π - -π = 2 * π by ring] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono hr.1.le
    rw [hF_eq r hr]
    linarith
  have hF_int_Ioo : IntegrableOn F (Ioo (0 : ℝ) 1) :=
    hF_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hmono_r := setIntegral_mono_on (hF_int_Ioo.const_mul (2 * π))
    (integrableOn_polar_circleMap hδ hf) measurableSet_Ioo hle_r
  rw [hf.area_eq_polar hδ]
  refine le_trans ?_ hmono_r
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]

end PolarIntegrability

/-! ### 3. Repaired area estimates (Theorem 2.4, Eq. (2.17)) -/

section AreaBounds

/-- **Theorem 2.4 (repaired lower bound of Eq. (2.17)):**
for every `f ∈ IsHarmonicRestrictedAnalytic δ α β` with `0 ≤ δ`,
`2π * ∫ r in 0..1, areaLowerIntegrand δ α β r ≤ ∫ z in ball 0 1, complexJacobian f z`. -/
theorem IsHarmonicRestrictedAnalytic.area_lower_bound {δ α β : ℝ} (hδ : 0 ≤ δ) {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    2 * Real.pi * ∫ r in (0 : ℝ)..1, areaLowerIntegrand δ α β r ≤
      ∫ z in Metric.ball (0 : ℂ) 1, Complex.complexJacobian f z := by
  let H : ℝ → ℝ := fun r ↦
    ((((2 - α) * (2 : ℝ) ^ (δ - 1) - r * (1 - α)) ^ 2) /
        ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) *
      (((1 - β ^ 2) * (1 - r ^ 2)) / (1 + β * r) ^ 2)
  refine le_area_of_le_circleMap hδ hf (H := H)
    (fun r _ ↦ by rw [areaLowerIntegrand_apply]; dsimp only [H]; ring)
    (continuousOn_areaLowerIntegrand hf.2.2.1) fun r hr θ ↦ ?_
  have hz : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]
    exact hr.2
  have hnorm_z : ‖circleMap 0 r θ‖ = r := by
    rw [norm_circleMap_zero, abs_of_pos hr.1]
  have hh_lb := (hf.norm_deriv_analyticPart_bounds hδ hz).1
  rw [hnorm_z] at hh_lb
  have hh_pos := one_sub_kumarDistort_pos hδ hf.1 hf.2.1 hr.2
  have hh_sq : (((2 - α) * (2 : ℝ) ^ (δ - 1) - r * (1 - α)) ^ 2) /
      ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1))) ≤
      ‖deriv (harmonicAnalyticPart f) (circleMap 0 r θ)‖ ^ 2 := by
    rw [← one_sub_kumarDistort_sq (by linarith [hf.2.1])]
    exact pow_le_pow_left₀ hh_pos.le hh_lb 2
  have hw_ub := hf.norm_secondDilatation_le hz
  rw [hnorm_z] at hw_ub
  have hw_sq : ‖secondDilatation f (circleMap 0 r θ)‖ ^ 2 ≤ ((β + r) / (1 + β * r)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hw_ub 2
  have hden_pos : 0 < 1 + β * r := by nlinarith [hf.2.2.1, hr.1]
  have hw_one_sub : ((1 - β ^ 2) * (1 - r ^ 2)) / (1 + β * r) ^ 2 ≤
      1 - ‖secondDilatation f (circleMap 0 r θ)‖ ^ 2 := by
    rw [← one_sub_add_div_one_add_mul_sq hden_pos.ne']
    linarith
  have hfac1_nn : 0 ≤ (((2 - α) * (2 : ℝ) ^ (δ - 1) - r * (1 - α)) ^ 2) /
      ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1))) := by
    rw [← one_sub_kumarDistort_sq (by linarith [hf.2.1])]
    exact sq_nonneg _
  have hfac2_nn : 0 ≤ ((1 - β ^ 2) * (1 - r ^ 2)) / (1 + β * r) ^ 2 := by
    have h1β2 : 0 ≤ 1 - β ^ 2 := by nlinarith [hf.2.2.1, hf.2.2.2.1]
    have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    exact div_nonneg (mul_nonneg h1β2 h1r2) (sq_nonneg _)
  rw [hf.complexJacobian_eq_mul_one_sub hz]
  exact mul_le_mul hh_sq hw_one_sub hfac2_nn (sq_nonneg _)

/-- **Theorem 2.4 (sharp unconditional upper bound):**
for every `f ∈ IsHarmonicRestrictedAnalytic δ α β` with `0 ≤ δ`,
`∫ z in ball 0 1, complexJacobian f z ≤ 2π * ∫ r in 0..1, areaUpperIntegrandUncond δ α β r`. -/
theorem IsHarmonicRestrictedAnalytic.area_upper_bound_uncond {δ α β : ℝ} (hδ : 0 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    (∫ z in Metric.ball (0 : ℂ) 1, Complex.complexJacobian f z) ≤
      2 * Real.pi * ∫ r in (0 : ℝ)..1, areaUpperIntegrandUncond δ α β r := by
  let H : ℝ → ℝ := fun r ↦
    ((((2 - α) * (2 : ℝ) ^ (δ - 1) + r * (1 - α)) ^ 2) /
        ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) *
      (1 - (max 0 ((β - r) / (1 - β * r))) ^ 2)
  refine area_le_of_circleMap_le hδ hf (H := H)
    (fun r _ ↦ by rw [areaUpperIntegrandUncond_apply]; dsimp only [H]; ring)
    (continuousOn_areaUpperIntegrandUncond hf.2.2.2.1) fun r hr θ ↦ ?_
  have hz : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]
    exact hr.2
  have hnorm_z : ‖circleMap 0 r θ‖ = r := by
    rw [norm_circleMap_zero, abs_of_pos hr.1]
  have hh_ub := (hf.norm_deriv_analyticPart_bounds hδ hz).2
  rw [hnorm_z] at hh_ub
  have hh_sq : ‖deriv (harmonicAnalyticPart f) (circleMap 0 r θ)‖ ^ 2 ≤
      (((2 - α) * (2 : ℝ) ^ (δ - 1) + r * (1 - α)) ^ 2) /
        ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1))) := by
    rw [← one_add_kumarDistort_sq (by linarith [hf.2.1])]
    exact pow_le_pow_left₀ (norm_nonneg _) hh_ub 2
  have hw_lb := hf.max_zero_sub_div_le_norm_secondDilatation hz
  rw [hnorm_z] at hw_lb
  have hw_sq : (max 0 ((β - r) / (1 - β * r))) ^ 2 ≤
      ‖secondDilatation f (circleMap 0 r θ)‖ ^ 2 :=
    pow_le_pow_left₀ (le_max_left _ _) hw_lb 2
  have hw_one_sub : 1 - ‖secondDilatation f (circleMap 0 r θ)‖ ^ 2 ≤
      1 - (max 0 ((β - r) / (1 - β * r))) ^ 2 := by
    linarith
  obtain ⟨_, _, hw_lt, _⟩ := hf.2.2.2.2.1.secondDilatation_spec
  have hjac_fac_nn : 0 ≤ 1 - ‖secondDilatation f (circleMap 0 r θ)‖ ^ 2 := by
    have hlt := hw_lt (circleMap 0 r θ) hz
    nlinarith [norm_nonneg (secondDilatation f (circleMap 0 r θ))]
  have hfac1_nn : 0 ≤ (((2 - α) * (2 : ℝ) ^ (δ - 1) + r * (1 - α)) ^ 2) /
      ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1))) := by
    rw [← one_add_kumarDistort_sq (by linarith [hf.2.1])]
    exact sq_nonneg _
  rw [hf.complexJacobian_eq_mul_one_sub hz]
  exact mul_le_mul hh_sq hw_one_sub hjac_fac_nn hfac1_nn

/-- Splitting identity breaking the unconditional upper area integral over `[0, 1]` at
`β ∈ [0, 1)` into the conditional integrand on `[0, β]` and the trivial dilatation bound `1` on
`[β, 1]`. -/
theorem area_upper_bound_split {δ α β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∫ r in (0 : ℝ)..1, areaUpperIntegrandUncond δ α β r =
      (∫ r in (0 : ℝ)..β, areaUpperIntegrandCond δ α β r) +
        ∫ r in β..1, r * ((((2 - α) * (2 : ℝ) ^ (δ - 1) + r * (1 - α)) ^ 2) /
          ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) := by
  have hint : IntervalIntegrable (areaUpperIntegrandUncond δ α β) volume 0 1 :=
    (continuousOn_areaUpperIntegrandUncond hβ1).intervalIntegrable_of_Icc zero_le_one
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le zero_le_one]; exact ⟨hβ0, hβ1.le⟩)))
    (hint.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le zero_le_one]; exact ⟨hβ0, hβ1.le⟩)))
  rw [← hsplit]
  congr 1
  · refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hβ0] at hr
    have hden : 0 < 1 - β * r := by nlinarith [hr.1, hr.2]
    have hnn : 0 ≤ (β - r) / (1 - β * r) := div_nonneg (sub_nonneg.mpr hr.2) hden.le
    rw [areaUpperIntegrandUncond_apply, areaUpperIntegrandCond_apply, max_eq_right hnn,
      one_sub_sub_div_one_sub_mul_sq hden.ne']
  · refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hβ1.le] at hr
    have hden : 0 < 1 - β * r := by nlinarith [hr.1, hr.2]
    have hnp : (β - r) / (1 - β * r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.1)
      hden.le
    rw [areaUpperIntegrandUncond_apply, max_eq_left hnp]
    ring

/-- **Theorem 2.4 (conditional repaired upper bound of Eq. (2.17)):**
under the additional hypothesis `|β - ‖z‖| / (1 - β * ‖z‖) ≤ ‖secondDilatation f z‖` on
`Metric.ball (0 : ℂ) 1` (used at line 383), the area integral satisfies the conditional upper
bound `2π * ∫ r in 0..1, areaUpperIntegrandCond δ α β r`. -/
theorem IsHarmonicRestrictedAnalytic.area_upper_bound_of_dilatation_lower {δ α β : ℝ}
    (hδ : 0 ≤ δ) {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f)
    (hw_lb : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      |β - ‖z‖| / (1 - β * ‖z‖) ≤ ‖secondDilatation f z‖) :
    (∫ z in Metric.ball (0 : ℂ) 1, Complex.complexJacobian f z) ≤
      2 * Real.pi * ∫ r in (0 : ℝ)..1, areaUpperIntegrandCond δ α β r := by
  let H : ℝ → ℝ := fun r ↦
    ((((2 - α) * (2 : ℝ) ^ (δ - 1) + r * (1 - α)) ^ 2) /
        ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1)))) *
      (((1 - β ^ 2) * (1 - r ^ 2)) / (1 - β * r) ^ 2)
  refine area_le_of_circleMap_le hδ hf (H := H)
    (fun r _ ↦ by rw [areaUpperIntegrandCond_apply]; dsimp only [H]; ring)
    (continuousOn_areaUpperIntegrandCond hf.2.2.2.1) fun r hr θ ↦ ?_
  have hz : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]
    exact hr.2
  have hnorm_z : ‖circleMap 0 r θ‖ = r := by
    rw [norm_circleMap_zero, abs_of_pos hr.1]
  have hh_ub := (hf.norm_deriv_analyticPart_bounds hδ hz).2
  rw [hnorm_z] at hh_ub
  have hh_sq : ‖deriv (harmonicAnalyticPart f) (circleMap 0 r θ)‖ ^ 2 ≤
      (((2 - α) * (2 : ℝ) ^ (δ - 1) + r * (1 - α)) ^ 2) /
        ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1))) := by
    rw [← one_add_kumarDistort_sq (by linarith [hf.2.1])]
    exact pow_le_pow_left₀ (norm_nonneg _) hh_ub 2
  have hden_pos : 0 < 1 - β * r := by nlinarith [hf.2.2.1, hf.2.2.2.1, hr.1, hr.2]
  have hw_dil := hw_lb (circleMap 0 r θ) hz
  rw [hnorm_z] at hw_dil
  have hw_abs_nn : 0 ≤ |β - r| / (1 - β * r) := div_nonneg (abs_nonneg _) hden_pos.le
  have hw_sq : ((β - r) / (1 - β * r)) ^ 2 ≤ ‖secondDilatation f (circleMap 0 r θ)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ hw_abs_nn hw_dil 2
    rwa [div_pow, sq_abs, ← div_pow] at hsq
  have hw_one_sub : 1 - ‖secondDilatation f (circleMap 0 r θ)‖ ^ 2 ≤
      ((1 - β ^ 2) * (1 - r ^ 2)) / (1 - β * r) ^ 2 := by
    rw [← one_sub_sub_div_one_sub_mul_sq hden_pos.ne']
    linarith
  obtain ⟨_, _, hw_lt, _⟩ := hf.2.2.2.2.1.secondDilatation_spec
  have hjac_fac_nn : 0 ≤ 1 - ‖secondDilatation f (circleMap 0 r θ)‖ ^ 2 := by
    have hlt := hw_lt (circleMap 0 r θ) hz
    nlinarith [norm_nonneg (secondDilatation f (circleMap 0 r θ))]
  have hfac1_nn : 0 ≤ (((2 - α) * (2 : ℝ) ^ (δ - 1) + r * (1 - α)) ^ 2) /
      ((2 - α) ^ 2 * (2 : ℝ) ^ (2 * (δ - 1))) := by
    rw [← one_add_kumarDistort_sq (by linarith [hf.2.1])]
    exact sq_nonneg _
  rw [hf.complexJacobian_eq_mul_one_sub hz]
  exact mul_le_mul hh_sq hw_one_sub hjac_fac_nn hfac1_nn

private lemma diskMoebiusSub_lower_bound {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    |β - ‖z‖| / (1 - β * ‖z‖) ≤ ‖((β : ℂ) - z) / (1 - (β : ℂ) * z)‖ := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden_r : 0 < 1 - β * ‖z‖ := by nlinarith [norm_nonneg z]
  have h1β2 : 0 < 1 - β ^ 2 := by nlinarith
  have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hdiff_sq : ‖1 - (β : ℂ) * z‖ ^ 2 - ‖(β : ℂ) - z‖ ^ 2 = (1 - β ^ 2) * (1 - ‖z‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im,
      ofReal_re, ofReal_im, one_re, one_im, zero_mul, sub_zero, add_zero]
    ring
  have hden_ge : 1 - β * ‖z‖ ≤ ‖1 - (β : ℂ) * z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((β : ℂ) * z)
    rwa [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0] at htri
  have hden_c : 0 < ‖1 - (β : ℂ) * z‖ := hden_r.trans_le hden_ge
  have hsq_ge : (1 - β * ‖z‖) ^ 2 ≤ ‖1 - (β : ℂ) * z‖ ^ 2 :=
    pow_le_pow_left₀ hden_r.le hden_ge 2
  have hfrac_le : (1 - β ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - (β : ℂ) * z‖ ^ 2 ≤
      (1 - β ^ 2) * (1 - ‖z‖ ^ 2) / (1 - β * ‖z‖) ^ 2 :=
    div_le_div_of_nonneg_left (mul_pos h1β2 h1z2).le (sq_pos_of_pos hden_r) hsq_ge
  have hw_sq : ‖((β : ℂ) - z) / (1 - (β : ℂ) * z)‖ ^ 2 =
      1 - (1 - β ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - (β : ℂ) * z‖ ^ 2 := by
    rw [norm_div, div_pow, eq_sub_iff_add_eq]
    field_simp [hden_c.ne']
    linarith [hdiff_sq]
  have h1 : ((β - ‖z‖) / (1 - β * ‖z‖)) ^ 2 =
      1 - (1 - β ^ 2) * (1 - ‖z‖ ^ 2) / (1 - β * ‖z‖) ^ 2 := by
    linarith [one_sub_sub_div_one_sub_mul_sq hden_r.ne']
  have hsq_cmp : (|β - ‖z‖| / (1 - β * ‖z‖)) ^ 2 ≤ ‖((β : ℂ) - z) / (1 - (β : ℂ) * z)‖ ^ 2 := by
    rw [div_pow, sq_abs, ← div_pow, h1, hw_sq]
    linarith
  exact (sq_le_sq₀ (div_nonneg (abs_nonneg _) hden_r.le) (norm_nonneg _)).mp hsq_cmp

private lemma exists_coanalytic_moebius_quad {δ α β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ g 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt g
        ((((β : ℂ) - z) / (1 - (β : ℂ) * z)) * deriv (quadWitnessAnalytic δ α) z) z := by
  let c : ℝ := (1 - α) / ((2 : ℝ) ^ δ * (2 - α))
  have hquad_deriv : ∀ z : ℂ, deriv (quadWitnessAnalytic δ α) z = 1 + 2 * (c : ℂ) * z := fun z ↦ by
    have hsq : HasDerivAt (fun w : ℂ ↦ (c : ℂ) * w ^ 2) ((c : ℂ) * (2 * z)) z := by
      simpa using ((hasDerivAt_pow 2 z).const_mul (c : ℂ))
    have hq : HasDerivAt (quadWitnessAnalytic δ α) (1 + (c : ℂ) * (2 * z)) z := by
      rw [quadWitnessAnalytic_def]
      exact (hasDerivAt_id' z).fun_add hsq
    rw [hq.deriv]
    ring
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · let g : ℂ → ℂ := fun z ↦ -(z ^ 2 / 2 + 2 * (c : ℂ) * z ^ 3 / 3)
    have hg_deriv : ∀ z : ℂ, HasDerivAt g
        ((((0 : ℂ) - z) / (1 - (0 : ℂ) * z)) * deriv (quadWitnessAnalytic δ α) z) z := fun z ↦ by
      have h2 : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z := by
        simpa using (hasDerivAt_pow 2 z).div_const (2 : ℂ)
      have h3 : HasDerivAt (fun w : ℂ ↦ 2 * (c : ℂ) * w ^ 3 / 3) (2 * (c : ℂ) * z ^ 2) z := by
        simpa using (((hasDerivAt_pow 3 z).const_mul (2 * (c : ℂ))).div_const (3 : ℂ)).congr_deriv
          (by push_cast; ring)
      refine (h2.fun_add h3).fun_neg.congr_deriv ?_
      rw [hquad_deriv z]; simp; ring
    exact ⟨g, fun z _ ↦ (hg_deriv z).differentiableAt.differentiableWithinAt, by simp [g],
      fun z _ ↦ hg_deriv z⟩
  · let a₂ : ℝ := c / β
    let a₁ : ℝ := 1 / β + 2 * c / β ^ 2 - 2 * c
    let aL : ℝ := (1 - β ^ 2) * (β + 2 * c) / β ^ 3
    let g : ℂ → ℂ := fun z ↦
      (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (aL : ℂ) * Complex.log (1 - (β : ℂ) * z)
    have hg_deriv : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt g
        ((((β : ℂ) - z) / (1 - (β : ℂ) * z)) * deriv (quadWitnessAnalytic δ α) z) z :=
      fun z hz ↦ by
        have hslit : 1 - (β : ℂ) * z ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]; left
          have hnorm : ‖(β : ℂ) * z‖ < 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ_pos.le]
            exact (mul_le_of_le_one_left (norm_nonneg z) hβ1.le).trans_lt
              (mem_ball_zero_iff.mp hz)
          have hre_le : ((β : ℂ) * z).re ≤ ‖(β : ℂ) * z‖ := Complex.re_le_norm _
          simp only [sub_re, one_re]; linarith
        have h1 : HasDerivAt (fun w : ℂ ↦ (a₂ : ℂ) * w ^ 2) (2 * (a₂ : ℂ) * z) z := by
          simpa [mul_comm, mul_assoc] using ((hasDerivAt_pow 2 z).const_mul (a₂ : ℂ)).congr_deriv
            (by push_cast; ring)
        have h2 : HasDerivAt (fun w : ℂ ↦ (a₁ : ℂ) * w) (a₁ : ℂ) z := by
          simpa using (hasDerivAt_id' z).const_mul (a₁ : ℂ)
        have hlin : HasDerivAt (fun w : ℂ ↦ 1 - (β : ℂ) * w) (-(β : ℂ)) z := by
          simpa using ((hasDerivAt_id' z).const_mul (β : ℂ)).const_sub (1 : ℂ)
        have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - (β : ℂ) * w))
            ((1 - (β : ℂ) * z)⁻¹ * (-(β : ℂ))) z := by
          simpa [Function.comp_def] using (Complex.hasDerivAt_log hslit).comp z hlin
        refine ((h1.fun_add h2).fun_add (hlog.const_mul (aL : ℂ))).congr_deriv ?_
        have hden_ne := Complex.slitPlane_ne_zero hslit
        have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_pos.ne'
        rw [hquad_deriv z]
        dsimp only [a₂, a₁, aL]
        push_cast
        field_simp [hden_ne, hβ_ne]
        ring
    exact ⟨g, fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt, by simp [g],
      hg_deriv⟩

/-- **Non-vacuity of `area_upper_bound_of_dilatation_lower`:** for all `δ ≥ 0`, `α ∈ [0, 1)`, and
`β ∈ [0, 1)`, there exists a non-degenerate `f ∈ IsHarmonicRestrictedAnalytic δ α β` (with
non-quadratic analytic part `quadWitnessAnalytic δ α`, so `a₂ ≠ 0`) satisfying the dilatation
lower-bound hypothesis `|β - ‖z‖| / (1 - β * ‖z‖) ≤ ‖secondDilatation f z‖` everywhere on
`Metric.ball (0 : ℂ) 1`. -/
theorem exists_isHarmonicRestrictedAnalytic_dilatation_lower {δ α β : ℝ} (hδ : 0 ≤ δ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ f : ℂ → ℂ, IsHarmonicRestrictedAnalytic δ α β f ∧
      taylorCoeffZero (harmonicAnalyticPart f) 2 ≠ 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        |β - ‖z‖| / (1 - β * ‖z‖) ≤ ‖secondDilatation f z‖ := by
  let h := quadWitnessAnalytic δ α
  let c : ℝ := (1 - α) / ((2 : ℝ) ^ δ * (2 - α))
  have hc_pos : 0 < c :=
    div_pos (sub_pos.mpr hα1) (mul_pos (rpow_pos_of_pos two_pos δ) (by linarith))
  have hh_kumar : IsKumarStarlike δ α h := by
    have heq : EqOn (kumarExtremal δ α 2 0) h (ball 0 1) := fun z _ ↦ by
      dsimp only [h]
      rw [kumarExtremal_apply, quadWitnessAnalytic_def]
      simp
    exact (isKumarStarlike_kumarExtremal δ hα0 hα1 le_rfl 0).congr heq
  obtain ⟨g, hg_diff, hg0, hg_deriv⟩ := exists_coanalytic_moebius_quad (δ := δ) (α := α) hβ0 hβ1
  have hmoeb_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖((β : ℂ) - z) / (1 - (β : ℂ) * z)‖ < 1 := fun z hz ↦ by
    have hdiff_sq : ‖1 - (β : ℂ) * z‖ ^ 2 - ‖(β : ℂ) - z‖ ^ 2 = (1 - β ^ 2) * (1 - ‖z‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im,
        ofReal_re, ofReal_im, one_re, one_im, zero_mul, sub_zero, add_zero]
      ring
    have h1β2 : 0 < 1 - β ^ 2 := by nlinarith
    have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have hsq : ‖(β : ℂ) - z‖ ^ 2 < ‖1 - (β : ℂ) * z‖ ^ 2 := by nlinarith
    have hlt := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rwa [norm_div, div_lt_one ((norm_nonneg _).trans_lt hlt)]
  have hb1 : ‖deriv g 0‖ = β := by
    rw [(hg_deriv 0 (mem_ball_self one_pos)).deriv, hh_kumar.isNormalizedAnalytic.deriv_zero]
    simp [norm_real, Real.norm_of_nonneg hβ0]
  have hsense : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖ := fun z hz ↦ by
    have hdh_ne : deriv h z ≠ 0 := by
      have hpos := one_sub_kumarDistort_pos hδ hα0 hα1 (mem_ball_zero_iff.mp hz)
      exact norm_pos_iff.mp (hpos.trans_le (hh_kumar.norm_deriv_bounds hδ hz).1)
    rw [(hg_deriv z hz).deriv, norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hdh_ne) (hmoeb_lt z hz)
  let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
  have hf : IsHarmonicRestrictedAnalytic δ α β f :=
    isHarmonicRestrictedAnalytic_of_add_conj hβ0 hβ1 hh_kumar hg_diff hg0 hb1 hsense (fun _ _ ↦ rfl)
  obtain ⟨heq_h, heq_g⟩ := harmonicAnalyticPart_eqOn_of_add_conj
    hh_kumar.isNormalizedAnalytic.differentiableOn hg_diff hg0 (f := f) (fun _ _ ↦ rfl)
  have ha2_ne : taylorCoeffZero (harmonicAnalyticPart f) 2 ≠ 0 := by
    have hev : harmonicAnalyticPart f =ᶠ[𝓝 (0 : ℂ)] h :=
      heq_h.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have htc : taylorCoeffZero (harmonicAnalyticPart f) 2 = taylorCoeffZero h 2 := by
      rw [taylorCoeffZero_def, taylorCoeffZero_def, hev.iteratedDeriv_eq]
    have htc_ext : taylorCoeffZero h 2 = (c : ℂ) := by
      have hev2 : h =ᶠ[𝓝 (0 : ℂ)] kumarExtremal δ α 2 0 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) fun z _ ↦ by
          dsimp only [h]
          rw [kumarExtremal_apply, quadWitnessAnalytic_def]
          simp
      rw [taylorCoeffZero_def, hev2.iteratedDeriv_eq, ← taylorCoeffZero_def,
        taylorCoeffZero_kumarExtremal δ α le_rfl 0 2]
      simp [c]
    rw [htc, htc_ext]
    exact Complex.ofReal_ne_zero.mpr hc_pos.ne'
  refine ⟨f, hf, ha2_ne, fun z hz ↦ ?_⟩
  have hdh_eq : deriv (harmonicAnalyticPart f) z = deriv h z :=
    (heq_h.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have hdg_eq : deriv (harmonicCoanalyticPart f) z = deriv g z :=
    (heq_g.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have hdh_ne : deriv h z ≠ 0 := by
    have hpos := one_sub_kumarDistort_pos hδ hα0 hα1 (mem_ball_zero_iff.mp hz)
    exact norm_pos_iff.mp (hpos.trans_le (hh_kumar.norm_deriv_bounds hδ hz).1)
  have hdil_eq : secondDilatation f z = ((β : ℂ) - z) / (1 - (β : ℂ) * z) := by
    rw [secondDilatation_apply, hdg_eq, hdh_eq, (hg_deriv z hz).deriv,
      mul_div_cancel_right₀ _ hdh_ne]
  rw [hdil_eq]
  exact diskMoebiusSub_lower_bound hβ0 hβ1 hz

end AreaBounds

end Papers.arxiv_1809_05251
