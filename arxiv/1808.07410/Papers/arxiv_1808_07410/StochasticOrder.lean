module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameesa Jan, T. R. Jan, and Peer Bilal
   Ahmad, "Exponentiated Inverse Power Lindley Distribution and its Applications",
   arXiv:1808.07410v1, https://arxiv.org/abs/1808.07410. Original paper copyright (c) 2018 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1808_07410.Distributions
public import PaperLib.Statistics.Survival.LikelihoodRatio

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Density

/-!
# Stochastic Ordering of the Exponentiated Inverse Power Lindley Distribution

Formalization of Section 8 (Stochastic Ordering, Theorem 4) of Rameesa Jan, T. R. Jan, and Peer
Bilal Ahmad, *Exponentiated Inverse Power Lindley Distribution and its Applications*
(`arXiv:1808.07410v1`).

## Main declarations

- **Likelihood-ratio ordering (Theorem 4)**:
  - `Papers.arxiv_1808_07410.isLikelihoodRatioDominated_eipld_case1` (`β₁ = β₂ = β`, `θ₁ ≤ θ₂`),
  - `Papers.arxiv_1808_07410.isLikelihoodRatioDominated_eipld_case2` (`β₁ ≤ β₂`, `θ₁ = θ₂ = θ`),
  - `Papers.arxiv_1808_07410.eipld_likelihoodRatio_cases`.
- **Survival-order hierarchy consequences**:
  - `Papers.arxiv_1808_07410.hazardRateLe_eipldMeasure`,
  - `Papers.arxiv_1808_07410.stochOrderLe_eipldMeasure`,
  - `Papers.arxiv_1808_07410.eipldCDFReal_le_of_order`,
  - `Papers.arxiv_1808_07410.eipldHazard_le_of_order`,
  - `Papers.arxiv_1808_07410.integrable_id_eipldMeasure_of_one_lt`,
  - `Papers.arxiv_1808_07410.mrlOrderLe_eipldMeasure`,
  - `Papers.arxiv_1808_07410.meanResidualLife_eipldMeasure_le_of_order`.
- **Section 8 discrepancy witnesses**:
  - `Papers.arxiv_1808_07410.not_isLikelihoodRatioDominated_eipld_diff_alpha`,
  - `Papers.arxiv_1808_07410.meanResidualLife_strict_lt_eipld_case1`.

## Source correspondence

- Section 8 (`eipldnew.tex` lines 276--315):
  - Ordering definitions and Shaked--Shanthikumar hierarchy (lines 280--291):
    `hazardRateLe_eipldMeasure`, `stochOrderLe_eipldMeasure`, `eipldCDFReal_le_of_order`,
    `eipldHazard_le_of_order`, `mrlOrderLe_eipldMeasure`,
    `meanResidualLife_eipldMeasure_le_of_order`.
  - Theorem 4 (lines 297--315, repaired with `α₁ = α₂`):
    `isLikelihoodRatioDominated_eipld_case1`, `isLikelihoodRatioDominated_eipld_case2`,
    `eipld_likelihoodRatio_cases`.

## Formalization notes

- Theorem 4 (`eipldnew.tex` line 298) omits the hypothesis `α₁ = α₂` in the theorem statement,
  inserting "Setting `α₁ = α₂`" only mid-proof on line 310. When `α₁ ≠ α₂`, likelihood-ratio
  ordering can fail even with `β₁ = β₂` and `θ₁ = θ₂`; see
  `not_isLikelihoodRatioDominated_eipld_diff_alpha` at `(1, 1, 1)` vs `(2, 1, 1)`.
- Line 282 defines `Y ≤_{mlr} Z` (a subscript typo for `≤_{mrl}`) by the reversed inequality
  `m_Z(z) ≤ m_Y(z)` for all `z`. Under the standard implication `Y ≤_{lr} Z → Y ≤_{hr} Z →
  Y ≤_{mrl} Z` (when first moments are finite, which for EIPLD requires `1 < α`), the larger
  variable has larger mean residual life (`m_Y(z) ≤ m_Z(z)`);
  `meanResidualLife_strict_lt_eipld_case1` witnesses `MrlOrderLe` together with `m_Y(0) < m_Z(0)`
  at `(α, β, θ₁, θ₂) = (2, 1, 1, 2)`.
- Line 307 writes `z^{2α₁+1} / z^{α₂+1}` instead of `z^{2α₁+1} / z^{2α₂+1}` in the density
  ratio, and lines 312--313 refer to `(d/dz)(g_Z(z)/g_Y(z))` as an increasing function of `z`
  rather than nonnegative (making `g_Z(z)/g_Y(z)` increasing).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_1808_07410

variable {α β β₁ β₂ θ θ₁ θ₂ z : ℝ}

/-! ### Private analytic and measure-theoretic helpers -/

private lemma eipldMeasure_eq_withDensity_ofReal (α β θ : ℝ) :
    eipldMeasure α β θ = volume.withDensity fun z ↦ ENNReal.ofReal (eipldPDFReal α β θ z) := by
  rw [eipldMeasure_def]; congr 1; ext z; exact eipldPDF_eq_ofReal α β θ z

private lemma isProbabilityMeasure_withDensity_eipldPDFReal
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) :
    IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (eipldPDFReal α β θ z)) := by
  rw [← eipldMeasure_eq_withDensity_ofReal]
  exact isProbabilityMeasure_eipldMeasure hα hβ hθ

private lemma params_pos_of_cases (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hcases : (β₁ = β₂ ∧ θ₁ ≤ θ₂) ∨ (β₁ ≤ β₂ ∧ θ₁ = θ₂)) : 0 < β₂ ∧ 0 < θ₂ := by
  rcases hcases with ⟨rfl, hθ⟩ | ⟨hβ, rfl⟩
  · exact ⟨hβ₁, hθ₁.trans_le hθ⟩
  · exact ⟨hβ₁.trans_le hβ, hθ₁⟩

private lemma monotoneOn_ipldCDFReal (hα : 0 < α) (hβ : 0 < β) :
    MonotoneOn (ipldCDFReal α β) (Ioi 0) := by
  intro x hx y hy hxy
  rw [← eipldCDFReal_one, ← eipldCDFReal_one]
  exact (strictMonoOn_eipldCDFReal hα hβ one_pos).monotoneOn
    (mem_Ici.mpr (mem_Ioi.mp hx).le) (mem_Ici.mpr (mem_Ioi.mp hy).le) hxy

private lemma eipldPDFReal_div_eq_case1 (hα : 0 < α) (hβ : 0 < β) (hθ₁ : 0 < θ₁)
    (hle : θ₁ ≤ θ₂) (hz : 0 < z) :
    eipldPDFReal α β θ₂ z / eipldPDFReal α β θ₁ z =
      (θ₂ / θ₁) * (ipldCDFReal α β z) ^ (θ₂ - θ₁) := by
  have hθ₂ : 0 < θ₂ := hθ₁.trans_le hle
  rw [eipldPDFReal_of_pos hα hβ hθ₂ hz, eipldPDFReal_of_pos hα hβ hθ₁ hz,
    ipldCDFReal_of_pos hα hβ hz]
  set A : ℝ := 1 + (β / (1 + β)) * z ^ (-α)
  set E : ℝ := Real.exp (-β / z ^ α)
  have hA : 0 < A := by positivity
  have hE : 0 < E := Real.exp_pos _
  have hE1 : Real.exp (-(θ₁ * β) / z ^ α) = E ^ θ₁ := by
    dsimp only [E]; rw [← Real.exp_mul]; congr 1; ring
  have hE2 : Real.exp (-(θ₂ * β) / z ^ α) = E ^ θ₂ := by
    dsimp only [E]; rw [← Real.exp_mul]; congr 1; ring
  have hQ : 0 < (1 + z ^ α) / z ^ (2 * α + 1) := by positivity
  have h1b : 0 < 1 + β := by positivity
  have hA_pow : A ^ (θ₁ - 1) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  have hE_pow : E ^ θ₁ ≠ 0 := (Real.rpow_pos_of_pos hE _).ne'
  rw [hE1, hE2, Real.mul_rpow hA.le hE.le]
  calc
    ((α * β ^ 2 * θ₂ / (1 + β)) * ((1 + z ^ α) / z ^ (2 * α + 1)) * E ^ θ₂ * A ^ (θ₂ - 1)) /
        ((α * β ^ 2 * θ₁ / (1 + β)) * ((1 + z ^ α) / z ^ (2 * α + 1)) * E ^ θ₁ * A ^ (θ₁ - 1))
      = (θ₂ / θ₁) * ((A ^ (θ₂ - 1) / A ^ (θ₁ - 1)) * (E ^ θ₂ / E ^ θ₁)) := by
          have := hQ.ne'; have := h1b.ne'; field_simp
    _ = (θ₂ / θ₁) * (A ^ (θ₂ - θ₁) * E ^ (θ₂ - θ₁)) := by
          rw [← Real.rpow_sub hA, ← Real.rpow_sub hE, sub_sub_sub_cancel_right]

private def case2LogRatio (β₁ β₂ θ x : ℝ) : ℝ :=
  -θ * (β₂ - β₁) * x +
    (θ - 1) * (Real.log (1 + (β₂ / (1 + β₂)) * x) - Real.log (1 + (β₁ / (1 + β₁)) * x))

private lemma eipldPDFReal_div_eq_case2 (hα : 0 < α) (hβ₁ : 0 < β₁) (hle : β₁ ≤ β₂)
    (hθ : 0 < θ) (hz : 0 < z) :
    eipldPDFReal α β₂ θ z / eipldPDFReal α β₁ θ z =
      (β₂ ^ 2 * (1 + β₁) / (β₁ ^ 2 * (1 + β₂))) *
        Real.exp (case2LogRatio β₁ β₂ θ (z ^ (-α))) := by
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hle
  rw [eipldPDFReal_of_pos hα hβ₂ hθ hz, eipldPDFReal_of_pos hα hβ₁ hθ hz]
  set x : ℝ := z ^ (-α)
  set A₁ : ℝ := 1 + (β₁ / (1 + β₁)) * x
  set A₂ : ℝ := 1 + (β₂ / (1 + β₂)) * x
  have hx : 0 < x := Real.rpow_pos_of_pos hz _
  have hA₁ : 0 < A₁ := by positivity
  have hA₂ : 0 < A₂ := by positivity
  have hexp_ratio :
      Real.exp (-(θ * β₂) / z ^ α) / Real.exp (-(θ * β₁) / z ^ α) =
        Real.exp (-θ * (β₂ - β₁) * x) := by
    rw [← Real.exp_sub]
    congr 1
    dsimp only [x]
    rw [Real.rpow_neg hz.le]
    ring
  have hpow_ratio :
      A₂ ^ (θ - 1) / A₁ ^ (θ - 1) =
        Real.exp ((θ - 1) * (Real.log A₂ - Real.log A₁)) := by
    rw [← Real.div_rpow hA₂.le hA₁.le, Real.rpow_def_of_pos (div_pos hA₂ hA₁),
      Real.log_div hA₂.ne' hA₁.ne', mul_comm]
  have hQ_pos : 0 < (1 + z ^ α) / z ^ (2 * α + 1) := by positivity
  have hQ : (1 + z ^ α) / z ^ (2 * α + 1) ≠ 0 := hQ_pos.ne'
  have h1b1 : 1 + β₁ ≠ 0 := by linarith
  have h1b2 : 1 + β₂ ≠ 0 := by linarith
  have hA1_pow : A₁ ^ (θ - 1) ≠ 0 := (Real.rpow_pos_of_pos hA₁ _).ne'
  have hE1 : Real.exp (-(θ * β₁) / z ^ α) ≠ 0 := Real.exp_ne_zero _
  calc
    ((α * β₂ ^ 2 * θ / (1 + β₂)) * ((1 + z ^ α) / z ^ (2 * α + 1)) *
          Real.exp (-(θ * β₂) / z ^ α) * A₂ ^ (θ - 1)) /
        ((α * β₁ ^ 2 * θ / (1 + β₁)) * ((1 + z ^ α) / z ^ (2 * α + 1)) *
          Real.exp (-(θ * β₁) / z ^ α) * A₁ ^ (θ - 1))
      = (β₂ ^ 2 * (1 + β₁) / (β₁ ^ 2 * (1 + β₂))) *
          ((Real.exp (-(θ * β₂) / z ^ α) / Real.exp (-(θ * β₁) / z ^ α)) *
            (A₂ ^ (θ - 1) / A₁ ^ (θ - 1))) := by
          field_simp
    _ = (β₂ ^ 2 * (1 + β₁) / (β₁ ^ 2 * (1 + β₂))) *
          Real.exp (case2LogRatio β₁ β₂ θ x) := by
          rw [hexp_ratio, hpow_ratio, ← Real.exp_add]; rfl

private lemma antitoneOn_case2LogRatio (hβ₁ : 0 < β₁) (hle : β₁ ≤ β₂) (hθ : 0 < θ) :
    AntitoneOn (case2LogRatio β₁ β₂ θ) (Ioi 0) := by
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hle
  set a₁ : ℝ := β₁ / (1 + β₁)
  set a₂ : ℝ := β₂ / (1 + β₂)
  let d : ℝ → ℝ := fun x ↦ -θ * (β₂ - β₁) + (θ - 1) * (a₂ / (1 + a₂ * x) - a₁ / (1 + a₁ * x))
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (case2LogRatio β₁ β₂ θ) (d x) x := by
    intro x (hx : 0 < x)
    have hpos1 : 0 < 1 + a₁ * x := by positivity
    have hpos2 : 0 < 1 + a₂ * x := by positivity
    have hlin : HasDerivAt (fun t ↦ -θ * (β₂ - β₁) * t) (-θ * (β₂ - β₁)) x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (-θ * (β₂ - β₁))
    have harg1 : HasDerivAt (fun t ↦ 1 + a₁ * t) a₁ x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul a₁).const_add 1
    have harg2 : HasDerivAt (fun t ↦ 1 + a₂ * t) a₂ x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul a₂).const_add 1
    exact hlin.add (((harg2.log hpos2.ne').sub (harg1.log hpos1.ne')).const_mul (θ - 1))
  have hd_nonpos : ∀ x ∈ Ioi (0 : ℝ), d x ≤ 0 := by
    intro x (hx : 0 < x)
    set D : ℝ := (1 + β₁) * (1 + β₂) * (1 + a₁ * x) * (1 + a₂ * x)
    have hD_gt_one : 1 < D := by
      have h12 : 1 < (1 + β₁) * (1 + β₂) := by nlinarith
      have h34 : 1 ≤ (1 + a₁ * x) * (1 + a₂ * x) := by
        have ha1 : 0 ≤ a₁ * x := by positivity
        have ha2 : 0 ≤ a₂ * x := by positivity
        nlinarith
      nlinarith
    have hD_pos : 0 < D := zero_lt_one.trans hD_gt_one
    have h1b1 : 1 + β₁ ≠ 0 := by linarith
    have h1b2 : 1 + β₂ ≠ 0 := by linarith
    have hpos1 : 1 + a₁ * x ≠ 0 := (by positivity : 0 < 1 + a₁ * x).ne'
    have hpos2 : 1 + a₂ * x ≠ 0 := (by positivity : 0 < 1 + a₂ * x).ne'
    have hd_eq : d x = (β₂ - β₁) * ((θ * (1 - D) - 1) / D) := by
      dsimp only [d, D, a₁, a₂]
      field_simp
      ring
    rw [hd_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle)
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hD_pos.le)
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt)
    fun x hx ↦ hd_nonpos x (interior_subset hx)

/-! ### Theorem 4: Likelihood-ratio ordering of EIPLD -/

/-- **Theorem 4 (Case 1):** For fixed shape `α > 0` and rate `β > 0`, the EIPLD family is
likelihood-ratio ordered in the exponentiation shape parameter `θ₁ ≤ θ₂`. -/
theorem isLikelihoodRatioDominated_eipld_case1
    (hα : 0 < α) (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hle : θ₁ ≤ θ₂) :
    IsLikelihoodRatioDominated (eipldPDFReal α β θ₁) (eipldPDFReal α β θ₂) := by
  have hθ₂ : 0 < θ₂ := hθ₁.trans_le hle
  refine isLikelihoodRatioDominated_of_Ioi_monotoneOn_div
    (fun x hx ↦ eipldPDFReal_of_nonpos hx α β θ₁)
    (fun x hx ↦ eipldPDFReal_of_nonpos hx α β θ₂)
    (fun x hx ↦ eipldPDFReal_pos hα hβ hθ₁ hx)
    (fun x _ ↦ eipldPDFReal_nonneg α β θ₂ x)
    fun x (hx : 0 < x) y (hy : 0 < y) hxy ↦ ?_
  dsimp only
  rw [eipldPDFReal_div_eq_case1 hα hβ hθ₁ hle hx, eipldPDFReal_div_eq_case1 hα hβ hθ₁ hle hy]
  have hGx : 0 < ipldCDFReal α β x := by rw [ipldCDFReal_of_pos hα hβ hx]; positivity
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hGx.le (monotoneOn_ipldCDFReal hα hβ hx hy hxy) (sub_nonneg.mpr hle))
    (div_pos hθ₂ hθ₁).le

/-- **Theorem 4 (Case 2):** For fixed shape `α > 0` and exponentiation parameter `θ > 0`, the
EIPLD family is likelihood-ratio ordered in the rate parameter `β₁ ≤ β₂`. -/
theorem isLikelihoodRatioDominated_eipld_case2
    (hα : 0 < α) (hβ₁ : 0 < β₁) (hle : β₁ ≤ β₂) (hθ : 0 < θ) :
    IsLikelihoodRatioDominated (eipldPDFReal α β₁ θ) (eipldPDFReal α β₂ θ) := by
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hle
  refine isLikelihoodRatioDominated_of_Ioi_monotoneOn_div
    (fun x hx ↦ eipldPDFReal_of_nonpos hx α β₁ θ)
    (fun x hx ↦ eipldPDFReal_of_nonpos hx α β₂ θ)
    (fun x hx ↦ eipldPDFReal_pos hα hβ₁ hθ hx)
    (fun x _ ↦ eipldPDFReal_nonneg α β₂ θ x)
    fun x (hx : 0 < x) y (hy : 0 < y) hxy ↦ ?_
  dsimp only
  rw [eipldPDFReal_div_eq_case2 hα hβ₁ hle hθ hx, eipldPDFReal_div_eq_case2 hα hβ₁ hle hθ hy]
  have hpow : y ^ (-α) ≤ x ^ (-α) := by
    rw [Real.rpow_neg hy.le, Real.rpow_neg hx.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx α) (Real.rpow_le_rpow hx.le hxy hα.le)
  have hphi : case2LogRatio β₁ β₂ θ (x ^ (-α)) ≤ case2LogRatio β₁ β₂ θ (y ^ (-α)) :=
    antitoneOn_case2LogRatio hβ₁ hle hθ (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hx _) hpow
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hphi) (by positivity)

/-- **Theorem 4 (Combined):** For common shape parameter `α > 0`, if either `β₁ = β₂` and `θ₁ ≤ θ₂`
or `β₁ ≤ β₂` and `θ₁ = θ₂`, then `eipldPDFReal α β₁ θ₁` is likelihood-ratio dominated by
`eipldPDFReal α β₂ θ₂`. -/
theorem eipld_likelihoodRatio_cases (hα : 0 < α) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hcases : (β₁ = β₂ ∧ θ₁ ≤ θ₂) ∨ (β₁ ≤ β₂ ∧ θ₁ = θ₂)) :
    IsLikelihoodRatioDominated (eipldPDFReal α β₁ θ₁) (eipldPDFReal α β₂ θ₂) := by
  rcases hcases with ⟨rfl, hθ⟩ | ⟨hβ, rfl⟩
  · exact isLikelihoodRatioDominated_eipld_case1 hα hβ₁ hθ₁ hθ
  · exact isLikelihoodRatioDominated_eipld_case2 hα hβ₁ hβ hθ₁

/-! ### Survival-order hierarchy consequences -/

/-- Hazard-rate ordering `Y ≤_{hr} Z` for EIPLD laws under the Theorem 4 parameter conditions. -/
theorem hazardRateLe_eipldMeasure (hα : 0 < α) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hcases : (β₁ = β₂ ∧ θ₁ ≤ θ₂) ∨ (β₁ ≤ β₂ ∧ θ₁ = θ₂)) :
    HazardRateLe (eipldMeasure α β₁ θ₁) (eipldMeasure α β₂ θ₂) := by
  obtain ⟨hβ₂, hθ₂⟩ := params_pos_of_cases hβ₁ hθ₁ hcases
  let _ := isProbabilityMeasure_withDensity_eipldPDFReal hα hβ₁ hθ₁
  let _ := isProbabilityMeasure_withDensity_eipldPDFReal hα hβ₂ hθ₂
  rw [eipldMeasure_eq_withDensity_ofReal, eipldMeasure_eq_withDensity_ofReal]
  exact (eipld_likelihoodRatio_cases hα hβ₁ hθ₁ hcases).hazardRateLe_withDensity
    (measurable_eipldPDFReal α β₁ θ₁) (measurable_eipldPDFReal α β₂ θ₂)

/-- First-order stochastic dominance `Y ≤_{st} Z` for EIPLD laws under the Theorem 4 parameter
conditions. -/
theorem stochOrderLe_eipldMeasure (hα : 0 < α) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hcases : (β₁ = β₂ ∧ θ₁ ≤ θ₂) ∨ (β₁ ≤ β₂ ∧ θ₁ = θ₂)) :
    StochOrderLe (eipldMeasure α β₁ θ₁) (eipldMeasure α β₂ θ₂) := by
  obtain ⟨hβ₂, hθ₂⟩ := params_pos_of_cases hβ₁ hθ₁ hcases
  let _ := isProbabilityMeasure_withDensity_eipldPDFReal hα hβ₁ hθ₁
  let _ := isProbabilityMeasure_withDensity_eipldPDFReal hα hβ₂ hθ₂
  rw [eipldMeasure_eq_withDensity_ofReal, eipldMeasure_eq_withDensity_ofReal]
  exact (eipld_likelihoodRatio_cases hα hβ₁ hθ₁ hcases).stochOrderLe_withDensity
    (measurable_eipldPDFReal α β₁ θ₁) (measurable_eipldPDFReal α β₂ θ₂)

/-- Pointwise CDF inequality `G_Z(z) ≤ G_Y(z)` corresponding to `Y ≤_{st} Z` for EIPLD laws. -/
theorem eipldCDFReal_le_of_order (hα : 0 < α) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hcases : (β₁ = β₂ ∧ θ₁ ≤ θ₂) ∨ (β₁ ≤ β₂ ∧ θ₁ = θ₂)) (z : ℝ) :
    eipldCDFReal α β₂ θ₂ z ≤ eipldCDFReal α β₁ θ₁ z := by
  obtain ⟨hβ₂, hθ₂⟩ := params_pos_of_cases hβ₁ hθ₁ hcases
  rw [← cdf_eipldMeasure_eq hα hβ₂ hθ₂ z, ← cdf_eipldMeasure_eq hα hβ₁ hθ₁ z]
  exact stochOrderLe_iff_cdf_le.mp (stochOrderLe_eipldMeasure hα hβ₁ hθ₁ hcases) z

/-- Pointwise hazard-rate inequality `h_Z(z) ≤ h_Y(z)` on `(0, ∞)` under the Theorem 4 parameter
conditions. -/
theorem eipldHazard_le_of_order (hα : 0 < α) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hcases : (β₁ = β₂ ∧ θ₁ ≤ θ₂) ∨ (β₁ ≤ β₂ ∧ θ₁ = θ₂)) (hz : 0 < z) :
    eipldHazard α β₂ θ₂ z ≤ eipldHazard α β₁ θ₁ z := by
  obtain ⟨hβ₂, hθ₂⟩ := params_pos_of_cases hβ₁ hθ₁ hcases
  let _ := isProbabilityMeasure_withDensity_eipldPDFReal hα hβ₁ hθ₁
  let _ := isProbabilityMeasure_withDensity_eipldPDFReal hα hβ₂ hθ₂
  rw [eipldHazard_eq_pdf_div_survivalFun hα hβ₂ hθ₂ z,
    eipldHazard_eq_pdf_div_survivalFun hα hβ₁ hθ₁ z,
    eipldMeasure_eq_withDensity_ofReal, eipldMeasure_eq_withDensity_ofReal]
  have hS1 : 0 < survivalFun
      (volume.withDensity fun y ↦ ENNReal.ofReal (eipldPDFReal α β₁ θ₁ y)) z := by
    rw [← eipldMeasure_eq_withDensity_ofReal, ← eipldSurvival_eq_survivalFun hα hβ₁ hθ₁ z]
    exact eipldSurvival_pos α β₁ θ₁ z
  have hS2 : 0 < survivalFun
      (volume.withDensity fun y ↦ ENNReal.ofReal (eipldPDFReal α β₂ θ₂ y)) z := by
    rw [← eipldMeasure_eq_withDensity_ofReal, ← eipldSurvival_eq_survivalFun hα hβ₂ hθ₂ z]
    exact eipldSurvival_pos α β₂ θ₂ z
  exact (eipld_likelihoodRatio_cases hα hβ₁ hθ₁ hcases).hazard_le_of_continuousAt
    (measurable_eipldPDFReal α β₁ θ₁) (measurable_eipldPDFReal α β₂ θ₂)
    ((continuousOn_eipldPDFReal α β₁ θ₁).continuousAt (Ioi_mem_nhds hz))
    ((continuousOn_eipldPDFReal α β₂ θ₂).continuousAt (Ioi_mem_nhds hz)) hS1 hS2

/-- For shape `1 < α`, the EIPLD law has finite first moment (`Integrable id (eipldMeasure α β θ)`).
-/
theorem integrable_id_eipldMeasure_of_one_lt (hα : 1 < α) (hβ : 0 < β) (hθ : 0 < θ) :
    Integrable id (eipldMeasure α β θ) := by
  rw [eipldMeasure_eq_withDensity_ofReal, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_eipldPDFReal α β θ).aemeasurable (ae_of_all _ (eipldPDFReal_nonneg α β θ))]
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hIic : IntegrableOn (fun z ↦ eipldPDFReal α β θ z * z) (Iic 0) :=
    (integrableOn_zero (μ := volume) (s := Iic 0)).congr_fun
      (fun z hz ↦ by simp [eipldPDFReal_of_nonpos hz]) measurableSet_Iic
  have hIoc : IntegrableOn (fun z ↦ eipldPDFReal α β θ z * z) (Ioc 0 1) := by
    refine (integrable_eipldPDFReal α β θ).integrableOn.mono'
      ((measurable_eipldPDFReal α β θ).mul measurable_id).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun z hz ↦ ?_)
    have hnn : 0 ≤ eipldPDFReal α β θ z * z :=
      mul_nonneg (eipldPDFReal_nonneg α β θ z) hz.1.le
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_of_le_one_right (eipldPDFReal_nonneg α β θ z) hz.2
  have hIoi1 : IntegrableOn (fun z ↦ eipldPDFReal α β θ z * z) (Ioi 1) := by
    set C : ℝ := (α * β ^ 2 * θ / (1 + β)) * 2 * max 1 ((2 : ℝ) ^ (θ - 1))
    refine ((integrableOn_Ioi_rpow_of_lt (neg_lt_neg hα) zero_lt_one).const_mul C).mono'
      ((measurable_eipldPDFReal α β θ).mul measurable_id).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun z (hz : 1 < z) ↦ ?_)
    have hz0 : 0 < z := zero_lt_one.trans hz
    have hza : 1 ≤ z ^ α := Real.one_le_rpow hz.le hα_pos.le
    have hzna : z ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hz.le (neg_nonpos.mpr hα_pos.le)
    have hA1 : 1 ≤ 1 + (β / (1 + β)) * z ^ (-α) := le_add_of_nonneg_right (by positivity)
    have hA2 : 1 + (β / (1 + β)) * z ^ (-α) ≤ 2 := by
      have hb1 : β / (1 + β) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hmul : (β / (1 + β)) * z ^ (-α) ≤ 1 :=
        (mul_le_of_le_one_left (Real.rpow_nonneg hz0.le _) hb1).trans hzna
      linarith
    have hApow : (1 + (β / (1 + β)) * z ^ (-α)) ^ (θ - 1) ≤ max 1 ((2 : ℝ) ^ (θ - 1)) := by
      rcases le_total (θ - 1) 0 with hθ1 | hθ1
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hA1 hθ1).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow (by positivity) hA2 hθ1).trans (le_max_right _ _)
    have hexp : Real.exp (-(θ * β) / z ^ α) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    have hfrac : ((1 + z ^ α) / z ^ (2 * α + 1)) * z ≤ 2 * z ^ (-α) := by
      have hz2a : z ^ (2 * α + 1) = z ^ α * z ^ α * z := by
        rw [Real.rpow_add hz0, Real.rpow_one, two_mul, Real.rpow_add hz0]
      have hza_ne : z ^ α ≠ 0 := (Real.rpow_pos_of_pos hz0 α).ne'
      rw [hz2a, Real.rpow_neg hz0.le]
      have hle2 : (1 + z ^ α) * z / (z ^ α * z ^ α * z) ≤
          (2 * z ^ α) * z / (z ^ α * z ^ α * z) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hz0.le) (by positivity)
      calc
        ((1 + z ^ α) / (z ^ α * z ^ α * z)) * z = (1 + z ^ α) * z / (z ^ α * z ^ α * z) := by
            ring
        _ ≤ (2 * z ^ α) * z / (z ^ α * z ^ α * z) := hle2
        _ = 2 * (z ^ α)⁻¹ := by field_simp
    have hnn : 0 ≤ eipldPDFReal α β θ z * z :=
      mul_nonneg (eipldPDFReal_nonneg α β θ z) hz0.le
    rw [Real.norm_of_nonneg hnn, eipldPDFReal_of_pos hα_pos hβ hθ hz0]
    dsimp only [C]
    calc
      (α * β ^ 2 * θ / (1 + β)) * ((1 + z ^ α) / z ^ (2 * α + 1)) *
          Real.exp (-(θ * β) / z ^ α) * (1 + (β / (1 + β)) * z ^ (-α)) ^ (θ - 1) * z
        = (α * β ^ 2 * θ / (1 + β)) * (((1 + z ^ α) / z ^ (2 * α + 1)) * z) *
            Real.exp (-(θ * β) / z ^ α) * (1 + (β / (1 + β)) * z ^ (-α)) ^ (θ - 1) := by ring
      _ ≤ (α * β ^ 2 * θ / (1 + β)) * (2 * z ^ (-α)) * 1 * max 1 ((2 : ℝ) ^ (θ - 1)) := by
            gcongr
      _ = (α * β ^ 2 * θ / (1 + β)) * 2 * max 1 ((2 : ℝ) ^ (θ - 1)) * z ^ (-α) := by ring
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  exact hIic.union (hIoc.union hIoi1)

/-- Mean residual life ordering `Y ≤_{mrl} Z` for EIPLD laws with finite mean (`1 < α`) under the
Theorem 4 parameter conditions. -/
theorem mrlOrderLe_eipldMeasure (hα : 1 < α) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hcases : (β₁ = β₂ ∧ θ₁ ≤ θ₂) ∨ (β₁ ≤ β₂ ∧ θ₁ = θ₂)) :
    MrlOrderLe (eipldMeasure α β₁ θ₁) (eipldMeasure α β₂ θ₂) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  obtain ⟨hβ₂, hθ₂⟩ := params_pos_of_cases hβ₁ hθ₁ hcases
  let _ := isProbabilityMeasure_withDensity_eipldPDFReal hα_pos hβ₁ hθ₁
  let _ := isProbabilityMeasure_withDensity_eipldPDFReal hα_pos hβ₂ hθ₂
  have h1_int := integrable_id_eipldMeasure_of_one_lt hα hβ₁ hθ₁
  have h2_int := integrable_id_eipldMeasure_of_one_lt hα hβ₂ hθ₂
  have h2_pos : 0 < survivalFun
      (volume.withDensity fun z ↦ ENNReal.ofReal (eipldPDFReal α β₂ θ₂ z)) 0 := by
    rw [← eipldMeasure_eq_withDensity_ofReal, ← eipldSurvival_eq_survivalFun hα_pos hβ₂ hθ₂ 0]
    exact eipldSurvival_pos α β₂ θ₂ 0
  rw [eipldMeasure_eq_withDensity_ofReal] at h1_int h2_int
  rw [eipldMeasure_eq_withDensity_ofReal, eipldMeasure_eq_withDensity_ofReal]
  exact (eipld_likelihoodRatio_cases hα_pos hβ₁ hθ₁ hcases).mrlOrderLe_withDensity
    (measurable_eipldPDFReal α β₁ θ₁) (measurable_eipldPDFReal α β₂ θ₂) h1_int h2_int h2_pos

/-- Pointwise mean residual life inequality `m_Y(z) ≤ m_Z(z)` on `[0, ∞)` for EIPLD laws with
finite mean (`1 < α`) under the Theorem 4 parameter conditions. -/
theorem meanResidualLife_eipldMeasure_le_of_order (hα : 1 < α) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hcases : (β₁ = β₂ ∧ θ₁ ≤ θ₂) ∨ (β₁ ≤ β₂ ∧ θ₁ = θ₂)) (hz : 0 ≤ z) :
    meanResidualLife (eipldMeasure α β₁ θ₁) z ≤ meanResidualLife (eipldMeasure α β₂ θ₂) z := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hSz : 0 < survivalFun (eipldMeasure α β₁ θ₁) z := by
    rw [← eipldSurvival_eq_survivalFun hα_pos hβ₁ hθ₁ z]
    exact eipldSurvival_pos α β₁ θ₁ z
  exact (mrlOrderLe_iff.mp (mrlOrderLe_eipldMeasure hα hβ₁ hθ₁ hcases) z hz hSz).2

/-! ### Section 8 discrepancy witnesses -/

/-- Counterexample to the omitted `α₁ = α₂` hypothesis in Theorem 4 (`eipldnew.tex` line 298):
with `β₁ = β₂ = 1` and `θ₁ = θ₂ = 1`, `eipldPDFReal 1 1 1` is not likelihood-ratio dominated by
`eipldPDFReal 2 1 1`. -/
theorem not_isLikelihoodRatioDominated_eipld_diff_alpha :
    ¬ IsLikelihoodRatioDominated (eipldPDFReal 1 1 1) (eipldPDFReal 2 1 1) := by
  intro hlr
  have h14 := hlr.mul_le_mul (by norm_num : (1 : ℝ) ≤ 4)
  rw [eipldPDFReal_of_pos one_pos one_pos one_pos (by norm_num : (0 : ℝ) < 4),
    eipldPDFReal_of_pos two_pos one_pos one_pos one_pos,
    eipldPDFReal_of_pos one_pos one_pos one_pos one_pos,
    eipldPDFReal_of_pos two_pos one_pos one_pos (by norm_num : (0 : ℝ) < 4)] at h14
  norm_num at h14
  have hlhs : 5 / 128 * Real.exp (-(1 / 4)) * (2 * Real.exp (-1)) =
      (5 / 64 : ℝ) * Real.exp (-5 / 4) := by
    rw [mul_assoc, mul_left_comm (Real.exp (-(1 / 4))), ← Real.exp_add]
    norm_num
    ring
  have hrhs : Real.exp (-1) * (17 / 1024 * Real.exp (-(1 / 16))) =
      (17 / 1024 : ℝ) * Real.exp (-17 / 16) := by
    rw [mul_left_comm, ← Real.exp_add]
    norm_num
  rw [hlhs, hrhs] at h14
  have hexp_split : Real.exp (-5 / 4 : ℝ) = Real.exp (-3 / 16) * Real.exp (-17 / 16) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hexp_split, ← mul_assoc] at h14
  have hle_exp : (5 / 64 : ℝ) * Real.exp (-3 / 16) ≤ 17 / 1024 :=
    le_of_mul_le_mul_right h14 (Real.exp_pos _)
  have hlin : (13 / 16 : ℝ) ≤ Real.exp (-3 / 16) := by
    linarith [Real.add_one_le_exp (-3 / 16 : ℝ)]
  nlinarith

/-- Explicit witness refuting the reversed mean-residual-life inequality `m_Z(z) ≤ m_Y(z)` printed
in `eipldnew.tex` line 282: at `(α, β, θ₁, θ₂) = (2, 1, 1, 2)`, we have both
`MrlOrderLe (eipldMeasure 2 1 1) (eipldMeasure 2 1 2)` and strictly
`meanResidualLife (eipldMeasure 2 1 1) 0 < meanResidualLife (eipldMeasure 2 1 2) 0`. -/
theorem meanResidualLife_strict_lt_eipld_case1 :
    MrlOrderLe (eipldMeasure 2 1 1) (eipldMeasure 2 1 2) ∧
      meanResidualLife (eipldMeasure 2 1 1) 0 < meanResidualLife (eipldMeasure 2 1 2) 0 := by
  have hmrl : MrlOrderLe (eipldMeasure 2 1 1) (eipldMeasure 2 1 2) :=
    mrlOrderLe_eipldMeasure one_lt_two one_pos one_pos (Or.inl ⟨rfl, by norm_num⟩)
  refine ⟨hmrl, ?_⟩
  let _ := isProbabilityMeasure_eipldMeasure two_pos one_pos one_pos
  let _ := isProbabilityMeasure_eipldMeasure two_pos one_pos two_pos
  have h1_int : IntegrableOn (survivalFun (eipldMeasure 2 1 1)) (Ioi 0) :=
    integrableOn_survivalFun_Ioi_zero
      (integrable_id_eipldMeasure_of_one_lt one_lt_two one_pos one_pos)
  have h2_int : IntegrableOn (survivalFun (eipldMeasure 2 1 2)) (Ioi 0) :=
    integrableOn_survivalFun_Ioi_zero
      (integrable_id_eipldMeasure_of_one_lt one_lt_two one_pos two_pos)
  have hst : StochOrderLe (eipldMeasure 2 1 1) (eipldMeasure 2 1 2) :=
    stochOrderLe_eipldMeasure two_pos one_pos one_pos (Or.inl ⟨rfl, by norm_num⟩)
  have hdiff_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun u ↦ survivalFun (eipldMeasure 2 1 2) u - survivalFun (eipldMeasure 2 1 1) u :=
    ae_of_all _ fun u ↦ sub_nonneg.mpr (stochOrderLe_iff.mp hst u)
  have hdiff_pos : 0 < ∫ u in Ioi (0 : ℝ),
      (survivalFun (eipldMeasure 2 1 2) u - survivalFun (eipldMeasure 2 1 1) u) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hdiff_nn (h2_int.sub h1_int)]
    have hsub : Ioi (0 : ℝ) ⊆
        Function.support (fun u ↦
          survivalFun (eipldMeasure 2 1 2) u - survivalFun (eipldMeasure 2 1 1) u) ∩ Ioi 0 := by
      intro u (hu : 0 < u)
      refine ⟨?_, hu⟩
      have hG_pos : 0 < ipldCDFReal 2 1 u := by
        rw [ipldCDFReal_of_pos two_pos one_pos hu]; positivity
      have hG_lt : ipldCDFReal 2 1 u < 1 := by
        rw [← eipldCDFReal_one]; exact eipldCDFReal_lt_one 2 1 1 u
      have hcdf_lt : eipldCDFReal 2 1 2 u < eipldCDFReal 2 1 1 u := by
        rw [eipldCDFReal_eq_ipldCDFReal_rpow 2 1 two_pos, eipldCDFReal_one]
        simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hG_pos hG_lt one_lt_two
      have hS_lt : survivalFun (eipldMeasure 2 1 1) u < survivalFun (eipldMeasure 2 1 2) u := by
        rw [← eipldSurvival_eq_survivalFun two_pos one_pos one_pos,
          ← eipldSurvival_eq_survivalFun two_pos one_pos two_pos,
          eipldSurvival_def, eipldSurvival_def]
        linarith
      exact Function.mem_support.mpr (sub_pos.mpr hS_lt).ne'
    have hvol : (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ)) := by simp
    exact hvol.trans_le (measure_mono hsub)
  have hIoi_lt : ∫ u in Ioi (0 : ℝ), survivalFun (eipldMeasure 2 1 1) u <
      ∫ u in Ioi (0 : ℝ), survivalFun (eipldMeasure 2 1 2) u := by
    rw [integral_sub h2_int h1_int, sub_pos] at hdiff_pos
    exact hdiff_pos
  have hS1_0 : survivalFun (eipldMeasure 2 1 1) 0 = 1 := by
    rw [← eipldSurvival_eq_survivalFun two_pos one_pos one_pos, eipldSurvival_of_nonpos le_rfl]
  have hS2_0 : survivalFun (eipldMeasure 2 1 2) 0 = 1 := by
    rw [← eipldSurvival_eq_survivalFun two_pos one_pos two_pos, eipldSurvival_of_nonpos le_rfl]
  rw [meanResidualLife_def, meanResidualLife_def, hS1_0, hS2_0, div_one, div_one]
  exact hIoi_lt

end Papers.arxiv_1808_07410
end
end
