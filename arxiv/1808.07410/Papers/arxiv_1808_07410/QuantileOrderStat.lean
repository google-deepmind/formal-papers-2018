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
public import PaperLib.Analysis.SpecialFunctions.LambertLower
public import TauCeti.Probability.Distributions.OrderStatistic.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.Binomial
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Quantile

/-!
# Quantile Function, Inverse-CDF Simulation, and Order Statistics of EIPLD

Formalization of Sections 5, 7, and the Section 11 inverse-CDF simulation theorem of Rameesa Jan,
T. R. Jan, and Peer Bilal Ahmad, *Exponentiated Inverse Power Lindley Distribution and its
Applications* (`arXiv:1808.07410v1`).

## Main declarations

- **Quantile function & simulation (Sections 5 and 11)**:
  - `Papers.arxiv_1808_07410.eipldQuantile`, `Papers.arxiv_1808_07410.eipldQuantile_def`,
    `Papers.arxiv_1808_07410.eipldQuantile_of_mem_Ioo`,
    `Papers.arxiv_1808_07410.eipldQuantile_pos`,
    `Papers.arxiv_1808_07410.eipldQuantile_strictMonoOn`,
    `Papers.arxiv_1808_07410.eipldQuantile_le_iff`,
    `Papers.arxiv_1808_07410.continuousOn_eipldQuantile`,
    `Papers.arxiv_1808_07410.measurable_eipldQuantile`.
  - `Papers.arxiv_1808_07410.eipldCDFReal_eipldQuantile` (Theorem 3, eq. (13)),
    `Papers.arxiv_1808_07410.eipldQuantile_eipldCDFReal`,
    `Papers.arxiv_1808_07410.quantile_eipldMeasure_eq`,
    `Papers.arxiv_1808_07410.eipldMedian_eq`.
  - `Papers.arxiv_1808_07410.hasLaw_eipldQuantile_uniformMeasure`,
    `Papers.arxiv_1808_07410.hasLaw_eipldQuantile_of_hasLaw_uniformMeasure` (Section 11 inverse-CDF
    simulation).
- **Order statistics (Section 7)**:
  - `Papers.arxiv_1808_07410.eipldOrderStatPDFReal`,
    `Papers.arxiv_1808_07410.eipldOrderStatPDFReal_def`,
    `Papers.arxiv_1808_07410.eipldOrderStatPDFReal_nonneg`,
    `Papers.arxiv_1808_07410.measurable_eipldOrderStatPDFReal`,
    `Papers.arxiv_1808_07410.eipldOrderStatPDF`,
    `Papers.arxiv_1808_07410.eipldOrderStatPDF_eq_ofReal`.
  - `Papers.arxiv_1808_07410.isFiniteMeasure_eipldMeasure`,
    `Papers.arxiv_1808_07410.hasDerivAt_cdf_orderStatistic_eipldMeasure`,
    `Papers.arxiv_1808_07410.integrable_eipldOrderStatPDFReal`,
    `Papers.arxiv_1808_07410.lintegral_eipldOrderStatPDF_eq_one`,
    `Papers.arxiv_1808_07410.isProbabilityMeasure_withDensity_eipldOrderStatPDF`,
    `Papers.arxiv_1808_07410.map_orderStatistic_pi_eipldMeasure_eq_withDensity`,
    `Papers.arxiv_1808_07410.hasLaw_orderStatistic_iid_eipldMeasure`,
    `Papers.arxiv_1808_07410.hasPDF_orderStatistic_iid_eipldMeasure`,
    `Papers.arxiv_1808_07410.pdf_orderStatistic_iid_eipldMeasure`.
  - `Papers.arxiv_1808_07410.eipldOrderStatPDFReal_eq_binomial_sum`,
    `Papers.arxiv_1808_07410.eipldOrderStatPDFReal_nat_succ_eq_double_sum`,
    `Papers.arxiv_1808_07410.eipldOrderStatPDFReal_paper_formula_ne`.

## Source correspondence

- Section 5 (`eipldnew.tex` lines 202--235): Theorem 3 (`eipldCDFReal_eipldQuantile`),
  quantile function (`eipldQuantile`, lines 205 and 229), and median (`eipldMedian_eq`, line 233).
- Section 7 (`eipldnew.tex` lines 259--274): `k`-th order statistic PDF (`eipldOrderStatPDFReal`,
  line 264, using 0-based `k : Fin n` for `(k + 1)`-th order statistic), finite `i`-sum expansion
  (`eipldOrderStatPDFReal_eq_binomial_sum`, line 269), and repaired positive-integer-`θ` double sum
  (`eipldOrderStatPDFReal_nat_succ_eq_double_sum`, lines 270--273).
- Section 11 (`eipldnew.tex` lines 433--434): inverse-CDF simulation
  (`hasLaw_eipldQuantile_uniformMeasure`).

## Formalization notes

- Section 5 (`eipldnew.tex` lines 215, 223): line 215 writes "Multiplying (13) both sides by
  `e^{-1-\beta}`" omitting taking the `θ`-th root and multiplying by `-(1 + β)`; line 223 prints
  `-u(1 + β)e^{1 + β}` in prose while line 225 displays `-u^{1/θ} e^{-(1 + β)} (1 + β)`.
- Section 7 (`eipldnew.tex` lines 269--273):
  1. Line 269 duplicates `g_θ(z)` both in the prefactor and inside the sum, and writes infinite
     sums `∑_{i=0}^∞` / `∑_{j=0}^∞` even though the binomial expansion of `(1 - G(z))^{n - k}`
     terminates at `i = n - k` (and for positive integer `θ` the inner sum terminates at
     `j = θ(i + k) - 1`).
  2. Lines 270--273 omit the factor `(i + k)` in the exponential `exp(-θβ / z^α)` (which should be
     `exp(-θ(i + k)β / z^α)`, i.e. `i + (k : ℕ) + 1` in 0-based indexing), and lines 272--273 move
     `β^{j+2} / (1 + β)^{j+1}` outside `∑_j`. `eipldOrderStatPDFReal_paper_formula_ne` records a
     concrete discrepancy at `(α, β, θ, n, k, z) = (1, 1, 1, 2, 1, 1)`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_1808_07410

variable {α β θ u x z : ℝ}

/-! ### Private analytic and measure-theoretic helpers -/

private lemma isProbabilityMeasure_and_cdf_of_hasDerivAt_Ioi {F f : ℝ → ℝ}
    (hF_nonpos : ∀ x ≤ 0, F x = 0) (hf_nonpos : ∀ x ≤ 0, f x = 0) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hF_cont0 : ContinuousWithinAt F (Ici 0) 0)
    (hF_deriv : ∀ x ∈ Ioi 0, HasDerivAt F (f x) x) (hF_top : Tendsto F atTop (𝓝 1)) :
    ∫ x in Ioi 0, f x = 1 ∧ Integrable f ∧ ∫⁻ x, ENNReal.ofReal (f x) = 1 ∧
      IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ∧
      ∀ x, cdf (volume.withDensity fun t ↦ ENNReal.ofReal (f t)) x = F x := by
  have hIntIoi := integrableOn_Ioi_deriv_of_nonneg hF_cont0 hF_deriv (fun x _ ↦ hf_nonneg x) hF_top
  have hIntEqOne : ∫ x in Ioi 0, f x = 1 := by
    simpa [hF_nonpos 0 le_rfl] using
      integral_Ioi_of_hasDerivAt_of_nonneg hF_cont0 hF_deriv (fun x _ ↦ hf_nonneg x) hF_top
  have hInt : Integrable f := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact ((integrableOn_zero (μ := volume) (s := Iic 0)).congr_fun
      (fun x hx ↦ (hf_nonpos x hx).symm) measurableSet_Iic).union hIntIoi
  have hLint : ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hf_nonneg),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx ↦ hf_nonpos x (not_lt.mp (mem_Ioi.not.mp hx))), hIntEqOne, ENNReal.ofReal_one]
  have hProb : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hLint]⟩
  refine ⟨hIntEqOne, hInt, hLint, hProb, fun x ↦ ?_⟩
  rw [cdf_eq_real, TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hf_nonneg)
    measurableSet_Iic hInt.integrableOn.aestronglyMeasurable.aemeasurable]
  rcases le_or_gt x 0 with hx | hx
  · rw [hF_nonpos x hx]
    exact integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Iic).mono
      fun t ht ↦ hf_nonpos t (ht.trans hx))
  · have heq : ∫ t in Iic x, f t = ∫ t in Ioc 0 x, f t := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by
        rcases le_or_gt t 0 with ht | ht <;> by_cases htx : t ≤ x <;>
          simp [htx, ht, ht.not_gt, hf_nonpos])
    have hcont : ContinuousOn F (Icc 0 x) := fun t ht ↦ ht.1.eq_or_lt.elim
      (fun h ↦ h ▸ hF_cont0.mono Icc_subset_Ici_self)
      fun ht0 ↦ (hF_deriv t ht0).continuousAt.continuousWithinAt
    rw [heq, ← intervalIntegral.integral_of_le hx.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hcont
        (fun t ht ↦ hF_deriv t ht.1) hInt.intervalIntegrable, hF_nonpos 0 le_rfl, sub_zero]

/-! ### Section 5 & Section 11: Quantile Function and Inverse-CDF Simulation -/

/-- Real-valued quantile function of the EIPLD (Theorem 3, eq. (13); `0` outside valid positive
parameters `(α, β, θ)` or outside `u ∈ (0, 1)`). -/
def eipldQuantile (α β θ u : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < θ ∧ 0 < u ∧ u < 1 then
    (-1 - β⁻¹ - β⁻¹ *
      Real.lambertWLower (-u ^ θ⁻¹ * (1 + β) * Real.exp (-(1 + β)))) ^ (-α⁻¹)
  else 0

/-- Definitional expansion of `eipldQuantile`. -/
theorem eipldQuantile_def (α β θ u : ℝ) : eipldQuantile α β θ u =
    if 0 < α ∧ 0 < β ∧ 0 < θ ∧ 0 < u ∧ u < 1 then
      (-1 - β⁻¹ - β⁻¹ *
        Real.lambertWLower (-u ^ θ⁻¹ * (1 + β) * Real.exp (-(1 + β)))) ^ (-α⁻¹)
    else 0 := by rfl

/-- Evaluation of `eipldQuantile` at valid positive parameters and interior level `u ∈ (0, 1)`. -/
@[simp] theorem eipldQuantile_of_mem_Ioo (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ)
    (hu : u ∈ Ioo 0 1) :
    eipldQuantile α β θ u =
      (-1 - β⁻¹ - β⁻¹ *
        Real.lambertWLower (-u ^ θ⁻¹ * (1 + β) * Real.exp (-(1 + β)))) ^ (-α⁻¹) := by
  rw [eipldQuantile_def, ite_eq_left ⟨hα, hβ, hθ, hu.1, hu.2⟩]

/-- `eipldQuantile` vanishes outside the open unit interval `(0, 1)`. -/
@[simp] theorem eipldQuantile_of_not_mem_Ioo (hu : u ∉ Ioo 0 1) (α β θ : ℝ) :
    eipldQuantile α β θ u = 0 := by
  rw [eipldQuantile_def, ite_eq_right fun h ↦ hu ⟨h.2.2.2.1, h.2.2.2.2⟩]

/-- `eipldQuantile` vanishes at nonpositive levels. -/
theorem eipldQuantile_of_nonpos (hu : u ≤ 0) (α β θ : ℝ) :
    eipldQuantile α β θ u = 0 :=
  eipldQuantile_of_not_mem_Ioo (fun h ↦ hu.not_gt h.1) α β θ

/-- `eipldQuantile` vanishes at levels greater than or equal to `1`. -/
theorem eipldQuantile_of_one_le (hu : 1 ≤ u) (α β θ : ℝ) :
    eipldQuantile α β θ u = 0 :=
  eipldQuantile_of_not_mem_Ioo (fun h ↦ hu.not_gt h.2) α β θ

/-- `eipldQuantile` vanishes when any distribution parameter is nonpositive. -/
@[simp] theorem eipldQuantile_of_not_valid (h : ¬ (0 < α ∧ 0 < β ∧ 0 < θ)) (u : ℝ) :
    eipldQuantile α β θ u = 0 := by
  rw [eipldQuantile_def, ite_eq_right fun hu ↦ h ⟨hu.1, hu.2.1, hu.2.2.1⟩]

private lemma lambertArg_lt_mul_exp (hβ : 0 < β) (hθ : 0 < θ) (hu : u ∈ Ioo 0 1) :
    u ^ θ⁻¹ * (1 + β) * Real.exp (-(1 + β)) < (1 + β) * Real.exp (-(1 + β)) := by
  have hur : u ^ θ⁻¹ < 1 := Real.rpow_lt_one hu.1.le hu.2 (inv_pos.mpr hθ)
  have hpos : 0 < (1 + β) * Real.exp (-(1 + β)) := by positivity
  simpa only [mul_assoc, one_mul] using mul_lt_mul_of_pos_right hur hpos

private lemma mul_exp_neg_lt_exp_neg_one (hβ : 0 < β) :
    (1 + β) * Real.exp (-(1 + β)) < Real.exp (-1) := by
  have hexp : 1 + β < Real.exp β := by linarith [Real.add_one_lt_exp hβ.ne']
  calc (1 + β) * Real.exp (-(1 + β))
      < Real.exp β * Real.exp (-(1 + β)) := mul_lt_mul_of_pos_right hexp (Real.exp_pos _)
    _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring

private lemma neg_lambertArg_mem_Ioo (hβ : 0 < β) (hθ : 0 < θ) (hu : u ∈ Ioo 0 1) :
    -u ^ θ⁻¹ * (1 + β) * Real.exp (-(1 + β)) ∈ Ioo (-Real.exp (-1)) 0 := by
  have h1 : u ^ θ⁻¹ * (1 + β) * Real.exp (-(1 + β)) < Real.exp (-1) :=
    (lambertArg_lt_mul_exp hβ hθ hu).trans (mul_exp_neg_lt_exp_neg_one hβ)
  have h2 : 0 < u ^ θ⁻¹ * (1 + β) * Real.exp (-(1 + β)) := by
    have := hu.1; positivity
  refine ⟨?_, ?_⟩ <;> linarith

private lemma lambertWLower_neg_lambertArg_lt (hβ : 0 < β) (hθ : 0 < θ) (hu : u ∈ Ioo 0 1) :
    Real.lambertWLower (-u ^ θ⁻¹ * (1 + β) * Real.exp (-(1 + β))) < -(1 + β) := by
  have hmem : -u ^ θ⁻¹ * (1 + β) * Real.exp (-(1 + β)) ∈ Ico (-Real.exp (-1)) 0 := by
    have hm := neg_lambertArg_mem_Ioo hβ hθ hu
    exact ⟨hm.1.le, hm.2⟩
  rw [Real.lambertWLower_lt_iff hmem (by linarith : -(1 + β) ≤ -1)]
  linarith [lambertArg_lt_mul_exp hβ hθ hu]

private lemma eipldQuantile_base_pos (hβ : 0 < β) (hθ : 0 < θ) (hu : u ∈ Ioo 0 1) :
    0 < -1 - β⁻¹ - β⁻¹ * Real.lambertWLower (-u ^ θ⁻¹ * (1 + β) * Real.exp (-(1 + β))) := by
  have hlt := lambertWLower_neg_lambertArg_lt hβ hθ hu
  have hid : -1 - β⁻¹ - β⁻¹ * Real.lambertWLower (-u ^ θ⁻¹ * (1 + β) * Real.exp (-(1 + β))) =
      β⁻¹ * (-(1 + β) - Real.lambertWLower (-u ^ θ⁻¹ * (1 + β) * Real.exp (-(1 + β)))) := by
    field_simp [hβ.ne']; ring
  rw [hid]
  exact mul_pos (inv_pos.mpr hβ) (sub_pos.mpr hlt)

/-- Strict positivity of `eipldQuantile` at valid parameters and `u ∈ (0, 1)`. -/
theorem eipldQuantile_pos (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hu : u ∈ Ioo 0 1) :
    0 < eipldQuantile α β θ u := by
  rw [eipldQuantile_of_mem_Ioo hα hβ hθ hu]
  exact Real.rpow_pos_of_pos (eipldQuantile_base_pos hβ hθ hu) _

/-- Nonnegativity of `eipldQuantile` everywhere. -/
theorem eipldQuantile_nonneg (α β θ u : ℝ) : 0 ≤ eipldQuantile α β θ u := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < θ ∧ u ∈ Ioo 0 1
  · exact (eipldQuantile_pos h.1 h.2.1 h.2.2.1 h.2.2.2).le
  · rw [eipldQuantile_def, ite_eq_right fun hu ↦ h ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1,
      hu.2.2.2.2⟩]

/-- Theorem 3 (eq. (13)): `eipldQuantile` is a right inverse of `eipldCDFReal` on `(0, 1)`. -/
theorem eipldCDFReal_eipldQuantile (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ)
    (hu : u ∈ Ioo 0 1) :
    eipldCDFReal α β θ (eipldQuantile α β θ u) = u := by
  set c : ℝ := u ^ θ⁻¹ * (1 + β) * Real.exp (-(1 + β))
  set W : ℝ := Real.lambertWLower (-c)
  set B : ℝ := -1 - β⁻¹ - β⁻¹ * W
  have hnegc : -c = -u ^ θ⁻¹ * (1 + β) * Real.exp (-(1 + β)) := by dsimp only [c]; ring
  have hB : 0 < B := by
    simpa only [W, B, hnegc] using eipldQuantile_base_pos hβ hθ hu
  have hq : eipldQuantile α β θ u = B ^ (-α⁻¹) := by
    simpa only [W, B, hnegc] using eipldQuantile_of_mem_Ioo hα hβ hθ hu
  have hqpos : 0 < eipldQuantile α β θ u := eipldQuantile_pos hα hβ hθ hu
  have hqpow_neg : (eipldQuantile α β θ u) ^ (-α) = B := by
    rw [hq, ← Real.rpow_mul hB.le, neg_mul_neg, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  have hqpow : (eipldQuantile α β θ u) ^ α = B⁻¹ := by
    rw [hq, ← Real.rpow_mul hB.le, neg_mul, inv_mul_cancel₀ hα.ne', Real.rpow_neg_one]
  have hW_mem : -c ∈ Ico (-Real.exp (-1)) 0 := by
    have hm := neg_lambertArg_mem_Ioo hβ hθ hu
    rw [hnegc]
    exact ⟨hm.1.le, hm.2⟩
  have hW_eq : W * Real.exp W = -c := Real.lambertWLower_mul_exp hW_mem
  have h1β : 1 + β ≠ 0 := by linarith
  have hlin : 1 + (β / (1 + β)) * B = -W / (1 + β) := by
    dsimp only [B]; field_simp [hβ.ne']; ring
  have hexp_arg : -β / B⁻¹ = 1 + β + W := by
    dsimp only [B]; field_simp [hβ.ne']; ring
  have hcore : (-W / (1 + β)) * Real.exp (1 + β + W) = u ^ θ⁻¹ := by
    calc (-W / (1 + β)) * Real.exp (1 + β + W)
        = -(W * Real.exp W) * Real.exp (1 + β) / (1 + β) := by
            rw [Real.exp_add]; ring
      _ = c * Real.exp (1 + β) / (1 + β) := by rw [hW_eq, neg_neg]
      _ = u ^ θ⁻¹ * ((1 + β) / (1 + β)) * (Real.exp (-(1 + β)) * Real.exp (1 + β)) := by
            dsimp only [c]; ring
      _ = u ^ θ⁻¹ := by
            rw [div_self h1β, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, mul_one]
  rw [eipldCDFReal_of_pos hα hβ hθ hqpos, hqpow_neg, hqpow, hlin, hexp_arg, hcore,
    ← Real.rpow_mul hu.1.le, inv_mul_cancel₀ hθ.ne', Real.rpow_one]

/-- `eipldQuantile` is a left inverse of `eipldCDFReal` on `(0, ∞)`. -/
theorem eipldQuantile_eipldCDFReal (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : 0 < z) :
    eipldQuantile α β θ (eipldCDFReal α β θ z) = z := by
  have hu : eipldCDFReal α β θ z ∈ Ioo 0 1 :=
    ⟨eipldCDFReal_pos hα hβ hθ hz, eipldCDFReal_lt_one α β θ z⟩
  exact (strictMonoOn_eipldCDFReal hα hβ hθ).injOn
    (eipldQuantile_pos hα hβ hθ hu).le hz.le
    (eipldCDFReal_eipldQuantile hα hβ hθ hu)

/-- `eipldQuantile` is strictly increasing on `(0, 1)` at valid positive parameters. -/
theorem eipldQuantile_strictMonoOn (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) :
    StrictMonoOn (eipldQuantile α β θ) (Ioo 0 1) := by
  intro u hu v hv huv
  refine lt_of_not_ge fun hle ↦ ?_
  have hcdf := (strictMonoOn_eipldCDFReal hα hβ hθ).monotoneOn
    (eipldQuantile_pos hα hβ hθ hv).le (eipldQuantile_pos hα hβ hθ hu).le hle
  rw [eipldCDFReal_eipldQuantile hα hβ hθ hv, eipldCDFReal_eipldQuantile hα hβ hθ hu] at hcdf
  exact huv.not_ge hcdf

/-- Galois characterization of `eipldQuantile` against `eipldCDFReal` on `(0, 1)`. -/
theorem eipldQuantile_le_iff (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hu : u ∈ Ioo 0 1) :
    eipldQuantile α β θ u ≤ x ↔ u ≤ eipldCDFReal α β θ x := by
  constructor
  · intro h
    have hq := eipldQuantile_pos hα hβ hθ hu
    have hmono := (strictMonoOn_eipldCDFReal hα hβ hθ).monotoneOn hq.le (hq.le.trans h) h
    rwa [eipldCDFReal_eipldQuantile hα hβ hθ hu] at hmono
  · intro h
    have hx : 0 < x := by
      by_contra! hx0
      rw [eipldCDFReal_of_nonpos hx0] at h
      exact hu.1.not_ge h
    refine le_of_not_gt fun hlt ↦ ?_
    have hmono := strictMonoOn_eipldCDFReal hα hβ hθ hx.le (eipldQuantile_pos hα hβ hθ hu).le hlt
    rw [eipldCDFReal_eipldQuantile hα hβ hθ hu] at hmono
    exact hmono.not_ge h

/-- Strict Galois characterization of `eipldQuantile` against `eipldCDFReal` on `(0, 1)`. -/
theorem lt_eipldQuantile_iff (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hu : u ∈ Ioo 0 1) :
    x < eipldQuantile α β θ u ↔ eipldCDFReal α β θ x < u := by
  simpa only [not_le] using (eipldQuantile_le_iff hα hβ hθ hu).not

/-- Continuity of `eipldQuantile α β θ` on `(0, 1)` at valid positive parameters. -/
theorem continuousOn_eipldQuantile (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) :
    ContinuousOn (eipldQuantile α β θ) (Ioo 0 1) := by
  let arg : ℝ → ℝ := fun v ↦ -v ^ θ⁻¹ * (1 + β) * Real.exp (-(1 + β))
  have harg_cont : ContinuousOn arg (Ioo 0 1) := fun v hv ↦ by
    have hv0 : v ≠ 0 := hv.1.ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact Or.inl hv0))
  have harg_maps : MapsTo arg (Ioo 0 1) (Ico (-Real.exp (-1)) 0) := fun v hv ↦ by
    have hm := neg_lambertArg_mem_Ioo hβ hθ hv
    exact ⟨hm.1.le, hm.2⟩
  have hW_cont : ContinuousOn (fun v ↦ Real.lambertWLower (arg v)) (Ioo 0 1) :=
    Real.continuousOn_lambertWLower.comp harg_cont harg_maps
  have hbase_cont : ContinuousOn (fun v ↦ -1 - β⁻¹ - β⁻¹ * Real.lambertWLower (arg v))
      (Ioo 0 1) :=
    continuousOn_const.sub (continuousOn_const.mul hW_cont)
  have hpow_cont : ContinuousOn
      (fun v ↦ (-1 - β⁻¹ - β⁻¹ * Real.lambertWLower (arg v)) ^ (-α⁻¹)) (Ioo 0 1) :=
    hbase_cont.rpow_const fun v hv ↦ Or.inl (eipldQuantile_base_pos hβ hθ hv).ne'
  exact hpow_cont.congr fun v hv ↦ eipldQuantile_of_mem_Ioo hα hβ hθ hv

/-- Borel measurability of `eipldQuantile α β θ`. -/
@[fun_prop] theorem measurable_eipldQuantile (α β θ : ℝ) : Measurable (eipldQuantile α β θ) := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < θ
  · have hp := (continuousOn_eipldQuantile h.1 h.2.1 h.2.2).measurable_piecewise
      (g := fun _ : ℝ ↦ 0) continuousOn_const measurableSet_Ioo
    convert hp using 1
    funext v
    by_cases hv : v ∈ Ioo 0 1
    · simp [hv]
    · simp only [Set.piecewise, hv, ↓reduceIte, eipldQuantile_of_not_mem_Ioo hv]
  · rw [show eipldQuantile α β θ = 0 from funext fun v ↦ eipldQuantile_of_not_valid h v]
    exact measurable_const

/-- The measure-theoretic quantile of `eipldMeasure α β θ` agrees with `eipldQuantile α β θ`
on `(0, 1)`. -/
theorem quantile_eipldMeasure_eq (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hu : u ∈ Ioo 0 1) :
    (eipldMeasure α β θ).quantile u = eipldQuantile α β θ u := by
  have _ := isProbabilityMeasure_eipldMeasure hα hβ hθ
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff _ hu.1 hu.2, cdf_eipldMeasure_eq hα hβ hθ,
      eipldCDFReal_eipldQuantile hα hβ hθ hu]
  · rw [eipldQuantile_le_iff hα hβ hθ hu, ← cdf_eipldMeasure_eq hα hβ hθ]
    exact (eipldMeasure α β θ).le_cdf_quantile hu.2

/-- Closed-form median of the EIPLD (Section 5, line 233). -/
theorem eipldMedian_eq (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) :
    (eipldMeasure α β θ).quantile (1 / 2) =
      (-1 - β⁻¹ - β⁻¹ * Real.lambertWLower
        (-(1 / 2 : ℝ) ^ θ⁻¹ * (1 + β) * Real.exp (-(1 + β)))) ^ (-α⁻¹) := by
  rw [quantile_eipldMeasure_eq hα hβ hθ (by norm_num),
    eipldQuantile_of_mem_Ioo hα hβ hθ (by norm_num)]

/-- Section 11 inverse-CDF simulation: pushing `uniformMeasure 0 1` forward under `eipldQuantile`
yields `eipldMeasure`. -/
theorem hasLaw_eipldQuantile_uniformMeasure (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) :
    HasLaw (eipldQuantile α β θ) (eipldMeasure α β θ) (TauCeti.Probability.uniformMeasure 0 1) := by
  have _ := isProbabilityMeasure_eipldMeasure hα hβ hθ
  refine ⟨(measurable_eipldQuantile α β θ).aemeasurable, ?_⟩
  have hunif : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul]
    norm_num
    exact MeasureTheory.restrict_Ioo_eq_restrict_Ioc.symm
  have hcongr : eipldQuantile α β θ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (eipldMeasure α β θ).quantile := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact (quantile_eipldMeasure_eq hα hβ hθ hv).symm
  rw [hunif, Measure.map_congr hcongr, (eipldMeasure α β θ).map_quantile_volume_Ioo]

/-- Random-variable form of Section 11 inverse-CDF simulation: transforming a standard uniform
random variable `U` by `eipldQuantile α β θ` produces an EIPLD random variable. -/
theorem hasLaw_eipldQuantile_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ eipldQuantile α β θ (U ω)) (eipldMeasure α β θ) P :=
  (hasLaw_eipldQuantile_uniformMeasure hα hβ hθ).fun_comp hU

/-! ### Section 7: Distribution of Order Statistics -/

/-- Every EIPLD measure is a finite measure (probability measure on valid parameters, zero
otherwise). -/
instance isFiniteMeasure_eipldMeasure (α β θ : ℝ) : IsFiniteMeasure (eipldMeasure α β θ) := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < θ
  · have _ := isProbabilityMeasure_eipldMeasure h.1 h.2.1 h.2.2
    infer_instance
  · rw [eipldMeasure_of_not_valid h]
    infer_instance

/-- Real-valued PDF of the `(k + 1)`-th order statistic (`k : Fin n`, 0-indexed) of an i.i.d.
sample of size `n` from `eipldMeasure α β θ` (line 264). -/
def eipldOrderStatPDFReal (α β θ : ℝ) (n : ℕ) (k : Fin n) (z : ℝ) : ℝ :=
  ((n.factorial : ℝ) / ((k : ℕ).factorial * (n - 1 - (k : ℕ)).factorial)) *
    (eipldCDFReal α β θ z) ^ (k : ℕ) *
    (1 - eipldCDFReal α β θ z) ^ (n - 1 - (k : ℕ)) *
    eipldPDFReal α β θ z

/-- Definitional expansion of `eipldOrderStatPDFReal`. -/
theorem eipldOrderStatPDFReal_def (α β θ : ℝ) (n : ℕ) (k : Fin n) (z : ℝ) :
    eipldOrderStatPDFReal α β θ n k z =
      ((n.factorial : ℝ) / ((k : ℕ).factorial * (n - 1 - (k : ℕ)).factorial)) *
        (eipldCDFReal α β θ z) ^ (k : ℕ) *
        (1 - eipldCDFReal α β θ z) ^ (n - 1 - (k : ℕ)) *
        eipldPDFReal α β θ z := by rfl

/-- `eipldOrderStatPDFReal` vanishes on the nonpositive half-line. -/
@[simp] theorem eipldOrderStatPDFReal_of_nonpos (hz : z ≤ 0) (α β θ : ℝ) (n : ℕ) (k : Fin n) :
    eipldOrderStatPDFReal α β θ n k z = 0 := by
  rw [eipldOrderStatPDFReal_def, eipldPDFReal_of_nonpos hz, mul_zero]

/-- `eipldOrderStatPDFReal` vanishes when any parameter is nonpositive. -/
@[simp] theorem eipldOrderStatPDFReal_of_not_valid (h : ¬ (0 < α ∧ 0 < β ∧ 0 < θ))
    (n : ℕ) (k : Fin n) (z : ℝ) :
    eipldOrderStatPDFReal α β θ n k z = 0 := by
  rw [eipldOrderStatPDFReal_def, eipldPDFReal_of_not_valid h, mul_zero]

/-- Nonnegativity of `eipldOrderStatPDFReal` everywhere. -/
theorem eipldOrderStatPDFReal_nonneg (α β θ : ℝ) (n : ℕ) (k : Fin n) (z : ℝ) :
    0 ≤ eipldOrderStatPDFReal α β θ n k z := by
  rw [eipldOrderStatPDFReal_def]
  have hG0 : 0 ≤ eipldCDFReal α β θ z := eipldCDFReal_nonneg α β θ z
  have hG1 : 0 ≤ 1 - eipldCDFReal α β θ z := sub_nonneg.mpr (eipldCDFReal_lt_one α β θ z).le
  have hg : 0 ≤ eipldPDFReal α β θ z := eipldPDFReal_nonneg α β θ z
  positivity

/-- Strict positivity of `eipldOrderStatPDFReal` at valid positive parameters and positive point. -/
theorem eipldOrderStatPDFReal_pos (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ)
    (n : ℕ) (k : Fin n) (hz : 0 < z) :
    0 < eipldOrderStatPDFReal α β θ n k z := by
  rw [eipldOrderStatPDFReal_def]
  have hn : 0 < (n.factorial : ℝ) := by positivity
  have hk : 0 < ((k : ℕ).factorial : ℝ) := by positivity
  have hnk : 0 < ((n - 1 - (k : ℕ)).factorial : ℝ) := by positivity
  have hG0 : 0 < eipldCDFReal α β θ z := eipldCDFReal_pos hα hβ hθ hz
  have hG1 : 0 < 1 - eipldCDFReal α β θ z := sub_pos.mpr (eipldCDFReal_lt_one α β θ z)
  have hg : 0 < eipldPDFReal α β θ z := eipldPDFReal_pos hα hβ hθ hz
  positivity

/-- Borel measurability of `eipldOrderStatPDFReal α β θ n k`. -/
@[fun_prop] theorem measurable_eipldOrderStatPDFReal (α β θ : ℝ) (n : ℕ) (k : Fin n) :
    Measurable (eipldOrderStatPDFReal α β θ n k) := by
  unfold eipldOrderStatPDFReal
  fun_prop

/-- The `ℝ≥0∞`-valued order-statistic probability density function. -/
def eipldOrderStatPDF (α β θ : ℝ) (n : ℕ) (k : Fin n) (z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (eipldOrderStatPDFReal α β θ n k z)

/-- Definitional expansion of `eipldOrderStatPDF`. -/
@[simp] theorem eipldOrderStatPDF_eq_ofReal (α β θ : ℝ) (n : ℕ) (k : Fin n) (z : ℝ) :
    eipldOrderStatPDF α β θ n k z = ENNReal.ofReal (eipldOrderStatPDFReal α β θ n k z) := by rfl

/-- Borel measurability of `eipldOrderStatPDF α β θ n k`. -/
@[fun_prop] theorem measurable_eipldOrderStatPDF (α β θ : ℝ) (n : ℕ) (k : Fin n) :
    Measurable (eipldOrderStatPDF α β θ n k) :=
  (measurable_eipldOrderStatPDFReal α β θ n k).ennreal_ofReal

private lemma beta_orderStat_eq (n : ℕ) (k : Fin n) :
    beta ((k : ℝ) + 1) ((n : ℝ) - k) =
      ((k : ℕ).factorial * (n - 1 - (k : ℕ)).factorial : ℝ) / n.factorial := by
  have hk_lt : (k : ℕ) < n := k.isLt
  have hnk_sub : (n : ℝ) - k = ((n - 1 - (k : ℕ) : ℕ) : ℝ) + 1 := by
    have hnat : n - 1 - (k : ℕ) + 1 + (k : ℕ) = n := by omega
    have hreal : ((n - 1 - (k : ℕ) : ℕ) : ℝ) + 1 + (k : ℝ) = n := by exact_mod_cast hnat
    linarith
  have hsum : ((k : ℝ) + 1) + ((n : ℝ) - k) = (n : ℝ) + 1 := by ring
  rw [beta, hsum, hnk_sub, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial]

/-- Derivative of the CDF of the `(k + 1)`-th order statistic of an i.i.d. EIPLD sample on `(0, ∞)`.
-/
theorem hasDerivAt_cdf_orderStatistic_eipldMeasure (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ)
    {n : ℕ} (k : Fin n) (hz : 0 < z) :
    HasDerivAt
      (cdf ((Measure.pi fun _ : Fin n ↦ eipldMeasure α β θ).map (TauCeti.orderStatistic k)))
      (eipldOrderStatPDFReal α β θ n k z) z := by
  have _ := isProbabilityMeasure_eipldMeasure hα hβ hθ
  have hfun :
      cdf ((Measure.pi fun _ : Fin n ↦ eipldMeasure α β θ).map (TauCeti.orderStatistic k)) =
        fun t ↦ TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k)
          (eipldCDFReal α β θ t) := by
    ext t
    rw [TauCeti.Probability.cdf_map_orderStatistic_pi_eq_regularizedIncompleteBeta,
      cdf_eipldMeasure_eq hα hβ hθ]
  rw [hfun]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast k.isLt)
  have houter := TauCeti.hasDerivAt_regularizedIncompleteBeta hk_pos hnk_pos
    (eipldCDFReal_pos hα hβ hθ hz) (eipldCDFReal_lt_one α β θ z)
  refine (houter.comp z (hasDerivAt_eipldCDFReal hα hβ hθ hz)).congr_deriv ?_
  have hk_exp : ((k : ℝ) + 1) - 1 = ((k : ℕ) : ℝ) := by ring
  have hnk_exp : ((n : ℝ) - k) - 1 = ((n - 1 - (k : ℕ) : ℕ) : ℝ) := by
    have hk_le : (k : ℕ) + 1 ≤ n := k.isLt
    have hnat : n - 1 - (k : ℕ) + (k : ℕ) + 1 = n := by omega
    have hreal : ((n - 1 - (k : ℕ) : ℕ) : ℝ) + (k : ℝ) + 1 = n := by exact_mod_cast hnat
    linarith
  rw [hk_exp, hnk_exp, Real.rpow_natCast, Real.rpow_natCast, beta_orderStat_eq n k,
    eipldOrderStatPDFReal_def]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hk : ((k : ℕ).factorial : ℝ) ≠ 0 := by positivity
  have hnk : ((n - 1 - (k : ℕ)).factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma orderStat_withDensity_bundle (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ)
    {n : ℕ} (k : Fin n) :
    Integrable (eipldOrderStatPDFReal α β θ n k) ∧
      ∫⁻ z, eipldOrderStatPDF α β θ n k z = 1 ∧
      IsProbabilityMeasure (volume.withDensity (eipldOrderStatPDF α β θ n k)) ∧
      ∀ z, cdf (volume.withDensity (eipldOrderStatPDF α β θ n k)) z =
        cdf ((Measure.pi fun _ : Fin n ↦ eipldMeasure α β θ).map (TauCeti.orderStatistic k)) z := by
  have _ := isProbabilityMeasure_eipldMeasure hα hβ hθ
  set μ_ord : Measure ℝ :=
    (Measure.pi fun _ : Fin n ↦ eipldMeasure α β θ).map (TauCeti.orderStatistic k)
  have _ : IsProbabilityMeasure μ_ord := by
    have : AEMeasurable (TauCeti.orderStatistic (α := ℝ) k)
        (Measure.pi fun _ : Fin n ↦ eipldMeasure α β θ) :=
      (TauCeti.measurable_orderStatistic k).aemeasurable
    infer_instance
  have hF_nonpos : ∀ t ≤ 0, cdf μ_ord t = 0 := by
    intro t ht
    rw [TauCeti.Probability.cdf_map_orderStatistic_pi_eq_regularizedIncompleteBeta,
      cdf_eipldMeasure_eq hα hβ hθ, eipldCDFReal_of_nonpos ht]
    exact TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos (by positivity) _ le_rfl
  have hF_cont : Continuous (cdf μ_ord) := by
    have hfun : cdf μ_ord = fun t ↦
        TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k)
          (eipldCDFReal α β θ t) := by
      ext t
      rw [TauCeti.Probability.cdf_map_orderStatistic_pi_eq_regularizedIncompleteBeta,
        cdf_eipldMeasure_eq hα hβ hθ]
    rw [hfun]
    exact (TauCeti.continuous_regularizedIncompleteBeta (by positivity)
      ((n : ℝ) - k)).comp (continuous_eipldCDFReal α β θ)
  have hbundle := isProbabilityMeasure_and_cdf_of_hasDerivAt_Ioi hF_nonpos
    (fun t ht ↦ eipldOrderStatPDFReal_of_nonpos ht α β θ n k)
    (eipldOrderStatPDFReal_nonneg α β θ n k)
    hF_cont.continuousWithinAt
    (fun _ hz ↦ hasDerivAt_cdf_orderStatistic_eipldMeasure hα hβ hθ k hz)
    (tendsto_cdf_atTop μ_ord)
  rw [← funext (eipldOrderStatPDF_eq_ofReal α β θ n k)] at hbundle
  exact hbundle.2

/-- Integrability of `eipldOrderStatPDFReal α β θ n k` on `ℝ`. -/
theorem integrable_eipldOrderStatPDFReal (α β θ : ℝ) (n : ℕ) (k : Fin n) :
    Integrable (eipldOrderStatPDFReal α β θ n k) := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < θ
  · exact (orderStat_withDensity_bundle h.1 h.2.1 h.2.2 k).1
  · rw [show eipldOrderStatPDFReal α β θ n k = 0 from
      funext fun z ↦ eipldOrderStatPDFReal_of_not_valid h n k z]
    exact integrable_zero ℝ ℝ volume

/-- The `ℝ≥0∞`-valued order-statistic density integrates to `1` at valid positive parameters. -/
theorem lintegral_eipldOrderStatPDF_eq_one (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ)
    (n : ℕ) (k : Fin n) :
    ∫⁻ z, eipldOrderStatPDF α β θ n k z = 1 :=
  (orderStat_withDensity_bundle hα hβ hθ k).2.1

/-- `volume.withDensity (eipldOrderStatPDF α β θ n k)` is a probability measure at valid positive
parameters. -/
theorem isProbabilityMeasure_withDensity_eipldOrderStatPDF (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ)
    (n : ℕ) (k : Fin n) :
    IsProbabilityMeasure (volume.withDensity (eipldOrderStatPDF α β θ n k)) :=
  (orderStat_withDensity_bundle hα hβ hθ k).2.2.1

/-- Exact law of the `(k + 1)`-th order statistic of `n` i.i.d. EIPLD variables as a Lebesgue
density measure. -/
theorem map_orderStatistic_pi_eipldMeasure_eq_withDensity (α β θ : ℝ) {n : ℕ} (k : Fin n) :
    (Measure.pi fun _ : Fin n ↦ eipldMeasure α β θ).map (TauCeti.orderStatistic k) =
      volume.withDensity (eipldOrderStatPDF α β θ n k) := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < θ
  · have _ := isProbabilityMeasure_eipldMeasure h.1 h.2.1 h.2.2
    have _ : IsProbabilityMeasure
        ((Measure.pi fun _ : Fin n ↦ eipldMeasure α β θ).map (TauCeti.orderStatistic k)) := by
      have : AEMeasurable (TauCeti.orderStatistic (α := ℝ) k)
          (Measure.pi fun _ : Fin n ↦ eipldMeasure α β θ) :=
        (TauCeti.measurable_orderStatistic k).aemeasurable
      infer_instance
    have _ := isProbabilityMeasure_withDensity_eipldOrderStatPDF h.1 h.2.1 h.2.2 n k
    refine (Measure.cdf_eq_iff _ _).mp ?_
    ext z
    exact ((orderStat_withDensity_bundle h.1 h.2.1 h.2.2 k).2.2.2 z).symm
  · have hpi : (Measure.pi fun _ : Fin n ↦ eipldMeasure α β θ) = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [eipldMeasure_of_not_valid h])
    have hpdf : eipldOrderStatPDF α β θ n k = 0 := funext fun z ↦ by
      simp [eipldOrderStatPDF_eq_ofReal, eipldOrderStatPDFReal_of_not_valid h]
    rw [hpi, Measure.map_zero, hpdf, withDensity_zero]

/-- Random-variable law of the `(k + 1)`-th order statistic of an i.i.d. EIPLD sample. -/
theorem hasLaw_orderStatistic_iid_eipldMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (eipldMeasure α β θ) P) (k : Fin n) :
    HasLaw (fun ω ↦ TauCeti.orderStatistic k fun i ↦ X i ω)
      (volume.withDensity (eipldOrderStatPDF α β θ n k)) P := by
  rw [← map_orderStatistic_pi_eipldMeasure_eq_withDensity α β θ k]
  exact (hasLaw_map (TauCeti.measurable_orderStatistic k).aemeasurable).comp
    (hindep.hasLaw_pi hlaw)

/-- An order statistic of an i.i.d. EIPLD sample admits a Lebesgue density (`HasPDF`). -/
theorem hasPDF_orderStatistic_iid_eipldMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (eipldMeasure α β θ) P) (k : Fin n) :
    HasPDF (fun ω ↦ TauCeti.orderStatistic k fun i ↦ X i ω) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_eipldOrderStatPDF α β θ n k).aemeasurable
    (hasLaw_orderStatistic_iid_eipldMeasure hindep hlaw k)

/-- The Lebesgue PDF of the `(k + 1)`-th order statistic of an i.i.d. EIPLD sample agrees
almost everywhere with `eipldOrderStatPDF α β θ n k`. -/
theorem pdf_orderStatistic_iid_eipldMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (eipldMeasure α β θ) P) (k : Fin n) :
    pdf (fun ω ↦ TauCeti.orderStatistic k fun i ↦ X i ω) P volume =ᵐ[volume]
      eipldOrderStatPDF α β θ n k :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_eipldOrderStatPDF α β θ n k).aemeasurable
    (hasLaw_orderStatistic_iid_eipldMeasure hindep hlaw k)

/-- Finite binomial expansion of the order-statistic PDF (line 269, valid for all `θ > 0` without
infinite summation or duplicate `g_θ(z)` factor). -/
theorem eipldOrderStatPDFReal_eq_binomial_sum (α β θ : ℝ) (n : ℕ) (k : Fin n) (z : ℝ) :
    eipldOrderStatPDFReal α β θ n k z =
      ((n.factorial : ℝ) / ((k : ℕ).factorial * (n - 1 - (k : ℕ)).factorial)) *
        ∑ i ∈ Finset.range (n - (k : ℕ)),
          (-1 : ℝ) ^ i * (((n - 1 - (k : ℕ)).choose i : ℕ) : ℝ) *
            (eipldCDFReal α β θ z) ^ (i + (k : ℕ)) * eipldPDFReal α β θ z := by
  have hk_lt : (k : ℕ) < n := k.isLt
  have hrange : n - 1 - (k : ℕ) + 1 = n - (k : ℕ) := by omega
  have hbin : (1 - eipldCDFReal α β θ z) ^ (n - 1 - (k : ℕ)) =
      ∑ i ∈ Finset.range (n - (k : ℕ)),
        (-1 : ℝ) ^ i * (((n - 1 - (k : ℕ)).choose i : ℕ) : ℝ) *
          (eipldCDFReal α β θ z) ^ i := by
    rw [sub_eq_neg_add, add_pow, hrange]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, neg_pow]
    ring
  rw [eipldOrderStatPDFReal_def, hbin, mul_assoc ((n.factorial : ℝ) / _),
    mul_assoc ((n.factorial : ℝ) / _), Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_add]
  ring

/-- Repaired double-sum expansion of the order-statistic PDF for positive integer shape parameter
`θ = (m + 1 : ℕ)` (lines 270--273 repaired with `(i + (k : ℕ) + 1)` inside `exp` and
`(β / (1 + β)) ^ j` inside `∑ j`). -/
theorem eipldOrderStatPDFReal_nat_succ_eq_double_sum (hα : 0 < α) (hβ : 0 < β)
    (m n : ℕ) (k : Fin n) (hz : 0 < z) :
    eipldOrderStatPDFReal α β ((m + 1 : ℕ) : ℝ) n k z =
      (α * β ^ 2 * ((m + 1 : ℕ) : ℝ) / (1 + β)) *
        ((n.factorial : ℝ) / ((k : ℕ).factorial * (n - 1 - (k : ℕ)).factorial)) *
        ∑ i ∈ Finset.range (n - (k : ℕ)),
          ∑ j ∈ Finset.range ((m + 1) * (i + (k : ℕ) + 1)),
            (-1 : ℝ) ^ i * (((n - 1 - (k : ℕ)).choose i : ℕ) : ℝ) *
              ((((m + 1) * (i + (k : ℕ) + 1) - 1).choose j : ℕ) : ℝ) *
              (β / (1 + β)) ^ j * ((1 + z ^ α) / z ^ (((j : ℝ) + 2) * α + 1)) *
              Real.exp (-(((m + 1 : ℕ) : ℝ) * ((i + (k : ℕ) + 1 : ℕ) : ℝ) * β) / z ^ α) := by
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  set A : ℝ := 1 + (β / (1 + β)) * z ^ (-α)
  set C : ℝ := α * β ^ 2 * ((m + 1 : ℕ) : ℝ) / (1 + β)
  set K : ℝ := (n.factorial : ℝ) / ((k : ℕ).factorial * (n - 1 - (k : ℕ)).factorial)
  rw [eipldOrderStatPDFReal_eq_binomial_sum, Finset.mul_sum]
  rw [show C * K * ∑ i ∈ Finset.range (n - (k : ℕ)),
        ∑ j ∈ Finset.range ((m + 1) * (i + (k : ℕ) + 1)),
          (-1 : ℝ) ^ i * (((n - 1 - (k : ℕ)).choose i : ℕ) : ℝ) *
            ((((m + 1) * (i + (k : ℕ) + 1) - 1).choose j : ℕ) : ℝ) *
            (β / (1 + β)) ^ j * ((1 + z ^ α) / z ^ (((j : ℝ) + 2) * α + 1)) *
            Real.exp (-(((m + 1 : ℕ) : ℝ) * ((i + (k : ℕ) + 1 : ℕ) : ℝ) * β) / z ^ α) =
      ∑ i ∈ Finset.range (n - (k : ℕ)), C * K *
        ∑ j ∈ Finset.range ((m + 1) * (i + (k : ℕ) + 1)),
          (-1 : ℝ) ^ i * (((n - 1 - (k : ℕ)).choose i : ℕ) : ℝ) *
            ((((m + 1) * (i + (k : ℕ) + 1) - 1).choose j : ℕ) : ℝ) *
            (β / (1 + β)) ^ j * ((1 + z ^ α) / z ^ (((j : ℝ) + 2) * α + 1)) *
            Real.exp (-(((m + 1 : ℕ) : ℝ) * ((i + (k : ℕ) + 1 : ℕ) : ℝ) * β) / z ^ α) by
      rw [Finset.mul_sum]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp_prod :
      (eipldCDFReal α β ((m + 1 : ℕ) : ℝ) z) ^ (i + (k : ℕ)) *
        eipldPDFReal α β ((m + 1 : ℕ) : ℝ) z =
      C * Real.exp (-(((m + 1 : ℕ) : ℝ) * ((i + (k : ℕ) + 1 : ℕ) : ℝ) * β) / z ^ α) *
        ((1 + z ^ α) / z ^ (2 * α + 1)) * A ^ ((m + 1) * (i + (k : ℕ) + 1) - 1) := by
    rw [eipldCDFReal_of_pos hα hβ hm_pos hz, eipldPDFReal_of_pos hα hβ hm_pos hz]
    change ((A * Real.exp (-β / z ^ α)) ^ ((m + 1 : ℕ) : ℝ)) ^ (i + (k : ℕ)) *
        (C * ((1 + z ^ α) / z ^ (2 * α + 1)) *
          Real.exp (-(((m + 1 : ℕ) : ℝ) * β) / z ^ α) *
          A ^ (((m + 1 : ℕ) : ℝ) - 1)) = _
    have hA_pow1 : ((A * Real.exp (-β / z ^ α)) ^ ((m + 1 : ℕ) : ℝ)) ^ (i + (k : ℕ)) =
        A ^ ((m + 1) * (i + (k : ℕ))) *
          Real.exp (-(((m + 1 : ℕ) : ℝ) * (i + (k : ℕ) : ℝ) * β) / z ^ α) := by
      rw [Real.rpow_natCast, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    have hA_pow2 : A ^ (((m + 1 : ℕ) : ℝ) - 1) = A ^ m := by
      rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hpow_nat : (m + 1) * (i + (k : ℕ)) + m = (m + 1) * (i + (k : ℕ) + 1) - 1 := by
      have h1 : (m + 1) * (i + (k : ℕ) + 1) = (m + 1) * (i + (k : ℕ)) + m + 1 := by ring
      omega
    rw [hA_pow1, hA_pow2]
    calc A ^ ((m + 1) * (i + (k : ℕ))) *
          Real.exp (-(((m + 1 : ℕ) : ℝ) * (i + (k : ℕ) : ℝ) * β) / z ^ α) *
          (C * ((1 + z ^ α) / z ^ (2 * α + 1)) *
            Real.exp (-(((m + 1 : ℕ) : ℝ) * β) / z ^ α) * A ^ m)
        = C * (Real.exp (-(((m + 1 : ℕ) : ℝ) * (i + (k : ℕ) : ℝ) * β) / z ^ α) *
            Real.exp (-(((m + 1 : ℕ) : ℝ) * β) / z ^ α)) *
            ((1 + z ^ α) / z ^ (2 * α + 1)) * (A ^ ((m + 1) * (i + (k : ℕ))) * A ^ m) := by
              ring
      _ = C * Real.exp (-(((m + 1 : ℕ) : ℝ) * ((i + (k : ℕ) + 1 : ℕ) : ℝ) * β) / z ^ α) *
            ((1 + z ^ α) / z ^ (2 * α + 1)) * A ^ ((m + 1) * (i + (k : ℕ) + 1) - 1) := by
          have hexp_eq :
              -(((m + 1 : ℕ) : ℝ) * (i + (k : ℕ) : ℝ) * β) / z ^ α +
                -(((m + 1 : ℕ) : ℝ) * β) / z ^ α =
              -(((m + 1 : ℕ) : ℝ) * ((i + (k : ℕ) + 1 : ℕ) : ℝ) * β) / z ^ α := by
            push_cast; ring
          rw [← Real.exp_add, hexp_eq, ← pow_add, hpow_nat]
  have hA_bin : A ^ ((m + 1) * (i + (k : ℕ) + 1) - 1) =
      ∑ j ∈ Finset.range ((m + 1) * (i + (k : ℕ) + 1)),
        ((((m + 1) * (i + (k : ℕ) + 1) - 1).choose j : ℕ) : ℝ) *
          (β / (1 + β)) ^ j * z ^ (-(j : ℝ) * α) := by
    have hsub : (m + 1) * (i + (k : ℕ) + 1) - 1 + 1 = (m + 1) * (i + (k : ℕ) + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos _))
    dsimp only [A]
    rw [add_comm 1 _, add_pow, hsub]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, mul_pow, ← Real.rpow_natCast (z ^ (-α)) j,
      ← Real.rpow_mul hz.le, show (-α) * (j : ℝ) = -(j : ℝ) * α by ring]
    ring
  have hz_pow (j : ℕ) : z ^ (-(j : ℝ) * α) * ((1 + z ^ α) / z ^ (2 * α + 1)) =
      (1 + z ^ α) / z ^ (((j : ℝ) + 2) * α + 1) := by
    have h1 : (z ^ ((j : ℝ) * α)) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
    have h2 : (z ^ (2 * α + 1)) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
    have hexp_eq : z ^ (((j : ℝ) + 2) * α + 1) = z ^ ((j : ℝ) * α) * z ^ (2 * α + 1) := by
      rw [← Real.rpow_add hz]
      congr 1
      ring
    rw [show -(j : ℝ) * α = -((j : ℝ) * α) by ring, Real.rpow_neg hz.le, hexp_eq]
    field_simp
  rw [mul_assoc ((-1 : ℝ) ^ i * _), hexp_prod, hA_bin, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hz_j := hz_pow j
  calc K * ((-1 : ℝ) ^ i * (((n - 1 - (k : ℕ)).choose i : ℕ) : ℝ) *
        (C * Real.exp (-(((m + 1 : ℕ) : ℝ) * ((i + (k : ℕ) + 1 : ℕ) : ℝ) * β) / z ^ α) *
          ((1 + z ^ α) / z ^ (2 * α + 1)) *
          (((((m + 1) * (i + (k : ℕ) + 1) - 1).choose j : ℕ) : ℝ) *
            (β / (1 + β)) ^ j * z ^ (-(j : ℝ) * α))))
      = C * K * ((-1 : ℝ) ^ i * (((n - 1 - (k : ℕ)).choose i : ℕ) : ℝ) *
          ((((m + 1) * (i + (k : ℕ) + 1) - 1).choose j : ℕ) : ℝ) * (β / (1 + β)) ^ j *
          (z ^ (-(j : ℝ) * α) * ((1 + z ^ α) / z ^ (2 * α + 1))) *
          Real.exp (-(((m + 1 : ℕ) : ℝ) * ((i + (k : ℕ) + 1 : ℕ) : ℝ) * β) / z ^ α)) := by
          ring
    _ = C * K * ((-1 : ℝ) ^ i * (((n - 1 - (k : ℕ)).choose i : ℕ) : ℝ) *
          ((((m + 1) * (i + (k : ℕ) + 1) - 1).choose j : ℕ) : ℝ) * (β / (1 + β)) ^ j *
          ((1 + z ^ α) / z ^ (((j : ℝ) + 2) * α + 1)) *
          Real.exp (-(((m + 1 : ℕ) : ℝ) * ((i + (k : ℕ) + 1 : ℕ) : ℝ) * β) / z ^ α)) := by
          rw [hz_j]

/-- Counterexample to the display at `eipldnew.tex` line 273: at `α = 1, β = 1, θ = 1, n = 2,
k = 1` (`Fin 2`, corresponding to the 2nd order statistic `k_paper = 2`), `z = 1`, the paper's
formula with `exp (-θ * β / z ^ α)` evaluates to `3 * Real.exp (-1)`, whereas
`eipldOrderStatPDFReal 1 1 1 2 1 1 = 3 * Real.exp (-2) ≠ 3 * Real.exp (-1)`. -/
theorem eipldOrderStatPDFReal_paper_formula_ne :
    eipldOrderStatPDFReal 1 1 1 2 1 1 = 3 * Real.exp (-2) ∧
      (∑ i ∈ Finset.range (2 - 1), ∑ j ∈ Finset.range (1 * (i + 1 + 1)),
        (1 * 1 * (1 : ℝ) ^ (j + 2) * (Nat.factorial 2 : ℝ)) /
          ((1 + 1) ^ (j + 1) * (Nat.factorial 1 : ℝ) * (Nat.factorial 0 : ℝ)) *
          (-1 : ℝ) ^ i * (((2 - 1 - 1).choose i : ℕ) : ℝ) *
          (((1 * (i + 1 + 1) - 1).choose j : ℕ) : ℝ) *
          ((1 + (1 : ℝ) ^ (1 : ℝ)) / (1 : ℝ) ^ (((j : ℝ) + 2) * 1 + 1)) *
          Real.exp (-1 * 1 / (1 : ℝ) ^ (1 : ℝ))) = 3 * Real.exp (-1) ∧
      eipldOrderStatPDFReal 1 1 1 2 1 1 ≠ 3 * Real.exp (-1) := by
  have hval : eipldOrderStatPDFReal 1 1 1 2 1 1 = 3 * Real.exp (-2) := by
    rw [eipldOrderStatPDFReal_def, eipldCDFReal_of_pos one_pos one_pos one_pos one_pos,
      eipldPDFReal_of_pos one_pos one_pos one_pos one_pos]
    simp only [Fin.val_one, Nat.factorial_two, Nat.factorial_one, Nat.sub_self, Nat.factorial_zero,
      pow_one, pow_zero, mul_one, one_pow, Real.rpow_one, Real.rpow_neg_one]
    norm_num
    calc (2 : ℝ) * ((3 / 2) * Real.exp (-1)) * Real.exp (-1)
        = 3 * (Real.exp (-1) * Real.exp (-1)) := by ring
      _ = 3 * Real.exp (-2) := by rw [← Real.exp_add]; norm_num
  have hpaper :
      (∑ i ∈ Finset.range (2 - 1), ∑ j ∈ Finset.range (1 * (i + 1 + 1)),
        (1 * 1 * (1 : ℝ) ^ (j + 2) * (Nat.factorial 2 : ℝ)) /
          ((1 + 1) ^ (j + 1) * (Nat.factorial 1 : ℝ) * (Nat.factorial 0 : ℝ)) *
          (-1 : ℝ) ^ i * (((2 - 1 - 1).choose i : ℕ) : ℝ) *
          (((1 * (i + 1 + 1) - 1).choose j : ℕ) : ℝ) *
          ((1 + (1 : ℝ) ^ (1 : ℝ)) / (1 : ℝ) ^ (((j : ℝ) + 2) * 1 + 1)) *
          Real.exp (-1 * 1 / (1 : ℝ) ^ (1 : ℝ))) = 3 * Real.exp (-1) := by
    simp only [Nat.reduceSub, zero_add, mul_one, Nat.reduceAdd, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_self, Nat.factorial_two,
      Nat.factorial_one, Nat.factorial_zero, pow_zero, pow_one, one_pow, Real.rpow_one,
      Real.one_rpow]
    norm_num
    ring
  refine ⟨hval, hpaper, ?_⟩
  rw [hval]
  intro heq
  have hexp : Real.exp (-2) = Real.exp (-1) := by linarith
  have hinj := Real.exp_injective hexp
  norm_num at hinj

end Papers.arxiv_1808_07410
end
end
