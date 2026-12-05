module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameesa Jan, T. R. Jan, and Peer Bilal
   Ahmad, "Exponentiated Inverse Power Lindley Distribution and its Applications",
   arXiv:1808.07410v1, https://arxiv.org/abs/1808.07410. Original paper copyright (c) 2018 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Probability.Density
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Hazard

/-!
# The Exponentiated Inverse Power Lindley Distribution and Background Laws

Formalization of Sections 1 and 2 of Rameesa Jan, T. R. Jan, and Peer Bilal Ahmad,
*Exponentiated Inverse Power Lindley Distribution and its Applications* (`arXiv:1808.07410v1`).

## Main declarations

- **Lindley**: `Papers.arxiv_1808_07410.lindleyCDFReal`, `Papers.arxiv_1808_07410.lindleyPDFReal`,
  `Papers.arxiv_1808_07410.lindleyPDF`, `Papers.arxiv_1808_07410.lindleyMeasure`,
  `Papers.arxiv_1808_07410.isProbabilityMeasure_lindleyMeasure`,
  `Papers.arxiv_1808_07410.cdf_lindleyMeasure_eq`,
  `Papers.arxiv_1808_07410.lindleyMeasure_Iic_zero`,
  `Papers.arxiv_1808_07410.ae_pos_lindleyMeasure`.
- **Inverse Lindley**: `Papers.arxiv_1808_07410.invLindleyCDFReal`,
  `Papers.arxiv_1808_07410.invLindleyPDFReal`, `Papers.arxiv_1808_07410.invLindleyPDF`,
  `Papers.arxiv_1808_07410.invLindleyMeasure`,
  `Papers.arxiv_1808_07410.invLindleyMeasure_eq_map_lindleyMeasure`,
  `Papers.arxiv_1808_07410.isProbabilityMeasure_invLindleyMeasure`,
  `Papers.arxiv_1808_07410.cdf_invLindleyMeasure_eq`.
- **IPLD**: `Papers.arxiv_1808_07410.ipldCDFReal`, `Papers.arxiv_1808_07410.ipldPDFReal`,
  `Papers.arxiv_1808_07410.ipldPDF`, `Papers.arxiv_1808_07410.ipldMeasure`,
  `Papers.arxiv_1808_07410.ipldMeasure_eq_map_invLindleyMeasure`,
  `Papers.arxiv_1808_07410.isProbabilityMeasure_ipldMeasure`,
  `Papers.arxiv_1808_07410.cdf_ipldMeasure_eq`.
- **EIPLD**: `Papers.arxiv_1808_07410.eipldCDFReal`, `Papers.arxiv_1808_07410.eipldPDFReal`,
  `Papers.arxiv_1808_07410.eipldPDF`, `Papers.arxiv_1808_07410.eipldMeasure`,
  `Papers.arxiv_1808_07410.hasDerivAt_eipldCDFReal`,
  `Papers.arxiv_1808_07410.integral_Ioi_eipldPDFReal_eq_one`,
  `Papers.arxiv_1808_07410.lintegral_eipldPDF_eq_one`,
  `Papers.arxiv_1808_07410.isProbabilityMeasure_eipldMeasure`,
  `Papers.arxiv_1808_07410.cdf_eipldMeasure_eq`,
  `Papers.arxiv_1808_07410.eipldCDFReal_eq_ipldCDFReal_rpow`,
  `Papers.arxiv_1808_07410.eipldMeasure_nat_eq_max_ipld`,
  `Papers.arxiv_1808_07410.eipldMeasure_one`, `Papers.arxiv_1808_07410.eipldMeasure_one_one`.
- **Reliability**: `Papers.arxiv_1808_07410.eipldSurvival`, `Papers.arxiv_1808_07410.eipldHazard`,
  `Papers.arxiv_1808_07410.eipldReversedHazard`,
  `Papers.arxiv_1808_07410.hasDerivAt_neg_log_eipldSurvival`,
  `Papers.arxiv_1808_07410.integral_eipldHazard_eq`,
  `Papers.arxiv_1808_07410.hasDerivAt_log_eipldCDFReal`.

## Source correspondence

- Section 1 (`eipldnew.tex` lines 60--92): Lindley, Inverse Lindley (eq. (1)), IPLD (eq. (2)),
  EIPLD (eqs. (3)--(4)), `eipldMeasure_nat_eq_max_ipld`, Special Cases 1--2 (`θ = 1`, `α = θ = 1`).
- Section 2 (`eipldnew.tex` lines 94--112): survival (eq. (5)), hazard rate (eq. (6)), and
  reversed hazard rate (eq. (7)).

## Formalization notes

- Eq. (2) (`eipldnew.tex` lines 72--73) writes `f(x, β)` and `F(x, β)` omitting `α` on the
  left-hand side despite `α > 0` on the right; we expose `α` in `ipldPDFReal`/`ipldCDFReal`.
- Eq. (6) (`eipldnew.tex` lines 101--103) writes `h_z(z) = g_z(z) / S_z(z)` in prose with
  subscript `z` instead of `θ`/`Z`; we formalize `eipldHazard α β θ z`.
- Lines 106--109 call `g_θ(z) / G_θ(z)` the "proportional reversed hazard rate function"
  (standardly the reversed hazard rate function, `eipldReversedHazard α β θ z`).
-/

public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace Papers.arxiv_1808_07410
variable {α β θ x z : ℝ}

/-! ### Private analytic and measure-transport helpers -/

private lemma withDensity_ofReal_Iic_zero {f : ℝ → ℝ} (hf : ∀ x ≤ 0, f x = 0) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (Iic 0) = 0 := by
  rw [withDensity_apply _ measurableSet_Iic]
  exact lintegral_eq_zero_of_ae_eq_zero
    (by filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx; simp [hf x hx])
private lemma ae_pos_of_Iic_zero {μ : Measure ℝ} (h : μ (Iic 0) = 0) : ∀ᵐ x ∂μ, 0 < x := by
  rw [ae_iff]; simpa only [not_lt, ← Iic_def] using h
private lemma isProbabilityMeasure_iff_of_eq_zero {P : Prop} {μ : Measure ℝ}
    (hzero : ¬ P → μ = 0) (hprob : P → IsProbabilityMeasure μ) : IsProbabilityMeasure μ ↔ P :=
  ⟨fun hp ↦ by_contra fun h ↦ by rw [hzero h] at hp; exact not_isProbabilityMeasure_zero hp, hprob⟩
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
private lemma map_withDensity_ofReal_Ioi {f g φ φ' : ℝ → ℝ}
    (hf_nonpos : ∀ x ≤ 0, f x = 0) (hg_nonpos : ∀ x ≤ 0, g x = 0)
    (himage : φ '' Ioi 0 = Ioi 0) (hinj : InjOn φ (Ioi 0))
    (hφ' : ∀ x ∈ Ioi 0, HasDerivAt φ (φ' x) x) (hjac : ∀ x ∈ Ioi 0, |φ' x| * g (φ x) = f x) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).map φ =
      volume.withDensity fun x ↦ ENNReal.ofReal (g x) := by
  have hres_eq (h : ℝ → ℝ) (hh : ∀ x ≤ 0, h x = 0) :
      volume.withDensity (fun x ↦ ENNReal.ofReal (h x)) =
        (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (h x)) := by
    rw [← withDensity_indicator measurableSet_Ioi]; congr 1; ext x
    by_cases hx : 0 < x
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hh x (not_lt.mp hx), ENNReal.ofReal_zero]
  have hweight : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ ENNReal.ofReal |φ' x| * ENNReal.ofReal (g (φ x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [← ENNReal.ofReal_mul (abs_nonneg _), hjac x hx]
  rw [hres_eq f hf_nonpos, withDensity_congr_ae hweight,
    TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (f := fun x ↦ ENNReal.ofReal (g x))
      measurableSet_Ioi (fun x hx ↦ (hφ' x hx).hasDerivWithinAt) hinj,
    himage, ← hres_eq g hg_nonpos]

/-! ### Background distributions: Lindley, Inverse Lindley, and IPLD -/

section Lindley
/-- Real-valued CDF of the Lindley distribution with rate `β` (`0` for `x ≤ 0` or `β ≤ 0`). -/
def lindleyCDFReal (β x : ℝ) : ℝ :=
  if 0 < β ∧ 0 < x then 1 - (1 + β * x / (1 + β)) * Real.exp (-β * x) else 0
/-- Definitional expansion of `lindleyCDFReal`. -/
theorem lindleyCDFReal_def (β x : ℝ) : lindleyCDFReal β x =
    if 0 < β ∧ 0 < x then 1 - (1 + β * x / (1 + β)) * Real.exp (-β * x) else 0 := by rfl
/-- Evaluation of `lindleyCDFReal` at positive parameter and sample point. -/
@[simp] theorem lindleyCDFReal_of_pos (hβ : 0 < β) (hx : 0 < x) :
    lindleyCDFReal β x = 1 - (1 + β * x / (1 + β)) * Real.exp (-β * x) := by
  rw [lindleyCDFReal_def, ite_eq_left ⟨hβ, hx⟩]
/-- `lindleyCDFReal` vanishes on the nonpositive half-line. -/
@[simp] theorem lindleyCDFReal_of_nonpos (hx : x ≤ 0) (β : ℝ) :
    lindleyCDFReal β x = 0 := by rw [lindleyCDFReal_def, ite_eq_right fun h ↦ hx.not_gt h.2]
/-- `lindleyCDFReal` vanishes when the rate parameter is nonpositive. -/
@[simp] theorem lindleyCDFReal_of_not_pos (hβ : β ≤ 0) (x : ℝ) :
    lindleyCDFReal β x = 0 := by rw [lindleyCDFReal_def, ite_eq_right fun h ↦ hβ.not_gt h.1]
/-- Real-valued PDF of the Lindley distribution with rate `β` (`0` unless `0 < β` and `0 < x`). -/
def lindleyPDFReal (β x : ℝ) : ℝ :=
  if 0 < β ∧ 0 < x then (β ^ 2 / (1 + β)) * (1 + x) * Real.exp (-β * x) else 0
/-- Definitional expansion of `lindleyPDFReal`. -/
theorem lindleyPDFReal_def (β x : ℝ) : lindleyPDFReal β x =
    if 0 < β ∧ 0 < x then (β ^ 2 / (1 + β)) * (1 + x) * Real.exp (-β * x) else 0 := by rfl
/-- Evaluation of `lindleyPDFReal` at positive parameter and sample point. -/
@[simp] theorem lindleyPDFReal_of_pos (hβ : 0 < β) (hx : 0 < x) :
    lindleyPDFReal β x = (β ^ 2 / (1 + β)) * (1 + x) * Real.exp (-β * x) := by
  rw [lindleyPDFReal_def, ite_eq_left ⟨hβ, hx⟩]
/-- `lindleyPDFReal` vanishes on the nonpositive half-line. -/
@[simp] theorem lindleyPDFReal_of_nonpos (hx : x ≤ 0) (β : ℝ) :
    lindleyPDFReal β x = 0 := by rw [lindleyPDFReal_def, ite_eq_right fun h ↦ hx.not_gt h.2]
/-- `lindleyPDFReal` vanishes when the rate parameter is nonpositive. -/
@[simp] theorem lindleyPDFReal_of_not_pos (hβ : β ≤ 0) (x : ℝ) :
    lindleyPDFReal β x = 0 := by rw [lindleyPDFReal_def, ite_eq_right fun h ↦ hβ.not_gt h.1]
/-- Nonnegativity of `lindleyPDFReal` everywhere. -/
theorem lindleyPDFReal_nonneg (β x : ℝ) : 0 ≤ lindleyPDFReal β x := by
  rw [lindleyPDFReal_def]
  split_ifs with h <;> [exact (by have := h.1; have := h.2; positivity); rfl]
/-- The `ℝ≥0∞`-valued Lindley probability density function. -/
def lindleyPDF (β x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (lindleyPDFReal β x)
/-- Definitional expansion of `lindleyPDF`. -/
@[simp] theorem lindleyPDF_eq_ofReal (β x : ℝ) :
    lindleyPDF β x = ENNReal.ofReal (lindleyPDFReal β x) := by rfl
/-- Borel measurability of `lindleyPDFReal β`. -/
@[fun_prop] theorem measurable_lindleyPDFReal (β : ℝ) : Measurable (lindleyPDFReal β) := by
  unfold lindleyPDFReal; exact Measurable.ite (by measurability) (by fun_prop) measurable_const
/-- Borel measurability of `lindleyPDF β`. -/
@[fun_prop] theorem measurable_lindleyPDF (β : ℝ) : Measurable (lindleyPDF β) :=
  (measurable_lindleyPDFReal β).ennreal_ofReal
/-- The Lindley probability measure with rate `β` (zero measure when `β ≤ 0`). -/
def lindleyMeasure (β : ℝ) : Measure ℝ := volume.withDensity (lindleyPDF β)
/-- Definitional expansion of `lindleyMeasure`. -/
theorem lindleyMeasure_def (β : ℝ) : lindleyMeasure β = volume.withDensity (lindleyPDF β) := by
  rfl
/-- `lindleyMeasure β` is the zero measure when `β ≤ 0`. -/
@[simp] theorem lindleyMeasure_of_nonpos (hβ : β ≤ 0) : lindleyMeasure β = 0 := by
  rw [lindleyMeasure_def, show lindleyPDF β = 0 from funext fun x ↦ by simp [hβ], withDensity_zero]
/-- Every Lindley measure assigns zero mass to `(-∞, 0]`. -/
@[simp] theorem lindleyMeasure_Iic_zero (β : ℝ) : lindleyMeasure β (Iic 0) = 0 := by
  rw [lindleyMeasure_def, funext (lindleyPDF_eq_ofReal β)]
  exact withDensity_ofReal_Iic_zero fun _ hx ↦ lindleyPDFReal_of_nonpos hx β
/-- Every Lindley random variable is almost surely strictly positive. -/
theorem ae_pos_lindleyMeasure (β : ℝ) : ∀ᵐ x ∂lindleyMeasure β, 0 < x :=
  ae_pos_of_Iic_zero (lindleyMeasure_Iic_zero β)
/-- Every Lindley measure has null singletons. -/
instance nullSingletonClass_lindleyMeasure (β : ℝ) : NullSingletonClass (lindleyMeasure β) := by
  rw [lindleyMeasure_def]; infer_instance
/-- Derivative of `lindleyCDFReal β` at every positive point `x` for `0 < β`. -/
theorem hasDerivAt_lindleyCDFReal (hβ : 0 < β) (hx : 0 < x) :
    HasDerivAt (lindleyCDFReal β) (lindleyPDFReal β x) x := by
  let g : ℝ → ℝ := fun t ↦ 1 - (1 + (β / (1 + β)) * t) * Real.exp (-β * t)
  have heq : lindleyCDFReal β =ᶠ[𝓝 x] g := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [lindleyCDFReal_of_pos hβ ht]; dsimp only [g]; rw [mul_div_right_comm]
  have hlin : HasDerivAt (fun t ↦ 1 + (β / (1 + β)) * t) (β / (1 + β)) x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (β / (1 + β))).const_add 1
  have hexp : HasDerivAt (fun t ↦ Real.exp (-β * t)) (Real.exp (-β * x) * (-β)) x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (-β)).exp
  refine (((hlin.mul hexp).const_sub 1).congr_deriv ?_).congr_of_eventuallyEq heq
  rw [lindleyPDFReal_of_pos hβ hx]; have : 1 + β ≠ 0 := by linarith
  field_simp; ring

private lemma lindley_bundle (hβ : 0 < β) :
    ∫ x in Ioi 0, lindleyPDFReal β x = 1 ∧ Integrable (lindleyPDFReal β) ∧
      ∫⁻ x, lindleyPDF β x = 1 ∧ IsProbabilityMeasure (lindleyMeasure β) ∧
      ∀ x, cdf (lindleyMeasure β) x = lindleyCDFReal β x := by
  have hcont0 : ContinuousWithinAt (lindleyCDFReal β) (Ici 0) 0 := by
    have hlim : Tendsto (fun x ↦ 1 - (1 + β * x / (1 + β)) * Real.exp (-β * x)) (𝓝[>] 0)
        (𝓝 (1 - (1 + β * 0 / (1 + β)) * Real.exp (-β * 0))) :=
      Continuous.continuousWithinAt (by fun_prop)
    simp only [mul_zero, zero_div, add_zero, Real.exp_zero, mul_one, sub_self] at hlim
    rw [ContinuousWithinAt, lindleyCDFReal_of_nonpos le_rfl,
      show Ici (0 : ℝ) = insert 0 (Ioi 0) by ext; simp [le_iff_eq_or_lt],
      nhdsWithin_insert, tendsto_sup]
    exact ⟨by simpa [lindleyCDFReal_of_nonpos le_rfl] using tendsto_pure_nhds (lindleyCDFReal β) 0,
      hlim.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (lindleyCDFReal_of_pos hβ hx).symm)⟩
  have htop : Tendsto (lindleyCDFReal β) atTop (𝓝 1) := by
    have hpow : Tendsto (fun x : ℝ ↦ (β * x) * Real.exp (-(β * x))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, pow_one] using
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hβ)
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-β * x)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, neg_mul] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hβ)
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hexp.add ((tendsto_const_nhds (x := (1 + β)⁻¹)).mul hpow))).congr' ?_ |>.trans
      (by simp)
    filter_upwards [Ioi_mem_atTop 0] with x hx; rw [lindleyCDFReal_of_pos hβ hx, neg_mul]; ring
  rw [lindleyMeasure_def, funext (lindleyPDF_eq_ofReal β)]
  exact isProbabilityMeasure_and_cdf_of_hasDerivAt_Ioi (fun x hx ↦ lindleyCDFReal_of_nonpos hx β)
    (fun x hx ↦ lindleyPDFReal_of_nonpos hx β) (lindleyPDFReal_nonneg β) hcont0
    (fun _ hx ↦ hasDerivAt_lindleyCDFReal hβ hx) htop
/-- For `0 < β`, `lindleyMeasure β` is a probability measure. -/
theorem isProbabilityMeasure_lindleyMeasure (hβ : 0 < β) :
    IsProbabilityMeasure (lindleyMeasure β) := (lindley_bundle hβ).2.2.2.1
/-- `lindleyMeasure β` is a probability measure if and only if `0 < β`. -/
@[simp] theorem isProbabilityMeasure_lindleyMeasure_iff (β : ℝ) :
    IsProbabilityMeasure (lindleyMeasure β) ↔ 0 < β :=
  isProbabilityMeasure_iff_of_eq_zero (fun h ↦ lindleyMeasure_of_nonpos (not_lt.mp h))
    isProbabilityMeasure_lindleyMeasure
/-- Closed-form CDF of `lindleyMeasure β` for `0 < β`. -/
theorem cdf_lindleyMeasure_eq (hβ : 0 < β) (x : ℝ) :
    cdf (lindleyMeasure β) x = lindleyCDFReal β x := (lindley_bundle hβ).2.2.2.2 x
end Lindley

section InverseLindley
/-- Real-valued CDF of the inverse Lindley distribution (eq. (1); `0` for `x ≤ 0` or `β ≤ 0`). -/
def invLindleyCDFReal (β x : ℝ) : ℝ :=
  if 0 < β ∧ 0 < x then (1 + (β / (1 + β)) / x) * Real.exp (-β / x) else 0
/-- Definitional expansion of `invLindleyCDFReal`. -/
theorem invLindleyCDFReal_def (β x : ℝ) : invLindleyCDFReal β x =
    if 0 < β ∧ 0 < x then (1 + (β / (1 + β)) / x) * Real.exp (-β / x) else 0 := by rfl
/-- Evaluation of `invLindleyCDFReal` at positive rate and sample point. -/
@[simp] theorem invLindleyCDFReal_of_pos (hβ : 0 < β) (hx : 0 < x) :
    invLindleyCDFReal β x = (1 + (β / (1 + β)) / x) * Real.exp (-β / x) := by
  rw [invLindleyCDFReal_def, ite_eq_left ⟨hβ, hx⟩]
/-- `invLindleyCDFReal` vanishes on the nonpositive half-line. -/
@[simp] theorem invLindleyCDFReal_of_nonpos (hx : x ≤ 0) (β : ℝ) :
    invLindleyCDFReal β x = 0 := by rw [invLindleyCDFReal_def, ite_eq_right fun h ↦ hx.not_gt h.2]
/-- `invLindleyCDFReal` vanishes when the rate parameter is nonpositive. -/
@[simp] theorem invLindleyCDFReal_of_not_pos (hβ : β ≤ 0) (x : ℝ) :
    invLindleyCDFReal β x = 0 := by rw [invLindleyCDFReal_def, ite_eq_right fun h ↦ hβ.not_gt h.1]
/-- Real-valued PDF of the inverse Lindley distribution (eq. (1); `0` unless `0 < β ∧ 0 < x`). -/
def invLindleyPDFReal (β x : ℝ) : ℝ :=
  if 0 < β ∧ 0 < x then (β ^ 2 / (1 + β)) * ((1 + x) / x ^ 3) * Real.exp (-β / x) else 0
/-- Definitional expansion of `invLindleyPDFReal`. -/
theorem invLindleyPDFReal_def (β x : ℝ) : invLindleyPDFReal β x =
    if 0 < β ∧ 0 < x then (β ^ 2 / (1 + β)) * ((1 + x) / x ^ 3) * Real.exp (-β / x) else 0 := by
  rfl
/-- Evaluation of `invLindleyPDFReal` at positive rate and sample point. -/
@[simp] theorem invLindleyPDFReal_of_pos (hβ : 0 < β) (hx : 0 < x) :
    invLindleyPDFReal β x = (β ^ 2 / (1 + β)) * ((1 + x) / x ^ 3) * Real.exp (-β / x) := by
  rw [invLindleyPDFReal_def, ite_eq_left ⟨hβ, hx⟩]
/-- `invLindleyPDFReal` vanishes on the nonpositive half-line. -/
@[simp] theorem invLindleyPDFReal_of_nonpos (hx : x ≤ 0) (β : ℝ) :
    invLindleyPDFReal β x = 0 := by rw [invLindleyPDFReal_def, ite_eq_right fun h ↦ hx.not_gt h.2]
/-- `invLindleyPDFReal` vanishes when the rate parameter is nonpositive. -/
@[simp] theorem invLindleyPDFReal_of_not_pos (hβ : β ≤ 0) (x : ℝ) :
    invLindleyPDFReal β x = 0 := by rw [invLindleyPDFReal_def, ite_eq_right fun h ↦ hβ.not_gt h.1]
/-- Nonnegativity of `invLindleyPDFReal` everywhere. -/
theorem invLindleyPDFReal_nonneg (β x : ℝ) : 0 ≤ invLindleyPDFReal β x := by
  rw [invLindleyPDFReal_def]
  split_ifs with h <;> [exact (by have := h.1; have := h.2; positivity); rfl]
/-- The `ℝ≥0∞`-valued inverse Lindley probability density function. -/
def invLindleyPDF (β x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (invLindleyPDFReal β x)
/-- Definitional expansion of `invLindleyPDF`. -/
@[simp] theorem invLindleyPDF_eq_ofReal (β x : ℝ) :
    invLindleyPDF β x = ENNReal.ofReal (invLindleyPDFReal β x) := by rfl
/-- Borel measurability of `invLindleyPDFReal β`. -/
@[fun_prop] theorem measurable_invLindleyPDFReal (β : ℝ) : Measurable (invLindleyPDFReal β) := by
  unfold invLindleyPDFReal; exact Measurable.ite (by measurability) (by fun_prop) measurable_const
/-- Borel measurability of `invLindleyPDF β`. -/
@[fun_prop] theorem measurable_invLindleyPDF (β : ℝ) : Measurable (invLindleyPDF β) :=
  (measurable_invLindleyPDFReal β).ennreal_ofReal
/-- The inverse Lindley probability measure with rate `β` (zero measure when `β ≤ 0`). -/
def invLindleyMeasure (β : ℝ) : Measure ℝ := volume.withDensity (invLindleyPDF β)
/-- Definitional expansion of `invLindleyMeasure`. -/
theorem invLindleyMeasure_def (β : ℝ) :
    invLindleyMeasure β = volume.withDensity (invLindleyPDF β) := by rfl
/-- `invLindleyMeasure β` is the zero measure when `β ≤ 0`. -/
@[simp] theorem invLindleyMeasure_of_nonpos (hβ : β ≤ 0) : invLindleyMeasure β = 0 := by
  rw [invLindleyMeasure_def, show invLindleyPDF β = 0 from funext fun x ↦ by simp [hβ],
    withDensity_zero]
/-- Every inverse Lindley measure assigns zero mass to `(-∞, 0]`. -/
@[simp] theorem invLindleyMeasure_Iic_zero (β : ℝ) : invLindleyMeasure β (Iic 0) = 0 := by
  rw [invLindleyMeasure_def, funext (invLindleyPDF_eq_ofReal β)]
  exact withDensity_ofReal_Iic_zero fun _ hx ↦ invLindleyPDFReal_of_nonpos hx β
/-- Every inverse Lindley random variable is almost surely strictly positive. -/
theorem ae_pos_invLindleyMeasure (β : ℝ) : ∀ᵐ x ∂invLindleyMeasure β, 0 < x :=
  ae_pos_of_Iic_zero (invLindleyMeasure_Iic_zero β)
/-- Every inverse Lindley measure has null singletons. -/
instance nullSingletonClass_invLindleyMeasure (β : ℝ) :
    NullSingletonClass (invLindleyMeasure β) := by rw [invLindleyMeasure_def]; infer_instance
/-- Pushing `lindleyMeasure β` forward under inversion yields `invLindleyMeasure β`. -/
theorem invLindleyMeasure_eq_map_lindleyMeasure (β : ℝ) :
    (lindleyMeasure β).map Inv.inv = invLindleyMeasure β := by
  rcases le_or_gt β 0 with hβ | hβ
  · simp [hβ]
  · rw [lindleyMeasure_def, invLindleyMeasure_def, funext (lindleyPDF_eq_ofReal β),
      funext (invLindleyPDF_eq_ofReal β)]
    refine map_withDensity_ofReal_Ioi (fun x hx ↦ lindleyPDFReal_of_nonpos hx β)
      (fun x hx ↦ invLindleyPDFReal_of_nonpos hx β) (by ext y; simp [Set.image_inv_eq_inv])
      inv_injective.injOn (fun x hx ↦ hasDerivAt_inv hx.ne') fun x hx ↦ ?_
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hx)),
      invLindleyPDFReal_of_pos hβ (inv_pos.mpr hx), lindleyPDFReal_of_pos hβ hx]
    field_simp [hx.ne']; ring
/-- For `0 < β`, `invLindleyMeasure β` is a probability measure. -/
theorem isProbabilityMeasure_invLindleyMeasure (hβ : 0 < β) :
    IsProbabilityMeasure (invLindleyMeasure β) := by
  rw [← invLindleyMeasure_eq_map_lindleyMeasure β]
  have _ := isProbabilityMeasure_lindleyMeasure hβ; infer_instance
/-- `invLindleyMeasure β` is a probability measure if and only if `0 < β`. -/
@[simp] theorem isProbabilityMeasure_invLindleyMeasure_iff (β : ℝ) :
    IsProbabilityMeasure (invLindleyMeasure β) ↔ 0 < β :=
  isProbabilityMeasure_iff_of_eq_zero (fun h ↦ invLindleyMeasure_of_nonpos (not_lt.mp h))
    isProbabilityMeasure_invLindleyMeasure
/-- Closed-form CDF of `invLindleyMeasure β` for `0 < β`. -/
theorem cdf_invLindleyMeasure_eq (hβ : 0 < β) (x : ℝ) :
    cdf (invLindleyMeasure β) x = invLindleyCDFReal β x := by
  have _ := isProbabilityMeasure_lindleyMeasure hβ
  have _ := isProbabilityMeasure_invLindleyMeasure hβ
  rcases le_or_gt x 0 with hx | hx
  · rw [invLindleyCDFReal_of_nonpos hx, cdf_eq_real, measureReal_def,
      measure_mono_null (Iic_subset_Iic.mpr hx) (invLindleyMeasure_Iic_zero β), ENNReal.toReal_zero]
  · rw [← invLindleyMeasure_eq_map_lindleyMeasure β, cdf_eq_real,
      map_measureReal_apply measurable_inv measurableSet_Iic]
    have hpre : Inv.inv ⁻¹' Iic x =ᵐ[lindleyMeasure β] Ici x⁻¹ :=
      (ae_pos_lindleyMeasure β).mono fun y hy ↦ by
        simp only [mem_preimage, mem_Iic, mem_Ici]; exact inv_le_comm₀ hy hx
    rw [measureReal_congr (hpre.trans (Ioi_ae_eq_Ici' (measure_singleton x⁻¹)).symm),
      Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_lindleyMeasure_eq hβ,
      lindleyCDFReal_of_pos hβ (inv_pos.mpr hx), invLindleyCDFReal_of_pos hβ hx]
    simp only [div_eq_mul_inv]; ring
end InverseLindley

section IPLD
/-- Real-valued CDF of the inverse power Lindley distribution (eq. (2)). -/
def ipldCDFReal (α β x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < x then (1 + (β / (1 + β)) * x ^ (-α)) * Real.exp (-β / x ^ α) else 0
/-- Definitional expansion of `ipldCDFReal`. -/
theorem ipldCDFReal_def (α β x : ℝ) : ipldCDFReal α β x =
    if 0 < α ∧ 0 < β ∧ 0 < x then (1 + (β / (1 + β)) * x ^ (-α)) * Real.exp (-β / x ^ α)
    else 0 := by rfl
/-- Evaluation of `ipldCDFReal` at valid parameters and positive point. -/
@[simp] theorem ipldCDFReal_of_pos (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    ipldCDFReal α β x = (1 + (β / (1 + β)) * x ^ (-α)) * Real.exp (-β / x ^ α) := by
  rw [ipldCDFReal_def, ite_eq_left ⟨hα, hβ, hx⟩]
/-- `ipldCDFReal` vanishes on the nonpositive half-line. -/
@[simp] theorem ipldCDFReal_of_nonpos (hx : x ≤ 0) (α β : ℝ) : ipldCDFReal α β x = 0 := by
  rw [ipldCDFReal_def, ite_eq_right fun h ↦ hx.not_gt h.2.2]
/-- `ipldCDFReal` vanishes when parameters are outside `(0, ∞) × (0, ∞)`. -/
@[simp] theorem ipldCDFReal_of_not_pos (h : ¬ (0 < α ∧ 0 < β)) (x : ℝ) :
    ipldCDFReal α β x = 0 := by rw [ipldCDFReal_def, ite_eq_right fun hx ↦ h ⟨hx.1, hx.2.1⟩]
/-- At `α = 1`, `ipldCDFReal` reduces to `invLindleyCDFReal`. -/
@[simp] theorem ipldCDFReal_one (β x : ℝ) : ipldCDFReal 1 β x = invLindleyCDFReal β x := by
  by_cases h : 0 < β ∧ 0 < x
  · rw [ipldCDFReal_of_pos one_pos h.1 h.2, invLindleyCDFReal_of_pos h.1 h.2,
      Real.rpow_neg_one, Real.rpow_one, ← div_eq_mul_inv]
  · rw [ipldCDFReal_def, invLindleyCDFReal_def, ite_eq_right fun hx ↦ h ⟨hx.2.1, hx.2.2⟩,
      ite_eq_right h]
/-- Real-valued PDF of the inverse power Lindley distribution (eq. (2)). -/
def ipldPDFReal (α β x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < x then
    (α * β ^ 2 / (1 + β)) * ((1 + x ^ α) / x ^ (2 * α + 1)) * Real.exp (-β / x ^ α)
  else 0
/-- Definitional expansion of `ipldPDFReal`. -/
theorem ipldPDFReal_def (α β x : ℝ) : ipldPDFReal α β x =
    if 0 < α ∧ 0 < β ∧ 0 < x then
      (α * β ^ 2 / (1 + β)) * ((1 + x ^ α) / x ^ (2 * α + 1)) * Real.exp (-β / x ^ α)
    else 0 := by rfl
/-- Evaluation of `ipldPDFReal` at valid parameters and positive point. -/
@[simp] theorem ipldPDFReal_of_pos (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    ipldPDFReal α β x =
      (α * β ^ 2 / (1 + β)) * ((1 + x ^ α) / x ^ (2 * α + 1)) * Real.exp (-β / x ^ α) := by
  rw [ipldPDFReal_def, ite_eq_left ⟨hα, hβ, hx⟩]
/-- `ipldPDFReal` vanishes on the nonpositive half-line. -/
@[simp] theorem ipldPDFReal_of_nonpos (hx : x ≤ 0) (α β : ℝ) : ipldPDFReal α β x = 0 := by
  rw [ipldPDFReal_def, ite_eq_right fun h ↦ hx.not_gt h.2.2]
/-- `ipldPDFReal` vanishes when parameters are outside `(0, ∞) × (0, ∞)`. -/
@[simp] theorem ipldPDFReal_of_not_pos (h : ¬ (0 < α ∧ 0 < β)) (x : ℝ) :
    ipldPDFReal α β x = 0 := by rw [ipldPDFReal_def, ite_eq_right fun hx ↦ h ⟨hx.1, hx.2.1⟩]
/-- At `α = 1`, `ipldPDFReal` reduces to `invLindleyPDFReal`. -/
@[simp] theorem ipldPDFReal_one (β x : ℝ) : ipldPDFReal 1 β x = invLindleyPDFReal β x := by
  by_cases h : 0 < β ∧ 0 < x
  · rw [ipldPDFReal_of_pos one_pos h.1 h.2, invLindleyPDFReal_of_pos h.1 h.2, Real.rpow_one,
      one_mul, show (2 : ℝ) * 1 + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  · rw [ipldPDFReal_def, invLindleyPDFReal_def, ite_eq_right fun hx ↦ h ⟨hx.2.1, hx.2.2⟩,
      ite_eq_right h]
/-- Nonnegativity of `ipldPDFReal` everywhere. -/
theorem ipldPDFReal_nonneg (α β x : ℝ) : 0 ≤ ipldPDFReal α β x := by
  rw [ipldPDFReal_def]; split_ifs with h <;>
    [exact (by have := h.1; have := h.2.1; have := h.2.2; positivity); rfl]

/-- The `ℝ≥0∞`-valued IPLD probability density function. -/
def ipldPDF (α β x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (ipldPDFReal α β x)
/-- Definitional expansion of `ipldPDF`. -/
@[simp] theorem ipldPDF_eq_ofReal (α β x : ℝ) :
    ipldPDF α β x = ENNReal.ofReal (ipldPDFReal α β x) := by rfl
/-- Borel measurability of `ipldPDFReal α β`. -/
@[fun_prop] theorem measurable_ipldPDFReal (α β : ℝ) : Measurable (ipldPDFReal α β) := by
  unfold ipldPDFReal; exact Measurable.ite (by measurability) (by fun_prop) measurable_const
/-- Borel measurability of `ipldPDF α β`. -/
@[fun_prop] theorem measurable_ipldPDF (α β : ℝ) : Measurable (ipldPDF α β) :=
  (measurable_ipldPDFReal α β).ennreal_ofReal

/-- The inverse power Lindley (IPLD) measure with shape `α` and rate `β`. -/
def ipldMeasure (α β : ℝ) : Measure ℝ := volume.withDensity (ipldPDF α β)
/-- Definitional expansion of `ipldMeasure`. -/
theorem ipldMeasure_def (α β : ℝ) : ipldMeasure α β = volume.withDensity (ipldPDF α β) := by rfl
/-- `ipldMeasure α β` is the zero measure when parameters are nonpositive. -/
@[simp] theorem ipldMeasure_of_not_pos (h : ¬ (0 < α ∧ 0 < β)) : ipldMeasure α β = 0 := by
  rw [ipldMeasure_def, show ipldPDF α β = 0 from funext fun x ↦ by simp [h], withDensity_zero]
/-- At `α = 1`, `ipldMeasure` reduces to `invLindleyMeasure`. -/
@[simp] theorem ipldMeasure_one (β : ℝ) : ipldMeasure 1 β = invLindleyMeasure β := by
  rw [ipldMeasure_def, invLindleyMeasure_def]; congr 1; ext x
  rw [ipldPDF_eq_ofReal, invLindleyPDF_eq_ofReal, ipldPDFReal_one]
/-- Every IPLD measure assigns zero mass to `(-∞, 0]`. -/
@[simp] theorem ipldMeasure_Iic_zero (α β : ℝ) : ipldMeasure α β (Iic 0) = 0 := by
  rw [ipldMeasure_def, funext (ipldPDF_eq_ofReal α β)]
  exact withDensity_ofReal_Iic_zero fun _ hx ↦ ipldPDFReal_of_nonpos hx α β
/-- Every IPLD random variable is almost surely strictly positive. -/
theorem ae_pos_ipldMeasure (α β : ℝ) : ∀ᵐ x ∂ipldMeasure α β, 0 < x :=
  ae_pos_of_Iic_zero (ipldMeasure_Iic_zero α β)
/-- Every IPLD measure has null singletons. -/
instance nullSingletonClass_ipldMeasure (α β : ℝ) : NullSingletonClass (ipldMeasure α β) := by
  rw [ipldMeasure_def]; infer_instance

/-- Pushing `invLindleyMeasure β` forward along `y ↦ y ^ α⁻¹` (`X = Y^{1/α}`) gives
`ipldMeasure α β` for `0 < α`. -/
theorem ipldMeasure_eq_map_invLindleyMeasure (hα : 0 < α) (β : ℝ) :
    (invLindleyMeasure β).map (fun y ↦ y ^ α⁻¹) = ipldMeasure α β := by
  rcases le_or_gt β 0 with hβ | hβ
  · simp [hβ, hβ.not_gt]
  · have himage : (fun y : ℝ ↦ y ^ α⁻¹) '' Ioi 0 = Ioi 0 := by
      ext x; refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ Real.rpow_pos_of_pos hy _, fun hx ↦
        ⟨x ^ α, Real.rpow_pos_of_pos hx _, by
          dsimp only; rw [← Real.rpow_mul hx.le, mul_inv_cancel₀ hα.ne', Real.rpow_one]⟩⟩
    have hinj : InjOn (fun y : ℝ ↦ y ^ α⁻¹) (Ioi 0) :=
      (Real.strictMonoOn_rpow_Ici_of_exponent_pos (inv_pos.mpr hα)).injOn.mono Ioi_subset_Ici_self
    rw [invLindleyMeasure_def, ipldMeasure_def, funext (invLindleyPDF_eq_ofReal β),
      funext (ipldPDF_eq_ofReal α β)]
    refine map_withDensity_ofReal_Ioi (fun x hx ↦ invLindleyPDFReal_of_nonpos hx β)
      (fun x hx ↦ ipldPDFReal_of_nonpos hx α β) himage hinj
      (fun y hy ↦ by simpa only [id_eq, one_mul] using
        (hasDerivAt_id y).rpow_const (p := α⁻¹) (Or.inl hy.ne')) fun y hy ↦ ?_
    have hypos := Real.rpow_pos_of_pos hy α⁻¹
    have hpow1 : (y ^ α⁻¹) ^ α = y := by
      rw [← Real.rpow_mul hy.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
    have hpow2 : (y ^ α⁻¹) ^ (2 * α + 1) = y ^ 2 * y ^ α⁻¹ := by
      rw [Real.rpow_add hypos, ← Real.rpow_mul hy.le,
        show α⁻¹ * (2 * α) = (2 : ℝ) by field_simp, Real.rpow_two, Real.rpow_one]
    rw [abs_of_pos (mul_pos (inv_pos.mpr hα) (Real.rpow_pos_of_pos hy _)),
      ipldPDFReal_of_pos hα hβ hypos, invLindleyPDFReal_of_pos hβ hy, hpow1, hpow2,
      Real.rpow_sub hy, Real.rpow_one]
    field_simp [hα.ne', hy.ne', hypos.ne']
/-- For `0 < α` and `0 < β`, `ipldMeasure α β` is a probability measure. -/
theorem isProbabilityMeasure_ipldMeasure (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (ipldMeasure α β) := by
  rw [← ipldMeasure_eq_map_invLindleyMeasure hα β]
  have _ := isProbabilityMeasure_invLindleyMeasure hβ; infer_instance
/-- `ipldMeasure α β` is a probability measure if and only if `0 < α ∧ 0 < β`. -/
@[simp] theorem isProbabilityMeasure_ipldMeasure_iff (α β : ℝ) :
    IsProbabilityMeasure (ipldMeasure α β) ↔ 0 < α ∧ 0 < β :=
  isProbabilityMeasure_iff_of_eq_zero ipldMeasure_of_not_pos
    fun h ↦ isProbabilityMeasure_ipldMeasure h.1 h.2
/-- Closed-form CDF of `ipldMeasure α β` for `0 < α` and `0 < β`. -/
theorem cdf_ipldMeasure_eq (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    cdf (ipldMeasure α β) x = ipldCDFReal α β x := by
  have _ := isProbabilityMeasure_invLindleyMeasure hβ
  have _ := isProbabilityMeasure_ipldMeasure hα hβ
  rcases le_or_gt x 0 with hx | hx
  · rw [ipldCDFReal_of_nonpos hx, cdf_eq_real, measureReal_def,
      measure_mono_null (Iic_subset_Iic.mpr hx) (ipldMeasure_Iic_zero α β), ENNReal.toReal_zero]
  · rw [← ipldMeasure_eq_map_invLindleyMeasure hα β, cdf_eq_real,
      map_measureReal_apply (by fun_prop) measurableSet_Iic]
    have hpre : (fun y : ℝ ↦ y ^ α⁻¹) ⁻¹' Iic x =ᵐ[invLindleyMeasure β] Iic (x ^ α) :=
      (ae_pos_invLindleyMeasure β).mono fun y hy ↦ by
        simp only [mem_preimage, mem_Iic]
        exact Real.rpow_inv_le_iff_of_pos hy.le hx.le hα
    rw [measureReal_congr hpre, ← cdf_eq_real, cdf_invLindleyMeasure_eq hβ,
      invLindleyCDFReal_of_pos hβ (Real.rpow_pos_of_pos hx α), ipldCDFReal_of_pos hα hβ hx,
      Real.rpow_neg hx.le, div_eq_mul_inv]
end IPLD

/-! ### Exponentiated Inverse Power Lindley Distribution (EIPLD) -/

section EIPLD
/-- Real-valued CDF of the EIPLD (eq. (3); `0` unless `0 < α, 0 < β, 0 < θ, 0 < z`). -/
def eipldCDFReal (α β θ z : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < θ ∧ 0 < z then
    ((1 + (β / (1 + β)) * z ^ (-α)) * Real.exp (-β / z ^ α)) ^ θ
  else 0
/-- Definitional expansion of `eipldCDFReal`. -/
theorem eipldCDFReal_def (α β θ z : ℝ) : eipldCDFReal α β θ z =
    if 0 < α ∧ 0 < β ∧ 0 < θ ∧ 0 < z then
      ((1 + (β / (1 + β)) * z ^ (-α)) * Real.exp (-β / z ^ α)) ^ θ
    else 0 := by rfl
/-- Evaluation of `eipldCDFReal` at valid parameters and positive point. -/
@[simp] theorem eipldCDFReal_of_pos (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : 0 < z) :
    eipldCDFReal α β θ z = ((1 + (β / (1 + β)) * z ^ (-α)) * Real.exp (-β / z ^ α)) ^ θ := by
  rw [eipldCDFReal_def, ite_eq_left ⟨hα, hβ, hθ, hz⟩]
/-- `eipldCDFReal` vanishes on the nonpositive half-line. -/
@[simp] theorem eipldCDFReal_of_nonpos (hz : z ≤ 0) (α β θ : ℝ) :
    eipldCDFReal α β θ z = 0 := by rw [eipldCDFReal_def, ite_eq_right fun h ↦ hz.not_gt h.2.2.2]
/-- `eipldCDFReal` vanishes when any parameter is nonpositive. -/
@[simp] theorem eipldCDFReal_of_not_valid (h : ¬ (0 < α ∧ 0 < β ∧ 0 < θ)) (z : ℝ) :
    eipldCDFReal α β θ z = 0 := by
  rw [eipldCDFReal_def, ite_eq_right fun hz ↦ h ⟨hz.1, hz.2.1, hz.2.2.1⟩]

/-- Real-valued PDF of the EIPLD (eq. (4); `0` unless `0 < α, 0 < β, 0 < θ, 0 < z`). -/
def eipldPDFReal (α β θ z : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < θ ∧ 0 < z then
    (α * β ^ 2 * θ / (1 + β)) * ((1 + z ^ α) / z ^ (2 * α + 1)) *
      Real.exp (-(θ * β) / z ^ α) * (1 + (β / (1 + β)) * z ^ (-α)) ^ (θ - 1)
  else 0
/-- Definitional expansion of `eipldPDFReal`. -/
theorem eipldPDFReal_def (α β θ z : ℝ) : eipldPDFReal α β θ z =
    if 0 < α ∧ 0 < β ∧ 0 < θ ∧ 0 < z then
      (α * β ^ 2 * θ / (1 + β)) * ((1 + z ^ α) / z ^ (2 * α + 1)) *
        Real.exp (-(θ * β) / z ^ α) * (1 + (β / (1 + β)) * z ^ (-α)) ^ (θ - 1)
    else 0 := by rfl
/-- Evaluation of `eipldPDFReal` at valid parameters and positive point. -/
@[simp] theorem eipldPDFReal_of_pos (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : 0 < z) :
    eipldPDFReal α β θ z =
      (α * β ^ 2 * θ / (1 + β)) * ((1 + z ^ α) / z ^ (2 * α + 1)) *
        Real.exp (-(θ * β) / z ^ α) * (1 + (β / (1 + β)) * z ^ (-α)) ^ (θ - 1) := by
  rw [eipldPDFReal_def, ite_eq_left ⟨hα, hβ, hθ, hz⟩]
/-- `eipldPDFReal` vanishes on the nonpositive half-line. -/
@[simp] theorem eipldPDFReal_of_nonpos (hz : z ≤ 0) (α β θ : ℝ) :
    eipldPDFReal α β θ z = 0 := by rw [eipldPDFReal_def, ite_eq_right fun h ↦ hz.not_gt h.2.2.2]
/-- `eipldPDFReal` vanishes when any parameter is nonpositive. -/
@[simp] theorem eipldPDFReal_of_not_valid (h : ¬ (0 < α ∧ 0 < β ∧ 0 < θ)) (z : ℝ) :
    eipldPDFReal α β θ z = 0 := by
  rw [eipldPDFReal_def, ite_eq_right fun hz ↦ h ⟨hz.1, hz.2.1, hz.2.2.1⟩]
/-- The `ℝ≥0∞`-valued EIPLD probability density function. -/
def eipldPDF (α β θ z : ℝ) : ℝ≥0∞ := ENNReal.ofReal (eipldPDFReal α β θ z)
/-- Definitional expansion of `eipldPDF`. -/
@[simp] theorem eipldPDF_eq_ofReal (α β θ z : ℝ) :
    eipldPDF α β θ z = ENNReal.ofReal (eipldPDFReal α β θ z) := by rfl
/-- Strict positivity of `eipldPDFReal` at valid parameters and positive sample point. -/
theorem eipldPDFReal_pos (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : 0 < z) :
    0 < eipldPDFReal α β θ z := by rw [eipldPDFReal_of_pos hα hβ hθ hz]; positivity
/-- Nonnegativity of `eipldPDFReal` everywhere. -/
theorem eipldPDFReal_nonneg (α β θ z : ℝ) : 0 ≤ eipldPDFReal α β θ z := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < θ ∧ 0 < z
  · exact (eipldPDFReal_pos h.1 h.2.1 h.2.2.1 h.2.2.2).le
  · rw [eipldPDFReal_def, ite_eq_right h]
/-- Nonnegativity of `eipldCDFReal` everywhere. -/
theorem eipldCDFReal_nonneg (α β θ z : ℝ) : 0 ≤ eipldCDFReal α β θ z := by
  rw [eipldCDFReal_def]
  split_ifs with h <;> [exact (by have := h.2.1; have := h.2.2.2; positivity); rfl]
/-- Strict positivity of `eipldCDFReal` at valid parameters and positive point. -/
theorem eipldCDFReal_pos (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : 0 < z) :
    0 < eipldCDFReal α β θ z := by rw [eipldCDFReal_of_pos hα hβ hθ hz]; positivity

private lemma ipld_core_lt_one (hβ : 0 < β) (hz : 0 < z) :
    (1 + (β / (1 + β)) * z ^ (-α)) * Real.exp (-β / z ^ α) < 1 := by
  set u : ℝ := β / z ^ α
  have h1 : 1 + (β / (1 + β)) * z ^ (-α) < Real.exp u := by
    have hu : 0 < u := div_pos hβ (Real.rpow_pos_of_pos hz α)
    have hfrac : (β / (1 + β)) * z ^ (-α) = u / (1 + β) := by
      dsimp only [u]; rw [Real.rpow_neg hz.le]; ring
    linarith [div_lt_self hu (by linarith : 1 < 1 + β), Real.add_one_le_exp u]
  have hmul := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-u))
  dsimp only [u] at hmul; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  simpa only [← neg_div] using hmul
/-- `eipldCDFReal` is strictly less than `1` everywhere. -/
theorem eipldCDFReal_lt_one (α β θ z : ℝ) : eipldCDFReal α β θ z < 1 := by
  rw [eipldCDFReal_def]; split_ifs with h
  · exact Real.rpow_lt_one (by positivity [h.2.1, h.2.2.2]) (ipld_core_lt_one h.2.1 h.2.2.2)
      h.2.2.1
  · exact zero_lt_one
/-- Borel measurability of `eipldCDFReal α β θ`. -/
@[fun_prop] theorem measurable_eipldCDFReal (α β θ : ℝ) : Measurable (eipldCDFReal α β θ) := by
  unfold eipldCDFReal; exact Measurable.ite (by measurability) (by fun_prop) measurable_const
/-- Borel measurability of `eipldPDFReal α β θ`. -/
@[fun_prop] theorem measurable_eipldPDFReal (α β θ : ℝ) : Measurable (eipldPDFReal α β θ) := by
  unfold eipldPDFReal; exact Measurable.ite (by measurability) (by fun_prop) measurable_const
/-- Borel measurability of `eipldPDF α β θ`. -/
@[fun_prop] theorem measurable_eipldPDF (α β θ : ℝ) : Measurable (eipldPDF α β θ) :=
  (measurable_eipldPDFReal α β θ).ennreal_ofReal
/-- Continuity of `eipldPDFReal α β θ` on `(0, ∞)`. -/
theorem continuousOn_eipldPDFReal (α β θ : ℝ) : ContinuousOn (eipldPDFReal α β θ) (Ioi 0) := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < θ
  · obtain ⟨hα, hβ, hθ⟩ := h
    have hcont : ContinuousOn (fun z ↦
        (α * β ^ 2 * θ / (1 + β)) * ((1 + z ^ α) / z ^ (2 * α + 1)) *
          Real.exp (-(θ * β) / z ^ α) * (1 + (β / (1 + β)) * z ^ (-α)) ^ (θ - 1)) (Ioi 0) :=
      fun z (hz : 0 < z) ↦ ContinuousAt.continuousWithinAt
        (by fun_prop (disch := first | exact Or.inl (by positivity) | positivity))
    exact hcont.congr fun z hz ↦ eipldPDFReal_of_pos hα hβ hθ hz
  · exact continuousOn_const.congr fun z _ ↦ eipldPDFReal_of_not_valid h z
/-- Right-hand limit of `eipldCDFReal α β θ` at `0⁺` is `0`. -/
theorem tendsto_eipldCDFReal_nhdsGT_zero (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) :
    Tendsto (eipldCDFReal α β θ) (𝓝[>] 0) (𝓝 0) := by
  have hu : Tendsto (fun z : ℝ ↦ β / z ^ α) (𝓝[>] 0) atTop := by
    refine (Tendsto.const_mul_atTop hβ
      (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hα))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    rw [Real.rpow_neg hz.le, div_eq_mul_inv]
  have hlin : Tendsto (fun u : ℝ ↦ (1 + u / (1 + β)) * Real.exp (-u)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simpa only [mul_zero, add_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.add
      ((tendsto_const_nhds (x := (1 + β)⁻¹)).mul h2)).congr fun u ↦ by ring
  have hcore : Tendsto (fun z : ℝ ↦
      (1 + (β / (1 + β)) * z ^ (-α)) * Real.exp (-β / z ^ α)) (𝓝[>] 0) (𝓝 0) := by
    refine (hlin.comp hu).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    simp only [Function.comp_def, Real.rpow_neg hz.le, div_eq_mul_inv, neg_mul]; ring_nf
  simpa [Real.zero_rpow hθ.ne'] using
    ((Real.continuous_rpow_const hθ.le).continuousAt.tendsto.comp hcore).congr'
      (eventually_nhdsWithin_of_forall fun z hz ↦ (eipldCDFReal_of_pos hα hβ hθ hz).symm)
/-- Right continuity of `eipldCDFReal α β θ` on `[0, ∞)` at `0`. -/
theorem continuousWithinAt_eipldCDFReal_zero (α β θ : ℝ) :
    ContinuousWithinAt (eipldCDFReal α β θ) (Ici 0) 0 := by
  rw [ContinuousWithinAt, eipldCDFReal_of_nonpos le_rfl,
    show Ici (0 : ℝ) = insert 0 (Ioi 0) by ext; simp [le_iff_eq_or_lt], nhdsWithin_insert,
    tendsto_sup]
  refine ⟨by simpa [eipldCDFReal_of_nonpos le_rfl] using
    tendsto_pure_nhds (eipldCDFReal α β θ) 0, ?_⟩
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < θ
  · exact tendsto_eipldCDFReal_nhdsGT_zero h.1 h.2.1 h.2.2
  · exact tendsto_const_nhds.congr fun z ↦ (eipldCDFReal_of_not_valid h z).symm
/-- Global continuity of `eipldCDFReal α β θ` on `ℝ`. -/
theorem continuous_eipldCDFReal (α β θ : ℝ) : Continuous (eipldCDFReal α β θ) := by
  rw [continuous_iff_continuousAt]; intro z
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · exact (continuousAt_const (y := (0 : ℝ))).congr (eventually_of_mem (Iio_mem_nhds hz)
      fun t ht ↦ (eipldCDFReal_of_nonpos (le_of_lt ht) α β θ).symm)
  · rw [ContinuousAt, ← nhdsWithin_univ, ← Iic_union_Ioi (a := (0 : ℝ)), nhdsWithin_union,
      tendsto_sup]
    exact ⟨tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by
        rw [eipldCDFReal_of_nonpos ht, eipldCDFReal_of_nonpos le_rfl]),
      (continuousWithinAt_eipldCDFReal_zero α β θ).mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)⟩
  · by_cases h : 0 < α ∧ 0 < β ∧ 0 < θ
    · obtain ⟨hα, hβ, hθ⟩ := h
      have hcont : ContinuousAt (fun t ↦
          ((1 + (β / (1 + β)) * t ^ (-α)) * Real.exp (-β / t ^ α)) ^ θ) z := by
        fun_prop (disch := first | exact Or.inl (by positivity) | positivity)
      exact hcont.congr (eventually_of_mem (Ioi_mem_nhds hz)
        fun t ht ↦ (eipldCDFReal_of_pos hα hβ hθ ht).symm)
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (Eventually.of_forall fun t ↦ (eipldCDFReal_of_not_valid h t).symm)
/-- Limit of `eipldCDFReal α β θ z` as `z → +∞` is `1`. -/
theorem tendsto_eipldCDFReal_atTop (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) :
    Tendsto (eipldCDFReal α β θ) atTop (𝓝 1) := by
  have hcore : Tendsto (fun z : ℝ ↦
      (1 + (β / (1 + β)) * z ^ (-α)) * Real.exp (-β / z ^ α)) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := β / (1 + β))).mul (tendsto_rpow_neg_atTop hα))
    have h2 : Tendsto (fun z : ℝ ↦ Real.exp (-β / z ^ α)) atTop (𝓝 (Real.exp (-β * 0))) :=
      (Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := -β)).mul (tendsto_rpow_atTop hα).inv_tendsto_atTop)).congr
        fun z ↦ by simp only [Function.comp_def, Pi.inv_apply, div_eq_mul_inv]
    simpa only [mul_zero, add_zero, Real.exp_zero, mul_one] using h1.mul h2
  simpa [Real.one_rpow] using
    ((Real.continuousAt_rpow_const _ θ (Or.inl one_ne_zero)).tendsto.comp hcore).congr'
      (by filter_upwards [Ioi_mem_atTop 0] with z hz; exact (eipldCDFReal_of_pos hα hβ hθ hz).symm)
/-- Derivative of `ipldCDFReal α β` at every positive point `z` for `0 < α` and `0 < β`. -/
theorem hasDerivAt_ipldCDFReal (hα : 0 < α) (hβ : 0 < β) (hz : 0 < z) :
    HasDerivAt (ipldCDFReal α β) (ipldPDFReal α β z) z := by
  let g : ℝ → ℝ := fun t ↦ (1 + (β / (1 + β)) * t ^ (-α)) * Real.exp (-β * t ^ (-α))
  have heq : ipldCDFReal α β =ᶠ[𝓝 z] g := by
    filter_upwards [Ioi_mem_nhds hz] with t ht
    rw [ipldCDFReal_of_pos hα hβ ht]; dsimp only [g]; rw [Real.rpow_neg ht.le, div_eq_mul_inv (-β)]
  have hu : HasDerivAt (fun t : ℝ ↦ t ^ (-α)) ((-α) * z ^ (-α - 1)) z := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id z).rpow_const (p := -α) (Or.inl hz.ne')
  refine ((((hu.const_mul _).const_add 1).mul (hu.const_mul (-β)).exp).congr_deriv ?_)
    |>.congr_of_eventuallyEq heq
  rw [ipldPDFReal_of_pos hα hβ hz, Real.rpow_neg hz.le, div_eq_mul_inv (-β),
    show z ^ (2 * α + 1) = z ^ α * z ^ (α + 1) by rw [← Real.rpow_add hz]; congr 1; ring,
    show z ^ (-α - 1) = (z ^ (α + 1))⁻¹ by rw [← Real.rpow_neg hz.le]; congr 1; ring]
  have := (Real.rpow_pos_of_pos hz α).ne'; have := (Real.rpow_pos_of_pos hz (α + 1)).ne'
  have : 1 + β ≠ 0 := by linarith
  field_simp; ring
/-- Derivative of `eipldCDFReal α β θ` at every positive point `z`. -/
theorem hasDerivAt_eipldCDFReal (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : 0 < z) :
    HasDerivAt (eipldCDFReal α β θ) (eipldPDFReal α β θ z) z := by
  have heq : eipldCDFReal α β θ =ᶠ[𝓝 z] fun t ↦ (ipldCDFReal α β t) ^ θ := by
    filter_upwards [Ioi_mem_nhds hz] with t ht
    rw [eipldCDFReal_of_pos hα hβ hθ ht, ipldCDFReal_of_pos hα hβ ht]
  have hipld_pos : 0 < ipldCDFReal α β z := by rw [ipldCDFReal_of_pos hα hβ hz]; positivity
  refine ((hasDerivAt_ipldCDFReal hα hβ hz).rpow_const (Or.inl hipld_pos.ne') |>.congr_deriv ?_)
    |>.congr_of_eventuallyEq heq
  rw [ipldPDFReal_of_pos hα hβ hz, ipldCDFReal_of_pos hα hβ hz, eipldPDFReal_of_pos hα hβ hθ hz,
    Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    ← show Real.exp (-β / z ^ α) ^ (θ - 1) * Real.exp (-β / z ^ α) =
      Real.exp (-(θ * β) / z ^ α) by rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring]
  ring
/-- Strict monotonicity of `eipldCDFReal α β θ` on `[0, ∞)`. -/
theorem strictMonoOn_eipldCDFReal (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) :
    StrictMonoOn (eipldCDFReal α β θ) (Ici 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (continuous_eipldCDFReal α β θ).continuousOn (f' := eipldPDFReal α β θ)
    (fun _ hz ↦
      (hasDerivAt_eipldCDFReal hα hβ hθ (by simpa [interior_Ici] using hz)).hasDerivWithinAt)
    (fun _ hz ↦ eipldPDFReal_pos hα hβ hθ (by simpa [interior_Ici] using hz))
/-- The EIPLD probability measure with parameters `α`, `β`, `θ` (zero measure off `(0, ∞)^3`). -/
def eipldMeasure (α β θ : ℝ) : Measure ℝ := volume.withDensity (eipldPDF α β θ)
/-- Definitional expansion of `eipldMeasure`. -/
theorem eipldMeasure_def (α β θ : ℝ) :
    eipldMeasure α β θ = volume.withDensity (eipldPDF α β θ) := by rfl
/-- `eipldMeasure α β θ` is the zero measure when any parameter is nonpositive. -/
@[simp] theorem eipldMeasure_of_not_valid (h : ¬ (0 < α ∧ 0 < β ∧ 0 < θ)) :
    eipldMeasure α β θ = 0 := by
  rw [eipldMeasure_def, show eipldPDF α β θ = 0 from funext fun z ↦ by simp [h], withDensity_zero]
/-- Every EIPLD measure assigns zero mass to `(-∞, 0]`. -/
@[simp] theorem eipldMeasure_Iic_zero (α β θ : ℝ) : eipldMeasure α β θ (Iic 0) = 0 := by
  rw [eipldMeasure_def, funext (eipldPDF_eq_ofReal α β θ)]
  exact withDensity_ofReal_Iic_zero fun _ hz ↦ eipldPDFReal_of_nonpos hz α β θ
/-- Every EIPLD random variable is almost surely strictly positive. -/
theorem ae_pos_eipldMeasure (α β θ : ℝ) : ∀ᵐ z ∂eipldMeasure α β θ, 0 < z :=
  ae_pos_of_Iic_zero (eipldMeasure_Iic_zero α β θ)
/-- Every EIPLD measure has null singletons. -/
instance nullSingletonClass_eipldMeasure (α β θ : ℝ) : NullSingletonClass (eipldMeasure α β θ) := by
  rw [eipldMeasure_def]; infer_instance
private lemma eipld_bundle (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) :
    ∫ z in Ioi 0, eipldPDFReal α β θ z = 1 ∧ Integrable (eipldPDFReal α β θ) ∧
      ∫⁻ z, eipldPDF α β θ z = 1 ∧ IsProbabilityMeasure (eipldMeasure α β θ) ∧
      ∀ z, cdf (eipldMeasure α β θ) z = eipldCDFReal α β θ z := by
  rw [eipldMeasure_def, funext (eipldPDF_eq_ofReal α β θ)]
  exact isProbabilityMeasure_and_cdf_of_hasDerivAt_Ioi
    (fun z hz ↦ eipldCDFReal_of_nonpos hz α β θ)
    (fun z hz ↦ eipldPDFReal_of_nonpos hz α β θ) (eipldPDFReal_nonneg α β θ)
    (continuousWithinAt_eipldCDFReal_zero α β θ)
    (fun _ hz ↦ hasDerivAt_eipldCDFReal hα hβ hθ hz) (tendsto_eipldCDFReal_atTop hα hβ hθ)
/-- The EIPLD real density integrates to `1` over `(0, ∞)` at valid parameters. -/
theorem integral_Ioi_eipldPDFReal_eq_one (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) :
    ∫ z in Ioi 0, eipldPDFReal α β θ z = 1 := (eipld_bundle hα hβ hθ).1
/-- Integrability of `eipldPDFReal α β θ` on `ℝ`. -/
theorem integrable_eipldPDFReal (α β θ : ℝ) : Integrable (eipldPDFReal α β θ) := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < θ
  · exact (eipld_bundle h.1 h.2.1 h.2.2).2.1
  · rw [show eipldPDFReal α β θ = 0 from funext fun z ↦ eipldPDFReal_of_not_valid h z]
    exact integrable_zero ℝ ℝ volume
/-- The `ℝ≥0∞`-valued EIPLD density integrates to `1` at valid parameters. -/
theorem lintegral_eipldPDF_eq_one (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) :
    ∫⁻ z, eipldPDF α β θ z = 1 := (eipld_bundle hα hβ hθ).2.2.1
/-- For positive parameters `α, β, θ`, `eipldMeasure α β θ` is a probability measure. -/
theorem isProbabilityMeasure_eipldMeasure (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) :
    IsProbabilityMeasure (eipldMeasure α β θ) := (eipld_bundle hα hβ hθ).2.2.2.1
/-- `eipldMeasure α β θ` is a probability measure if and only if `0 < α ∧ 0 < β ∧ 0 < θ`. -/
@[simp] theorem isProbabilityMeasure_eipldMeasure_iff (α β θ : ℝ) :
    IsProbabilityMeasure (eipldMeasure α β θ) ↔ 0 < α ∧ 0 < β ∧ 0 < θ :=
  isProbabilityMeasure_iff_of_eq_zero eipldMeasure_of_not_valid
    fun h ↦ isProbabilityMeasure_eipldMeasure h.1 h.2.1 h.2.2
section PDFInterface
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
/-- A random variable distributed according to `eipldMeasure α β θ` has a Lebesgue density. -/
theorem hasPDF_of_hasLaw_eipldMeasure (hX : HasLaw X (eipldMeasure α β θ) P) : HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_eipldPDF α β θ).aemeasurable
    (by rwa [eipldMeasure_def] at hX)
/-- The Lebesgue density of an EIPLD random variable agrees a.e. with `eipldPDF α β θ`. -/
theorem pdf_eq_eipldPDF_of_hasLaw_eipldMeasure (hX : HasLaw X (eipldMeasure α β θ) P) :
    pdf X P volume =ᵐ[volume] eipldPDF α β θ :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity (measurable_eipldPDF α β θ).aemeasurable
    (by rwa [eipldMeasure_def] at hX)
end PDFInterface
/-- Closed-form CDF of `eipldMeasure α β θ` for positive parameters. -/
theorem cdf_eipldMeasure_eq (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (z : ℝ) :
    cdf (eipldMeasure α β θ) z = eipldCDFReal α β θ z := (eipld_bundle hα hβ hθ).2.2.2.2 z
/-- A valid EIPLD law has CDF strictly less than `1` at every finite point. -/
theorem cdf_eipldMeasure_lt_one (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (z : ℝ) :
    cdf (eipldMeasure α β θ) z < 1 := by
  rw [cdf_eipldMeasure_eq hα hβ hθ]; exact eipldCDFReal_lt_one α β θ z
/-- A valid EIPLD law has strictly positive CDF on `(0, ∞)`. -/
theorem cdf_eipldMeasure_pos (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : 0 < z) :
    0 < cdf (eipldMeasure α β θ) z := by
  rw [cdf_eipldMeasure_eq hα hβ hθ]; exact eipldCDFReal_pos hα hβ hθ hz

/-! ### Exponentiated transformation, order statistics, and special cases -/

/-- Exponentiated CDF identity `H(z) = [G(z)]^θ` linking EIPLD to IPLD for `0 < θ`. -/
theorem eipldCDFReal_eq_ipldCDFReal_rpow (α β : ℝ) (hθ : 0 < θ) (z : ℝ) :
    eipldCDFReal α β θ z = (ipldCDFReal α β z) ^ θ := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < z
  · rw [eipldCDFReal_of_pos h.1 h.2.1 hθ h.2.2, ipldCDFReal_of_pos h.1 h.2.1 h.2.2]
  · have h' : ¬ (0 < α ∧ 0 < β ∧ 0 < θ ∧ 0 < z) := fun hx ↦ h ⟨hx.1, hx.2.1, hx.2.2.2⟩
    rw [eipldCDFReal_def, ipldCDFReal_def, ite_eq_right h', ite_eq_right h, Real.zero_rpow hθ.ne']
/-- The maximum of `n` i.i.d. IPLD random variables (`0 < n`) has law `eipldMeasure α β n`. -/
theorem eipldMeasure_nat_eq_max_ipld {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (ipldMeasure α β) P) :
    P.map (fun ω ↦ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦ X i ω) =
      eipldMeasure α β n := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have _ := isProbabilityMeasure_ipldMeasure hα hβ
  have _ := isProbabilityMeasure_eipldMeasure hα hβ hn_pos
  have _ := (hlaw ⟨0, hn⟩).isProbabilityMeasure
  have _ : IsProbabilityMeasure (P.map fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      fun i ↦ X i ω) := by
    have : AEMeasurable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) P := by
      simp_rw [Finset.sup'_univ_eq_ciSup]; exact AEMeasurable.iSup fun i ↦ (hlaw i).aemeasurable
    infer_instance
  refine (Measure.cdf_eq_iff _ _).mp ?_; ext z
  rw [TauCeti.Probability.cdf_max_iid hindep hlaw z, Fintype.card_fin, cdf_ipldMeasure_eq hα hβ,
    cdf_eipldMeasure_eq hα hβ hn_pos, eipldCDFReal_eq_ipldCDFReal_rpow α β hn_pos,
    Real.rpow_natCast]
/-- Special Case 1: for `θ = 1`, `eipldCDFReal` reduces to `ipldCDFReal`. -/
@[simp] theorem eipldCDFReal_one (α β z : ℝ) : eipldCDFReal α β 1 z = ipldCDFReal α β z := by
  rw [eipldCDFReal_eq_ipldCDFReal_rpow α β one_pos, Real.rpow_one]
/-- Special Case 1: for `θ = 1`, `eipldPDFReal` reduces to `ipldPDFReal`. -/
@[simp] theorem eipldPDFReal_one (α β z : ℝ) : eipldPDFReal α β 1 z = ipldPDFReal α β z := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < z
  · rw [eipldPDFReal_of_pos h.1 h.2.1 one_pos h.2.2, ipldPDFReal_of_pos h.1 h.2.1 h.2.2,
      mul_one, one_mul, sub_self, Real.rpow_zero, mul_one]
  · have h' : ¬ (0 < α ∧ 0 < β ∧ 0 < (1 : ℝ) ∧ 0 < z) := fun hx ↦ h ⟨hx.1, hx.2.1, hx.2.2.2⟩
    rw [eipldPDFReal_def, ipldPDFReal_def, ite_eq_right h', ite_eq_right h]
/-- Special Case 1: for `θ = 1`, `eipldMeasure` reduces to `ipldMeasure`. -/
@[simp] theorem eipldMeasure_one (α β : ℝ) : eipldMeasure α β 1 = ipldMeasure α β := by
  rw [eipldMeasure_def, ipldMeasure_def]; congr 1; ext z
  rw [eipldPDF_eq_ofReal, ipldPDF_eq_ofReal, eipldPDFReal_one]
/-- Special Case 2: for `α = 1, θ = 1`, `eipldCDFReal` reduces to `invLindleyCDFReal`. -/
theorem eipldCDFReal_one_one (β z : ℝ) :
    eipldCDFReal 1 β 1 z = invLindleyCDFReal β z := by rw [eipldCDFReal_one, ipldCDFReal_one]
/-- Special Case 2: for `α = 1, θ = 1`, `eipldPDFReal` reduces to `invLindleyPDFReal`. -/
theorem eipldPDFReal_one_one (β z : ℝ) :
    eipldPDFReal 1 β 1 z = invLindleyPDFReal β z := by rw [eipldPDFReal_one, ipldPDFReal_one]
/-- Special Case 2: for `α = 1, θ = 1`, `eipldMeasure` reduces to `invLindleyMeasure`. -/
theorem eipldMeasure_one_one (β : ℝ) : eipldMeasure 1 β 1 = invLindleyMeasure β := by
  rw [eipldMeasure_one, ipldMeasure_one]
end EIPLD

/-! ### Reliability measures: survival, hazard rate, and reversed hazard rate -/

section Reliability
/-- Survival function of the EIPLD (eq. (5)): `S_z(z) = 1 - G_θ(z)`. -/
def eipldSurvival (α β θ z : ℝ) : ℝ := 1 - eipldCDFReal α β θ z
/-- Definitional expansion of `eipldSurvival`. -/
theorem eipldSurvival_def (α β θ z : ℝ) :
    eipldSurvival α β θ z = 1 - eipldCDFReal α β θ z := by rfl
/-- Evaluation of `eipldSurvival` at valid parameters and positive point. -/
@[simp] theorem eipldSurvival_of_pos (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : 0 < z) :
    eipldSurvival α β θ z =
      1 - ((1 + (β / (1 + β)) * z ^ (-α)) * Real.exp (-β / z ^ α)) ^ θ := by
  rw [eipldSurvival_def, eipldCDFReal_of_pos hα hβ hθ hz]
/-- On the nonpositive half-line, `eipldSurvival` equals `1`. -/
@[simp] theorem eipldSurvival_of_nonpos (hz : z ≤ 0) (α β θ : ℝ) :
    eipldSurvival α β θ z = 1 := by rw [eipldSurvival_def, eipldCDFReal_of_nonpos hz, sub_zero]
/-- `eipldSurvival` agrees with `ProbabilityTheory.survivalFun (eipldMeasure α β θ)`. -/
theorem eipldSurvival_eq_survivalFun (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (z : ℝ) :
    eipldSurvival α β θ z = survivalFun (eipldMeasure α β θ) z := by
  rw [eipldSurvival_def, survivalFun_def, cdf_eipldMeasure_eq hα hβ hθ]
/-- `eipldSurvival` is strictly positive everywhere. -/
theorem eipldSurvival_pos (α β θ z : ℝ) : 0 < eipldSurvival α β θ z := by
  rw [eipldSurvival_def, sub_pos]; exact eipldCDFReal_lt_one α β θ z
/-- Hazard rate function of the EIPLD (eq. (6)): `h_Z(z) = g_θ(z) / S_z(z)`. -/
def eipldHazard (α β θ z : ℝ) : ℝ := eipldPDFReal α β θ z / eipldSurvival α β θ z
/-- Definitional expansion of `eipldHazard`. -/
theorem eipldHazard_def (α β θ z : ℝ) :
    eipldHazard α β θ z = eipldPDFReal α β θ z / eipldSurvival α β θ z := by rfl
/-- Evaluation of `eipldHazard` at valid parameters and positive point (eq. (6)). -/
@[simp] theorem eipldHazard_of_pos (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : 0 < z) :
    eipldHazard α β θ z =
      ((α * β ^ 2 * θ / (1 + β)) * ((1 + z ^ α) / z ^ (2 * α + 1)) *
          Real.exp (-(θ * β) / z ^ α) * (1 + (β / (1 + β)) * z ^ (-α)) ^ (θ - 1)) /
        (1 - ((1 + (β / (1 + β)) * z ^ (-α)) * Real.exp (-β / z ^ α)) ^ θ) := by
  rw [eipldHazard_def, eipldPDFReal_of_pos hα hβ hθ hz, eipldSurvival_of_pos hα hβ hθ hz]
/-- On the nonpositive half-line, `eipldHazard` vanishes. -/
@[simp] theorem eipldHazard_of_nonpos (hz : z ≤ 0) (α β θ : ℝ) :
    eipldHazard α β θ z = 0 := by rw [eipldHazard_def, eipldPDFReal_of_nonpos hz, zero_div]
/-- `eipldHazard` agrees with the PDF divided by `survivalFun (eipldMeasure α β θ)`. -/
theorem eipldHazard_eq_pdf_div_survivalFun (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (z : ℝ) :
    eipldHazard α β θ z = eipldPDFReal α β θ z / survivalFun (eipldMeasure α β θ) z := by
  rw [eipldHazard_def, eipldSurvival_eq_survivalFun hα hβ hθ]
/-- Strict positivity of `eipldHazard` at valid parameters and positive point. -/
theorem eipldHazard_pos (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : 0 < z) :
    0 < eipldHazard α β θ z := div_pos (eipldPDFReal_pos hα hβ hθ hz) (eipldSurvival_pos α β θ z)
/-- The cumulative hazard `-Real.log (eipldSurvival α β θ)` has derivative `eipldHazard`. -/
theorem hasDerivAt_neg_log_eipldSurvival (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : 0 < z) :
    HasDerivAt (fun t ↦ -Real.log (eipldSurvival α β θ t)) (eipldHazard α β θ z) z := by
  have hd : HasDerivAt (fun t ↦ eipldSurvival α β θ t) (-eipldPDFReal α β θ z) z := by
    simpa only [eipldSurvival_def] using (hasDerivAt_eipldCDFReal hα hβ hθ hz).const_sub 1
  simpa only [eipldHazard_def, neg_div, neg_neg] using
    (hd.log (eipldSurvival_pos α β θ z).ne').fun_neg
/-- Integrated hazard on `[0, z]` equals `-Real.log (eipldSurvival α β θ z)` for `0 ≤ z`. -/
theorem integral_eipldHazard_eq (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : 0 ≤ z) :
    ∫ t in (0 : ℝ)..z, eipldHazard α β θ t = -Real.log (eipldSurvival α β θ z) := by
  rcases hz.eq_or_lt with rfl | _
  · simp
  · have _ := isProbabilityMeasure_eipldMeasure hα hβ hθ
    have hEq : (fun t ↦ eipldHazard α β θ t) =
        fun t ↦ eipldPDFReal α β θ t / (1 - cdf (eipldMeasure α β θ) t) := by
      ext t; rw [eipldHazard_def, eipldSurvival_def, cdf_eipldMeasure_eq hα hβ hθ]
    rw [hEq, TauCeti.Probability.integral_div_one_sub_cdf_of_eq_withDensity
      (by rw [eipldMeasure_def, funext (eipldPDF_eq_ofReal α β θ)])
      (measurable_eipldPDFReal α β θ).aemeasurable
      (ae_of_all _ (eipldPDFReal_nonneg α β θ))
      (measure_mono_null Iio_subset_Iic_self (eipldMeasure_Iic_zero α β θ))
      (cdf_eipldMeasure_lt_one hα hβ hθ z), cdf_eipldMeasure_eq hα hβ hθ, eipldSurvival_def]
/-- Reversed hazard rate function of the EIPLD (eq. (7)): `λ(z) = g_θ(z) / G_θ(z)`. -/
def eipldReversedHazard (α β θ z : ℝ) : ℝ := eipldPDFReal α β θ z / eipldCDFReal α β θ z
/-- Definitional expansion of `eipldReversedHazard`. -/
theorem eipldReversedHazard_def (α β θ z : ℝ) :
    eipldReversedHazard α β θ z = eipldPDFReal α β θ z / eipldCDFReal α β θ z := by rfl
/-- Evaluation of `eipldReversedHazard` at valid parameters and positive point (eq. (7)). -/
@[simp] theorem eipldReversedHazard_of_pos (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : 0 < z) :
    eipldReversedHazard α β θ z =
      ((α * β ^ 2 * θ / (1 + β)) * ((1 + z ^ α) / z ^ (2 * α + 1)) *
          Real.exp (-(θ * β) / z ^ α) * (1 + (β / (1 + β)) * z ^ (-α)) ^ (θ - 1)) /
        ((1 + (β / (1 + β)) * z ^ (-α)) * Real.exp (-β / z ^ α)) ^ θ := by
  rw [eipldReversedHazard_def, eipldPDFReal_of_pos hα hβ hθ hz, eipldCDFReal_of_pos hα hβ hθ hz]
/-- On the nonpositive half-line, `eipldReversedHazard` vanishes. -/
@[simp] theorem eipldReversedHazard_of_nonpos (hz : z ≤ 0) (α β θ : ℝ) :
    eipldReversedHazard α β θ z = 0 := by
  rw [eipldReversedHazard_def, eipldPDFReal_of_nonpos hz, zero_div]
/-- Simplified closed form of the EIPLD reversed hazard rate on `(0, ∞)`. -/
theorem eipldReversedHazard_eq_simplified (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : 0 < z) :
    eipldReversedHazard α β θ z =
      α * β ^ 2 * θ * (1 + z ^ α) / (z ^ (α + 1) * ((1 + β) * z ^ α + β)) := by
  rw [eipldReversedHazard_of_pos hα hβ hθ hz]
  set A : ℝ := 1 + (β / (1 + β)) * z ^ (-α)
  have hA : 0 < A := by positivity
  have := (Real.rpow_pos_of_pos hz α).ne'; have := (Real.rpow_pos_of_pos hz (α + 1)).ne'
  have : 1 + β ≠ 0 := by linarith
  have hprod : (1 + β) * z ^ α * A = (1 + β) * z ^ α + β := by
    dsimp only [A]; rw [Real.rpow_neg hz.le]; field_simp
  rw [Real.mul_rpow hA.le (Real.exp_pos _).le,
    show A ^ θ = A ^ (θ - 1) * A by rw [← Real.rpow_add_one hA.ne']; congr 1; ring,
    show (Real.exp (-β / z ^ α)) ^ θ = Real.exp (-(θ * β) / z ^ α) by
      rw [← Real.exp_mul]; congr 1; ring,
    show z ^ (2 * α + 1) = z ^ (α + 1) * z ^ α by rw [← Real.rpow_add hz]; congr 1; ring]
  have := (Real.rpow_pos_of_pos hA (θ - 1)).ne'; have := Real.exp_ne_zero (-(θ * β) / z ^ α)
  have := hA.ne'; rw [← hprod]; field_simp
/-- Strict positivity of `eipldReversedHazard` at valid parameters and positive point. -/
theorem eipldReversedHazard_pos (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : 0 < z) :
    0 < eipldReversedHazard α β θ z :=
  div_pos (eipldPDFReal_pos hα hβ hθ hz) (eipldCDFReal_pos hα hβ hθ hz)
/-- The log-CDF `Real.log (eipldCDFReal α β θ)` has derivative `eipldReversedHazard` on `(0, ∞)`. -/
theorem hasDerivAt_log_eipldCDFReal (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : 0 < z) :
    HasDerivAt (fun t ↦ Real.log (eipldCDFReal α β θ t)) (eipldReversedHazard α β θ z) z := by
  simpa only [eipldReversedHazard_def] using
    (hasDerivAt_eipldCDFReal hα hβ hθ hz).log (eipldCDFReal_pos hα hβ hθ hz).ne'
end Reliability
end Papers.arxiv_1808_07410
end
end
