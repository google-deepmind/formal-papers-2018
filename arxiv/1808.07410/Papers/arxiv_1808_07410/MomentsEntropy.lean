module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameesa Jan, T. R. Jan, and Peer Bilal
   Ahmad, "Exponentiated Inverse Power Lindley Distribution and its Applications",
   arXiv:1808.07410v1, https://arxiv.org/abs/1808.07410. Original paper copyright (c) 2018 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Renyi.Differential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_1808_07410.Distributions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Density
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Moments, Moment Generating Function, and Rényi Entropy of EIPLD

Formalization of Sections 3, 4, and 6 of Rameesa Jan, T. R. Jan, and Peer Bilal Ahmad,
*Exponentiated Inverse Power Lindley Distribution and its Applications* (`arXiv:1808.07410v1`).

## Main declarations

- **Gamma kernel**: `Papers.arxiv_1808_07410.integrableOn_Ioi_rpow_mul_exp_neg_div_rpow`,
  `Papers.arxiv_1808_07410.integral_Ioi_rpow_mul_exp_neg_div_rpow`.
- **Section 3 (Moments)**: `Papers.arxiv_1808_07410.integrable_rpow_eipldMeasure_iff`,
  `Papers.arxiv_1808_07410.integrable_pow_eipldMeasure_iff`,
  `Papers.arxiv_1808_07410.eipldMomentTerm`, `Papers.arxiv_1808_07410.eipldMomentTerm_def`,
  `Papers.arxiv_1808_07410.eipldMomentTerm_nat_succ_of_lt`,
  `Papers.arxiv_1808_07410.eipldMomentTerm_one_zero`,
  `Papers.arxiv_1808_07410.integral_rpow_eipldMeasure_nat_succ`,
  `Papers.arxiv_1808_07410.integral_rpow_eipldMeasure_nat_succ_tsum`,
  `Papers.arxiv_1808_07410.moment_id_eipldMeasure_nat_succ`,
  `Papers.arxiv_1808_07410.integral_rpow_ipldMeasure`,
  `Papers.arxiv_1808_07410.not_summable_eipldMomentTerm_half`,
  `Papers.arxiv_1808_07410.integral_rpow_eipldMeasure_half_ne_tsum`.
- **Section 4 (MGF)**: `Papers.arxiv_1808_07410.not_integrable_exp_mul_eipldMeasure`,
  `Papers.arxiv_1808_07410.integrable_exp_mul_eipldMeasure`,
  `Papers.arxiv_1808_07410.integrableExpSet_id_eipldMeasure`,
  `Papers.arxiv_1808_07410.mgf_id_eipldMeasure_zero`,
  `Papers.arxiv_1808_07410.mgf_id_eipldMeasure_pos_eq_zero`,
  `Papers.arxiv_1808_07410.mgf_id_eipldMeasure_neg_one_bounds`,
  `Papers.arxiv_1808_07410.tsum_eipldMomentTerm_one_neg_one_eq_one`,
  `Papers.arxiv_1808_07410.tsum_eipldMomentTerm_one_neg_one_ne_mgf`,
  `Papers.arxiv_1808_07410.tsum_double_eipldMomentTerm_one_neg_one_ne_mgf`.
- **Section 6 (Rényi Entropy)**: `Papers.arxiv_1808_07410.eipldRenyiEntropy`,
  `Papers.arxiv_1808_07410.eipldRenyiEntropy_def`,
  `Papers.arxiv_1808_07410.eipldRenyiEntropy_of_ne_one`,
  `Papers.arxiv_1808_07410.eipldRenyiEntropy_one`,
  `Papers.arxiv_1808_07410.integrable_rpow_eipldPDFReal_iff`,
  `Papers.arxiv_1808_07410.eipldRenyiSeriesTerm`,
  `Papers.arxiv_1808_07410.eipldRenyiSeriesTerm_def`,
  `Papers.arxiv_1808_07410.eipldRenyiEntropy_of_nat_mul`,
  `Papers.arxiv_1808_07410.eipldRenyiEntropy_nat_succ`,
  `Papers.arxiv_1808_07410.not_integrable_rpow_eipldPDFReal_half`,
  `Papers.arxiv_1808_07410.eipldRenyiEntropy_log_outside_ne`,
  `Papers.arxiv_1808_07410.not_summable_eipldRenyi_nonint_gamma`.

## Source correspondence

- Section 3 (`eipldnew.tex` lines 140--166): Theorem 1 (eq. (10)) for integer `θ = m + 1` and
  `r < α`, Special Case `θ = 1` (line 166), and sharp integrability threshold `r < α`.
- Section 4 (`eipldnew.tex` lines 167--197): Theorem 2 (series display at lines 170 and 196;
  integral eqs. (11)--(12)), exact exponential domain
  `integrableExpSet id (eipldMeasure α β θ) = Set.Iic 0`, and MGF values/counterexample.
- Section 6 (`eipldnew.tex` lines 236--257): differential Rényi entropy (eq. (14) and line 256),
  exact `L^γ`-integrability threshold `1 / (α + 1) < γ`, and repaired finite-sum formula when
  `γ = k : ℕ` (`2 ≤ k`) and `(m : ℝ) = k * (θ - 1)`.

## Formalization notes

- **Section 3 (Theorem 1, eq. (10), lines 142--166)**: the binomial expansion of
  `(1 + β / ((1 + β) * z ^ α)) ^ (θ - 1)` requires `β / ((1 + β) * z ^ α) < 1`, which fails
  near `z = 0⁺`. For non-integer `θ > 0`, termwise integration produces a divergent series
  (`not_summable_eipldMomentTerm_half`, `integral_rpow_eipldMeasure_half_ne_tsum`). The closed
  form holds as a finite sum when `θ = m + 1` is a positive integer and `r < α`
  (`integral_rpow_eipldMeasure_nat_succ`). Line 149 also prints `z ^ a` for `z ^ α`.
- **Section 4 (Theorem 2, lines 167--197; series display at lines 170 and 196)**: the EIPLD has
  power-law right tail of order `z ^ (-α - 1)`, so no positive exponential moment is integrable
  (`not_integrable_exp_mul_eipldMeasure`, `integrableExpSet_id_eipldMeasure`). Even for `t < 0`,
  expanding `exp (t * z)` termwise diverges because moments of order `n ≥ α` fail to exist;
  evaluating the series at lines 170 and 196 using Lean's totalized `Real.Gamma` at
  `α = β = θ = 1, t = -1` yields `1` rather than `mgf id (eipldMeasure 1 1 1) (-1) < 1`.
- **Section 6 (Rényi entropy, lines 236--257)**: integrability of `g_θ(z) ^ γ` requires
  `1 / (α + 1) < γ` (`integrable_rpow_eipldPDFReal_iff`), failing e.g. at `α = 1, γ = 1 / 2`
  (`not_integrable_rpow_eipldPDFReal_half`). Line 245 writes `^ γ` outside the integral, line 250
  writes `(α * β ^ 2 * γ / (1 + β)) ^ γ` and `exp (-γ * β * α / z ^ α)` in place of `θ`,
  line 256 leaves `log` outside the double sum (`eipldRenyiEntropy_log_outside_ne`), and the
  `j`-binomial series diverges for non-integer `γ` such as `γ = 3 / 2`
  (`not_summable_eipldRenyi_nonint_gamma`).
-/

public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Nat Topology
namespace Papers.arxiv_1808_07410

/-! ### Reusable power-inverse-exponential Gamma kernel -/

section GammaKernel

/-- The inverse-power exponential kernel `z ^ (-α * k + r - 1) * exp (-c / z ^ α)` equals its
substituted Gamma integral on `(0, ∞)` whenever `0 < α`, `0 < c`, `0 < k`, and `r < α * k`. -/
theorem integral_Ioi_rpow_mul_exp_neg_div_rpow {α c k r : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hk : 0 < k) (hr : r < α * k) :
    ∫ z in Ioi (0 : ℝ), z ^ (-α * k + r - 1) * Real.exp (-c / z ^ α) =
      α⁻¹ * c ^ (r / α - k) * Real.Gamma (k - r / α) := by
  have hpos : 0 < k - r / α := by
    rcases le_or_gt r 0 with hr0 | hr0
    · exact add_pos_of_pos_of_nonneg hk (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hr0 hα.le))
    · exact sub_pos.mpr ((div_lt_iff₀ hα).mpr (by linarith))
  have hsub := integral_comp_rpow_Ioi
    (fun z : ℝ ↦ z ^ (-α * k + r - 1) * Real.exp (-c / z ^ α)) (p := -α⁻¹)
    (neg_ne_zero.mpr (inv_ne_zero hα.ne'))
  have hrew : ∫ y in Ioi (0 : ℝ),
      (|-α⁻¹| * y ^ (-α⁻¹ - 1)) •
        ((y ^ (-α⁻¹)) ^ (-α * k + r - 1) * Real.exp (-c / (y ^ (-α⁻¹)) ^ α)) =
      α⁻¹ * ∫ y in Ioi (0 : ℝ), y ^ (k - r / α - 1) * Real.exp (-(c * y)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := hy
    have hpow1 : (y ^ (-α⁻¹)) ^ (-α * k + r - 1) = y ^ (-α⁻¹ * (-α * k + r - 1)) :=
      (Real.rpow_mul hy0.le _ _).symm
    have hpow2 : (y ^ (-α⁻¹)) ^ α = y⁻¹ := by
      rw [← Real.rpow_mul hy0.le, show -α⁻¹ * α = -1 by field_simp [hα.ne'], Real.rpow_neg_one]
    have hexp : -α⁻¹ - 1 + -(α⁻¹ * (-α * k + r - 1)) = k - r / α - 1 := by
      field_simp [hα.ne']; ring
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr hα), hpow1, hpow2, div_inv_eq_mul,
      neg_mul, mul_assoc α⁻¹ _ _, ← mul_assoc (y ^ _), ← Real.rpow_add hy0, hexp, neg_mul]
  rw [← hsub, hrew, Real.integral_rpow_mul_exp_neg_mul_Ioi hpos hc, one_div, Real.inv_rpow hc.le,
    ← Real.rpow_neg hc.le, show -(k - r / α) = r / α - k by ring, mul_assoc]

/-- Integrability of the inverse-power exponential kernel `z ^ (-α * k + r - 1) * exp (-c / z ^ α)`
on `(0, ∞)` for `0 < α`, `0 < c`, `0 < k`, and `r < α * k`. -/
theorem integrableOn_Ioi_rpow_mul_exp_neg_div_rpow {α c k r : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hk : 0 < k) (hr : r < α * k) :
    IntegrableOn (fun z : ℝ ↦ z ^ (-α * k + r - 1) * Real.exp (-c / z ^ α)) (Ioi 0) := by
  have hpos : 0 < k - r / α := sub_pos.mpr ((div_lt_iff₀ hα).mpr (by linarith))
  exact Integrable.of_integral_ne_zero <| by
    rw [integral_Ioi_rpow_mul_exp_neg_div_rpow hα hc hk hr]; positivity

end GammaKernel

/-! ### Private analytic and recurrence helpers -/

private lemma integrable_iff_integrableOn_Ioc_and_Ioi {f : ℝ → ℝ}
    (hf0 : ∀ z ≤ 0, f z = 0) :
    Integrable f volume ↔ IntegrableOn f (Ioc 0 1) ∧ IntegrableOn f (Ioi 1) := by
  have hind : (Ioi (0 : ℝ)).indicator f = f := by
    ext z; by_cases hz : 0 < z
    · simp [hz]
    · simp [hz, hf0 z (not_lt.mp hz)]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext z; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun hz ↦ (le_or_gt z 1).imp (fun h1 ↦ ⟨hz, h1⟩) id,
      fun h ↦ h.elim And.left (lt_trans zero_lt_one)⟩
  nth_rw 1 [← hind]
  rw [integrable_indicator_iff measurableSet_Ioi, hsplit, integrableOn_union]

private lemma integrableOn_Ioi_one_iff_rpow {f : ℝ → ℝ} {s cLo cHi : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 1)))
    (hcLo : 0 < cLo) (hf_nonneg : ∀ z ∈ Ioi (1 : ℝ), 0 ≤ f z)
    (hbounds : ∀ z ∈ Ioi (1 : ℝ), cLo * z ^ s ≤ f z ∧ f z ≤ cHi * z ^ s) :
    IntegrableOn f (Ioi 1) ↔ s < -1 := by
  have hequiv : IntegrableOn f (Ioi 1) ↔ IntegrableOn (fun z : ℝ ↦ z ^ s) (Ioi 1) := by
    refine ⟨fun h ↦ (h.const_mul cLo⁻¹).mono' (by fun_prop) ?_, fun h ↦
      (h.const_mul cHi).mono' hf_meas ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one hz).le _)]
      have hlo := (hbounds z hz).1
      calc z ^ s = cLo⁻¹ * (cLo * z ^ s) := by field_simp [hcLo.ne']
        _ ≤ cLo⁻¹ * f z := by gcongr
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      rw [Real.norm_of_nonneg (hf_nonneg z hz)]; exact (hbounds z hz).2
  rw [hequiv, integrableOn_Ioi_rpow_iff zero_lt_one]

private lemma one_add_const_mul_rpow_le_on_Ioc {α a p z : ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hz : z ∈ Ioc (0 : ℝ) 1) :
    (1 + a * z ^ (-α)) ^ p ≤ (1 + a) ^ max p 0 * z ^ (-α * max p 0) := by
  have h1_le_zneg : 1 ≤ z ^ (-α) := by
    rw [Real.rpow_neg hz.1.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hz.1 α)).mpr (Real.rpow_le_one hz.1.le hz.2 hα.le)
  have h1_le_base : 1 ≤ 1 + a * z ^ (-α) := le_add_of_nonneg_right (mul_nonneg ha (by positivity))
  have hbase_le : 1 + a * z ^ (-α) ≤ (1 + a) * z ^ (-α) := by
    linarith [mul_nonneg ha (by positivity : 0 ≤ z ^ (-α))]
  calc (1 + a * z ^ (-α)) ^ p
      ≤ (1 + a * z ^ (-α)) ^ max p 0 :=
        Real.rpow_le_rpow_of_exponent_le h1_le_base (le_max_left p 0)
    _ ≤ ((1 + a) * z ^ (-α)) ^ max p 0 :=
        Real.rpow_le_rpow (by positivity) hbase_le (le_max_right p 0)
    _ = (1 + a) ^ max p 0 * z ^ (-α * max p 0) := by
        rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hz.1.le]

private lemma rpow_one_add_const_mul_bounds_on_Ioi {α a p z : ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hz : 1 < z) :
    min 1 ((1 + a) ^ p) ≤ (1 + a * z ^ (-α)) ^ p ∧
      (1 + a * z ^ (-α)) ^ p ≤ max 1 ((1 + a) ^ p) := by
  have hz0 : 0 < z := lt_trans zero_lt_one hz
  have hzneg_le : z ^ (-α) ≤ 1 := by
    rw [Real.rpow_neg hz0.le]; exact inv_le_one_of_one_le₀ (Real.one_lt_rpow hz hα).le
  have h1_le : 1 ≤ 1 + a * z ^ (-α) := le_add_of_nonneg_right (mul_nonneg ha (by positivity))
  have h_le : 1 + a * z ^ (-α) ≤ 1 + a := by linarith [mul_le_of_le_one_right ha hzneg_le]
  rcases le_or_gt 0 p with hp | hp
  · exact ⟨(min_le_left _ _).trans (by simpa using Real.rpow_le_rpow zero_le_one h1_le hp),
      (Real.rpow_le_rpow (by positivity) h_le hp).trans (le_max_right _ _)⟩
  · have hhi : (1 + a * z ^ (-α)) ^ p ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one h1_le hp.le
    exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by positivity) h_le hp.le),
      hhi.trans (le_max_left _ _)⟩

private lemma integrable_eipldPDFReal_rpow_mul_rpow_iff {α β θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) {γ : ℝ} (hγ : 0 < γ) (r : ℝ) :
    Integrable (fun z : ℝ ↦ (eipldPDFReal α β θ z) ^ γ * z ^ r) volume ↔
      1 + r < γ * (α + 1) := by
  rw [integrable_iff_integrableOn_Ioc_and_Ioi fun z hz ↦ by
    simp [eipldPDFReal_of_nonpos hz, Real.zero_rpow hγ.ne']]
  set a : ℝ := β / (1 + β)
  have ha : 0 ≤ a := by positivity
  set A : ℝ := α * β ^ 2 * θ / (1 + β)
  have hA : 0 < A := by positivity
  have hmeas : Measurable (fun z : ℝ ↦ (eipldPDFReal α β θ z) ^ γ * z ^ r) :=
    ((measurable_eipldPDFReal α β θ).pow_const γ).mul (measurable_id.pow_const r)
  have hIoc : IntegrableOn (fun z : ℝ ↦ (eipldPDFReal α β θ z) ^ γ * z ^ r) (Ioc 0 1) := by
    set M : ℝ := max (γ * (θ - 1)) 0
    set K : ℝ := max (2 * γ + M) ((1 - γ + r) / α + 1)
    have hK_ge : 2 * γ + M ≤ K := le_max_left _ _
    have hK_pos : 0 < K := lt_of_lt_of_le (by have : 0 ≤ M := le_max_right _ _; linarith) hK_ge
    have hr_lt : 1 - γ + r < α * K := by
      rw [← div_lt_iff₀' hα]; linarith [le_max_right (2 * γ + M) ((1 - γ + r) / α + 1)]
    have hker : IntegrableOn
        (fun z : ℝ ↦ z ^ (-α * K + (1 - γ + r) - 1) * Real.exp (-(γ * θ * β) / z ^ α))
        (Ioc 0 1) :=
      (integrableOn_Ioi_rpow_mul_exp_neg_div_rpow hα (by positivity : 0 < γ * θ * β)
        hK_pos hr_lt).mono_set (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from Ioc_subset_Ioi_self)
    refine (hker.const_mul (A ^ γ * 2 ^ γ * (1 + a) ^ M)).mono' hmeas.aestronglyMeasurable.restrict
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have hz0 : 0 < z := hz.1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (eipldPDFReal_nonneg _ _ _ _) _)
      (Real.rpow_nonneg hz0.le _)), eipldPDFReal_of_pos hα hβ hθ hz0]
    have h1z : 1 + z ^ α ≤ 2 := by linarith [Real.rpow_le_one hz0.le hz.2 hα.le]
    have hbase_le : (1 + z ^ α) / z ^ (2 * α + 1) ≤ 2 * z ^ (-2 * α - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hz0.le, show -(2 * α + 1) = -2 * α - 1 by ring]; gcongr
    have hpow_mid : ((1 + z ^ α) / z ^ (2 * α + 1)) ^ γ ≤ 2 ^ γ * z ^ (-γ * (2 * α + 1)) :=
      (Real.rpow_le_rpow (by positivity) hbase_le hγ.le).trans_eq <| by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hz0.le]; ring_nf
    have hexp_eq : (Real.exp (-(θ * β) / z ^ α)) ^ γ = Real.exp (-(γ * θ * β) / z ^ α) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hbin_eq : ((1 + a * z ^ (-α)) ^ (θ - 1)) ^ γ =
        (1 + a * z ^ (-α)) ^ (γ * (θ - 1)) := by rw [← Real.rpow_mul (by positivity)]; congr 1; ring
    have hbin := one_add_const_mul_rpow_le_on_Ioc hα ha (p := γ * (θ - 1)) hz
    have hzr_le : z ^ (-α * (2 * γ + M) + (1 - γ + r) - 1) ≤ z ^ (-α * K + (1 - γ + r) - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hz0 hz.2 (by nlinarith [hK_ge, hα])
    have hmul : z ^ (-γ * (2 * α + 1)) * z ^ (-α * M) * z ^ r =
        z ^ (-α * (2 * γ + M) + (1 - γ + r) - 1) := by
      rw [← Real.rpow_add hz0, ← Real.rpow_add hz0]; congr 1; ring
    calc (A * ((1 + z ^ α) / z ^ (2 * α + 1)) * Real.exp (-(θ * β) / z ^ α) *
            (1 + a * z ^ (-α)) ^ (θ - 1)) ^ γ * z ^ r
        = A ^ γ * ((1 + z ^ α) / z ^ (2 * α + 1)) ^ γ * (1 + a * z ^ (-α)) ^ (γ * (θ - 1)) *
            z ^ r * Real.exp (-(γ * θ * β) / z ^ α) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity), hexp_eq, hbin_eq]; ring
      _ ≤ A ^ γ * (2 ^ γ * z ^ (-γ * (2 * α + 1))) * ((1 + a) ^ M * z ^ (-α * M)) *
            z ^ r * Real.exp (-(γ * θ * β) / z ^ α) := by gcongr
      _ = A ^ γ * 2 ^ γ * (1 + a) ^ M *
            (z ^ (-α * (2 * γ + M) + (1 - γ + r) - 1) * Real.exp (-(γ * θ * β) / z ^ α)) := by
          rw [← hmul]; ring
      _ ≤ A ^ γ * 2 ^ γ * (1 + a) ^ M *
            (z ^ (-α * K + (1 - γ + r) - 1) * Real.exp (-(γ * θ * β) / z ^ α)) := by gcongr
  set cLo : ℝ := A ^ γ * Real.exp (-(γ * θ * β)) * min 1 ((1 + a) ^ (γ * (θ - 1)))
  set cHi : ℝ := A ^ γ * 2 ^ γ * 1 * max 1 ((1 + a) ^ (γ * (θ - 1)))
  have hIoi_equiv : IntegrableOn (fun z : ℝ ↦ (eipldPDFReal α β θ z) ^ γ * z ^ r) (Ioi 1) ↔
      -γ * (α + 1) + r < -1 := by
    refine integrableOn_Ioi_one_iff_rpow (cLo := cLo) (cHi := cHi)
      hmeas.aestronglyMeasurable.restrict (by positivity)
      (fun z hz ↦ mul_nonneg (Real.rpow_nonneg (eipldPDFReal_nonneg _ _ _ _) _)
        (Real.rpow_nonneg (lt_trans zero_lt_one hz).le _)) fun z hz ↦ ?_
    have hz0 : 0 < z := lt_trans zero_lt_one hz
    have h1_lt_za : 1 < z ^ α := Real.one_lt_rpow hz hα
    have hdiv_pow : (z ^ α / z ^ (2 * α + 1)) ^ γ = z ^ (-γ * (α + 1)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hz0.le, ← Real.rpow_add hz0, ← Real.rpow_mul hz0.le]
      congr 1; ring
    have hmid_lo : z ^ (-γ * (α + 1)) ≤ ((1 + z ^ α) / z ^ (2 * α + 1)) ^ γ :=
      hdiv_pow ▸ Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)) hγ.le
    have hmid_hi : ((1 + z ^ α) / z ^ (2 * α + 1)) ^ γ ≤ 2 ^ γ * z ^ (-γ * (α + 1)) := by
      rw [← hdiv_pow, ← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity)
        (by rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) (by positivity))
        hγ.le
    have hexp_eq : (Real.exp (-(θ * β) / z ^ α)) ^ γ = Real.exp (-(γ * θ * β) / z ^ α) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hexp_lo : Real.exp (-(γ * θ * β)) ≤ (Real.exp (-(θ * β) / z ^ α)) ^ γ := by
      rw [hexp_eq, Real.exp_le_exp, neg_div, neg_le_neg_iff, div_eq_mul_inv]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ h1_lt_za.le)
    have hexp_hi : (Real.exp (-(θ * β) / z ^ α)) ^ γ ≤ 1 := by
      rw [hexp_eq, Real.exp_le_one_iff, neg_div, neg_nonpos]
      exact div_nonneg (by positivity) (lt_trans zero_lt_one h1_lt_za).le
    have hbin_eq : ((1 + a * z ^ (-α)) ^ (θ - 1)) ^ γ =
        (1 + a * z ^ (-α)) ^ (γ * (θ - 1)) := by rw [← Real.rpow_mul (by positivity)]; congr 1; ring
    have hbin := rpow_one_add_const_mul_bounds_on_Ioi hα ha (p := γ * (θ - 1)) hz
    have hzr : z ^ (-γ * (α + 1)) * z ^ r = z ^ (-γ * (α + 1) + r) := (Real.rpow_add hz0 _ _).symm
    rw [eipldPDFReal_of_pos hα hβ hθ hz0, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), hbin_eq]
    refine ⟨?_, ?_⟩
    · calc cLo * z ^ (-γ * (α + 1) + r)
          = A ^ γ * z ^ (-γ * (α + 1)) * Real.exp (-(γ * θ * β)) *
              min 1 ((1 + a) ^ (γ * (θ - 1))) * z ^ r := by rw [← hzr]; ring
        _ ≤ A ^ γ * ((1 + z ^ α) / z ^ (2 * α + 1)) ^ γ * (Real.exp (-(θ * β) / z ^ α)) ^ γ *
              (1 + a * z ^ (-α)) ^ (γ * (θ - 1)) * z ^ r := by gcongr; exact hbin.1
    · calc (A ^ γ * ((1 + z ^ α) / z ^ (2 * α + 1)) ^ γ * (Real.exp (-(θ * β) / z ^ α)) ^ γ *
              (1 + a * z ^ (-α)) ^ (γ * (θ - 1))) * z ^ r
          ≤ A ^ γ * (2 ^ γ * z ^ (-γ * (α + 1))) * 1 * max 1 ((1 + a) ^ (γ * (θ - 1))) *
              z ^ r := by gcongr; exact hbin.2
        _ = cHi * z ^ (-γ * (α + 1) + r) := by rw [← hzr]; ring
  rw [iff_true_intro hIoc, true_and, hIoi_equiv]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ring_choose_succ (a : ℝ) (i : ℕ) :
    Ring.choose a (i + 1) = Ring.choose a i * (a - i) / (i + 1) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
    descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, npow_one, npow_zero, nsmul_one,
    Nat.factorial_succ, Nat.cast_mul, mul_inv]
  push_cast; ring

/-! ### Section 3: Moments of EIPLD (Theorem 1) -/

section Moments

/-- **Exact real-power moment existence criterion** for `eipldMeasure α β θ` (`α, β, θ > 0`):
`z ↦ z ^ r` is integrable iff `r < α`. -/
@[simp]
theorem integrable_rpow_eipldMeasure_iff {α β θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (r : ℝ) :
    Integrable (fun z : ℝ ↦ z ^ r) (eipldMeasure α β θ) ↔ r < α := by
  have hdens : eipldMeasure α β θ =
      volume.withDensity fun z ↦ ENNReal.ofReal (eipldPDFReal α β θ z) := by
    rw [eipldMeasure_def, funext (eipldPDF_eq_ofReal α β θ)]
  rw [hdens, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_eipldPDFReal α β θ).aemeasurable (ae_of_all _ (eipldPDFReal_nonneg α β θ))]
  have hrew : (fun z : ℝ ↦ eipldPDFReal α β θ z • z ^ r) =
      fun z : ℝ ↦ (eipldPDFReal α β θ z) ^ (1 : ℝ) * z ^ r := by
    ext z; simp [smul_eq_mul]
  rw [hrew, integrable_eipldPDFReal_rpow_mul_rpow_iff hα hβ hθ one_pos r]
  constructor <;> intro h <;> linarith

/-- **Exact natural-power moment existence criterion** for `eipldMeasure α β θ` (`α, β, θ > 0`):
`z ↦ z ^ n` is integrable iff `(n : ℝ) < α`. -/
@[simp]
theorem integrable_pow_eipldMeasure_iff {α β θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (n : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ n) (eipldMeasure α β θ) ↔ (n : ℝ) < α := by
  simpa only [Real.rpow_natCast] using integrable_rpow_eipldMeasure_iff hα hβ hθ (n : ℝ)

/-- Individual term in the series formula of Theorem 1 (`eipldnew.tex` eq. (10)) for the `r`-th
moment about the origin. -/
def eipldMomentTerm (α β θ r : ℝ) (i : ℕ) : ℝ :=
  (β * θ) ^ (r / α) * Ring.choose (θ - 1) i * ((θ * (β + 1)) ^ (i + 1))⁻¹ *
    (i + 1 - r / α + θ * β) * Real.Gamma (i + 1 - r / α)

/-- Definitional expansion of `eipldMomentTerm`. -/
theorem eipldMomentTerm_def (α β θ r : ℝ) (i : ℕ) :
    eipldMomentTerm α β θ r i =
      (β * θ) ^ (r / α) * Ring.choose (θ - 1) i * ((θ * (β + 1)) ^ (i + 1))⁻¹ *
        (i + 1 - r / α + θ * β) * Real.Gamma (i + 1 - r / α) := by rfl

/-- When `θ = m + 1` is a positive integer, `eipldMomentTerm` vanishes for all `i > m`. -/
theorem eipldMomentTerm_nat_succ_of_lt {α β r : ℝ} {m i : ℕ} (hi : m < i) :
    eipldMomentTerm α β (m + 1 : ℕ) r i = 0 := by
  rw [eipldMomentTerm_def, show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
    Ring.choose_natCast, Nat.choose_eq_zero_of_lt hi]
  simp

/-- At `θ = 1` and `i = 0`, `eipldMomentTerm` reduces to the IPLD moment expression. -/
@[simp, grind =]
theorem eipldMomentTerm_one_zero (α β r : ℝ) :
    eipldMomentTerm α β 1 r 0 =
      β ^ (r / α) * (1 + β - r / α) / (1 + β) * Real.Gamma (1 - r / α) := by
  rw [eipldMomentTerm_def]
  simp only [mul_one, sub_self, Ring.choose_zero_right, zero_add, pow_one, one_mul,
    Nat.cast_zero]
  rw [div_eq_mul_inv]
  ring

/-- **Theorem 1 (repaired for positive integer `θ = m + 1`)**: when `0 < α`, `0 < β`, `r < α`,
and `θ = m + 1`, the `r`-th moment of `eipldMeasure α β (m + 1)` equals the finite sum of
`eipldMomentTerm α β (m + 1) r i` over `i < m + 1`. -/
theorem integral_rpow_eipldMeasure_nat_succ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ)
    {r : ℝ} (hr : r < α) :
    ∫ z, z ^ r ∂eipldMeasure α β (m + 1 : ℕ) =
      ∑ i ∈ Finset.range (m + 1), eipldMomentTerm α β (m + 1 : ℕ) r i := by
  set θ : ℝ := ((m + 1 : ℕ) : ℝ)
  have hθ : 0 < θ := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hc : 0 < θ * β := mul_pos hθ hβ
  have hdens : eipldMeasure α β θ =
      volume.withDensity fun z ↦ ENNReal.ofReal (eipldPDFReal α β θ z) := by
    rw [eipldMeasure_def, funext (eipldPDF_eq_ofReal α β θ)]
  rw [hdens, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_eipldPDFReal α β θ).aemeasurable (ae_of_all _ (eipldPDFReal_nonneg α β θ))]
  simp_rw [smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun z hz ↦ by
    rw [eipldPDFReal_of_nonpos (not_lt.mp (mem_Ioi.not.mp hz)), zero_mul]]
  set C : ℝ := α * β ^ 2 * θ / (1 + β)
  let g : ℕ → ℝ → ℝ := fun i z ↦
    C * (m.choose i : ℝ) * (β / (1 + β)) ^ i *
      (z ^ (-α * (i + 2 : ℕ) + r - 1) * Real.exp (-(θ * β) / z ^ α) +
        z ^ (-α * (i + 1 : ℕ) + r - 1) * Real.exp (-(θ * β) / z ^ α))
  have hexpand : ∀ z ∈ Ioi (0 : ℝ),
      eipldPDFReal α β θ z * z ^ r = ∑ i ∈ Finset.range (m + 1), g i z := by
    intro z hz
    have hz0 : 0 < z := hz
    rw [eipldPDFReal_of_pos hα hβ hθ hz0]
    have hm_exp : (1 + (β / (1 + β)) * z ^ (-α)) ^ (θ - 1) =
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (β / (1 + β)) ^ i * z ^ (-α * (i : ℝ)) := by
      rw [show θ - 1 = (m : ℝ) by dsimp only [θ]; push_cast; ring,
        Real.rpow_natCast, add_comm (1 : ℝ), add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_pow, mul_one, mul_pow, ← Real.rpow_natCast (z ^ (-α)) i, ← Real.rpow_mul hz0.le]
      ring
    have hz_split : (1 + z ^ α) / z ^ (2 * α + 1) * z ^ r =
        z ^ (-α * ((2 : ℕ) : ℝ) + r - 1) + z ^ (-α * ((1 : ℕ) : ℝ) + r - 1) := by
      have hdiv1 : 1 / z ^ (2 * α + 1) * z ^ r = z ^ (-α * ((2 : ℕ) : ℝ) + r - 1) := by
        rw [one_div, ← Real.rpow_neg hz0.le, ← Real.rpow_add hz0]; congr 1; push_cast; ring
      have hdiv2 : z ^ α / z ^ (2 * α + 1) * z ^ r = z ^ (-α * ((1 : ℕ) : ℝ) + r - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hz0.le, ← Real.rpow_add hz0, ← Real.rpow_add hz0]
        congr 1; push_cast; ring
      rw [add_div, add_mul, hdiv1, hdiv2]
    rw [show C * ((1 + z ^ α) / z ^ (2 * α + 1)) * Real.exp (-(θ * β) / z ^ α) *
          (1 + (β / (1 + β)) * z ^ (-α)) ^ (θ - 1) * z ^ r =
        (C * (((1 + z ^ α) / z ^ (2 * α + 1)) * z ^ r) * Real.exp (-(θ * β) / z ^ α)) *
          (1 + (β / (1 + β)) * z ^ (-α)) ^ (θ - 1) by ring,
      hz_split, hm_exp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [g]
    have hp1 : z ^ (-α * ((2 : ℕ) : ℝ) + r - 1) * z ^ (-α * (i : ℝ)) =
        z ^ (-α * (i + 2 : ℕ) + r - 1) := by rw [← Real.rpow_add hz0]; congr 1; push_cast; ring
    have hp2 : z ^ (-α * ((1 : ℕ) : ℝ) + r - 1) * z ^ (-α * (i : ℝ)) =
        z ^ (-α * (i + 1 : ℕ) + r - 1) := by rw [← Real.rpow_add hz0]; congr 1; push_cast; ring
    calc C * (z ^ (-α * ((2 : ℕ) : ℝ) + r - 1) + z ^ (-α * ((1 : ℕ) : ℝ) + r - 1)) *
          Real.exp (-(θ * β) / z ^ α) * ((m.choose i : ℝ) * (β / (1 + β)) ^ i * z ^ (-α * (i : ℝ)))
        = C * (m.choose i : ℝ) * (β / (1 + β)) ^ i *
            ((z ^ (-α * ((2 : ℕ) : ℝ) + r - 1) * z ^ (-α * (i : ℝ))) * Real.exp (-(θ * β) / z ^ α) +
              (z ^ (-α * ((1 : ℕ) : ℝ) + r - 1) * z ^ (-α * (i : ℝ))) *
                Real.exp (-(θ * β) / z ^ α)) := by ring
      _ = _ := by rw [hp1, hp2]
  have hint_term : ∀ (j i : ℕ), 1 ≤ j → IntegrableOn (fun z : ℝ ↦
      z ^ (-α * (i + j : ℕ) + r - 1) * Real.exp (-(θ * β) / z ^ α)) (Ioi 0) := fun j i hj ↦
    integrableOn_Ioi_rpow_mul_exp_neg_div_rpow hα hc (by positivity)
      (lt_of_lt_of_le hr (le_mul_of_one_le_right hα.le (by exact_mod_cast (by omega : 1 ≤ i + j))))
  have hint_g : ∀ i ∈ Finset.range (m + 1), IntegrableOn (g i) (Ioi 0) := fun i _ ↦
    ((hint_term 2 i (by omega)).add (hint_term 1 i (by omega))).const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioi hexpand, integral_finsetSum _ hint_g]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2_val := integral_Ioi_rpow_mul_exp_neg_div_rpow hα hc (k := (i + 2 : ℕ)) (by positivity)
    (lt_of_lt_of_le hr (le_mul_of_one_le_right hα.le (by norm_cast; omega)))
  have h1_val := integral_Ioi_rpow_mul_exp_neg_div_rpow hα hc (k := (i + 1 : ℕ)) (by positivity)
    (lt_of_lt_of_le hr (le_mul_of_one_le_right hα.le (by norm_cast; omega)))
  have hchoose : Ring.choose (θ - 1) i = (m.choose i : ℝ) := by
    rw [show θ - 1 = (m : ℝ) by dsimp only [θ]; push_cast; ring, Ring.choose_natCast]
  have hpos_s : 0 < (i : ℝ) + 1 - r / α := by
    have : r / α < 1 := (div_lt_one hα).mpr hr; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hgam : Real.Gamma ((i + 2 : ℕ) - r / α) =
      ((i : ℝ) + 1 - r / α) * Real.Gamma ((i : ℝ) + 1 - r / α) := by
    rw [show ((i + 2 : ℕ) : ℝ) - r / α = ((i : ℝ) + 1 - r / α) + 1 by push_cast; ring]
    exact Real.Gamma_add_one hpos_s.ne'
  dsimp only [g]
  rw [integral_const_mul, integral_add (hint_term 2 i (by omega)) (hint_term 1 i (by omega)),
    h2_val, h1_val, eipldMomentTerm_def, hchoose,
    show ((i + 1 : ℕ) : ℝ) - r / α = (i : ℝ) + 1 - r / α by push_cast; ring, hgam,
    Real.rpow_sub hc, Real.rpow_sub hc, Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv,
    div_eq_mul_inv, show β * θ = θ * β by ring]
  have h1b : 1 + β ≠ 0 := by linarith
  dsimp only [C]; simp_rw [show β + 1 = 1 + β by ring, mul_pow, inv_pow]
  field_simp [hα.ne', hβ.ne', hθ.ne', h1b]; ring

/-- Series form of Theorem 1 for positive integer `θ = m + 1` and `r < α`. -/
theorem integral_rpow_eipldMeasure_nat_succ_tsum {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ)
    {r : ℝ} (hr : r < α) :
    ∫ z, z ^ r ∂eipldMeasure α β (m + 1 : ℕ) =
      ∑' i : ℕ, eipldMomentTerm α β (m + 1 : ℕ) r i := by
  rw [integral_rpow_eipldMeasure_nat_succ hα hβ m hr]
  exact (tsum_eq_sum fun i hi ↦
    eipldMomentTerm_nat_succ_of_lt (by simpa [Finset.mem_range, not_lt] using hi)).symm

/-- Natural moment formula for `eipldMeasure α β (m + 1)` when `(n : ℝ) < α`. -/
theorem moment_id_eipldMeasure_nat_succ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m n : ℕ)
    (hn : (n : ℝ) < α) :
    moment id n (eipldMeasure α β (m + 1 : ℕ)) =
      ∑ i ∈ Finset.range (m + 1), eipldMomentTerm α β (m + 1 : ℕ) n i := by
  rw [moment_def]; simp_rw [Pi.pow_apply, id_eq, ← Real.rpow_natCast]
  exact integral_rpow_eipldMeasure_nat_succ hα hβ m hn

/-- Special case `θ = 1` (`eipldnew.tex` line 166): the `r`-th moment of the IPLD law for
`r < α`. -/
theorem integral_rpow_ipldMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {r : ℝ} (hr : r < α) :
    ∫ z, z ^ r ∂ipldMeasure α β =
      β ^ (r / α) * (1 + β - r / α) / (1 + β) * Real.Gamma (1 - r / α) := by
  rw [← eipldMeasure_one]; simpa using integral_rpow_eipldMeasure_nat_succ hα hβ 0 hr

private lemma ring_choose_neg_half_lower (i : ℕ) :
    1 ≤ ((i : ℝ) + 1) * |Ring.choose (-(1 / 2 : ℝ)) i| := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ring_choose_succ, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
    have hneg : |-(1 / 2 : ℝ) - (i : ℝ)| = (2 * (i : ℝ) + 1) / 2 := by
      rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) i])]; ring
    rw [hneg, Nat.cast_succ, show (((i : ℝ) + 1) + 1) * (|Ring.choose (-(1 / 2 : ℝ)) i| *
          ((2 * (i : ℝ) + 1) / 2) / ((i : ℝ) + 1)) =
        (((i : ℝ) + 1) * |Ring.choose (-(1 / 2 : ℝ)) i|) *
          (((i : ℝ) + 2) * (2 * (i : ℝ) + 1) / (2 * ((i : ℝ) + 1) ^ 2)) by
      have hi0 : (i : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hi0]; ring]
    have hratio : 1 ≤ ((i : ℝ) + 2) * (2 * (i : ℝ) + 1) / (2 * ((i : ℝ) + 1) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) i]
    nlinarith

private lemma gamma_nat_add_half_ge {i : ℕ} (hi : 1 ≤ i) :
    Real.Gamma (3 / 2 : ℝ) ≤ Real.Gamma ((i : ℝ) + 1 / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hstep : ((k + 1 + 1 : ℕ) : ℝ) + 1 / 2 = (((k + 1 : ℕ) : ℝ) + 1 / 2) + 1 := by
      push_cast; ring
    have hs_ge : 1 ≤ ((k + 1 : ℕ) : ℝ) + 1 / 2 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [hstep, Real.Gamma_add_one (by linarith)]
    calc Real.Gamma (3 / 2 : ℝ)
        ≤ Real.Gamma (((k + 1 : ℕ) : ℝ) + 1 / 2) := ih (by omega)
      _ = 1 * Real.Gamma (((k + 1 : ℕ) : ℝ) + 1 / 2) := (one_mul _).symm
      _ ≤ (((k + 1 : ℕ) : ℝ) + 1 / 2) * Real.Gamma (((k + 1 : ℕ) : ℝ) + 1 / 2) := by gcongr

/-- **Divergence counterexample to Theorem 1 for non-integer `θ`**: at `α = 2, β = 1, θ = 1 / 2,
r = 1`, the terms of eq. (10) are bounded away from `0` and hence not summable. -/
theorem not_summable_eipldMomentTerm_half : ¬ Summable (eipldMomentTerm 2 1 (1 / 2) 1) := by
  intro hsum
  have hlim : Tendsto (fun i : ℕ ↦ ‖eipldMomentTerm 2 1 (1 / 2) 1 i‖) atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  set c0 : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ)
  have hbound : ∀ i : ℕ, 1 ≤ i → c0 ≤ ‖eipldMomentTerm 2 1 (1 / 2) 1 i‖ := by
    intro i hi
    have hval : eipldMomentTerm 2 1 (1 / 2) 1 i =
        (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * Ring.choose (-(1 / 2 : ℝ)) i * ((i : ℝ) + 1) *
          Real.Gamma ((i : ℝ) + 1 / 2) := by
      rw [eipldMomentTerm_def, show (1 : ℝ) * (1 / 2) = 1 / 2 by norm_num,
        show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, show (1 / 2 : ℝ) * (1 + 1) = 1 by norm_num,
        one_pow, inv_one, mul_one, show (i : ℝ) + 1 - 1 / 2 + 1 / 2 * 1 = (i : ℝ) + 1 by ring,
        show (i : ℝ) + 1 - 1 / 2 = (i : ℝ) + 1 / 2 by ring]
    rw [hval, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) _),
      abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1),
      abs_of_pos (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1 / 2)),
      show (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * |Ring.choose (-(1 / 2 : ℝ)) i| * ((i : ℝ) + 1) *
          Real.Gamma ((i : ℝ) + 1 / 2) = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) *
        (((i : ℝ) + 1) * |Ring.choose (-(1 / 2 : ℝ)) i|) * Real.Gamma ((i : ℝ) + 1 / 2) by ring]
    have h1 := ring_choose_neg_half_lower i; have h2 := gamma_nat_add_half_ge hi
    calc c0 = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * 1 * Real.Gamma (3 / 2 : ℝ) := by ring
      _ ≤ _ := by gcongr
  have hle : c0 ≤ 0 := ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, hbound⟩)
  have hc0 : 0 < c0 := by positivity
  linarith

/-- Even though the first moment `∫ z, z ^ 1 ∂eipldMeasure 2 1 (1 / 2)` is finite and strictly
positive, it does not equal the totalized sum of Theorem 1's divergent series. -/
theorem integral_rpow_eipldMeasure_half_ne_tsum :
    ∫ z, z ^ (1 : ℝ) ∂eipldMeasure 2 1 (1 / 2) ≠
      ∑' i : ℕ, eipldMomentTerm 2 1 (1 / 2) 1 i := by
  rw [tsum_eq_zero_of_not_summable not_summable_eipldMomentTerm_half]
  have hdens : eipldMeasure 2 1 (1 / 2) =
      volume.withDensity fun z ↦ ENNReal.ofReal (eipldPDFReal 2 1 (1 / 2) z) := by
    rw [eipldMeasure_def, funext (eipldPDF_eq_ofReal 2 1 (1 / 2))]
  have hm : AEMeasurable (eipldPDFReal 2 1 (1 / 2)) volume :=
    (measurable_eipldPDFReal 2 1 (1 / 2)).aemeasurable
  have hnn : 0 ≤ᵐ[volume] eipldPDFReal 2 1 (1 / 2) := ae_of_all _ (eipldPDFReal_nonneg _ _ _)
  have hint : Integrable (fun z : ℝ ↦ eipldPDFReal 2 1 (1 / 2) z * z ^ (1 : ℝ)) volume := by
    have h := (integrable_rpow_eipldMeasure_iff (by norm_num : (0 : ℝ) < 2) one_pos
      (by norm_num : (0 : ℝ) < 1 / 2) 1).mpr (by norm_num)
    rw [hdens, TauCeti.Probability.integrable_withDensity_ofReal_iff hm hnn] at h
    simpa [smul_eq_mul] using h
  have hpos : 0 < ∫ z, z ^ (1 : ℝ) ∂eipldMeasure 2 1 (1 / 2) := by
    rw [hdens, TauCeti.Probability.integral_withDensity_ofReal hm hnn]
    simp_rw [smul_eq_mul]
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z ↦ by
        rcases le_or_gt z 0 with hz | hz
        · simp [eipldPDFReal_of_nonpos hz]
        · exact mul_nonneg (eipldPDFReal_nonneg _ _ _ z) (Real.rpow_nonneg hz.le _)) hint]
    have hsup : Function.support (fun z : ℝ ↦ eipldPDFReal 2 1 (1 / 2) z * z ^ (1 : ℝ)) =
        Ioi 0 := by
      ext z; simp only [Function.mem_support, mem_Ioi]
      exact ⟨fun h ↦ by_contra fun hz ↦ h (by simp [eipldPDFReal_of_nonpos (not_lt.mp hz)]),
        fun hz ↦ mul_ne_zero (eipldPDFReal_pos (by norm_num) one_pos (by norm_num) hz).ne'
          (Real.rpow_pos_of_pos hz _).ne'⟩
    rw [hsup, Real.volume_Ioi]; simp
  exact hpos.ne'

end Moments

/-! ### Section 4: Moment Generating Function (Theorem 2) -/

section MGF

/-- No positive exponential moment `exp (t * z)` (`0 < t`) is integrable under
`eipldMeasure α β θ`. -/
theorem not_integrable_exp_mul_eipldMeasure {α β θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) {t : ℝ} (ht : 0 < t) :
    ¬ Integrable (fun z : ℝ ↦ Real.exp (t * z)) (eipldMeasure α β θ) := by
  let _ := isProbabilityMeasure_eipldMeasure hα hβ hθ
  exact TauCeti.not_integrable_exp_mul_of_not_integrable_pow ⌈α⌉₊
    ((ae_pos_eipldMeasure α β θ).mono fun _ hz ↦ hz.le)
    (fun h ↦ not_lt_of_ge (Nat.le_ceil α) ((integrable_pow_eipldMeasure_iff hα hβ hθ ⌈α⌉₊).mp h))
    ht

/-- Every nonpositive exponential moment `exp (t * z)` (`t ≤ 0`) is integrable under
`eipldMeasure α β θ`. -/
theorem integrable_exp_mul_eipldMeasure {α β θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) {t : ℝ} (ht : t ≤ 0) :
    Integrable (fun z : ℝ ↦ Real.exp (t * z)) (eipldMeasure α β θ) := by
  let _ := isProbabilityMeasure_eipldMeasure hα hβ hθ
  exact TauCeti.integrable_exp_mul_of_ge t 0 ht measurable_id.aemeasurable
    ((ae_pos_eipldMeasure α β θ).mono fun _ hz ↦ hz.le)

/-- Exact exponential-integrability domain of `eipldMeasure α β θ` for positive parameters:
`integrableExpSet id (eipldMeasure α β θ) = Set.Iic 0`. -/
@[simp]
theorem integrableExpSet_id_eipldMeasure {α β θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) :
    integrableExpSet id (eipldMeasure α β θ) = Iic 0 := by
  let _ := isProbabilityMeasure_eipldMeasure hα hβ hθ
  exact TauCeti.integrableExpSet_eq_Iic_of_not_integrable_pow measurable_id.aemeasurable
    ((ae_pos_eipldMeasure α β θ).mono fun _ hz ↦ hz.le) ⌈α⌉₊
    fun h ↦ not_lt_of_ge (Nat.le_ceil α) ((integrable_pow_eipldMeasure_iff hα hβ hθ ⌈α⌉₊).mp h)

/-- At `t = 0`, the MGF of `eipldMeasure α β θ` equals `1`. -/
theorem mgf_id_eipldMeasure_zero {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) :
    mgf id (eipldMeasure α β θ) 0 = 1 := by
  let _ := isProbabilityMeasure_eipldMeasure hα hβ hθ; exact mgf_zero

/-- For `0 < t`, the totalized Mathlib MGF of `eipldMeasure α β θ` vanishes because `exp (t * z)`
is not integrable. -/
theorem mgf_id_eipldMeasure_pos_eq_zero {α β θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) {t : ℝ} (ht : 0 < t) :
    mgf id (eipldMeasure α β θ) t = 0 :=
  mgf_undef (not_integrable_exp_mul_eipldMeasure hα hβ hθ ht)

/-- At `α = β = θ = 1` and `t = -1`, the true MGF satisfies `0 < M(-1) < 1`. -/
theorem mgf_id_eipldMeasure_neg_one_bounds :
    0 < mgf id (eipldMeasure 1 1 1) (-1) ∧ mgf id (eipldMeasure 1 1 1) (-1) < 1 := by
  let _ := isProbabilityMeasure_eipldMeasure one_pos one_pos one_pos
  refine ⟨mgf_pos (integrable_exp_mul_eipldMeasure one_pos one_pos one_pos (by norm_num)), ?_⟩
  have hpos : eipldMeasure 1 1 1 {z : ℝ | 0 < z} ≠ 0 := by
    have hcompl0 : eipldMeasure 1 1 1 ({z : ℝ | 0 < z} : Set ℝ)ᶜ = 0 := by
      rw [show ({z : ℝ | 0 < z} : Set ℝ)ᶜ = Iic 0 by ext z; simp]; exact eipldMeasure_Iic_zero 1 1 1
    have hsum := measure_add_measure_compl (s := {z : ℝ | 0 < z})
      (μ := eipldMeasure 1 1 1) measurableSet_Ioi
    rw [hcompl0, add_zero, measure_univ] at hsum
    intro h0; rw [h0] at hsum; exact zero_ne_one hsum
  exact TauCeti.mgf_lt_one_of_nonneg_of_neg measurable_id.aemeasurable
    ((ae_pos_eipldMeasure 1 1 1).mono fun _ hz ↦ hz.le) hpos (by norm_num)

/-- Evaluating Theorem 2's series at `α = β = θ = 1, t = -1` using Lean's totalized `Real.Gamma`
collapses to `1` because `Real.Gamma (1 - n) = 0` for every `n ≥ 1`. -/
theorem tsum_eipldMomentTerm_one_neg_one_eq_one :
    (∑' n : ℕ, ((-1 : ℝ) ^ n / (n ! : ℝ)) * eipldMomentTerm 1 1 1 n 0) = 1 := by
  rw [tsum_eq_single 0]
  · simp [eipldMomentTerm_one_zero]
  · intro n hn
    rcases n with _ | k
    · exact absurd rfl hn
    · have hgam : Real.Gamma (0 + 1 - ((k + 1 : ℕ) : ℝ) / 1) = 0 := by
        rw [show (0 : ℝ) + 1 - ((k + 1 : ℕ) : ℝ) / 1 = -(k : ℝ) by push_cast; ring]
        exact Real.Gamma_neg_nat_eq_zero k
      rw [eipldMomentTerm_def]; simp only [Nat.cast_zero, div_one] at hgam ⊢; rw [hgam]; ring

/-- Theorem 2's series at `α = β = θ = 1, t = -1` evaluates to `1` and therefore disagrees with
`mgf id (eipldMeasure 1 1 1) (-1) < 1`. -/
theorem tsum_eipldMomentTerm_one_neg_one_ne_mgf :
    (∑' n : ℕ, ((-1 : ℝ) ^ n / (n ! : ℝ)) * eipldMomentTerm 1 1 1 n 0) ≠
      mgf id (eipldMeasure 1 1 1) (-1) := by
  rw [tsum_eipldMomentTerm_one_neg_one_eq_one]; exact mgf_id_eipldMeasure_neg_one_bounds.2.ne'

/-- Double-series version of the Theorem 2 counterexample at `α = β = θ = 1, t = -1`. -/
theorem tsum_double_eipldMomentTerm_one_neg_one_ne_mgf :
    (∑' i : ℕ, ∑' n : ℕ, ((-1 : ℝ) ^ n / (n ! : ℝ)) * eipldMomentTerm 1 1 1 n i) ≠
      mgf id (eipldMeasure 1 1 1) (-1) := by
  have hsum : (∑' i : ℕ, ∑' n : ℕ, ((-1 : ℝ) ^ n / (n ! : ℝ)) * eipldMomentTerm 1 1 1 n i) = 1 := by
    rw [tsum_eq_single 0]
    · exact tsum_eipldMomentTerm_one_neg_one_eq_one
    · intro i hi; simp [show ∀ n : ℕ,
        ((-1 : ℝ) ^ n / (n ! : ℝ)) * eipldMomentTerm 1 1 1 n i = 0 from fun n ↦ by
          rw [show (1 : ℝ) = ((0 + 1 : ℕ) : ℝ) by norm_num,
            eipldMomentTerm_nat_succ_of_lt (Nat.pos_of_ne_zero hi), mul_zero]]
  rw [hsum]; exact mgf_id_eipldMeasure_neg_one_bounds.2.ne'

end MGF

/-! ### Section 6: Rényi Entropy -/

section RenyiEntropy

/-- Differential Rényi entropy of order `γ` for the EIPLD density `eipldPDFReal α β θ`. -/
def eipldRenyiEntropy (α β θ γ : ℝ) : ℝ := InformationTheory.renyiDiffEntropy γ (eipldPDFReal α β θ)

/-- Definitional expansion of `eipldRenyiEntropy`. -/
theorem eipldRenyiEntropy_def (α β θ γ : ℝ) :
    eipldRenyiEntropy α β θ γ = InformationTheory.renyiDiffEntropy γ (eipldPDFReal α β θ) := by rfl

/-- Closed-form expression for `eipldRenyiEntropy` at orders `γ ≠ 1`. -/
theorem eipldRenyiEntropy_of_ne_one (α β θ : ℝ) {γ : ℝ} (hγ : γ ≠ 1) :
    eipldRenyiEntropy α β θ γ = (1 - γ)⁻¹ * Real.log (∫ z, (eipldPDFReal α β θ z) ^ γ) := by
  rw [eipldRenyiEntropy_def, InformationTheory.renyiDiffEntropy_of_ne_one hγ]

/-- At `γ = 1`, `eipldRenyiEntropy` reduces to Shannon differential entropy. -/
@[simp, grind =]
theorem eipldRenyiEntropy_one (α β θ : ℝ) :
    eipldRenyiEntropy α β θ 1 = InformationTheory.shannonDiffEntropy (eipldPDFReal α β θ) := by
  rw [eipldRenyiEntropy_def, InformationTheory.renyiDiffEntropy_one]

/-- **Exact Rényi integrability threshold**: for `α, β, θ, γ > 0`, `z ↦ (eipldPDFReal α β θ z) ^ γ`
is Lebesgue integrable iff `1 / (α + 1) < γ`. -/
@[simp]
theorem integrable_rpow_eipldPDFReal_iff {α β θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun z : ℝ ↦ (eipldPDFReal α β θ z) ^ γ) volume ↔ 1 / (α + 1) < γ := by
  have hrew : (fun z : ℝ ↦ (eipldPDFReal α β θ z) ^ γ) =
      fun z : ℝ ↦ (eipldPDFReal α β θ z) ^ γ * z ^ (0 : ℝ) := funext fun _ ↦ by simp
  rw [hrew, integrable_eipldPDFReal_rpow_mul_rpow_iff hα hβ hθ hγ 0, add_zero]
  have hα1 : 0 < α + 1 := by linarith
  exact ⟨fun h ↦ (div_lt_iff₀ hα1).mpr (by linarith), fun h ↦ by linarith [(div_lt_iff₀ hα1).mp h]⟩

/-- Term `(i, j)` of the double series appearing in Section 6 (`eipldnew.tex` line 256). -/
def eipldRenyiSeriesTerm (α β θ γ : ℝ) (i j : ℕ) : ℝ :=
  Ring.choose (γ * θ - γ) i * Ring.choose γ j * (β / (1 + β)) ^ i *
    Real.Gamma (i + j + γ + (γ - 1) / α) / (θ * β * γ) ^ (i + j + γ + (γ - 1) / α)

/-- Definitional expansion of `eipldRenyiSeriesTerm`. -/
theorem eipldRenyiSeriesTerm_def (α β θ γ : ℝ) (i j : ℕ) :
    eipldRenyiSeriesTerm α β θ γ i j =
      Ring.choose (γ * θ - γ) i * Ring.choose γ j * (β / (1 + β)) ^ i *
        Real.Gamma (i + j + γ + (γ - 1) / α) / (θ * β * γ) ^ (i + j + γ + (γ - 1) / α) := by rfl

/-- When `k : ℕ` and `(m : ℝ) = k * (θ - 1)`, `eipldRenyiSeriesTerm` vanishes for `m < i`. -/
theorem eipldRenyiSeriesTerm_of_nat_mul_of_lt_left {α β θ : ℝ} {k m i j : ℕ}
    (hm : (m : ℝ) = (k : ℝ) * (θ - 1)) (hi : m < i) :
    eipldRenyiSeriesTerm α β θ k i j = 0 := by
  rw [eipldRenyiSeriesTerm_def, show (k : ℝ) * θ - (k : ℝ) = (m : ℝ) by linarith,
    Ring.choose_natCast, Nat.choose_eq_zero_of_lt hi]
  simp

/-- When `γ = k : ℕ`, `eipldRenyiSeriesTerm` vanishes for `k < j`. -/
@[simp, grind =]
theorem eipldRenyiSeriesTerm_nat_of_lt_right {α β θ : ℝ} {k i j : ℕ} (hj : k < j) :
    eipldRenyiSeriesTerm α β θ k i j = 0 := by
  rw [eipldRenyiSeriesTerm_def, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hj]
  simp

/-- **Repaired closed-form Rényi entropy** of order `k : ℕ` (`2 ≤ k`) when `(m : ℝ) = k * (θ - 1)`:
the finite binomial expansion is valid on all of `(0, ∞)` and `log` encloses the prefactor times
the finite double sum. -/
theorem eipldRenyiEntropy_of_nat_mul {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ)
    {k m : ℕ} (hk : 2 ≤ k) (hm : (m : ℝ) = (k : ℝ) * (θ - 1)) :
    eipldRenyiEntropy α β θ k =
      (1 - (k : ℝ))⁻¹ * Real.log ((α ^ ((k : ℝ) - 1) * β ^ (2 * k) * θ ^ k / (1 + β) ^ k) *
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
          (m.choose i : ℝ) * (k.choose j : ℝ) * (β / (1 + β)) ^ i *
            Real.Gamma (i + j + k + ((k : ℝ) - 1) / α) /
            (θ * β * k) ^ (i + j + k + ((k : ℝ) - 1) / α)) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hc : 0 < θ * β * (k : ℝ) := by positivity
  rw [eipldRenyiEntropy_of_ne_one α β θ hk_ne,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun z hz ↦ by
      rw [eipldPDFReal_of_nonpos (not_lt.mp (mem_Ioi.not.mp hz)), Real.zero_rpow hk_pos.ne']]
  set A : ℝ := α * β ^ 2 * θ / (1 + β)
  let g : ℕ → ℕ → ℝ → ℝ := fun i j z ↦
    A ^ k * (m.choose i : ℝ) * (k.choose j : ℝ) * (β / (1 + β)) ^ i *
      (z ^ (-α * ((i : ℝ) + j + k + ((k : ℝ) - 1) / α) - 1) *
        Real.exp (-(θ * β * (k : ℝ)) / z ^ α))
  have hexpand : ∀ z ∈ Ioi (0 : ℝ),
      (eipldPDFReal α β θ z) ^ (k : ℝ) =
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1), g i j z := by
    intro z hz
    have hz0 : 0 < z := hz
    rw [Real.rpow_natCast, eipldPDFReal_of_pos hα hβ hθ hz0, mul_pow, mul_pow, mul_pow]
    have hdiv_pow : ((1 + z ^ α) / z ^ (2 * α + 1)) ^ k =
        (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * z ^ (-α * (j : ℝ))) *
          z ^ (-((k : ℝ) * (α + 1))) := by
      have hfac : (1 + z ^ α) / z ^ (2 * α + 1) = (1 + z ^ (-α)) * z ^ (-(α + 1)) := by
        rw [show z ^ (2 * α + 1) = z ^ α * z ^ (α + 1) by rw [← Real.rpow_add hz0]; congr 1; ring,
          Real.rpow_neg hz0.le, Real.rpow_neg hz0.le]
        have h1 : z ^ α ≠ 0 := (Real.rpow_pos_of_pos hz0 α).ne'
        have h2 : z ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hz0 (α + 1)).ne'
        field_simp [h1, h2]; ring
      rw [hfac, mul_pow, ← Real.rpow_natCast (z ^ (-(α + 1))) k, ← Real.rpow_mul hz0.le,
        show -(α + 1) * (k : ℝ) = -((k : ℝ) * (α + 1)) by ring, add_comm (1 : ℝ), add_pow]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, ← Real.rpow_natCast (z ^ (-α)) j, ← Real.rpow_mul hz0.le]; ring
    have hexp_pow : (Real.exp (-(θ * β) / z ^ α)) ^ k =
        Real.exp (-(θ * β * (k : ℝ)) / z ^ α) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hbin_pow : ((1 + (β / (1 + β)) * z ^ (-α)) ^ (θ - 1)) ^ k =
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (β / (1 + β)) ^ i * z ^ (-α * (i : ℝ)) := by
      have hpow : ((1 + (β / (1 + β)) * z ^ (-α)) ^ (θ - 1)) ^ k =
          (1 + (β / (1 + β)) * z ^ (-α)) ^ m := by
        rw [← Real.rpow_natCast ((1 + (β / (1 + β)) * z ^ (-α)) ^ (θ - 1)) k,
          ← Real.rpow_mul (by positivity), mul_comm (θ - 1) _, ← hm, Real.rpow_natCast]
      rw [hpow, add_comm (1 : ℝ), add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_pow, mul_one, mul_pow, ← Real.rpow_natCast (z ^ (-α)) i, ← Real.rpow_mul hz0.le]
      ring
    rw [hdiv_pow, hexp_pow, hbin_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show A ^ k * ((∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * z ^ (-α * (j : ℝ))) *
          z ^ (-((k : ℝ) * (α + 1)))) * Real.exp (-(θ * β * (k : ℝ)) / z ^ α) *
        ((m.choose i : ℝ) * (β / (1 + β)) ^ i * z ^ (-α * (i : ℝ))) =
      (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * z ^ (-α * (j : ℝ))) *
        (A ^ k * (m.choose i : ℝ) * (β / (1 + β)) ^ i * z ^ (-((k : ℝ) * (α + 1))) *
          z ^ (-α * (i : ℝ)) * Real.exp (-(θ * β * (k : ℝ)) / z ^ α)) by ring, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g]
    have hzp : z ^ (-((k : ℝ) * (α + 1))) * z ^ (-α * (i : ℝ)) * z ^ (-α * (j : ℝ)) =
        z ^ (-α * ((i : ℝ) + j + k + ((k : ℝ) - 1) / α) - 1) := by
      rw [← Real.rpow_add hz0, ← Real.rpow_add hz0]; congr 1; field_simp [hα.ne']; ring
    rw [← hzp]; ring
  have hint_g : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (k + 1),
      IntegrableOn (g i j) (Ioi 0) := by
    intro i _ j _
    have hK : 0 < (i : ℝ) + j + k + ((k : ℝ) - 1) / α := by
      have : 0 < ((k : ℝ) - 1) / α := div_pos (by linarith) hα; positivity
    have hker := integrableOn_Ioi_rpow_mul_exp_neg_div_rpow hα hc hK (mul_pos hα hK)
    change Integrable (g i j) (volume.restrict (Ioi 0))
    simpa only [g, add_zero] using
      hker.const_mul (A ^ k * (m.choose i : ℝ) * (k.choose j : ℝ) * (β / (1 + β)) ^ i)
  have hint_outer : ∀ i ∈ Finset.range (m + 1),
      IntegrableOn (fun z ↦ ∑ j ∈ Finset.range (k + 1), g i j z) (Ioi 0) :=
    fun i hi ↦ integrable_finsetSum _ (fun j hj ↦ hint_g i hi j hj)
  rw [setIntegral_congr_fun measurableSet_Ioi hexpand, integral_finsetSum _ hint_outer]
  have hsum_eval :
      (∑ i ∈ Finset.range (m + 1), ∫ z in Ioi (0 : ℝ), ∑ j ∈ Finset.range (k + 1), g i j z) =
        (α ^ ((k : ℝ) - 1) * β ^ (2 * k) * θ ^ k / (1 + β) ^ k) *
          ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
            (m.choose i : ℝ) * (k.choose j : ℝ) * (β / (1 + β)) ^ i *
              Real.Gamma (i + j + k + ((k : ℝ) - 1) / α) /
              (θ * β * k) ^ (i + j + k + ((k : ℝ) - 1) / α) := by
    calc (∑ i ∈ Finset.range (m + 1), ∫ z in Ioi (0 : ℝ), ∑ j ∈ Finset.range (k + 1), g i j z)
        = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1), ∫ z in Ioi (0 : ℝ), g i j z :=
          Finset.sum_congr rfl fun i hi ↦ integral_finsetSum _ (fun j hj ↦ hint_g i hi j hj)
      _ = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
            (A ^ k * α⁻¹) * ((m.choose i : ℝ) * (k.choose j : ℝ) * (β / (1 + β)) ^ i *
              Real.Gamma (i + j + k + ((k : ℝ) - 1) / α) /
              (θ * β * k) ^ (i + j + k + ((k : ℝ) - 1) / α)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          set K : ℝ := (i : ℝ) + j + k + ((k : ℝ) - 1) / α
          have hK : 0 < K := by
            have : 0 < ((k : ℝ) - 1) / α := div_pos (by linarith) hα
            dsimp only [K]; positivity
          have hval := integral_Ioi_rpow_mul_exp_neg_div_rpow hα hc hK (mul_pos hα hK)
          simp only [add_zero, zero_div, zero_sub, sub_zero] at hval
          dsimp only [g]; rw [integral_const_mul, hval, Real.rpow_neg hc.le, div_eq_mul_inv]; ring
      _ = (A ^ k * α⁻¹) *
            ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
              (m.choose i : ℝ) * (k.choose j : ℝ) * (β / (1 + β)) ^ i *
                Real.Gamma (i + j + k + ((k : ℝ) - 1) / α) /
                (θ * β * k) ^ (i + j + k + ((k : ℝ) - 1) / α) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = _ := by
          congr 1
          have ha_pow : α ^ ((k : ℝ) - 1) = α ^ k * α⁻¹ := by
            rw [sub_eq_add_neg, ← Real.rpow_natCast α k, ← Real.rpow_neg_one α, ← Real.rpow_add hα]
          dsimp only [A]; rw [div_pow, mul_pow, mul_pow, ← pow_mul, ha_pow]; ring
  rw [hsum_eval]

/-- Repaired closed-form Rényi entropy of integer order `k : ℕ` (`2 ≤ k`) when `θ = p + 1` is a
positive integer. -/
theorem eipldRenyiEntropy_nat_succ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p : ℕ)
    {k : ℕ} (hk : 2 ≤ k) :
    eipldRenyiEntropy α β (p + 1 : ℕ) k =
      (1 - (k : ℝ))⁻¹ * Real.log ((α ^ ((k : ℝ) - 1) * β ^ (2 * k) * (p + 1 : ℕ) ^ k /
        (1 + β) ^ k) *
        ∑ i ∈ Finset.range (k * p + 1), ∑ j ∈ Finset.range (k + 1),
          ((k * p).choose i : ℝ) * (k.choose j : ℝ) * (β / (1 + β)) ^ i *
            Real.Gamma (i + j + k + ((k : ℝ) - 1) / α) /
            ((p + 1 : ℕ) * β * k) ^ (i + j + k + ((k : ℝ) - 1) / α)) := by
  exact eipldRenyiEntropy_of_nat_mul hα hβ (Nat.cast_pos.mpr (Nat.succ_pos p)) hk
    (by push_cast; ring)

/-- Counterexample for the missing lower threshold `1 / (α + 1) < γ` in Section 6: at
`α = β = θ = 1` and `γ = 1 / 2`, `g_θ ^ γ` is not Lebesgue integrable. -/
theorem not_integrable_rpow_eipldPDFReal_half :
    ¬ Integrable (fun z : ℝ ↦ (eipldPDFReal 1 1 1 z) ^ (1 / 2 : ℝ)) volume := by
  rw [integrable_rpow_eipldPDFReal_iff one_pos one_pos one_pos (by norm_num)]
  norm_num

/-- Counterexample for the mis-parenthesized logarithm at `eipldnew.tex` line 256:
at `α = β = θ = 1` and `γ = 2`, putting `Real.log` outside the double sum disagrees
with `eipldRenyiEntropy 1 1 1 2`. -/
theorem eipldRenyiEntropy_log_outside_ne :
    (1 - (2 : ℝ))⁻¹ * Real.log ((1 : ℝ) ^ ((2 : ℝ) - 1) * 1 ^ (2 * (2 : ℝ)) * 1 ^ (2 : ℝ) /
        (1 + 1) ^ (2 : ℝ)) *
      ∑' i : ℕ, ∑' j : ℕ, eipldRenyiSeriesTerm 1 1 1 2 i j ≠
    eipldRenyiEntropy 1 1 1 2 := by
  have htsum : (∑' i : ℕ, ∑' j : ℕ, eipldRenyiSeriesTerm 1 1 1 2 i j) = 7 / 4 := by
    have hi : ∀ i : ℕ, i ≠ 0 → (∑' j : ℕ, eipldRenyiSeriesTerm 1 1 1 2 i j) = 0 := fun i hi ↦ by
      simp [show ∀ j : ℕ, eipldRenyiSeriesTerm 1 1 1 2 i j = 0 from fun j ↦ by
        simpa using eipldRenyiSeriesTerm_of_nat_mul_of_lt_left (α := 1) (β := 1) (θ := 1)
          (k := 2) (m := 0) (by norm_num) (Nat.pos_of_ne_zero hi) (j := j)]
    rw [tsum_eq_single 0 hi, tsum_eq_sum (s := Finset.range 3) fun j hj ↦ by
      simpa using eipldRenyiSeriesTerm_nat_of_lt_right (α := 1) (β := 1) (θ := 1) (k := 2)
        (i := 0) (by simp only [Finset.mem_range, not_lt] at hj; omega)]
    have hc20 : Ring.choose (2 : ℝ) 0 = 1 := by simp
    have hc21 : Ring.choose (2 : ℝ) 1 = 2 := by simp
    have hc22 : Ring.choose (2 : ℝ) 2 = 1 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]; norm_num
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      eipldRenyiSeriesTerm_def]
    norm_num [hc20, hc21, hc22, Real.Gamma_ofNat_eq_factorial]
  have htrue : eipldRenyiEntropy 1 1 1 2 = Real.log (16 / 7) := by
    have h := eipldRenyiEntropy_nat_succ (α := 1) (β := 1) one_pos one_pos 0 (k := 2) le_rfl
    norm_num [Finset.sum_range_succ, Real.Gamma_ofNat_eq_factorial] at h
    rw [h, show -Real.log (7 / 16) = Real.log (16 / 7) by rw [← Real.log_inv]; norm_num]
  have hlog : (1 - (2 : ℝ))⁻¹ * Real.log ((1 : ℝ) ^ ((2 : ℝ) - 1) * 1 ^ (2 * (2 : ℝ)) *
      1 ^ (2 : ℝ) / (1 + 1) ^ (2 : ℝ)) = Real.log 4 := by
    rw [show (1 - (2 : ℝ))⁻¹ = -1 by norm_num, neg_one_mul, ← Real.log_inv]; norm_num
  rw [htsum, hlog, htrue]
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  exact ((Real.log_lt_log (by norm_num) (by norm_num : (16 / 7 : ℝ) < 4)).trans (by linarith)).ne'

/-- Counterexample showing the `j`-binomial series at `eipldnew.tex` line 256 diverges for
non-integer `γ`: at `α = β = θ = 1` and `γ = 3 / 2`, the `i = 0` slice
`eipldRenyiSeriesTerm 1 1 1 (3 / 2) 0` is not summable. -/
theorem not_summable_eipldRenyi_nonint_gamma :
    ¬ Summable (eipldRenyiSeriesTerm 1 1 1 (3 / 2) 0) := by
  intro hsum
  have hlim : Tendsto (fun j : ℕ ↦ ‖eipldRenyiSeriesTerm 1 1 1 (3 / 2) 0 j‖) atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  have hrew : ∀ j : ℕ, eipldRenyiSeriesTerm 1 1 1 (3 / 2) 0 j =
      Ring.choose (3 / 2 : ℝ) j * (((j + 1)! : ℝ)) / (3 / 2 : ℝ) ^ (j + 2) := by
    intro j
    have hpow : (1 * 1 * (3 / 2 : ℝ)) ^ ((0 : ℕ) + (j : ℝ) + 3 / 2 + (3 / 2 - 1) / 1) =
        (3 / 2 : ℝ) ^ (j + 2) := by
      rw [show (1 : ℝ) * 1 * (3 / 2 : ℝ) = 3 / 2 by norm_num,
        show (0 : ℕ) + (j : ℝ) + 3 / 2 + (3 / 2 - 1) / 1 = ((j + 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hgam : Real.Gamma ((0 : ℕ) + (j : ℝ) + 3 / 2 + (3 / 2 - 1) / 1) = ((j + 1)! : ℝ) := by
      rw [show (0 : ℕ) + (j : ℝ) + 3 / 2 + (3 / 2 - 1) / 1 = ((j + 1 : ℕ) : ℝ) + 1 by
        push_cast; ring]
      exact Real.Gamma_nat_eq_factorial (j + 1)
    rw [eipldRenyiSeriesTerm_def, show (3 / 2 : ℝ) * 1 - 3 / 2 = 0 by ring,
      Ring.choose_zero_right, pow_zero, one_mul, mul_one, hpow, hgam]
  have hmono : ∀ j : ℕ, 3 ≤ j →
      ‖eipldRenyiSeriesTerm 1 1 1 (3 / 2) 0 j‖ ≤
        ‖eipldRenyiSeriesTerm 1 1 1 (3 / 2) 0 (j + 1)‖ := by
    intro j hj
    have hratio_eq : eipldRenyiSeriesTerm 1 1 1 (3 / 2) 0 (j + 1) =
        eipldRenyiSeriesTerm 1 1 1 (3 / 2) 0 j *
          ((((3 / 2 : ℝ) - j) / (3 / 2 : ℝ)) * (((j : ℝ) + 2) / ((j : ℝ) + 1))) := by
      rw [hrew (j + 1), hrew j, ring_choose_succ, Nat.factorial_succ (j + 1), Nat.cast_mul,
        Nat.cast_succ, pow_succ]; push_cast
      have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (3 / 2 : ℝ) ^ (j + 2) ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    rw [hratio_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < ((j : ℝ) + 2) / ((j : ℝ) + 1))]
    have hj3 : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hfac1 : 1 ≤ |(3 / 2 : ℝ) - j| / (3 / 2 : ℝ) := by
      rw [abs_of_neg (by linarith), le_div_iff₀ (by norm_num)]; linarith
    have hfac2 : 1 ≤ ((j : ℝ) + 2) / ((j : ℝ) + 1) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hfac : 1 ≤ |(3 / 2 : ℝ) - j| / (3 / 2 : ℝ) * (((j : ℝ) + 2) / ((j : ℝ) + 1)) := by
      nlinarith
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    exact le_mul_of_one_le_right (abs_nonneg _) hfac
  have hlower : ∀ j : ℕ, 3 ≤ j →
      ‖eipldRenyiSeriesTerm 1 1 1 (3 / 2) 0 3‖ ≤
        ‖eipldRenyiSeriesTerm 1 1 1 (3 / 2) 0 j‖ := by
    intro j hj; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    induction k with
    | zero => simp
    | succ k ih => exact (ih (by omega)).trans (hmono (k + 3) (by omega))
  have h3 : ‖eipldRenyiSeriesTerm 1 1 1 (3 / 2) 0 3‖ = 16 / 81 := by
    rw [hrew 3, Real.norm_eq_abs, Ring.choose_eq_smul, smul_eq_mul]
    simp only [descPochhammer_succ_right, descPochhammer_zero, Polynomial.smeval_mul,
      Polynomial.smeval_one, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, npow_one, npow_zero, nsmul_one]
    norm_num [Nat.factorial]
  have hle : (16 / 81 : ℝ) ≤ 0 := by
    rw [← h3]; exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨3, hlower⟩)
  norm_num at hle

end RenyiEntropy

end Papers.arxiv_1808_07410
end
end
