module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Christine E. Heitsch,
   "Deconvolving RNA Base Pairing Signals", arXiv:1801.03055 (v2),
   https://arxiv.org/abs/1801.03055, DOI: https://doi.org/10.1007/s11538-020-00804-0. Original
   paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1801_03055.FisherRegularity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Left-Tail Bound and Right-Tail Moments for 1D SHAPE Fisher Information

Proves the Cauchy–Schwarz ratio inequality on intervals, the analytic left-tail upper bound
$\int_{v_0}^{-0.0247} I_{1\mathrm{D}}(t)\,dt \le 10^{-4}$, uniform derivative and Fisher-ratio
bounds for the paired GEV density, and polynomial lower and integral upper bounds for `sukosdM0` on
`(15000, ∞)`, supporting Section 5.2 (Eq. (7), line 517) of Greenwood and Heitsch
(`arXiv:1801.03055v2`).

## Main declarations

- `sukosdFisherIntegrand1D_nonneg`, `cauchySchwarz_fisher_Ioc_le`,
  `sukosdFisherIntegrand1D_le_of_gt`: pointwise nonnegativity and Cauchy–Schwarz ratio inequality
  $(\int_a^b f)^2 / (\int_a^b g) \le \int_a^b f^2 / g$ on finite intervals.
- `integrableOn_sukosdFisherIntegrand1D_leftTail`, `leftTail_fisherInfo_le`: integrability and
  analytic bound $\int_{v_0}^{-0.0247} I_{1\mathrm{D}}(t)\,dt \le 10^{-4}$ on the left tail.
- `gevShapePDFDeriv_abs_le_const`, `sukosdM0_Ioc_01_ge`, `sukosdM0_poly_lower`,
  `sukosdM0_integral_Ioi_15000_le`: uniform derivative bound and upper/lower moment bounds on
  `sukosdM0` used in the right-tail analysis.

## Source correspondence

- `DeconvolvingRNA.tex` (`arXiv:1801.03055v2`), Section 5.2 (lines 468–518):
  Eq. (7) and line 517 (`leftTail_fisherInfo_le`).

## Formalization notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_1801_03055

section LeftTailAndMoments

private lemma sukosdLambda_pos'' : 0 < sukosdLambda := by norm_num[sukosdLambda_def]
private lemma sukosdXi_pos'' : 0 < sukosdXi := by norm_num[sukosdXi_def]
private lemma sukosdSigma_pos'' : 0 < sukosdSigma := by norm_num[sukosdSigma_def]

private lemma pairedShapePDF_nonneg'' (v : ℝ) : 0 ≤ pairedShapePDF v :=
  gevShapePDF_nonneg sukosdSigma_pos'' v

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ), show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h3 := inv_anti₀ (by norm_num : (0 : ℝ) < 2⁻¹) h1
    simpa[inv_inv] using h3
  calc
    Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; norm_num
    _ ≤ 2 ^ 2 := by gcongr
    _ = 4 := by norm_num

private lemma exp_neg_one_le_four_ninths : Real.exp (-1) ≤ 4 / 9 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h2 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
    calc
      (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ Real.exp (1 / 2 : ℝ) ^ 2 := by gcongr
      _ = Real.exp 1 := by rw [sq, ← Real.exp_add]; congr 1; norm_num
  rw [Real.exp_neg]
  exact (inv_anti₀ (by norm_num) h2).trans (by norm_num)

private lemma rpow_mul_exp_neg_le'' {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    u ^ α * Real.exp (-u) ≤ 1 + ((Nat.ceil α).factorial : ℝ) := by
  by_cases hu1 : u ≤ 1
  · have := Real.rpow_le_one hu.le hu1 hα.le
    have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)
    nlinarith [Real.rpow_nonneg hu.le α, Real.exp_pos (-u),
      Nat.cast_nonneg (α := ℝ) (Nat.ceil α).factorial]
  · push Not at hu1; set N := Nat.ceil α
    have h1 : u ^ α ≤ u ^ N := by
      rw [← Real.rpow_natCast u N]
      exact Real.rpow_le_rpow_of_exponent_le hu1.le (Nat.le_ceil α)
    have h2 : u ^ N ≤ (N.factorial : ℝ) * Real.exp u := by
      linarith [(div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))).mp
        (Real.pow_div_factorial_le_exp u hu.le N), mul_comm (Real.exp u) (N.factorial : ℝ)]
    calc u ^ α * Real.exp (-u) ≤ u ^ N * Real.exp (-u) := by gcongr
      _ ≤ ((N.factorial : ℝ) * Real.exp u) * Real.exp (-u) := by gcongr
      _ = (N.factorial : ℝ) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 + (N.factorial : ℝ) := by linarith

/-- Pointwise nonnegativity of the 1D Fisher information integrand `sukosdFisherIntegrand1D`. -/
theorem sukosdFisherIntegrand1D_nonneg (t : ℝ) : 0 ≤ sukosdFisherIntegrand1D t := by
  rw [sukosdFisherIntegrand1D_def]; split_ifs with h
  · exact div_nonneg (mul_nonneg sukosdLambda_pos''.le (sq_nonneg _)) h.le
  · exact le_rfl

/-- Cauchy–Schwarz ratio inequality $(\int_a^b f)^2 / (\int_a^b g) \le \int_a^b f^2 / g$ for
measurable functions with $g > 0$ on $(a, b]$. -/
theorem cauchySchwarz_fisher_Ioc_le {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hg : ∀ v ∈ Set.Ioc a b, 0 < g v)
    (hf_int : IntegrableOn f (Set.Ioc a b)) (hg_int : IntegrableOn g (Set.Ioc a b))
    (hf2g_int : IntegrableOn (fun v ↦ f v ^ 2 / g v) (Set.Ioc a b)) :
    (0 < ∫ v in Set.Ioc a b, g v) ∧
      (∫ v in Set.Ioc a b, f v) ^ 2 / (∫ v in Set.Ioc a b, g v) ≤
        ∫ v in Set.Ioc a b, f v ^ 2 / g v := by
  have hG_pos : 0 < ∫ v in Set.Ioc a b, g v := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ (hg v hv).le) hg_int]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioc a b) fun v hv ↦ ?_)
    · rw [Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    · exact ⟨Function.mem_support.mpr (hg v hv).ne', hv⟩
  refine ⟨hG_pos, ?_⟩
  set F : ℝ := ∫ v in Set.Ioc a b, f v
  set G : ℝ := ∫ v in Set.Ioc a b, g v
  set c : ℝ := F / G
  have hquad_nonneg : 0 ≤ ∫ v in Set.Ioc a b, (f v - c * g v) ^ 2 / g v :=
    setIntegral_nonneg measurableSet_Ioc fun v hv ↦ div_nonneg (sq_nonneg _) (hg v hv).le
  have hquad_eq :
      (∫ v in Set.Ioc a b, (f v - c * g v) ^ 2 / g v) =
      (∫ v in Set.Ioc a b, f v ^ 2 / g v) - (2 * c) * F + c ^ 2 * G := by
    have hpt : Set.EqOn (fun v ↦ (f v - c * g v) ^ 2 / g v)
        (fun v ↦ f v ^ 2 / g v - (2 * c) * f v + c ^ 2 * g v) (Set.Ioc a b) := by
      intro v hv
      have hgv : g v ≠ 0 := (hg v hv).ne'
      field_simp [hgv]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hpt]
    have hsub_int : IntegrableOn (fun v ↦ f v ^ 2 / g v - (2 * c) * f v) (Set.Ioc a b) :=
      hf2g_int.sub (hf_int.const_mul (2 * c))
    calc
      (∫ v in Set.Ioc a b, (f v ^ 2 / g v - (2 * c) * f v + c ^ 2 * g v))
          = (∫ v in Set.Ioc a b, (f v ^ 2 / g v - (2 * c) * f v)) +
              ∫ v in Set.Ioc a b, c ^ 2 * g v :=
            integral_add hsub_int (hg_int.const_mul (c ^ 2))
      _ = (∫ v in Set.Ioc a b, f v ^ 2 / g v) - (2 * c) * F + c ^ 2 * G := by
            rw [integral_sub hf2g_int (hf_int.const_mul (2 * c)),
              integral_const_mul, integral_const_mul]
  have hcancel : (2 * c) * F - c ^ 2 * G = F ^ 2 / G := by
    dsimp only[c]
    field_simp [hG_pos.ne']
    ring
  linarith

/-- Uniform pointwise upper bound $(f_p'(v))^2 / f_p(v) \le 10^7$ on the paired GEV Fisher ratio. -/
theorem pairedShapePDF_fisher_ratio_le (v : ℝ) :
    0 ≤ gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ^ 2 / pairedShapePDF v ∧
      gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ^ 2 / pairedShapePDF v ≤ 10 ^ 7 := by
  set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
  have hξ : 0 < ξ := sukosdXi_pos''; have hσ : 0 < σ := sukosdSigma_pos''
  refine ⟨div_nonneg (sq_nonneg _) (pairedShapePDF_nonneg'' v), ?_⟩
  rw [pairedShapePDF_def, gevShapePDFDeriv_def, gevShapePDF_def]; split_ifs with hz
  · set z := 1 + ξ * ((v - μ) / σ)
    set u := z ^ (-1 / ξ)
    have hu : 0 < u := Real.rpow_pos_of_pos hz (-1 / ξ)
    have hpow : z ^ (-1 - 1 / ξ) / z ^ 2 = u ^ (3 * ξ + 1) := by
      dsimp only[u]
      rw [← Real.rpow_natCast z 2, ← Real.rpow_sub hz, ← Real.rpow_mul hz.le]
      congr 1
      field_simp [hξ.ne']
      ring
    have hexpr :
        (((1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u)) * ((u - (ξ + 1)) / (σ * z))) ^ 2 /
          ((1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u)) =
        (1 / σ ^ 3) * ((u - (ξ + 1)) ^ 2 * u ^ (3 * ξ + 1) * Real.exp (-u)) := by
      have hexp_ne : Real.exp (-u) ≠ 0 := (Real.exp_pos _).ne'
      have hzp_ne : z ^ (-1 - 1 / ξ) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
      calc
        (((1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u)) * ((u - (ξ + 1)) / (σ * z))) ^ 2 /
            ((1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u))
            = (1 / σ ^ 3) * ((u - (ξ + 1)) ^ 2 * (z ^ (-1 - 1 / ξ) / z ^ 2) * Real.exp (-u)) := by
              field_simp [hσ.ne', hz.ne', hexp_ne, hzp_ne]
        _ = (1 / σ ^ 3) * ((u - (ξ + 1)) ^ 2 * u ^ (3 * ξ + 1) * Real.exp (-u)) := by rw [hpow]
    rw [hexpr]
    have hsq : (u - (ξ + 1)) ^ 2 ≤ u ^ 2 + (ξ + 1) ^ 2 := by
      nlinarith [mul_pos hu (by linarith : 0 < ξ + 1)]
    have h33 : u ^ 2 * u ^ (3 * ξ + 1) = u ^ (3 * ξ + 3) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu]
      congr 1
      ring
    have hle1 := rpow_mul_exp_neg_le'' (by linarith : 0 < 3 * ξ + 3) hu
    have hle2 := rpow_mul_exp_neg_le'' (by linarith : 0 < 3 * ξ + 1) hu
    have h1_nn : 0 ≤ u ^ (3 * ξ + 1) * Real.exp (-u) := by positivity
    have hceil1 : Nat.ceil (3 * ξ + 3) ≤ 6 := Nat.ceil_le.mpr (by norm_num[ξ, sukosdXi_def])
    have hceil2 : Nat.ceil (3 * ξ + 1) ≤ 4 := Nat.ceil_le.mpr (by norm_num[ξ, sukosdXi_def])
    have hfac1 : ((Nat.ceil (3 * ξ + 3)).factorial : ℝ) ≤ 720 := by
      exact_mod_cast (Nat.factorial_le hceil1).trans (by decide : (6 : ℕ).factorial ≤ 720)
    have hfac2 : ((Nat.ceil (3 * ξ + 1)).factorial : ℝ) ≤ 24 := by
      exact_mod_cast (Nat.factorial_le hceil2).trans (by decide : (4 : ℕ).factorial ≤ 24)
    have hsig : 1 / σ ^ 3 ≤ 10000 := by norm_num[σ, sukosdSigma_def]
    have hxi1 : (ξ + 1) ^ 2 ≤ 4 := by norm_num[ξ, sukosdXi_def]
    have hinner :
        (u - (ξ + 1)) ^ 2 * u ^ (3 * ξ + 1) * Real.exp (-u) ≤ 1000 := by
      calc
        (u - (ξ + 1)) ^ 2 * u ^ (3 * ξ + 1) * Real.exp (-u)
            ≤ (u ^ 2 + (ξ + 1) ^ 2) * u ^ (3 * ξ + 1) * Real.exp (-u) := by gcongr
        _ = u ^ (3 * ξ + 3) * Real.exp (-u) +
              (ξ + 1) ^ 2 * (u ^ (3 * ξ + 1) * Real.exp (-u)) := by
            calc
              (u ^ 2 + (ξ + 1) ^ 2) * u ^ (3 * ξ + 1) * Real.exp (-u)
                  = (u ^ 2 * u ^ (3 * ξ + 1)) * Real.exp (-u) +
                      (ξ + 1) ^ 2 * (u ^ (3 * ξ + 1) * Real.exp (-u)) := by ring
              _ = u ^ (3 * ξ + 3) * Real.exp (-u) +
                    (ξ + 1) ^ 2 * (u ^ (3 * ξ + 1) * Real.exp (-u)) := by rw [h33]
        _ ≤ (1 + ((Nat.ceil (3 * ξ + 3)).factorial : ℝ)) +
              (ξ + 1) ^ 2 * (1 + ((Nat.ceil (3 * ξ + 1)).factorial : ℝ)) := by gcongr
        _ ≤ 1000 := by nlinarith
    nlinarith [show (0 : ℝ) ≤ 1 / σ ^ 3 by positivity,
      show (0 : ℝ) ≤ (u - (ξ + 1)) ^ 2 * u ^ (3 * ξ + 1) * Real.exp (-u) by positivity]
  · rw [zero_pow (by norm_num), zero_div]
    positivity

/-- Integrability of `pairedShapePDF` on `ℝ`. -/
theorem integrable_pairedShapePDF' : Integrable pairedShapePDF := by
  have h1 := integral_gevShapePDF_eq_one (μ := sukosdMu) sukosdXi_pos'' sukosdSigma_pos''
  by_contra hnot
  rw [pairedShapePDF_def] at hnot; rw [integral_undef hnot] at h1
  norm_num at h1

/-- Integrability of $v \mapsto e^{-\lambda(t - v)} f_p(v)$ on `(sukosdLeftEndpoint, t]`. -/
theorem integrableOn_exp_mul_pairedShapePDF' (t : ℝ) :
    IntegrableOn (fun v ↦ Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v)
      (Set.Ioc sukosdLeftEndpoint t) := by
  refine integrable_pairedShapePDF'.integrableOn.mono' ?_ ?_
  · rw [pairedShapePDF_def]
    exact ((Real.measurable_exp.comp (by fun_prop)).mul
      (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pairedShapePDF_nonneg'' v))]
    have hexp : Real.exp (-(sukosdLambda * (t - v))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg sukosdLambda_pos''.le (sub_nonneg.mpr hv.2)))
    nlinarith [pairedShapePDF_nonneg'' v]

/-- Measurability of `gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu`. -/
theorem measurable_gevShapePDFDeriv'' :
    Measurable (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu) := by
  have hz : Measurable (fun v : ℝ ↦ 1 + sukosdXi * ((v - sukosdMu) / sukosdSigma)) := by fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const hz)
    ((measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu).mul
      (((hz.pow_const (-1 / sukosdXi)).sub measurable_const).div (measurable_const.mul hz)))
    measurable_const

private lemma abs_le_of_mem_Ioc_leftEndpoint' {t v : ℝ}
    (hv : v ∈ Set.Ioc sukosdLeftEndpoint t) :
    |v| ≤ |t| + |sukosdLeftEndpoint| ∧ |t - v| ≤ 2 * |t| + |sukosdLeftEndpoint| := by
  have hv_abs : |v| ≤ |t| + |sukosdLeftEndpoint| := by
    rw [abs_le]
    constructor <;> linarith [hv.1, hv.2, neg_abs_le t, le_abs_self t,
      neg_abs_le sukosdLeftEndpoint, le_abs_self sukosdLeftEndpoint]
  have hsub0 : |t - v| ≤ |t| + |v| := by simpa[zero_sub, abs_neg] using abs_sub_le t 0 v
  exact ⟨hv_abs, by linarith⟩

/-- Integrability of the integration-by-parts numerator integrand on `(sukosdLeftEndpoint, t]`. -/
theorem integrableOn_preIBP_num (t : ℝ) :
    IntegrableOn (fun v ↦
        (2 * sukosdLambda * (t - v) * pairedShapePDF v +
          2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v) *
          Real.exp (-(sukosdLambda * (t - v))))
      (Set.Ioc sukosdLeftEndpoint t) := by
  have h_dp_le : ∀ v : ℝ,
      |gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| ≤
        (pairedShapePDF v + 10 ^ 7) := fun v ↦ by
    have hfp := pairedShapePDF_nonneg'' v
    by_cases hfp0 : pairedShapePDF v = 0
    · have hdp0 : gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v = 0 := by
        rw [pairedShapePDF_def] at hfp0
        rw [gevShapePDFDeriv_def]; split_ifs with hz
        · simp[hfp0]
        · rfl
      rw [hdp0, abs_zero]
      linarith
    · have hfp_pos : 0 < pairedShapePDF v := lt_of_le_of_ne hfp (Ne.symm hfp0)
      have hrat := (pairedShapePDF_fisher_ratio_le v).2
      rw [div_le_iff₀ hfp_pos] at hrat
      have hsq : |gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| ^ 2 ≤
          (pairedShapePDF v + 10 ^ 7) ^ 2 := by
        rw [sq_abs]
        nlinarith [sq_nonneg (pairedShapePDF v - 10 ^ 7), hfp_pos]
      nlinarith [abs_nonneg (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v), hfp_pos]
  let B : ℝ := 2 * sukosdLambda * (2 * |t| + |sukosdLeftEndpoint|) +
    2 * (|t| + |sukosdLeftEndpoint|)
  refine ((integrable_pairedShapePDF'.const_mul B).integrableOn.add
    (integrableOn_const (C := 2 * (|t| + |sukosdLeftEndpoint|) * 10 ^ 7)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))).mono' ?_ ?_
  · rw [pairedShapePDF_def]
    exact ((((by fun_prop : Measurable fun v : ℝ ↦ 2 * sukosdLambda * (t - v)).mul
        (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)).add
      ((by fun_prop : Measurable fun v : ℝ ↦ 2 * v).mul
        measurable_gevShapePDFDeriv'')).mul
      (Real.measurable_exp.comp (by fun_prop))).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(sukosdLambda * (t - v))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg sukosdLambda_pos''.le (sub_nonneg.mpr hv.2)))
    have hv_abs : |v| ≤ |t| + |sukosdLeftEndpoint| := (abs_le_of_mem_Ioc_leftEndpoint' hv).1
    have htv_abs : |t - v| ≤ 2 * |t| + |sukosdLeftEndpoint| := by
      have hsub0 : |t - v| ≤ |t| + |v| := by simpa[zero_sub, abs_neg] using abs_sub_le t 0 v
      linarith
    have hfp := pairedShapePDF_nonneg'' v
    have hdp := h_dp_le v
    have hB_nn : 0 ≤ B := by dsimp[B]; positivity [sukosdLambda_pos'']
    have h1 : |2 * sukosdLambda * (t - v) * pairedShapePDF v +
        2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| ≤
        B * pairedShapePDF v + 2 * (|t| + |sukosdLeftEndpoint|) * 10 ^ 7 := by
      calc
        |2 * sukosdLambda * (t - v) * pairedShapePDF v +
            2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v|
            ≤ |2 * sukosdLambda * (t - v) * pairedShapePDF v| +
              |2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| := abs_add_le _ _
        _ = 2 * sukosdLambda * |t - v| * pairedShapePDF v +
              2 * |v| * |gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos sukosdLambda_pos'',
              abs_of_nonneg hfp]
        _ ≤ 2 * sukosdLambda * (2 * |t| + |sukosdLeftEndpoint|) * pairedShapePDF v +
              2 * (|t| + |sukosdLeftEndpoint|) * (pairedShapePDF v + 10 ^ 7) := by
            have h2l : 0 ≤ 2 * sukosdLambda := by positivity [sukosdLambda_pos'']
            gcongr
        _ = B * pairedShapePDF v + 2 * (|t| + |sukosdLeftEndpoint|) * 10 ^ 7 := by
            dsimp only[B]; ring
    have hrhs_nn : 0 ≤ B * pairedShapePDF v + 2 * (|t| + |sukosdLeftEndpoint|) * 10 ^ 7 := by
      positivity
    calc
      |2 * sukosdLambda * (t - v) * pairedShapePDF v +
          2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| *
          Real.exp (-(sukosdLambda * (t - v)))
          ≤ (B * pairedShapePDF v + 2 * (|t| + |sukosdLeftEndpoint|) * 10 ^ 7) * 1 := by gcongr
      _ = B * pairedShapePDF v + 2 * (|t| + |sukosdLeftEndpoint|) * 10 ^ 7 := by ring

/-- Pointwise Cauchy–Schwarz upper bound on `sukosdFisherIntegrand1D t` for
`t > sukosdLeftEndpoint`. -/
theorem sukosdFisherIntegrand1D_le_of_gt {t : ℝ} (ht : sukosdLeftEndpoint < t) :
    sukosdFisherIntegrand1D t ≤ sukosdLambda * ∫ v in Set.Ioc sukosdLeftEndpoint t,
      (8 * sukosdLambda ^ 2 * (t - v) ^ 2 * pairedShapePDF v +
        8 * v ^ 2 * (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ^ 2 / pairedShapePDF v)) := by
  have hm0 : 0 < sukosdM0 t := sukosdM0_pos_of_gt ht
  rw [sukosdFisherIntegrand1D_def]; simp only[hm0, ↓reduceIte]
  rw [sukosdN_eq_preIBP ht, sukosdM0_def]
  let f : ℝ → ℝ := fun v ↦
    (2 * sukosdLambda * (t - v) * pairedShapePDF v +
      2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v) *
      Real.exp (-(sukosdLambda * (t - v)))
  let g : ℝ → ℝ := fun v ↦ Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v
  let h : ℝ → ℝ := fun v ↦
    8 * sukosdLambda ^ 2 * (t - v) ^ 2 * pairedShapePDF v +
      8 * v ^ 2 * (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ^ 2 / pairedShapePDF v)
  have hg_pos : ∀ v ∈ Set.Ioc sukosdLeftEndpoint t, 0 < g v := fun v hv ↦
    mul_pos (Real.exp_pos _)
      (gevShapePDF_pos_of_gt_leftEndpoint sukosdXi_pos'' sukosdSigma_pos'' hv.1)
  have hf2g_le_h : ∀ v ∈ Set.Ioc sukosdLeftEndpoint t, f v ^ 2 / g v ≤ h v := by
    intro v hv
    dsimp only[f, g, h]
    have hfp_pos : 0 < pairedShapePDF v :=
      gevShapePDF_pos_of_gt_leftEndpoint sukosdXi_pos'' sukosdSigma_pos'' hv.1
    have hexp_pos : 0 < Real.exp (-(sukosdLambda * (t - v))) := Real.exp_pos _
    have hexp_le : Real.exp (-(sukosdLambda * (t - v))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg sukosdLambda_pos''.le (sub_nonneg.mpr hv.2)))
    set A := 2 * sukosdLambda * (t - v) * pairedShapePDF v
    set B := 2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v
    have hsq_ab : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A - B)]
    have hdiv_eq : ((A + B) * Real.exp (-(sukosdLambda * (t - v)))) ^ 2 /
        (Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) =
        Real.exp (-(sukosdLambda * (t - v))) * ((A + B) ^ 2 / pairedShapePDF v) := by
      field_simp [hexp_pos.ne', hfp_pos.ne']
    rw [hdiv_eq]
    have h1 : Real.exp (-(sukosdLambda * (t - v))) * ((A + B) ^ 2 / pairedShapePDF v) ≤
        1 * ((2 * A ^ 2 + 2 * B ^ 2) / pairedShapePDF v) := by
      have h_nn : 0 ≤ (A + B) ^ 2 / pairedShapePDF v := div_nonneg (sq_nonneg _) hfp_pos.le
      gcongr
    have h2 : 1 * ((2 * A ^ 2 + 2 * B ^ 2) / pairedShapePDF v) =
        8 * sukosdLambda ^ 2 * (t - v) ^ 2 * pairedShapePDF v +
          8 * v ^ 2 *
            (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ^ 2 / pairedShapePDF v) := by
      dsimp only[A, B]
      field_simp [hfp_pos.ne']
      ring
    linarith
  have hh_int : IntegrableOn h (Set.Ioc sukosdLeftEndpoint t) := by
    let C₁ : ℝ := 8 * sukosdLambda ^ 2 * (2 * |t| + |sukosdLeftEndpoint|) ^ 2
    let C₂ : ℝ := 8 * (|t| + |sukosdLeftEndpoint|) ^ 2 * 10 ^ 7
    refine ((integrable_pairedShapePDF'.const_mul C₁).integrableOn.add
      (integrableOn_const (C := C₂)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))).mono' ?_ ?_
    · dsimp only[h, pairedShapePDF_def]
      exact (((by fun_prop : Measurable fun v : ℝ ↦ 8 * sukosdLambda ^ 2 * (t - v) ^ 2).mul
          (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)).add
        ((by fun_prop : Measurable fun v : ℝ ↦ 8 * v ^ 2).mul
          ((measurable_gevShapePDFDeriv''.pow_const 2).div
            (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
      have hv_abs : |v| ≤ |t| + |sukosdLeftEndpoint| := (abs_le_of_mem_Ioc_leftEndpoint' hv).1
      have htv_abs : |t - v| ≤ 2 * |t| + |sukosdLeftEndpoint| := by
        have hsub0 : |t - v| ≤ |t| + |v| := by simpa[zero_sub, abs_neg] using abs_sub_le t 0 v
        linarith
      have hfp := pairedShapePDF_nonneg'' v
      have hrat := pairedShapePDF_fisher_ratio_le v
      rw [Real.norm_of_nonneg (add_nonneg (by positivity [sukosdLambda_pos''])
        (mul_nonneg (by positivity) hrat.1))]
      have hv2 : v ^ 2 ≤ (|t| + |sukosdLeftEndpoint|) ^ 2 := by
        rw [← sq_abs v]; gcongr
      have htv2 : (t - v) ^ 2 ≤ (2 * |t| + |sukosdLeftEndpoint|) ^ 2 := by
        rw [← sq_abs (t - v)]; gcongr
      dsimp only[h, C₁, C₂, Pi.add_apply]
      have h8l : 0 ≤ 8 * sukosdLambda ^ 2 := by positivity [sukosdLambda_pos'']
      gcongr
      exact hrat.2
  have hf2g_int : IntegrableOn (fun v ↦ f v ^ 2 / g v) (Set.Ioc sukosdLeftEndpoint t) := by
    refine hh_int.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_)
    · dsimp only[f, g, pairedShapePDF_def]
      have hmeas : Measurable (fun v : ℝ ↦
          ((2 * sukosdLambda * (t - v) * gevShapePDF sukosdXi sukosdSigma sukosdMu v +
            2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v) *
            Real.exp (-(sukosdLambda * (t - v)))) ^ 2 /
          (Real.exp (-(sukosdLambda * (t - v))) *
            gevShapePDF sukosdXi sukosdSigma sukosdMu v)) := by
        have hm1 : Measurable (fun v : ℝ ↦
            (2 * sukosdLambda * (t - v) * gevShapePDF sukosdXi sukosdSigma sukosdMu v +
              2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v) *
              Real.exp (-(sukosdLambda * (t - v)))) :=
          (((by fun_prop : Measurable fun v : ℝ ↦ 2 * sukosdLambda * (t - v)).mul
              (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)).add
            ((by fun_prop : Measurable fun v : ℝ ↦ 2 * v).mul
              measurable_gevShapePDFDeriv'')).mul
            (Real.measurable_exp.comp (by fun_prop))
        have hm2 : Measurable (fun v : ℝ ↦
            Real.exp (-(sukosdLambda * (t - v))) *
              gevShapePDF sukosdXi sukosdSigma sukosdMu v) :=
          (Real.measurable_exp.comp (by fun_prop)).mul
            (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)
        exact (hm1.pow_const 2).div hm2
      exact hmeas.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hg_pos v hv).le)]
      exact hf2g_le_h v hv
  have hcs := (cauchySchwarz_fisher_Ioc_le ht hg_pos
    (integrableOn_preIBP_num t) (integrableOn_exp_mul_pairedShapePDF' t) hf2g_int).2
  have hmono : (∫ v in Set.Ioc sukosdLeftEndpoint t, f v ^ 2 / g v) ≤
      ∫ v in Set.Ioc sukosdLeftEndpoint t, h v :=
    setIntegral_mono_on hf2g_int hh_int measurableSet_Ioc hf2g_le_h
  calc
    sukosdLambda * (∫ v in Set.Ioc sukosdLeftEndpoint t, f v) ^ 2 /
        (∫ v in Set.Ioc sukosdLeftEndpoint t, g v)
        = sukosdLambda * ((∫ v in Set.Ioc sukosdLeftEndpoint t, f v) ^ 2 /
            (∫ v in Set.Ioc sukosdLeftEndpoint t, g v)) := by ring
    _ ≤ sukosdLambda * ∫ v in Set.Ioc sukosdLeftEndpoint t, h v :=
        mul_le_mul_of_nonneg_left (hcs.trans hmono) sukosdLambda_pos''.le

private lemma leftTail_u_exp_bound {u : ℝ} (hu : 200 < u) :
    u ^ 6 * Real.exp (-u) ≤ 1 / 10 ^ 20 := by
  have hu_pos : 0 < u := by linarith
  have hfact : u ^ 6 * Real.exp (-u / 2) ≤ 64 * 720 := by
    have hpow := Real.pow_div_factorial_le_exp (u / 2) (by positivity) 6
    have h6 : (u / 2) ^ 6 = u ^ 6 / 64 := by ring
    have hf6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num[Nat.factorial]
    rw [h6, hf6] at hpow
    have hdiv : u ^ 6 / 64 / 720 = u ^ 6 / (64 * 720) := by ring
    rw [hdiv] at hpow
    have h1 : u ^ 6 ≤ (64 * 720 : ℝ) * Real.exp (u / 2) := by
      linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 64 * 720)).mp hpow,
        mul_comm (Real.exp (u / 2)) (64 * 720 : ℝ)]
    calc
      u ^ 6 * Real.exp (-u / 2) ≤ ((64 * 720 : ℝ) * Real.exp (u / 2)) * Real.exp (-u / 2) := by
          gcongr
      _ = 64 * 720 := by
          rw [mul_assoc, ← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero, mul_one]
  have hexp_neg : Real.exp (-u / 2) ≤ (4 / 9 : ℝ) ^ 100 := by
    have he_inv := exp_neg_one_le_four_ninths
    have hpow100 : Real.exp (-100) ≤ (4 / 9 : ℝ) ^ 100 := by
      rw [show (-100 : ℝ) = (100 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le he_inv 100
    exact (Real.exp_le_exp.mpr (by linarith)).trans hpow100
  calc
    u ^ 6 * Real.exp (-u) = (u ^ 6 * Real.exp (-u / 2)) * Real.exp (-u / 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (64 * 720) * (4 / 9 : ℝ) ^ 100 := by gcongr
    _ ≤ 1 / 10 ^ 20 := by norm_num

/-- Measurability of `sukosdFisherIntegrand1D`. -/
theorem measurable_sukosdFisherIntegrand1D : Measurable sukosdFisherIntegrand1D := by
  have hfn : sukosdFisherIntegrand1D =
      fun t ↦ if 0 < sukosdM0 t then sukosdLambda * sukosdN t ^ 2 / sukosdM0 t else 0 :=
    funext sukosdFisherIntegrand1D_def
  rw [hfn]
  have hm0_meas : Measurable sukosdM0 := by
    have h_eq : sukosdM0 =
        fun t ↦ (1 / (2 * sukosdLambda)) * sukosdMixturePDF (1 / 2) (t / 2) := by
      ext t
      rw [sukosdMixturePDF_half_eq_sukosdM0]
      have hlam : sukosdLambda ≠ 0 := sukosdLambda_pos''.ne'
      field_simp [hlam]
    rw [h_eq]
    exact measurable_const.mul ((measurable_sukosdMixturePDF (1 / 2)).comp (by fun_prop))
  have hn_meas : Measurable sukosdN := by
    have hN : sukosdN = fun t ↦ 2 * t * pairedShapePDF t + sukosdD t := funext sukosdN_def
    have hD : sukosdD = fun t ↦ ∫ v in Set.Ioc sukosdLeftEndpoint t,
        (4 * sukosdLambda * (t - v) - 2 - 2 * sukosdLambda * t) *
          Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v := funext sukosdD_def
    rw [hN, hD, pairedShapePDF_def]
    refine ((measurable_const.mul measurable_id).mul
      (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)).add ?_
    let F_ind : ℝ → ℝ → ℝ := fun t v ↦
      (Set.Ioc sukosdLeftEndpoint t).indicator
        (fun w ↦ (4 * sukosdLambda * (t - w) - 2 - 2 * sukosdLambda * t) *
          Real.exp (-(sukosdLambda * (t - w))) *
          gevShapePDF sukosdXi sukosdSigma sukosdMu w) v
    have hsub : Measurable (fun p : ℝ × ℝ ↦
        (4 * sukosdLambda * (p.1 - p.2) - 2 - 2 * sukosdLambda * p.1) *
          Real.exp (-(sukosdLambda * (p.1 - p.2))) *
          gevShapePDF sukosdXi sukosdSigma sukosdMu p.2) := by
      exact (((by fun_prop : Measurable fun p : ℝ × ℝ ↦
          4 * sukosdLambda * (p.1 - p.2) - 2 - 2 * sukosdLambda * p.1).mul
        (Real.measurable_exp.comp (by fun_prop))).mul
        ((measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu).comp measurable_snd))
    have h_ind : Measurable (Function.uncurry F_ind) := by
      have hs : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc sukosdLeftEndpoint p.1} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst)
      rw [show Function.uncurry F_ind = fun p : ℝ × ℝ ↦
        if p.2 ∈ Set.Ioc sukosdLeftEndpoint p.1 then
          (4 * sukosdLambda * (p.1 - p.2) - 2 - 2 * sukosdLambda * p.1) *
            Real.exp (-(sukosdLambda * (p.1 - p.2))) *
            gevShapePDF sukosdXi sukosdSigma sukosdMu p.2
        else 0 by
          ext p
          simp only[Function.uncurry, F_ind, Set.indicator_apply]]
      exact hsub.ite hs measurable_const
    have hint_meas : Measurable (fun t : ℝ ↦ ∫ v, F_ind t v) :=
      (StronglyMeasurable.integral_prod_right h_ind.stronglyMeasurable).measurable
    simpa[F_ind, integral_indicator measurableSet_Ioc] using hint_meas
  exact Measurable.ite (measurableSet_lt measurable_const hm0_meas)
    ((measurable_const.mul (hn_meas.pow_const 2)).div hm0_meas) measurable_const

private lemma leftTail_pointwise_le {t : ℝ}
    (ht : t ∈ Set.Ioc sukosdLeftEndpoint (-247 / 10000)) :
    sukosdFisherIntegrand1D t ≤ 1 / 10 := by
  have hv0_lo : -251 / 10000 ≤ sukosdLeftEndpoint := by
    norm_num[sukosdLeftEndpoint_def, gevLeftEndpoint_def, sukosdXi_def, sukosdSigma_def,
      sukosdMu_def]
  refine (sukosdFisherIntegrand1D_le_of_gt ht.1).trans ?_
  have hv_bound : ∀ v ∈ Set.Ioc sukosdLeftEndpoint t,
      8 * sukosdLambda ^ 2 * (t - v) ^ 2 * pairedShapePDF v +
        8 * v ^ 2 * (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ^ 2 / pairedShapePDF v) ≤
      1 / 10 := by
    intro v hv
    set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
    have hξ : 0 < ξ := sukosdXi_pos''; have hσ : 0 < σ := sukosdSigma_pos''
    have hz_eq : 1 + ξ * ((v - μ) / σ) = (ξ / σ) * (v - sukosdLeftEndpoint) := by
      rw [sukosdLeftEndpoint_def, gevLeftEndpoint_def]; dsimp only[ξ, σ, μ]
      field_simp [sukosdXi_pos''.ne', sukosdSigma_pos''.ne']
      ring
    have hz_pos : 0 < 1 + ξ * ((v - μ) / σ) := by
      rw [hz_eq]
      exact mul_pos (div_pos hξ hσ) (sub_pos.mpr hv.1)
    have hz_lt : 1 + ξ * ((v - μ) / σ) < 1 / 200 := by
      have hv_le : v ≤ -247 / 10000 := hv.2.trans ht.2
      have h1 : 1 + ξ * ((v - μ) / σ) ≤ 1 + ξ * ((-247 / 10000 - μ) / σ) := by
        have hξσ : 0 ≤ ξ / σ := div_nonneg hξ.le hσ.le
        have heq1 : 1 + ξ * ((v - μ) / σ) = 1 + (ξ / σ) * (v - μ) := by ring
        have heq2 : 1 + ξ * ((-247 / 10000 - μ) / σ) = 1 + (ξ / σ) * (-247 / 10000 - μ) := by ring
        rw [heq1, heq2]
        gcongr
      have h2 : 1 + ξ * ((-247 / 10000 - μ) / σ) < 1 / 200 := by
        norm_num[ξ, σ, μ, sukosdXi_def, sukosdSigma_def, sukosdMu_def]
      exact lt_of_le_of_lt h1 h2
    set z := 1 + ξ * ((v - μ) / σ)
    set u := z ^ (-1 / ξ)
    have hu_gt : 200 < u := by
      have hz_inv : 200 < z⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) hz_pos]
        linarith
      have h1_lt : (1 : ℝ) ≤ 1 / ξ := by norm_num[ξ, sukosdXi_def]
      calc
        (200 : ℝ) = (200 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 200).symm
        _ ≤ (200 : ℝ) ^ (1 / ξ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1_lt
        _ < z⁻¹ ^ (1 / ξ) := Real.rpow_lt_rpow (by norm_num) hz_inv (by positivity)
        _ = u := by
            dsimp only[u]
            rw [Real.inv_rpow hz_pos.le, show (-1 / ξ : ℝ) = -(1 / ξ) by ring,
              Real.rpow_neg hz_pos.le]
    have hu_exp := leftTail_u_exp_bound hu_gt
    have hu_gt1 : 1 < u := by linarith
    have hfp_le : pairedShapePDF v ≤ 1 / 10 ^ 15 := by
      rw [pairedShapePDF_def, gevShapePDF_def]; split_ifs with h
      · have hpow_eq : z ^ (-1 - 1 / ξ) = u ^ (ξ + 1) := by
          dsimp only[u]
          rw [← Real.rpow_mul hz_pos.le]
          congr 1
          field_simp [hξ.ne']
          ring
        rw [hpow_eq, mul_assoc]
        have hle_u6 : u ^ (ξ + 1) ≤ u ^ 6 := by
          rw [← Real.rpow_natCast u 6]
          exact Real.rpow_le_rpow_of_exponent_le hu_gt1.le (by norm_num[ξ, sukosdXi_def])
        calc
          (1 / σ) * (u ^ (ξ + 1) * Real.exp (-u)) ≤ (1 / σ) * (u ^ 6 * Real.exp (-u)) := by
              gcongr
          _ ≤ (1 / σ) * (1 / 10 ^ 20) := by gcongr
          _ ≤ 1 / 10 ^ 15 := by norm_num[σ, sukosdSigma_def]
      · exfalso; exact h hz_pos
    have hrat_le :
        gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ^ 2 / pairedShapePDF v ≤ 1 / 10 ^ 15 := by
      rw [pairedShapePDF_def, gevShapePDFDeriv_def, gevShapePDF_def]; split_ifs with h
      · have hpow : z ^ (-1 - 1 / ξ) / z ^ 2 = u ^ (3 * ξ + 1) := by
          dsimp only[u]
          rw [← Real.rpow_natCast z 2, ← Real.rpow_sub hz_pos, ← Real.rpow_mul hz_pos.le]
          congr 1
          field_simp [hξ.ne']
          ring
        have hexp_ne : Real.exp (-u) ≠ 0 := (Real.exp_pos _).ne'
        have hzp_ne : z ^ (-1 - 1 / ξ) ≠ 0 := (Real.rpow_pos_of_pos hz_pos _).ne'
        have hexpr :
            (((1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u)) * ((u - (ξ + 1)) / (σ * z))) ^ 2 /
              ((1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u)) =
            (1 / σ ^ 3) * ((u - (ξ + 1)) ^ 2 * u ^ (3 * ξ + 1) * Real.exp (-u)) := by
          calc
            (((1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u)) * ((u - (ξ + 1)) / (σ * z))) ^ 2 /
                ((1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u))
                = (1 / σ ^ 3) *
                    ((u - (ξ + 1)) ^ 2 * (z ^ (-1 - 1 / ξ) / z ^ 2) * Real.exp (-u)) := by
                  field_simp [hσ.ne', hz_pos.ne', hexp_ne, hzp_ne]
            _ = (1 / σ ^ 3) * ((u - (ξ + 1)) ^ 2 * u ^ (3 * ξ + 1) * Real.exp (-u)) := by
                  rw [hpow]
        rw [hexpr]
        have hsq : (u - (ξ + 1)) ^ 2 ≤ u ^ 2 := by
          have hxi2 : ξ + 1 ≤ 2 := by norm_num[ξ, sukosdXi_def]
          nlinarith [show 0 < ξ + 1 by positivity]
        have hle_u4 : u ^ (3 * ξ + 1) ≤ u ^ 4 := by
          rw [← Real.rpow_natCast u 4]
          exact Real.rpow_le_rpow_of_exponent_le hu_gt1.le (by norm_num[ξ, sukosdXi_def])
        calc
          (1 / σ ^ 3) * ((u - (ξ + 1)) ^ 2 * u ^ (3 * ξ + 1) * Real.exp (-u))
              ≤ (1 / σ ^ 3) * (u ^ 2 * u ^ 4 * Real.exp (-u)) := by gcongr
          _ = (1 / σ ^ 3) * (u ^ 6 * Real.exp (-u)) := by ring
          _ ≤ (1 / σ ^ 3) * (1 / 10 ^ 20) := by gcongr
          _ ≤ 1 / 10 ^ 15 := by norm_num[σ, sukosdSigma_def]
      · exfalso; exact h hz_pos
    have htv2 : (t - v) ^ 2 ≤ 1 := by
      have h1 : 0 ≤ t - v := sub_nonneg.mpr hv.2
      have h2 : t - v ≤ 1 := by linarith [hv.1, ht.2]
      nlinarith
    have hv2 : v ^ 2 ≤ 1 := by
      nlinarith [hv.1, hv.2, ht.2]
    have hlam : sukosdLambda ≤ 2 := by norm_num[sukosdLambda_def]
    have hlam_sq : sukosdLambda ^ 2 ≤ 4 := by nlinarith [sukosdLambda_pos'']
    have hterm1 : 8 * sukosdLambda ^ 2 * (t - v) ^ 2 * pairedShapePDF v ≤
        8 * 4 * 1 * (1 / 10 ^ 15) := by
      have hfp := pairedShapePDF_nonneg'' v
      have h1 : 0 ≤ 8 * sukosdLambda ^ 2 := by positivity [sukosdLambda_pos'']
      gcongr
    have hterm2 :
        8 * v ^ 2 * (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ^ 2 / pairedShapePDF v) ≤
        8 * 1 * (1 / 10 ^ 15) := by
      have hrat0 := (pairedShapePDF_fisher_ratio_le v).1
      gcongr
    linarith
  have h_int_le :
      (∫ v in Set.Ioc sukosdLeftEndpoint t,
        (8 * sukosdLambda ^ 2 * (t - v) ^ 2 * pairedShapePDF v +
          8 * v ^ 2 *
            (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ^ 2 / pairedShapePDF v))) ≤
      (t - sukosdLeftEndpoint) * (1 / 10) := by
    have hconst := setIntegral_const (μ := volume) (c := (1 / 10 : ℝ))
      (s := Set.Ioc sukosdLeftEndpoint t)
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1.le),
      smul_eq_mul] at hconst
    rw [← hconst]
    refine setIntegral_mono_on ?_
      (integrableOn_const (C := 1 / 10) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioc hv_bound
    let C₁ : ℝ := 8 * sukosdLambda ^ 2 * (2 * |t| + |sukosdLeftEndpoint|) ^ 2
    let C₂ : ℝ := 8 * (|t| + |sukosdLeftEndpoint|) ^ 2 * 10 ^ 7
    refine ((integrable_pairedShapePDF'.const_mul C₁).integrableOn.add
      (integrableOn_const (C := C₂)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))).mono' ?_ ?_
    · dsimp only[pairedShapePDF_def]
      exact (((by fun_prop : Measurable fun v : ℝ ↦ 8 * sukosdLambda ^ 2 * (t - v) ^ 2).mul
          (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)).add
        ((by fun_prop : Measurable fun v : ℝ ↦ 8 * v ^ 2).mul
          ((measurable_gevShapePDFDeriv''.pow_const 2).div
            (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
      have hfp := pairedShapePDF_nonneg'' v
      rw [Real.norm_of_nonneg
        (add_nonneg (by positivity [sukosdLambda_pos''])
          (mul_nonneg (by positivity) (pairedShapePDF_fisher_ratio_le v).1))]
      have hv_abs : |v| ≤ |t| + |sukosdLeftEndpoint| := (abs_le_of_mem_Ioc_leftEndpoint' hv).1
      have htv_abs : |t - v| ≤ 2 * |t| + |sukosdLeftEndpoint| := by
        have hsub0 : |t - v| ≤ |t| + |v| := by simpa[zero_sub, abs_neg] using abs_sub_le t 0 v
        linarith
      have hv2 : v ^ 2 ≤ (|t| + |sukosdLeftEndpoint|) ^ 2 := by rw [← sq_abs v]; gcongr
      have htv2 : (t - v) ^ 2 ≤ (2 * |t| + |sukosdLeftEndpoint|) ^ 2 := by
        rw [← sq_abs (t - v)]; gcongr
      dsimp only[C₁, C₂, Pi.add_apply]
      have h8l : 0 ≤ 8 * sukosdLambda ^ 2 := by positivity [sukosdLambda_pos'']
      gcongr
      exact (pairedShapePDF_fisher_ratio_le v).2
  have hlen : t - sukosdLeftEndpoint ≤ 1 / 2000 := by
    linarith [ht.2]
  have hlam : sukosdLambda ≤ 2 := by norm_num[sukosdLambda_def]
  nlinarith [sukosdLambda_pos'']

/-- Integrability of `sukosdFisherIntegrand1D` on `(sukosdLeftEndpoint, -247 / 10000]`. -/
theorem integrableOn_sukosdFisherIntegrand1D_leftTail :
    IntegrableOn sukosdFisherIntegrand1D (Set.Ioc sukosdLeftEndpoint (-247 / 10000)) := by
  refine (integrableOn_const (C := 1 / 10)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
    measurable_sukosdFisherIntegrand1D.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
  rw [Real.norm_of_nonneg (sukosdFisherIntegrand1D_nonneg t)]
  exact leftTail_pointwise_le ht

/-- Analytic Cauchy–Schwarz bound on the left tail `(sukosdLeftEndpoint, -247 / 10000]`:
$\int_{v_0}^{-0.0247} I_{1\mathrm{D}}(t)\,dt \le 10^{-4}$. -/
theorem leftTail_fisherInfo_le :
    ∫ t in Set.Ioc sukosdLeftEndpoint (-247 / 10000), sukosdFisherIntegrand1D t ≤ 1 / 10000 := by
  have hv0_lt : sukosdLeftEndpoint < -247 / 10000 := by
    norm_num[sukosdLeftEndpoint_def, gevLeftEndpoint_def, sukosdXi_def, sukosdSigma_def,
      sukosdMu_def]
  have hconst := setIntegral_const (μ := volume) (c := (1 / 10 : ℝ))
    (s := Set.Ioc sukosdLeftEndpoint (-247 / 10000))
  rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hv0_lt.le),
    smul_eq_mul] at hconst
  calc
    ∫ t in Set.Ioc sukosdLeftEndpoint (-247 / 10000), sukosdFisherIntegrand1D t
        ≤ ∫ _ in Set.Ioc sukosdLeftEndpoint (-247 / 10000), (1 / 10 : ℝ) :=
          setIntegral_mono_on integrableOn_sukosdFisherIntegrand1D_leftTail
            (integrableOn_const (C := 1 / 10)
              (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioc fun _ ht ↦ leftTail_pointwise_le ht
    _ = (-247 / 10000 - sukosdLeftEndpoint) * (1 / 10) := hconst
    _ ≤ 1 / 10000 := by
          norm_num[sukosdLeftEndpoint_def, gevLeftEndpoint_def, sukosdXi_def, sukosdSigma_def,
            sukosdMu_def]

/-- Integrability and exact value of $\int_a^\infty e^{-\alpha t}\,dt = \alpha^{-1} e^{-\alpha a}$
for $\alpha > 0$. -/
theorem integral_Ioi_exp_neg_mul {α a : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t ↦ Real.exp (-(α * t))) (Set.Ioi a) ∧
      ∫ t in Set.Ioi a, Real.exp (-(α * t)) = (1 / α) * Real.exp (-(α * a)) := by
  let F : ℝ → ℝ := fun t ↦ -(1 / α) * Real.exp (-(α * t))
  have hderiv : ∀ t : ℝ, HasDerivAt F (Real.exp (-(α * t))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ -(α * s)) (-α) t := by
      simpa using ((hasDerivAt_id t).const_mul α).fun_neg
    exact (h1.exp.const_mul (-(1 / α))).congr_deriv (by field_simp [hα.ne'])
  have hcont : ContinuousWithinAt F (Set.Ici a) a := (hderiv a).continuousAt.continuousWithinAt
  have htendsto : Tendsto F atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -(α * t)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop hα)
    simpa[F] using (Real.tendsto_exp_atBot.comp hlin).const_mul (-(1 / α))
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont
    (fun t _ ↦ hderiv t) (fun t _ ↦ (Real.exp_pos _).le) htendsto
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv t) hint htendsto]
  dsimp[F]
  ring

private lemma integral_Ioi_gev_tail_14985 :
    IntegrableOn (fun v ↦ (1 / sukosdSigma) *
        ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi))
      (Set.Ioi 14985) ∧
      (∫ v in Set.Ioi 14985, (1 / sukosdSigma) *
        ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi)) =
      ((sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi) := by
  set ξ := sukosdXi; set σ := sukosdSigma
  have hξ : 0 < ξ := sukosdXi_pos''; have hσ : 0 < σ := sukosdSigma_pos''
  have hv0_lt : sukosdLeftEndpoint < 14985 := by have := sukosdLeftEndpoint_mem_Ioo.2; linarith
  let G : ℝ → ℝ := fun v ↦ -(((ξ / σ) * (v - sukosdLeftEndpoint)) ^ (-1 / ξ))
  have hderiv : ∀ v ∈ Set.Ici (14985 : ℝ), HasDerivAt G
      ((1 / σ) * ((ξ / σ) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / ξ)) v := by
    intro v hv
    have hpos : 0 < (ξ / σ) * (v - sukosdLeftEndpoint) :=
      mul_pos (div_pos hξ hσ) (by linarith [show (14985 : ℝ) ≤ v from hv])
    have h1 : HasDerivAt (fun s : ℝ ↦ (ξ / σ) * (s - sukosdLeftEndpoint)) (ξ / σ) v := by
      simpa using ((hasDerivAt_id v).sub_const sukosdLeftEndpoint).const_mul (ξ / σ)
    have h2 := (h1.rpow_const (Or.inl hpos.ne') (p := -1 / ξ)).neg
    refine h2.congr_deriv ?_
    rw [show (-1 / ξ - 1 : ℝ) = -1 - 1 / ξ by ring]
    field_simp [hξ.ne', hσ.ne']
  have hcont : ContinuousWithinAt G (Set.Ici (14985 : ℝ)) 14985 :=
    (hderiv 14985 le_rfl).continuousAt.continuousWithinAt
  have htendsto : Tendsto G atTop (𝓝 0) := by
    have hlin : Tendsto (fun v : ℝ ↦ (ξ / σ) * (v - sukosdLeftEndpoint)) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop (div_pos hξ hσ)
    have hrpow : Tendsto (fun r : ℝ ↦ r ^ (-1 / ξ)) atTop (𝓝 0) := by
      simpa[show (-1 / ξ : ℝ) = -(1 / ξ) by ring] using
        tendsto_rpow_neg_atTop (one_div_pos.mpr hξ)
    simpa[G] using (hrpow.comp hlin).neg
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont
    (fun v hv ↦ hderiv v (le_of_lt hv))
    (fun v hv ↦ mul_nonneg (by positivity)
      (Real.rpow_nonneg (mul_nonneg (div_nonneg hξ.le hσ.le)
        (by linarith [show (14985 : ℝ) < v from hv])) _))
    htendsto
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htendsto]
  dsimp[G]
  ring

/-- Uniform upper bound `pairedShapePDF v ≤ 100`. -/
theorem pairedShapePDF_le_100 (v : ℝ) : pairedShapePDF v ≤ 100 := by
  have h1 : pairedShapePDF v ≤
      1 / sukosdSigma * (1 + ((Nat.ceil (sukosdXi + 1)).factorial : ℝ)) := by
    rw [pairedShapePDF_def, gevShapePDF_def]; split_ifs with hz
    · set z := 1 + sukosdXi * ((v - sukosdMu) / sukosdSigma)
      rw [show z ^ (-1 - 1 / sukosdXi) = (z ^ (-1 / sukosdXi)) ^ (sukosdXi + 1) by
        rw [← Real.rpow_mul hz.le]; congr 1; field_simp [sukosdXi_pos''.ne']; ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (rpow_mul_exp_neg_le'' (by linarith [sukosdXi_pos'']) (Real.rpow_pos_of_pos hz _))
        (by positivity [sukosdSigma_pos''])
    · positivity [sukosdSigma_pos'', sukosdXi_pos'']
  have hceil : Nat.ceil (sukosdXi + 1) ≤ 2 := Nat.ceil_le.mpr (by norm_num[sukosdXi_def])
  have hfac : ((Nat.ceil (sukosdXi + 1)).factorial : ℝ) ≤ 2 := by
    exact_mod_cast (Nat.factorial_le hceil).trans (by decide : (2 : ℕ).factorial ≤ 2)
  have hsig : 1 / sukosdSigma ≤ 25 := by norm_num[sukosdSigma_def]
  nlinarith [sukosdSigma_pos'']

/-- Uniform upper bound `|gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| ≤ 10 ^ 8`. -/
theorem gevShapePDFDeriv_abs_le_const (v : ℝ) :
    |gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| ≤ 10 ^ 8 := by
  have hfp := pairedShapePDF_nonneg'' v
  by_cases hfp0 : pairedShapePDF v = 0
  · have hdp0 : gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v = 0 := by
      rw [pairedShapePDF_def] at hfp0
      rw [gevShapePDFDeriv_def]; split_ifs with hz
      · simp[hfp0]
      · rfl
    rw [hdp0, abs_zero]
    positivity
  · have hfp_pos : 0 < pairedShapePDF v := lt_of_le_of_ne hfp (Ne.symm hfp0)
    have hrat := (pairedShapePDF_fisher_ratio_le v).2
    rw [div_le_iff₀ hfp_pos] at hrat
    have hfp100 := pairedShapePDF_le_100 v
    have hsq : |gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| ^ 2 ≤ (10 ^ 8 : ℝ) ^ 2 := by
      rw [sq_abs]
      nlinarith
    nlinarith [abs_nonneg (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v)]

/-- Positive mass lower bound $\int_0^1 f_p(v)\,dv \ge 10^{-8}$. -/
theorem sukosdM0_Ioc_01_ge : 1 / 10 ^ 8 ≤ ∫ v in Set.Ioc 0 1, pairedShapePDF v := by
  have hconst : (∫ _ in Set.Ioc (0 : ℝ) 1, (1 / 10 ^ 8 : ℝ)) = 1 / 10 ^ 8 := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num),
      smul_eq_mul, sub_zero, one_mul]
  rw [← hconst]
  refine setIntegral_mono_on
    (integrableOn_const (C := 1 / 10 ^ 8) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    integrable_pairedShapePDF'.integrableOn measurableSet_Ioc fun v hv ↦ ?_
  set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
  have hξ : 0 < ξ := sukosdXi_pos''; have hσ : 0 < σ := sukosdSigma_pos''
  have hz_lo : 1 / 3 < 1 + ξ * ((v - μ) / σ) := by
    have hξσ : ξ / σ = 7625810 / 492536 := by norm_num[ξ, σ, sukosdXi_def, sukosdSigma_def]
    have hμ : μ = 395857 / 10000000 := by norm_num[μ, sukosdMu_def]
    have heq : 1 + ξ * ((v - μ) / σ) = 1 + (ξ / σ) * (v - μ) := by ring
    rw [heq, hξσ, hμ]
    linarith [hv.1]
  have hz_hi : 1 + ξ * ((v - μ) / σ) < 17 := by
    have hξσ : ξ / σ = 7625810 / 492536 := by norm_num[ξ, σ, sukosdXi_def, sukosdSigma_def]
    have hμ : μ = 395857 / 10000000 := by norm_num[μ, sukosdMu_def]
    have heq : 1 + ξ * ((v - μ) / σ) = 1 + (ξ / σ) * (v - μ) := by ring
    rw [heq, hξσ, hμ]
    linarith [hv.2]
  have hz_pos : 0 < 1 + ξ * ((v - μ) / σ) := by linarith
  set z := 1 + ξ * ((v - μ) / σ)
  set u := z ^ (-1 / ξ)
  rw [pairedShapePDF_def, gevShapePDF_def]; split_ifs with h
  · have hz_pow1 : (17 : ℝ) ^ (-3 : ℝ) ≤ z ^ (-1 - 1 / ξ) := by
      calc
        (17 : ℝ) ^ (-3 : ℝ) ≤ (17 : ℝ) ^ (-1 - 1 / ξ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num[ξ, sukosdXi_def])
        _ ≤ z ^ (-1 - 1 / ξ) :=
            Real.rpow_le_rpow_of_nonpos hz_pos hz_hi.le (by norm_num[ξ, sukosdXi_def])
    have hu_le : u ≤ 9 := by
      have hz_inv : z⁻¹ ≤ 3 := by
        rw [inv_le_comm₀ hz_pos (by norm_num)]
        linarith
      calc
        u = z⁻¹ ^ (1 / ξ) := by
            dsimp only[u]
            rw [Real.inv_rpow hz_pos.le, show (-1 / ξ : ℝ) = -(1 / ξ) by ring,
              Real.rpow_neg hz_pos.le]
        _ ≤ (3 : ℝ) ^ (1 / ξ) := Real.rpow_le_rpow (inv_nonneg.mpr hz_pos.le) hz_inv (by positivity)
        _ ≤ (3 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num[ξ, sukosdXi_def])
        _ = 9 := by norm_num
    have hexp_ge : (1 / 4 : ℝ) ^ 9 ≤ Real.exp (-u) := by
      have he1 : Real.exp 1 ≤ 4 := exp_one_le_four
      have he_inv : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg]
        exact (by norm_num : (1 / 4 : ℝ) ≤ (4 : ℝ)⁻¹).trans (inv_anti₀ (Real.exp_pos 1) he1)
      have hpow9 : (1 / 4 : ℝ) ^ 9 ≤ Real.exp (-9) := by
        rw [show (-9 : ℝ) = (9 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) he_inv 9
      exact hpow9.trans (Real.exp_le_exp.mpr (by linarith))
    have h1_nn : 0 ≤ (17 : ℝ) ^ (-3 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have h2_nn : 0 ≤ (1 / 4 : ℝ) ^ 9 := by positivity
    calc
      (1 / 10 ^ 8 : ℝ) ≤ (1 / σ) * ((17 : ℝ) ^ (-3 : ℝ) * (1 / 4 : ℝ) ^ 9) := by
          norm_num[σ, sukosdSigma_def]
      _ ≤ (1 / σ) * (z ^ (-1 - 1 / ξ) * Real.exp (-u)) := by gcongr
      _ = (1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u) := by ring
  · exfalso; exact h hz_pos

/-- Polynomial lower bound $M_0(t) \ge 10^{-6} t^{-3}$ for $t > 300$. -/
theorem sukosdM0_poly_lower {t : ℝ} (ht : 300 < t) :
    (1 / 10 ^ 6) * t ^ (-3 : ℝ) ≤ sukosdM0 t := by
  have hv0_lt_neg : sukosdLeftEndpoint < 0 := by
    have := sukosdLeftEndpoint_mem_Ioo.2; linarith
  have hsub : Set.Ioc (t - 1) t ⊆ Set.Ioc sukosdLeftEndpoint t :=
    Set.Ioc_subset_Ioc (by linarith) le_rfl
  have hpt : ∀ v ∈ Set.Ioc (t - 1) t,
      (1 / 10 ^ 6) * t ^ (-3 : ℝ) ≤ Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v := by
    intro v hv
    set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
    have hξ : 0 < ξ := sukosdXi_pos''; have hσ : 0 < σ := sukosdSigma_pos''
    have hv_gt : sukosdLeftEndpoint < v := by linarith [hv.1]
    have hz_eq : 1 + ξ * ((v - μ) / σ) = (ξ / σ) * (v - sukosdLeftEndpoint) := by
      rw [sukosdLeftEndpoint_def, gevLeftEndpoint_def]; dsimp only[ξ, σ, μ]
      field_simp [sukosdXi_pos''.ne', sukosdSigma_pos''.ne']
      ring
    have hz_pos : 0 < 1 + ξ * ((v - μ) / σ) := by
      rw [hz_eq]; exact mul_pos (div_pos hξ hσ) (sub_pos.mpr hv_gt)
    set z := 1 + ξ * ((v - μ) / σ)
    set u := z ^ (-1 / ξ)
    have hz_lo : 1 < z := by
      rw [show z = (ξ / σ) * (v - sukosdLeftEndpoint) from hz_eq]
      have hξσ : 15 ≤ ξ / σ := by norm_num[ξ, σ, sukosdXi_def, sukosdSigma_def]
      nlinarith [hv.1]
    have hz_hi : z ≤ 16 * t := by
      rw [show z = (ξ / σ) * (v - sukosdLeftEndpoint) from hz_eq]
      have hξσ : ξ / σ ≤ 155 / 10 := by norm_num[ξ, σ, sukosdXi_def, sukosdSigma_def]
      have hv0_lo : -1 / 10 ≤ sukosdLeftEndpoint := by
        have := sukosdLeftEndpoint_mem_Ioo.1; linarith
      nlinarith [hv.2]
    have hz_pow : (16 * t) ^ (-3 : ℝ) ≤ z ^ (-1 - 1 / ξ) := by
      calc
        (16 * t) ^ (-3 : ℝ) ≤ (16 * t) ^ (-1 - 1 / ξ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num[ξ, sukosdXi_def])
        _ ≤ z ^ (-1 - 1 / ξ) :=
            Real.rpow_le_rpow_of_nonpos hz_pos hz_hi (by norm_num[ξ, sukosdXi_def])
    have hu_le : u ≤ 1 := by
      dsimp only[u]
      rw [show (-1 / ξ : ℝ) = -(1 / ξ) by ring, Real.rpow_neg hz_pos.le]
      exact (inv_le_one_of_one_le₀ (Real.one_le_rpow hz_lo.le (one_div_nonneg.mpr hξ.le)))
    have hexp_u : 1 / 4 ≤ Real.exp (-u) := by
      have he1 : Real.exp 1 ≤ 4 := exp_one_le_four
      have he_inv : 1 / 4 ≤ Real.exp (-1) := by
        rw [Real.exp_neg]
        exact (by norm_num : (1 / 4 : ℝ) ≤ (4 : ℝ)⁻¹).trans (inv_anti₀ (Real.exp_pos 1) he1)
      exact he_inv.trans (Real.exp_le_exp.mpr (by linarith))
    have hexp_tv : 1 / 8 ≤ Real.exp (-(sukosdLambda * (t - v))) := by
      have hlam_tv : sukosdLambda * (t - v) ≤ 3 / 2 := by
        have hlam : sukosdLambda ≤ 3 / 2 := by norm_num[sukosdLambda_def]
        nlinarith [hv.1, hv.2]
      have he1 : Real.exp 1 ≤ 4 := exp_one_le_four
      have he2 : Real.exp (3 / 2 : ℝ) ≤ 8 := by
        have hsq : Real.exp (3 / 2 : ℝ) ^ 2 ≤ 64 := by
          rw [sq, ← Real.exp_add, show (3 / 2 : ℝ) + 3 / 2 = (3 : ℕ) * (1 : ℝ) by norm_num,
            Real.exp_nat_mul]
          exact (pow_le_pow_left₀ (Real.exp_pos _).le he1 3).trans (by norm_num)
        nlinarith [Real.exp_pos (3 / 2 : ℝ)]
      have he_inv : 1 / 8 ≤ Real.exp (-(3 / 2 : ℝ)) := by
        rw [Real.exp_neg]
        exact (by norm_num : (1 / 8 : ℝ) ≤ (8 : ℝ)⁻¹).trans
          (inv_anti₀ (Real.exp_pos (3 / 2 : ℝ)) he2)
      exact he_inv.trans (Real.exp_le_exp.mpr (by linarith))
    rw [pairedShapePDF_def, gevShapePDF_def]; split_ifs with h
    · have h16t : (16 * t) ^ (-3 : ℝ) = (1 / 4096) * t ^ (-3 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by linarith)]
        norm_num
      rw [h16t] at hz_pow
      have h1_nn : 0 ≤ (1 / 8 : ℝ) := by norm_num
      have h2_nn : 0 ≤ (1 / σ) * ((1 / 4096) * t ^ (-3 : ℝ)) * (1 / 4) := by
        exact mul_nonneg (mul_nonneg (by positivity)
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))) (by norm_num)
      calc
        (1 / 10 ^ 6) * t ^ (-3 : ℝ) ≤
            (1 / 8) * ((1 / σ) * ((1 / 4096) * t ^ (-3 : ℝ)) * (1 / 4)) := by
            have : 0 ≤ t ^ (-3 : ℝ) := Real.rpow_nonneg (by linarith) _
            have hsig : 20 ≤ 1 / σ := by norm_num[σ, sukosdSigma_def]
            nlinarith
        _ ≤ Real.exp (-(sukosdLambda * (t - v))) *
              ((1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u)) := by gcongr
    · exfalso; exact h hz_pos
  have hconst := setIntegral_const (μ := volume) (c := (1 / 10 ^ 6) * t ^ (-3 : ℝ))
    (s := Set.Ioc (t - 1) t)
  rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
    sub_sub_cancel, one_mul] at hconst
  calc
    (1 / 10 ^ 6) * t ^ (-3 : ℝ)
        = ∫ _ in Set.Ioc (t - 1) t, (1 / 10 ^ 6) * t ^ (-3 : ℝ) := hconst.symm
    _ ≤ ∫ v in Set.Ioc (t - 1) t, Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v :=
          setIntegral_mono_on
            (integrableOn_const (C := (1 / 10 ^ 6) * t ^ (-3 : ℝ))
              (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            ((integrableOn_exp_mul_pairedShapePDF' t).mono_set hsub) measurableSet_Ioc hpt
    _ ≤ sukosdM0 t :=
          setIntegral_mono_set (integrableOn_exp_mul_pairedShapePDF' t)
            (ae_of_all _ fun v ↦ mul_nonneg (Real.exp_pos _).le (pairedShapePDF_nonneg'' v))
            (Eventually.of_forall hsub)

/-- Integrability and Fubini upper bound on $\int_{15000}^\infty M_0(t)\,dt$. -/
theorem sukosdM0_integral_Ioi_15000_le :
    IntegrableOn sukosdM0 (Set.Ioi 15000) ∧
      ∫ t in Set.Ioi 15000, sukosdM0 t ≤
        (1 / sukosdLambda) *
          (Real.exp (-(15 * sukosdLambda)) +
            ((sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi)) := by
  have hv0_lt_b : sukosdLeftEndpoint < 14985 := by
    have := sukosdLeftEndpoint_mem_Ioo.2; linarith
  have h_pt : ∀ t ∈ Set.Ioi (15000 : ℝ),
      sukosdM0 t ≤ Real.exp (-(sukosdLambda * (t - 14985))) +
        ∫ v in Set.Ioc 14985 t, Real.exp (-(sukosdLambda * (t - v))) *
          ((1 / sukosdSigma) *
            ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi)) := by
    intro t ht
    have ht_gt : 15000 < t := ht.out
    have hdisj_t : Disjoint (Set.Ioc sukosdLeftEndpoint 14985) (Set.Ioc 14985 t) := by
      rw [Set.disjoint_iff]
      intro x hx
      linarith [hx.1.2, hx.2.1]
    have hunion : Set.Ioc sukosdLeftEndpoint t =
        Set.Ioc sukosdLeftEndpoint 14985 ∪ Set.Ioc 14985 t :=
      (Set.Ioc_union_Ioc_eq_Ioc hv0_lt_b.le (by linarith)).symm
    rw [sukosdM0_def, hunion, setIntegral_union hdisj_t measurableSet_Ioc
      ((integrableOn_exp_mul_pairedShapePDF' t).mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
      ((integrableOn_exp_mul_pairedShapePDF' t).mono_set (Set.Ioc_subset_Ioc_left hv0_lt_b.le))]
    have hA : (∫ v in Set.Ioc sukosdLeftEndpoint 14985,
        Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) ≤
        Real.exp (-(sukosdLambda * (t - 14985))) := by
      have h1 : (∫ v in Set.Ioc sukosdLeftEndpoint 14985,
          Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) ≤
          ∫ v in Set.Ioc sukosdLeftEndpoint 14985,
            Real.exp (-(sukosdLambda * (t - 14985))) * pairedShapePDF v := by
        refine setIntegral_mono_on
          ((integrableOn_exp_mul_pairedShapePDF' t).mono_set
            (Set.Ioc_subset_Ioc_right (by linarith)))
          (integrable_pairedShapePDF'.const_mul _).integrableOn measurableSet_Ioc fun v hv ↦ ?_
        have hfp := pairedShapePDF_nonneg'' v
        have hexp : Real.exp (-(sukosdLambda * (t - v))) ≤
            Real.exp (-(sukosdLambda * (t - 14985))) :=
          Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_pos'', hv.2])
        gcongr
      rw [integral_const_mul] at h1
      have h2 : (∫ v in Set.Ioc sukosdLeftEndpoint 14985, pairedShapePDF v) ≤ 1 := by
        calc
          (∫ v in Set.Ioc sukosdLeftEndpoint 14985, pairedShapePDF v)
              ≤ ∫ v, pairedShapePDF v :=
                setIntegral_le_integral integrable_pairedShapePDF'
                  (ae_of_all _ fun v ↦ pairedShapePDF_nonneg'' v)
          _ = 1 := integral_gevShapePDF_eq_one (μ := sukosdMu) sukosdXi_pos'' sukosdSigma_pos''
      nlinarith [Real.exp_pos (-(sukosdLambda * (t - 14985)))]
    have hB : (∫ v in Set.Ioc 14985 t,
        Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) ≤
        ∫ v in Set.Ioc 14985 t, Real.exp (-(sukosdLambda * (t - v))) *
          ((1 / sukosdSigma) *
            ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi)) := by
      refine setIntegral_mono_on
        ((integrableOn_exp_mul_pairedShapePDF' t).mono_set (Set.Ioc_subset_Ioc_left hv0_lt_b.le))
        ?_ measurableSet_Ioc fun v hv ↦ ?_
      · refine (integrableOn_const (C := (1 / sukosdSigma) *
            ((sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi))
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
        · exact ((Real.measurable_exp.comp (by fun_prop)).mul
            (measurable_const.mul
              ((measurable_const.mul (measurable_id.sub measurable_const)).pow_const _)))
            |>.aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
          have hz_v : 0 < (sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint) :=
            mul_pos (div_pos sukosdXi_pos'' sukosdSigma_pos'') (by linarith [hv.1])
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (by positivity [sukosdSigma_pos'']) (Real.rpow_nonneg hz_v.le _)))]
          have hexp1 : Real.exp (-(sukosdLambda * (t - v))) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (mul_nonneg sukosdLambda_pos''.le (sub_nonneg.mpr hv.2)))
          have hpow : ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi) ≤
              ((sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi) :=
            Real.rpow_le_rpow_of_nonpos
              (mul_pos (div_pos sukosdXi_pos'' sukosdSigma_pos'') (by linarith))
              (mul_le_mul_of_nonneg_left (by linarith [hv.1])
                (div_nonneg sukosdXi_pos''.le sukosdSigma_pos''.le))
              (by norm_num[sukosdXi_def])
          have h_nn : 0 ≤ (1 / sukosdSigma) *
              ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi) :=
            mul_nonneg (by positivity [sukosdSigma_pos'']) (Real.rpow_nonneg hz_v.le _)
          have hsig_nn : 0 ≤ (1 / sukosdSigma : ℝ) := by positivity [sukosdSigma_pos'']
          calc
            Real.exp (-(sukosdLambda * (t - v))) * ((1 / sukosdSigma) *
                ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi))
                ≤ 1 * ((1 / sukosdSigma) *
                    ((sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint)) ^
                      (-1 - 1 / sukosdXi)) := by gcongr
            _ = (1 / sukosdSigma) *
                  ((sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint)) ^
                    (-1 - 1 / sukosdXi) := by ring
      · have hv_gt : sukosdLeftEndpoint < v := by linarith [hv.1]
        have hz_eq : 1 + sukosdXi * ((v - sukosdMu) / sukosdSigma) =
            (sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint) := by
          rw [sukosdLeftEndpoint_def, gevLeftEndpoint_def]
          field_simp [sukosdXi_pos''.ne', sukosdSigma_pos''.ne']
          ring
        have hz_pos : 0 < 1 + sukosdXi * ((v - sukosdMu) / sukosdSigma) := by
          rw [hz_eq]; exact mul_pos (div_pos sukosdXi_pos'' sukosdSigma_pos'') (sub_pos.mpr hv_gt)
        rw [pairedShapePDF_def, gevShapePDF_def]; split_ifs; simp_rw [hz_eq]
        have hexp_u : Real.exp (-(((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^
            (-1 / sukosdXi))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg
            (mul_nonneg (div_nonneg sukosdXi_pos''.le sukosdSigma_pos''.le)
              (sub_nonneg.mpr hv_gt.le)) _))
        have h_nn : 0 ≤ Real.exp (-(sukosdLambda * (t - v))) := (Real.exp_pos _).le
        have h_nn2 : 0 ≤ (1 / sukosdSigma) *
            ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi) :=
          mul_nonneg (by positivity [sukosdSigma_pos'']) (Real.rpow_nonneg
            (mul_nonneg (div_nonneg sukosdXi_pos''.le sukosdSigma_pos''.le)
              (sub_nonneg.mpr hv_gt.le)) _)
        calc
          Real.exp (-(sukosdLambda * (t - v))) * ((1 / sukosdSigma) *
              ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi) *
              Real.exp (-(((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^
                (-1 / sukosdXi))))
              ≤ Real.exp (-(sukosdLambda * (t - v))) * ((1 / sukosdSigma) *
                  ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^
                    (-1 - 1 / sukosdXi) * 1) := by gcongr
          _ = Real.exp (-(sukosdLambda * (t - v))) * ((1 / sukosdSigma) *
                ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi)) := by
                ring
    linarith
  let g_tail : ℝ → ℝ := fun v ↦ (1 / sukosdSigma) *
    ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi)
  let hB_fn : ℝ → ℝ := fun t ↦
    ∫ v in Set.Ioc 14985 t, Real.exp (-(sukosdLambda * (t - v))) * g_tail v
  have hB_lint :
      (∫⁻ t in Set.Ioi (15000 : ℝ), ENNReal.ofReal (hB_fn t)) ≤
      ENNReal.ofReal ((1 / sukosdLambda) * ∫ v in Set.Ioi 14985, g_tail v) := by
    let μt : Measure ℝ := volume.restrict (Set.Ioi 15000)
    let μv : Measure ℝ := volume.restrict (Set.Ioi 14985)
    let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
      (if p.2 ≤ p.1 then Real.exp (-(sukosdLambda * (p.1 - p.2))) * g_tail p.2 else 0)
    have hK_meas : Measurable K := by
      have h1 : Measurable (fun p : ℝ × ℝ ↦
          Real.exp (-(sukosdLambda * (p.1 - p.2))) * g_tail p.2) :=
        (Real.measurable_exp.comp (by fun_prop)).mul
          ((measurable_const.mul
            ((measurable_const.mul (measurable_id.sub measurable_const)).pow_const _)).comp
            measurable_snd)
      exact (h1.ite (measurableSet_le measurable_snd measurable_fst)
        measurable_const).ennreal_ofReal
    have h_lhs_eq : (∫⁻ t in Set.Ioi (15000 : ℝ), ENNReal.ofReal (hB_fn t)) =
        ∫⁻ t, ∫⁻ v, K (t, v) ∂μv ∂μt := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have h_int_v : IntegrableOn (fun v ↦ Real.exp (-(sukosdLambda * (t - v))) * g_tail v)
          (Set.Ioc 14985 t) := by
        refine (integrableOn_const (C := g_tail 14985)
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
        · exact ((Real.measurable_exp.comp (by fun_prop)).mul
            (measurable_const.mul
              ((measurable_const.mul (measurable_id.sub measurable_const)).pow_const _)))
            |>.aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
          have hz_v : 0 < (sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint) :=
            mul_pos (div_pos sukosdXi_pos'' sukosdSigma_pos'') (by linarith [hv.1])
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (by positivity [sukosdSigma_pos'']) (Real.rpow_nonneg hz_v.le _)))]
          have hexp1 : Real.exp (-(sukosdLambda * (t - v))) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (mul_nonneg sukosdLambda_pos''.le (sub_nonneg.mpr hv.2)))
          have hg_le : g_tail v ≤ g_tail 14985 := by
            dsimp only[g_tail]
            have h1 : 0 ≤ (1 / sukosdSigma : ℝ) := by positivity [sukosdSigma_pos'']
            have h2 : 0 < (sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint) :=
              mul_pos (div_pos sukosdXi_pos'' sukosdSigma_pos'') (by linarith)
            have h3 : (sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint) ≤
                (sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint) :=
              mul_le_mul_of_nonneg_left (by linarith [hv.1])
                (div_nonneg sukosdXi_pos''.le sukosdSigma_pos''.le)
            have h4 : -1 - 1 / sukosdXi ≤ 0 := by
              have : 0 < 1 / sukosdXi := by positivity [sukosdXi_pos'']
              linarith
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h2 h3 h4) h1
          have hg_nn : 0 ≤ g_tail v :=
            mul_nonneg (by positivity [sukosdSigma_pos'']) (Real.rpow_nonneg hz_v.le _)
          calc
            Real.exp (-(sukosdLambda * (t - v))) * g_tail v ≤ 1 * g_tail 14985 := by gcongr
            _ = g_tail 14985 := one_mul _
      dsimp only[hB_fn, μv]
      rw [ofReal_integral_eq_lintegral_ofReal h_int_v
        (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (by positivity [sukosdSigma_pos''])
            (Real.rpow_nonneg (mul_nonneg (div_nonneg sukosdXi_pos''.le sukosdSigma_pos''.le)
              (by linarith [hv.1])) _)))]
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv1 : 14985 < v
      · by_cases hv2 : v ≤ t
        · rw [Set.indicator_of_mem (show v ∈ Set.Ioc 14985 t from ⟨hv1, hv2⟩),
            Set.indicator_of_mem (show v ∈ Set.Ioi 14985 from hv1)]
          dsimp only[K]
          simp only[hv2, ↓reduceIte]
        · rw [Set.indicator_of_notMem (fun h : v ∈ Set.Ioc 14985 t ↦ hv2 h.2),
            Set.indicator_of_mem (show v ∈ Set.Ioi 14985 from hv1)]
          dsimp only[K]
          simp only[hv2, ↓reduceIte, ENNReal.ofReal_zero]
      · rw [Set.indicator_of_notMem (fun h : v ∈ Set.Ioc 14985 t ↦ hv1 h.1),
          Set.indicator_of_notMem (fun h : v ∈ Set.Ioi 14985 ↦ hv1 h)]
    have h_inner_v : ∀ v ∈ Set.Ioi (14985 : ℝ),
        (∫⁻ t, K (t, v) ∂μt) ≤
        ENNReal.ofReal (1 / sukosdLambda) * ENNReal.ofReal (g_tail v) := by
      intro v hv
      have hv_gt : 14985 < v := hv.out
      have hg_nn : 0 ≤ g_tail v :=
        mul_nonneg (by positivity [sukosdSigma_pos''])
          (Real.rpow_nonneg (mul_nonneg (div_nonneg sukosdXi_pos''.le sukosdSigma_pos''.le)
            (by linarith)) _)
      have h_le_Ici : (∫⁻ t, K (t, v) ∂μt) ≤
          ∫⁻ t in Set.Ici v, ENNReal.ofReal (Real.exp (-(sukosdLambda * (t - v))) * g_tail v) := by
        dsimp only[μt]
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ici]
        refine lintegral_mono fun t ↦ ?_
        by_cases ht1 : 15000 < t
        · rw [Set.indicator_of_mem ht1]
          dsimp only[K]
          split_ifs with hv2
          · rw [Set.indicator_of_mem hv2]
          · simp
        · rw [Set.indicator_of_notMem ht1]; simp
      have h_ici_ioi :
          (∫⁻ t in Set.Ici v, ENNReal.ofReal (Real.exp (-(sukosdLambda * (t - v))) * g_tail v)) =
          ∫⁻ t in Set.Ioi v, ENNReal.ofReal (Real.exp (-(sukosdLambda * (t - v))) * g_tail v) :=
        setLIntegral_congr Ioi_ae_eq_Ici.symm
      rw [h_ici_ioi] at h_le_Ici
      have hint_t : IntegrableOn (fun t ↦ Real.exp (-(sukosdLambda * (t - v))) * g_tail v)
          (Set.Ioi v) := by
        have h_eq : (fun t ↦ Real.exp (-(sukosdLambda * (t - v))) * g_tail v) =
            fun t ↦ (Real.exp (sukosdLambda * v) * g_tail v) * Real.exp (-(sukosdLambda * t)) := by
          ext t
          rw [show -(sukosdLambda * (t - v)) = sukosdLambda * v + -(sukosdLambda * t) by ring,
            Real.exp_add]
          ring
        rw [h_eq]
        exact (integral_Ioi_exp_neg_mul sukosdLambda_pos'').1.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t
        (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le hg_nn)] at h_le_Ici
      have h_eval : (∫ t in Set.Ioi v, Real.exp (-(sukosdLambda * (t - v))) * g_tail v) =
          (1 / sukosdLambda) * g_tail v := by
        have h_eq : (fun t ↦ Real.exp (-(sukosdLambda * (t - v))) * g_tail v) =
            fun t ↦ (Real.exp (sukosdLambda * v) * g_tail v) * Real.exp (-(sukosdLambda * t)) := by
          ext t
          rw [show -(sukosdLambda * (t - v)) = sukosdLambda * v + -(sukosdLambda * t) by ring,
            Real.exp_add]
          ring
        rw [h_eq, integral_const_mul, (integral_Ioi_exp_neg_mul sukosdLambda_pos'').2]
        have h_exp_cancel : Real.exp (sukosdLambda * v) * Real.exp (-(sukosdLambda * v)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc
          Real.exp (sukosdLambda * v) * g_tail v *
              ((1 / sukosdLambda) * Real.exp (-(sukosdLambda * v)))
              = (Real.exp (sukosdLambda * v) * Real.exp (-(sukosdLambda * v))) *
                  ((1 / sukosdLambda) * g_tail v) := by ring
          _ = (1 / sukosdLambda) * g_tail v := by rw [h_exp_cancel, one_mul]
      rw [h_eval, ENNReal.ofReal_mul (by positivity [sukosdLambda_pos''])] at h_le_Ici
      exact h_le_Ici
    calc
      (∫⁻ t in Set.Ioi (15000 : ℝ), ENNReal.ofReal (hB_fn t))
          = ∫⁻ t, ∫⁻ v, K (t, v) ∂μv ∂μt := h_lhs_eq
      _ = ∫⁻ v, ∫⁻ t, K (t, v) ∂μt ∂μv := lintegral_lintegral_swap hK_meas.aemeasurable
      _ ≤ ∫⁻ v in Set.Ioi (14985 : ℝ),
            ENNReal.ofReal (1 / sukosdLambda) * ENNReal.ofReal (g_tail v) :=
          setLIntegral_mono' measurableSet_Ioi h_inner_v
      _ = ENNReal.ofReal (1 / sukosdLambda) *
            ∫⁻ v in Set.Ioi (14985 : ℝ), ENNReal.ofReal (g_tail v) :=
          lintegral_const_mul _
            ((measurable_const.mul
              ((measurable_const.mul (measurable_id.sub measurable_const)).pow_const _))
              |>.ennreal_ofReal)
      _ = ENNReal.ofReal ((1 / sukosdLambda) * ∫ v in Set.Ioi 14985, g_tail v) := by
          rw [← ofReal_integral_eq_lintegral_ofReal integral_Ioi_gev_tail_14985.1
            (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦
              mul_nonneg (by positivity [sukosdSigma_pos''])
                (Real.rpow_nonneg (mul_nonneg (div_nonneg sukosdXi_pos''.le sukosdSigma_pos''.le)
                  (by linarith [hv.out])) _)),
            ENNReal.ofReal_mul (by positivity [sukosdLambda_pos''])]
  have hB_int : IntegrableOn hB_fn (Set.Ioi 15000) := by
    let G_ind : ℝ → ℝ → ℝ := fun t v ↦
      (Set.Ioc 14985 t).indicator
        (fun w ↦ Real.exp (-(sukosdLambda * (t - w))) * g_tail w) v
    have hB_meas : Measurable hB_fn := by
      have hsub : Measurable (fun p : ℝ × ℝ ↦
          Real.exp (-(sukosdLambda * (p.1 - p.2))) * g_tail p.2) :=
        (Real.measurable_exp.comp (by fun_prop)).mul
          ((measurable_const.mul
            ((measurable_const.mul (measurable_id.sub measurable_const)).pow_const _)).comp
            measurable_snd)
      have h_ind : Measurable (Function.uncurry G_ind) := by
        have hs : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc 14985 p.1} :=
          (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd measurable_fst)
        rw [show Function.uncurry G_ind = fun p : ℝ × ℝ ↦
          if p.2 ∈ Set.Ioc 14985 p.1 then
            Real.exp (-(sukosdLambda * (p.1 - p.2))) * g_tail p.2
          else 0 by
            ext p
            simp only[Function.uncurry, G_ind, Set.indicator_apply]]
        exact hsub.ite hs measurable_const
      have hint_meas : Measurable (fun t : ℝ ↦ ∫ v, G_ind t v) :=
        (StronglyMeasurable.integral_prod_right h_ind.stronglyMeasurable).measurable
      simpa[hB_fn, G_ind, integral_indicator measurableSet_Ioc] using hint_meas
    have hB_nn : ∀ t : ℝ, 0 ≤ hB_fn t := fun t ↦
      setIntegral_nonneg measurableSet_Ioc fun v hv ↦ mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (by positivity [sukosdSigma_pos''])
          (Real.rpow_nonneg (mul_nonneg (div_nonneg sukosdXi_pos''.le sukosdSigma_pos''.le)
            (by linarith [hv.1])) _))
    refine ⟨hB_meas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have h_enorm : (∫⁻ t in Set.Ioi (15000 : ℝ), ‖hB_fn t‖ₑ) =
        ∫⁻ t in Set.Ioi (15000 : ℝ), ENNReal.ofReal (hB_fn t) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hB_nn t)]
    rw [h_enorm]
    exact lt_of_le_of_lt hB_lint ENNReal.ofReal_lt_top
  have hB_real_le : (∫ t in Set.Ioi 15000, hB_fn t) ≤
      (1 / sukosdLambda) *
        ((sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi) := by
    have hB_nn : ∀ t : ℝ, 0 ≤ hB_fn t := fun t ↦
      setIntegral_nonneg measurableSet_Ioc fun v hv ↦ mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (by positivity [sukosdSigma_pos''])
          (Real.rpow_nonneg (mul_nonneg (div_nonneg sukosdXi_pos''.le sukosdSigma_pos''.le)
            (by linarith [hv.1])) _))
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ hB_nn t) hB_int.1]
    have h_rhs_nn : 0 ≤ (1 / sukosdLambda) * ∫ v in Set.Ioi 14985, g_tail v :=
      mul_nonneg (by positivity [sukosdLambda_pos''])
        (setIntegral_nonneg measurableSet_Ioi fun v hv ↦
          mul_nonneg (by positivity [sukosdSigma_pos''])
            (Real.rpow_nonneg (mul_nonneg (div_nonneg sukosdXi_pos''.le sukosdSigma_pos''.le)
              (by linarith [hv.out])) _))
    calc
      (∫⁻ t in Set.Ioi (15000 : ℝ), ENNReal.ofReal (hB_fn t)).toReal
          ≤ (ENNReal.ofReal ((1 / sukosdLambda) * ∫ v in Set.Ioi 14985, g_tail v)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_lint
      _ = (1 / sukosdLambda) * ∫ v in Set.Ioi 14985, g_tail v := ENNReal.toReal_ofReal h_rhs_nn
      _ = (1 / sukosdLambda) *
            ((sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi) := by
          rw [integral_Ioi_gev_tail_14985.2]
  have hA_int : IntegrableOn (fun t ↦ Real.exp (-(sukosdLambda * (t - 14985))))
      (Set.Ioi 15000) := by
    have h_eq : (fun t ↦ Real.exp (-(sukosdLambda * (t - 14985)))) =
        fun t ↦ Real.exp (14985 * sukosdLambda) * Real.exp (-(sukosdLambda * t)) := by
      ext t
      rw [show -(sukosdLambda * (t - 14985)) = 14985 * sukosdLambda + -(sukosdLambda * t) by ring,
        Real.exp_add]
    rw [h_eq]
    exact (integral_Ioi_exp_neg_mul sukosdLambda_pos'').1.const_mul _
  have hA_real : (∫ t in Set.Ioi 15000, Real.exp (-(sukosdLambda * (t - 14985)))) =
      (1 / sukosdLambda) * Real.exp (-(15 * sukosdLambda)) := by
    have h_eq : (fun t ↦ Real.exp (-(sukosdLambda * (t - 14985)))) =
        fun t ↦ Real.exp (14985 * sukosdLambda) * Real.exp (-(sukosdLambda * t)) := by
      ext t
      rw [show -(sukosdLambda * (t - 14985)) = 14985 * sukosdLambda + -(sukosdLambda * t) by ring,
        Real.exp_add]
    rw [h_eq, integral_const_mul, (integral_Ioi_exp_neg_mul sukosdLambda_pos'').2,
      ← mul_assoc, mul_comm (Real.exp (14985 * sukosdLambda)) (1 / sukosdLambda), mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  have hm0_meas : Measurable sukosdM0 := by
    have h_eq : sukosdM0 =
        fun t ↦ (1 / (2 * sukosdLambda)) * sukosdMixturePDF (1 / 2) (t / 2) := by
      ext t
      rw [sukosdMixturePDF_half_eq_sukosdM0]
      have hlam : sukosdLambda ≠ 0 := sukosdLambda_pos''.ne'
      field_simp [hlam]
    rw [h_eq]
    exact measurable_const.mul ((measurable_sukosdMixturePDF (1 / 2)).comp (by fun_prop))
  have hm0_int : IntegrableOn sukosdM0 (Set.Ioi 15000) :=
    (hA_int.add hB_int).mono' hm0_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        rw [Real.norm_of_nonneg (sukosdM0_nonneg t)]
        exact h_pt t ht)
  refine ⟨hm0_int, ?_⟩
  calc
    ∫ t in Set.Ioi 15000, sukosdM0 t
        ≤ ∫ t in Set.Ioi 15000, (Real.exp (-(sukosdLambda * (t - 14985))) + hB_fn t) :=
          setIntegral_mono_on hm0_int (hA_int.add hB_int) measurableSet_Ioi h_pt
    _ = (∫ t in Set.Ioi 15000, Real.exp (-(sukosdLambda * (t - 14985)))) +
          (∫ t in Set.Ioi 15000, hB_fn t) := integral_add hA_int hB_int
    _ ≤ (1 / sukosdLambda) * Real.exp (-(15 * sukosdLambda)) +
          (1 / sukosdLambda) *
            ((sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi) := by
          linarith [hA_real, hB_real_le]
    _ = (1 / sukosdLambda) *
          (Real.exp (-(15 * sukosdLambda)) +
            ((sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi)) := by ring

end LeftTailAndMoments

end Papers.arxiv_1801_03055
