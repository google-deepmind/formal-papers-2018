module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Liming Wu, "Large deviations for
   empirical measures of mean-field Gibbs measures", arXiv:1804.02071,
   https://arxiv.org/abs/1804.02071, DOI: https://doi.org/10.1016/j.spa.2019.01.008. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Statistics.Asymptotic.UStatisticLaplace
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_1804_02071.Defs
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.Probability.LargeDeviations.InverseContraction
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.LargeDeviations.Contraction

/-!
# Exponential Approximation of $U$-Statistics and Joint Sanov-$U$-Statistic LDP

Formalization of Sections 3.2 (Lemma 3.6) and 3.3 (Lemma 3.7) of Wei Liu and Liming Wu,
*Large deviations for empirical measures of mean-field Gibbs measures* (`arXiv:1804.02071v2`,
`main.tex:541–655`):

1. **Exponential approximation of `U`-statistics (Lemma 3.6)**: under the strong exponential
   integrability condition Eq. (3.18) on `Fin k → S`, there exists a sequence of bounded continuous
   kernels `(W_m)_{m : ℕ}` converging to `W_k` in all exponential moment scales (Eq. (3.20)) such
   that `U_n(W_m)` exponentially approximates `U_n(W_k)` in the sense of Eq. (3.19) via Markov's
   inequality and the Laplace bound (`UStatisticLaplace`).
2. **Joint LDP for `(L_n, U_n(W^{(2)}), ..., U_n(W^{(N)}))` (Lemma 3.7)**: under all-scale
   exponential integrability of `|W^{(k)}|` (Eq. (3.23)), the joint empirical law satisfies a full
   `HasLDP` on `ProbabilityMeasure S × (Finset.Icc 2 N → ℝ)` with good rate function
   `jointUStatRate α W`.

## Main declarations

- `exists_boundedContinuous_exp_uStat_approx`: Lemma 3.6, producing bounded continuous
  approximations `(W_m)` satisfying both Eq. (3.20) and Eq. (3.19).
- `jointEmpiricalUStatMap`, `jointEmpiricalUStatLaw`, `jointUStatRate`: joint empirical measure and
  `U`-statistic map, its pushforward law under `α^{⊗ n}`, and the joint rate functional Eq. (3.24).
- `integrable_of_exp_abs_lintegral_lt_top`, `integral_abs_sub_le_klDiv_add_log`: Donsker–Varadhan
  `L^1(ν^{⊗ k})` integrability and uniform approximation bound Eq. (3.27) on entropy sublevels.
- `hasLDP_jointEmpiricalUStat`, `hasLDP_jointEmpiricalUStat_natInvSpeed`: Lemma 3.7 on
  `{n : ℕ // N ≤ n}` at speed `gibbsSpeed N` and on `ℕ` at speed `natInvSpeed`.

## Source correspondence

Source: `main.tex` (`arXiv:1804.02071v2`, Sections 3.2–3.3):
- Lemma 3.6 (Eqs. (3.18)–(3.20), `main.tex:541–583`):
  `exists_boundedContinuous_exp_uStat_approx`.
- Lemma 3.7 (Eqs. (3.23)–(3.27), `main.tex:588–655`): `jointEmpiricalUStatMap`,
  `jointEmpiricalUStatLaw`, `jointUStatRate`, `hasLDP_jointEmpiricalUStat`,
  `hasLDP_jointEmpiricalUStat_natInvSpeed`.
-/

public section
noncomputable section
namespace Papers.arxiv_1804_02071

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set Function
open TauCeti.Probability
open scoped ENNReal NNReal BoundedContinuousFunction

private lemma abs_orderedUStatistic_sub_le {k n : ℕ} {S : Type*} (f g : (Fin k → S) → ℝ)
    (x : Fin n → S) :
    |orderedUStatistic f x - orderedUStatistic g x| ≤
      orderedUStatistic (fun y ↦ |f y - g y|) x := by
  rw [orderedUStatistic_def, orderedUStatistic_def, orderedUStatistic_def, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.2 (Nat.cast_nonneg _))

private lemma integrable_exp_abs_of_lintegral_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) {lam : ℝ}
    (hexp : ∫⁻ y, ENNReal.ofReal (Real.exp (lam * |f y|)) ∂μ < ∞) :
    Integrable (fun y ↦ Real.exp (lam * |f y|)) μ :=
  ⟨(Real.continuous_exp.measurable.comp
      (continuous_abs.measurable.comp hf |>.const_mul lam)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).2 hexp⟩

/-- Any measurable real function `f` whose exponential `|f|` has finite `μ`-integral is
`μ`-integrable. -/
theorem integrable_of_exp_abs_lintegral_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Measurable f)
    (hexp : ∫⁻ y, ENNReal.ofReal (Real.exp |f y|) ∂μ < ∞) : Integrable f μ := by
  have hint := integrable_exp_abs_of_lintegral_lt_top hf (lam := 1)
    (by simpa only [one_mul] using hexp)
  refine hint.mono' hf.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  simpa only [one_mul, Real.norm_eq_abs] using
    (le_add_of_le_of_nonneg (le_rfl : |f y| ≤ |f y|) zero_le_one).trans
      (Real.add_one_le_exp |f y|)

private def clampReal (L r : ℝ) : ℝ := max (-L) (min r L)

private lemma abs_clampReal_le {L : ℝ} (hL : 0 ≤ L) (r : ℝ) : |clampReal L r| ≤ L := by
  dsimp only [clampReal]
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma clampReal_eq_self {L r : ℝ} (hr : |r| ≤ L) : clampReal L r = r := by
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  dsimp only [clampReal]; rw [min_eq_left h2, max_eq_right h1]

private lemma clampReal_sub_le_of_abs_le {L u v : ℝ} (hu : |u| ≤ L) :
    |u - clampReal L v| ≤ |u - v| := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  dsimp only [clampReal]
  rcases le_or_gt v (-L) with hv1 | hv1
  · have hmv : min v L = v := min_eq_left (hv1.trans (by linarith))
    rw [hmv, max_eq_left hv1, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_right (le_min hv1.le (by linarith))]
    rcases le_or_gt v L with hv2 | hv2
    · rw [min_eq_left hv2]
    · rw [min_eq_right hv2.le, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

private def clampBCF {α : Type*} [TopologicalSpace α] {L : ℝ} (hL : 0 ≤ L) (g : α →ᵇ ℝ) :
    α →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y ↦ clampReal L (g y), continuous_const.max (g.continuous.min continuous_const)⟩
    (2 * L) fun y z ↦ by
      change dist (clampReal L (g y)) (clampReal L (g z)) ≤ 2 * L
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [abs_clampReal_le hL (g y), abs_clampReal_le hL (g z)])

private lemma exp_sub_exp_le_of_nonneg {a h H : ℝ} (hh0 : 0 ≤ h) (hhH : h ≤ H) :
    Real.exp (a + h) - Real.exp a ≤ Real.exp a * Real.exp H * h := by
  have hexp : Real.exp h - 1 ≤ h * Real.exp h := by
    have h1 := Real.add_one_le_exp (-h)
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos h).le
    rw [add_mul, one_mul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos h).ne'] at hmul
    linarith
  rw [Real.exp_add, ← mul_sub_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hexp.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hhH) hh0).trans_eq (mul_comm _ _)))
    (Real.exp_pos a).le

/-! ### 1. Exponential Approximation of `U`-Statistics (Lemma 3.6) -/

section Lemma36

private lemma exists_trunc_exp_le {k : ℕ} {S : Type*} [MeasurableSpace S]
    (α : ProbabilityMeasure S) {W_k : (Fin k → S) → ℝ} (hW_meas : Measurable W_k)
    (hexp : ∀ lam : ℝ, 0 < lam →
      ∫⁻ y : Fin k → S, ENNReal.ofReal (Real.exp (lam * |W_k y|))
        ∂(Measure.pi fun _ : Fin k ↦ (α : Measure S)) < ∞)
    (m : ℕ) :
    ∃ L : ℕ, ∫ y : Fin k → S, Real.exp ((m + 1 : ℝ) * |W_k y - clampReal L (W_k y)|)
        ∂(Measure.pi fun _ : Fin k ↦ (α : Measure S)) ≤
      Real.exp (((m + 1 : ℝ))⁻¹) := by
  let μ := Measure.pi fun _ : Fin k ↦ (α : Measure S)
  set c : ℝ := (m + 1 : ℝ)
  have hc_pos : 0 < c := by positivity
  have hdom := integrable_exp_abs_of_lintegral_lt_top hW_meas (hexp c hc_pos)
  let F : ℕ → (Fin k → S) → ℝ := fun L y ↦ Real.exp (c * |W_k y - clampReal L (W_k y)|)
  have hF_meas (L : ℕ) : Measurable (F L) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul
      (continuous_abs.measurable.comp
        (hW_meas.sub (measurable_const.max (hW_meas.min measurable_const)))))
  have hF_bd (L : ℕ) : ∀ᵐ y ∂μ, ‖F L y‖ ≤ Real.exp (c * |W_k y|) := ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc_pos.le)
    rcases le_or_gt |W_k y| (L : ℝ) with hy | hy
    · rw [clampReal_eq_self hy, sub_self, abs_zero]; exact abs_nonneg _
    · have h0 : clampReal L 0 = 0 := clampReal_eq_self (by simp)
      have hsub : |W_k y - clampReal L (W_k y)| ≤ |W_k y| := by
        rcases le_total 0 (W_k y) with hnn | hnp
        · have hle : (0 : ℝ) ≤ clampReal L (W_k y) := by
            dsimp only [clampReal]; exact le_max_of_le_right (le_min hnn L.cast_nonneg)
          have hle2 : clampReal L (W_k y) ≤ W_k y := by
            dsimp only [clampReal]; exact max_le (by linarith) (min_le_left _ _)
          rw [abs_of_nonneg (sub_nonneg.2 hle2), abs_of_nonneg hnn]; linarith
        · have hge : clampReal L (W_k y) ≤ 0 := by
            dsimp only [clampReal]; exact max_le (by linarith) ((min_le_left _ _).trans hnp)
          have hge2 : W_k y ≤ clampReal L (W_k y) := by
            dsimp only [clampReal]; exact le_max_of_le_right (le_min le_rfl (by linarith))
          rw [abs_of_nonpos (sub_nonpos.2 hge2), abs_of_nonpos hnp]; linarith
      exact hsub
  have hF_lim : ∀ᵐ y ∂μ, Tendsto (fun L : ℕ ↦ F L y) atTop (𝓝 1) := ae_of_all _ fun y ↦ by
    obtain ⟨L₀, hL₀⟩ := exists_nat_ge |W_k y|
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop L₀).mono fun L hL ↦ ?_)
    have hyL : |W_k y| ≤ (L : ℝ) := hL₀.trans (Nat.cast_le.2 hL)
    simp [F, clampReal_eq_self hyL]
  have htend := tendsto_integral_of_dominated_convergence (fun y ↦ Real.exp (c * |W_k y|))
    (fun L ↦ (hF_meas L).aestronglyMeasurable) hdom hF_bd hF_lim
  rw [integral_const, probReal_univ, one_smul] at htend
  have hlt : 1 < Real.exp (c⁻¹) := Real.one_lt_exp_iff.2 (inv_pos.2 hc_pos)
  obtain ⟨L, hL⟩ := (htend.eventually (Iio_mem_nhds hlt)).exists
  exact ⟨L, hL.le⟩

private lemma exists_boundedContinuous_exp_approx_at_scale {k : ℕ} {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (α : ProbabilityMeasure S) {W_k : (Fin k → S) → ℝ} (hW_meas : Measurable W_k)
    (hexp : ∀ lam : ℝ, 0 < lam →
      ∫⁻ y : Fin k → S, ENNReal.ofReal (Real.exp (lam * |W_k y|))
        ∂(Measure.pi fun _ : Fin k ↦ (α : Measure S)) < ∞)
    (m : ℕ) :
    ∃ g : (Fin k → S) →ᵇ ℝ,
      ∫ y : Fin k → S, Real.exp ((m + 1 : ℝ) * |W_k y - g y|)
          ∂(Measure.pi fun _ : Fin k ↦ (α : Measure S)) ≤
        Real.exp (2 / (m + 1 : ℝ)) := by
  let μ := Measure.pi fun _ : Fin k ↦ (α : Measure S)
  set c : ℝ := (m + 1 : ℝ)
  have hc_pos : 0 < c := by positivity
  obtain ⟨L, hL⟩ := exists_trunc_exp_le α hW_meas hexp m
  set W_L : (Fin k → S) → ℝ := fun y ↦ clampReal L (W_k y)
  have hW_L_abs (y) : |W_L y| ≤ (L : ℝ) := abs_clampReal_le L.cast_nonneg (W_k y)
  have hW_L_meas : Measurable W_L :=
    measurable_const.max (hW_meas.min measurable_const)
  have hW_L_int : Integrable W_L μ :=
    Integrable.of_bound hW_L_meas.aestronglyMeasurable L
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hW_L_abs y)
  set ε : ℝ := Real.exp (2 / c) - Real.exp (c⁻¹)
  have hε_pos : 0 < ε := sub_pos.2 (Real.exp_lt_exp.2 (by
    rw [div_eq_mul_inv]; linarith [inv_pos.2 hc_pos]))
  let bound : (Fin k → S) → ℝ := fun y ↦ Real.exp (c * |W_k y| + 2 * c * (L : ℝ))
  have hbound_int : Integrable bound μ := by
    have heq : bound = fun y ↦ Real.exp (2 * c * (L : ℝ)) * Real.exp (c * |W_k y|) := by
      ext y; dsimp only [bound]; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact (integrable_exp_abs_of_lintegral_lt_top hW_meas (hexp c hc_pos)).const_mul _
  have htail_lim : Tendsto (fun R : ℕ ↦
      ∫ y, ({z : Fin k → S | (R : ℝ) < |W_k z|}).indicator bound y ∂μ) atTop (𝓝 0) := by
    have hm_ind (R : ℕ) : Measurable (({z : Fin k → S | (R : ℝ) < |W_k z|}).indicator bound) :=
      (Real.continuous_exp.measurable.comp ((continuous_abs.measurable.comp hW_meas |>.const_mul c
        ).add measurable_const)).indicator
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp hW_meas))
    have hbd (R : ℕ) : ∀ᵐ y ∂μ,
        ‖({z : Fin k → S | (R : ℝ) < |W_k z|}).indicator bound y‖ ≤ bound y :=
      ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)]
        by_cases hy : y ∈ {z : Fin k → S | (R : ℝ) < |W_k z|}
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy]
          exact (Real.exp_pos _).le
    have hlim : ∀ᵐ y ∂μ, Tendsto (fun R : ℕ ↦
        ({z : Fin k → S | (R : ℝ) < |W_k z|}).indicator bound y) atTop (𝓝 0) :=
      ae_of_all _ fun y ↦ by
        obtain ⟨R₀, hR₀⟩ := exists_nat_gt |W_k y|
        exact tendsto_const_nhds.congr' ((eventually_ge_atTop R₀).mono fun R hR ↦ by
          dsimp only
          exact (Set.indicator_of_notMem (show y ∉ {z : Fin k → S | (R : ℝ) < |W_k z|} from
            not_lt.2 ((hR₀.le).trans (Nat.cast_le.2 hR))) _).symm)
    simpa using tendsto_integral_of_dominated_convergence bound
      (fun R ↦ (hm_ind R).aestronglyMeasurable) hbound_int hbd hlim
  obtain ⟨R, hR⟩ := (htail_lim.eventually (Iio_mem_nhds (half_pos hε_pos))).exists
  set C : ℝ := Real.exp (c * (R : ℝ)) * Real.exp (2 * c * (L : ℝ)) * c
  have hC_pos : 0 < C := by positivity
  obtain ⟨g₀, hg₀_int, _⟩ := hW_L_int.exists_boundedContinuous_integral_sub_le
    (show 0 < (ε / 2) / C by positivity)
  let g : (Fin k → S) →ᵇ ℝ := clampBCF L.cast_nonneg g₀
  have hg_abs (y) : |g y| ≤ (L : ℝ) := abs_clampReal_le L.cast_nonneg (g₀ y)
  have hg_err : ∫ y, |W_L y - g y| ∂μ ≤ (ε / 2) / C := by
    have hmono : ∀ y, |W_L y - g y| ≤ |W_L y - g₀ y| :=
      fun y ↦ clampReal_sub_le_of_abs_le (hW_L_abs y)
    have hgm_int : Integrable (fun y ↦ |W_L y - g y|) μ :=
      (hW_L_int.sub (Integrable.of_bound g.continuous.measurable.aestronglyMeasurable L
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hg_abs y))).abs
    have hg₀m_int : Integrable (fun y ↦ |W_L y - g₀ y|) μ :=
      (hW_L_int.sub (Integrable.of_bound g₀.continuous.measurable.aestronglyMeasurable ‖g₀‖
        (ae_of_all _ g₀.norm_coe_le_norm))).abs
    refine (integral_mono hgm_int hg₀m_int hmono).trans ?_
    simpa only [Real.norm_eq_abs] using hg₀_int
  let A : Set (Fin k → S) := {y | |W_k y| ≤ (R : ℝ)}
  have hA_meas : MeasurableSet A :=
    measurableSet_le (continuous_abs.measurable.comp hW_meas) measurable_const
  let F_tot : (Fin k → S) → ℝ := fun y ↦ Real.exp (c * (|W_k y - W_L y| + |W_L y - g y|))
  let F_base : (Fin k → S) → ℝ := fun y ↦ Real.exp (c * |W_k y - W_L y|)
  have hdom : Integrable (fun y ↦ Real.exp (c * |W_k y|)) μ :=
    integrable_exp_abs_of_lintegral_lt_top hW_meas (hexp c hc_pos)
  have hF_base_int : Integrable F_base μ := by
    refine hdom.mono' (Real.continuous_exp.measurable.comp (measurable_const.mul
      (continuous_abs.measurable.comp (hW_meas.sub hW_L_meas)))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc_pos.le)
    rcases le_or_gt |W_k y| (L : ℝ) with hy | hy
    · dsimp only [W_L] at *
      rw [clampReal_eq_self hy, sub_self, abs_zero]
      exact abs_nonneg _
    · rcases le_total 0 (W_k y) with hnn | hnp
      · have hle2 : W_L y ≤ W_k y := max_le (by linarith) (min_le_left _ _)
        have hle1 : 0 ≤ W_L y := le_max_of_le_right (le_min hnn L.cast_nonneg)
        rw [abs_of_nonneg (sub_nonneg.2 hle2), abs_of_nonneg hnn]; linarith
      · have hge2 : W_k y ≤ W_L y := le_max_of_le_right (le_min le_rfl (by linarith))
        have hge1 : W_L y ≤ 0 := max_le (by linarith) ((min_le_left _ _).trans hnp)
        rw [abs_of_nonpos (sub_nonpos.2 hge2), abs_of_nonpos hnp]; linarith
  have hF_tot_bd : ∀ y, F_tot y ≤ bound y := fun y ↦ by
    dsimp only [F_tot, bound]
    refine Real.exp_le_exp.2 ?_
    have h1 : |W_k y - W_L y| ≤ |W_k y| := by
      rcases le_total 0 (W_k y) with hnn | hnp
      · have hle2 : W_L y ≤ W_k y := max_le (by linarith) (min_le_left _ _)
        have hle1 : 0 ≤ W_L y := le_max_of_le_right (le_min hnn L.cast_nonneg)
        rw [abs_of_nonneg (sub_nonneg.2 hle2), abs_of_nonneg hnn]; linarith
      · have hge2 : W_k y ≤ W_L y := le_max_of_le_right (le_min le_rfl (by linarith))
        have hge1 : W_L y ≤ 0 := max_le (by linarith) ((min_le_left _ _).trans hnp)
        rw [abs_of_nonpos (sub_nonpos.2 hge2), abs_of_nonpos hnp]; linarith
    have h2 : |W_L y - g y| ≤ 2 * (L : ℝ) :=
      (abs_sub _ _).trans (by linarith [hW_L_abs y, hg_abs y])
    nlinarith
  have hF_tot_int : Integrable F_tot μ :=
    hbound_int.mono' (Real.continuous_exp.measurable.comp (measurable_const.mul
      ((continuous_abs.measurable.comp (hW_meas.sub hW_L_meas)).add
        (continuous_abs.measurable.comp (hW_L_meas.sub g.continuous.measurable))))
      ).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hF_tot_bd y)
  have hD_nn (y) : 0 ≤ F_tot y - F_base y := sub_nonneg.2 (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hc_pos.le))
  have hD_A : ∫ y in A, (F_tot y - F_base y) ∂μ ≤ ε / 2 := by
    have hpt : ∀ y ∈ A, F_tot y - F_base y ≤ C * |W_L y - g y| := fun y hy ↦ by
      have h1 : c * |W_k y - W_L y| ≤ c * (R : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
        rcases le_total 0 (W_k y) with hnn | hnp
        · have hle2 : W_L y ≤ W_k y := max_le (by linarith) (min_le_left _ _)
          have hle1 : 0 ≤ W_L y := le_max_of_le_right (le_min hnn L.cast_nonneg)
          exact (abs_of_nonneg (sub_nonneg.2 hle2) ▸
            (by linarith [abs_of_nonneg hnn] : W_k y - W_L y ≤ |W_k y|)).trans hy
        · have hge2 : W_k y ≤ W_L y := le_max_of_le_right (le_min le_rfl (by linarith))
          have hge1 : W_L y ≤ 0 := max_le (by linarith) ((min_le_left _ _).trans hnp)
          exact (abs_of_nonpos (sub_nonpos.2 hge2) ▸
            (by linarith [abs_of_nonpos hnp] : -(W_k y - W_L y) ≤ |W_k y|)).trans hy
      have h2 : c * |W_L y - g y| ≤ 2 * c * (L : ℝ) := by
        have := (abs_sub _ _).trans (by linarith [hW_L_abs y, hg_abs y] :
          |W_L y| + |g y| ≤ 2 * (L : ℝ))
        nlinarith
      have hexp_s : F_tot y - F_base y =
          Real.exp (c * |W_k y - W_L y| + c * |W_L y - g y|) - Real.exp (c * |W_k y - W_L y|) := by
        dsimp only [F_tot, F_base]; rw [mul_add]
      rw [hexp_s]
      refine (exp_sub_exp_le_of_nonneg (mul_nonneg hc_pos.le (abs_nonneg _)) h2).trans ?_
      rw [show C * |W_L y - g y| = Real.exp (c * (R : ℝ)) * Real.exp (2 * c * (L : ℝ)) *
          (c * |W_L y - g y|) by dsimp only [C]; ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1) (Real.exp_pos _).le)
        (mul_nonneg hc_pos.le (abs_nonneg _))
    have hCm_int : Integrable (fun y ↦ C * |W_L y - g y|) μ :=
      ((hW_L_int.sub (Integrable.of_bound g.continuous.measurable.aestronglyMeasurable L
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hg_abs y))).abs).const_mul C
    calc ∫ y in A, (F_tot y - F_base y) ∂μ
        ≤ ∫ y in A, C * |W_L y - g y| ∂μ :=
          setIntegral_mono_on (hF_tot_int.sub hF_base_int).integrableOn hCm_int.integrableOn
            hA_meas hpt
      _ ≤ ∫ y, C * |W_L y - g y| ∂μ :=
          setIntegral_le_integral hCm_int (ae_of_all _ fun _ ↦ mul_nonneg hC_pos.le (abs_nonneg _))
      _ = C * ∫ y, |W_L y - g y| ∂μ := integral_const_mul _ _
      _ ≤ C * ((ε / 2) / C) := mul_le_mul_of_nonneg_left hg_err hC_pos.le
      _ = ε / 2 := mul_div_cancel₀ _ hC_pos.ne'
  have hD_Ac : ∫ y in Aᶜ, (F_tot y - F_base y) ∂μ ≤ ε / 2 := by
    have hAc_eq : Aᶜ = {z : Fin k → S | (R : ℝ) < |W_k z|} := by ext y; simp [A]
    calc ∫ y in Aᶜ, (F_tot y - F_base y) ∂μ
        ≤ ∫ y in Aᶜ, bound y ∂μ :=
          setIntegral_mono_on (hF_tot_int.sub hF_base_int).integrableOn hbound_int.integrableOn
            hA_meas.compl fun y _ ↦ (sub_le_self _ (Real.exp_pos _).le).trans (hF_tot_bd y)
      _ = ∫ y, ({z : Fin k → S | (R : ℝ) < |W_k z|}).indicator bound y ∂μ := by
          rw [← hAc_eq, integral_indicator hA_meas.compl]
      _ ≤ ε / 2 := hR.le
  have hdiff_sum : ∫ y, (F_tot y - F_base y) ∂μ =
      (∫ y in A, (F_tot y - F_base y) ∂μ) + ∫ y in Aᶜ, (F_tot y - F_base y) ∂μ :=
    (integral_add_compl hA_meas (hF_tot_int.sub hF_base_int)).symm
  have hF_tot_le : ∫ y, F_tot y ∂μ ≤ Real.exp (2 / c) := by
    have hdiff : ∫ y, F_tot y ∂μ - ∫ y, F_base y ∂μ ≤ ε / 2 + ε / 2 :=
      (integral_sub hF_tot_int hF_base_int).symm.le.trans
        (hdiff_sum.le.trans (add_le_add hD_A hD_Ac))
    have h2c : Real.exp (c⁻¹) + (ε / 2 + ε / 2) = Real.exp (2 / c) := by dsimp only [ε]; ring
    linarith
  have hg_int : Integrable (fun y ↦ Real.exp (c * |W_k y - g y|)) μ :=
    hF_tot_int.mono' (Real.continuous_exp.measurable.comp
      (measurable_const.mul (continuous_abs.measurable.comp
        (hW_meas.sub g.continuous.measurable)))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) hc_pos.le))
  refine ⟨g, (integral_mono hg_int hF_tot_int fun y ↦ Real.exp_le_exp.2 ?_).trans hF_tot_le⟩
  exact mul_le_mul_of_nonneg_left (abs_sub_le (W_k y) (W_L y) (g y)) hc_pos.le

/-- **Lemma 3.6 (`main.tex:541–583`)**: under all-scale exponential integrability Eq. (3.18) of
`|W_k|` under `α^{⊗ k}`, there exists a sequence of bounded continuous kernels
`W_m : ℕ → ((Fin k → S) →ᵇ ℝ)` converging to `W_k` in all exponential moments (Eq. (3.20)) and
exponentially approximating `orderedUStatistic W_k` (Eq. (3.19)). -/
theorem exists_boundedContinuous_exp_uStat_approx {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (α : ProbabilityMeasure S) {k : ℕ} (hk : 2 ≤ k)
    {W_k : (Fin k → S) → ℝ} (hW_meas : Measurable W_k)
    (hexp : ∀ lam : ℝ, 0 < lam →
      ∫⁻ y : Fin k → S, ENNReal.ofReal (Real.exp (lam * |W_k y|))
        ∂(Measure.pi fun _ : Fin k ↦ (α : Measure S)) < ∞) :
    ∃ W_m : ℕ → ((Fin k → S) →ᵇ ℝ),
      (∀ lam : ℝ, 0 < lam →
        Tendsto (fun m : ℕ ↦
          Real.log (∫ y : Fin k → S, Real.exp (lam * |W_k y - W_m m y|)
            ∂(Measure.pi fun _ : Fin k ↦ (α : Measure S)))) atTop (𝓝 0)) ∧
      (∀ δ : ℝ, 0 < δ →
        Tendsto (fun m : ℕ ↦ limsup (fun n : {n : ℕ // k ≤ n} ↦
          ((gibbsSpeed k n : ℝ) : EReal) *
            ENNReal.log (Measure.pi (fun _ : Fin n.1 ↦ (α : Measure S))
              {x | δ < |orderedUStatistic W_k x - orderedUStatistic (fun y ↦ W_m m y) x|})) atTop)
          atTop (𝓝 ⊥)) ∧
      (∀ δ : ℝ, 0 < δ →
        Tendsto (fun m : ℕ ↦ limsup (fun n : ℕ ↦
          ((natInvSpeed n : ℝ) : EReal) *
            ENNReal.log (Measure.pi (fun _ : Fin n ↦ (α : Measure S))
              {x | δ < |orderedUStatistic W_k x - orderedUStatistic (fun y ↦ W_m m y) x|})) atTop)
          atTop (𝓝 ⊥)) := by
  let μ := Measure.pi fun _ : Fin k ↦ (α : Measure S)
  choose W_m hW_m using fun m : ℕ ↦
    exists_boundedContinuous_exp_approx_at_scale α hW_meas hexp m
  have hlog : ∀ lam : ℝ, 0 < lam → Tendsto (fun m : ℕ ↦
      Real.log (∫ y : Fin k → S, Real.exp (lam * |W_k y - W_m m y|) ∂μ)) atTop (𝓝 0) := by
    intro lam hlam
    obtain ⟨M, hM⟩ := exists_nat_ge lam
    have hupper : ∀ m ≥ M,
        0 ≤ Real.log (∫ y, Real.exp (lam * |W_k y - W_m m y|) ∂μ) ∧
          Real.log (∫ y, Real.exp (lam * |W_k y - W_m m y|) ∂μ) ≤ 2 * lam / ((m : ℝ) + 1) ^ 2 := by
      intro m hm
      have hmeas_m : Measurable fun y ↦ Real.exp (lam * |W_k y - W_m m y|) :=
        Real.continuous_exp.measurable.comp
          (measurable_const.mul (continuous_abs.measurable.comp
            (hW_meas.sub (W_m m).continuous.measurable)))
      have hle_m : lam ≤ (m : ℝ) + 1 := hM.trans (by exact_mod_cast (by omega : M ≤ m + 1))
      have hr : 1 ≤ ((m : ℝ) + 1) / lam := (one_le_div hlam).2 hle_m
      have hr_pos : 0 < ((m : ℝ) + 1) / lam := zero_lt_one.trans_le hr
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hj := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul (μ := μ)
        (u := fun y ↦ ENNReal.ofReal (Real.exp (lam * |W_k y - W_m m y|))) hr
      rw [measure_univ, ENNReal.one_rpow, one_mul] at hj
      have hrew : (fun y ↦ ENNReal.ofReal (Real.exp (lam * |W_k y - W_m m y|)) ^
          (((m : ℝ) + 1) / lam)) =
          fun y ↦ ENNReal.ofReal (Real.exp (((m : ℝ) + 1) * |W_k y - W_m m y|)) := by
        ext y
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hr_pos.le, ← Real.exp_mul,
          show lam * |W_k y - W_m m y| * (((m : ℝ) + 1) / lam) =
            ((m : ℝ) + 1) * |W_k y - W_m m y| by field_simp]
      rw [hrew] at hj
      have hint_m1 : Integrable (fun y ↦ Real.exp (((m : ℝ) + 1) * |W_k y - W_m m y|)) μ :=
        integrable_exp_abs_of_lintegral_lt_top (hW_meas.sub (W_m m).continuous.measurable) <| by
          have hbd_pt : ∀ y,
              ENNReal.ofReal (Real.exp (((m : ℝ) + 1) * |(W_k - ⇑(W_m m)) y|)) ≤
                ENNReal.ofReal (Real.exp (((m : ℝ) + 1) * ‖W_m m‖)) *
                  ENNReal.ofReal (Real.exp (((m : ℝ) + 1) * |W_k y|)) := fun y ↦ by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            have hbd := BoundedContinuousFunction.norm_coe_le_norm (W_m m) y
            rw [Real.norm_eq_abs] at hbd
            have htri : |(W_k - ⇑(W_m m)) y| ≤ |W_k y| + ‖W_m m‖ :=
              (abs_sub (W_k y) ((W_m m) y)).trans (by linarith)
            nlinarith
          refine (lintegral_mono hbd_pt).trans_lt ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hexp ((m : ℝ) + 1) hm1_pos)
      have hlint_m1 : ∫⁻ y, ENNReal.ofReal (Real.exp (((m : ℝ) + 1) * |W_k y - W_m m y|)) ∂μ ≤
          ENNReal.ofReal (Real.exp (2 / ((m : ℝ) + 1))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_m1 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (hW_m m)
      have hj_pow := ENNReal.rpow_le_rpow (hj.trans hlint_m1) (inv_nonneg.2 hr_pos.le)
      rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr_pos.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (inv_nonneg.2 hr_pos.le),
        ← Real.exp_mul] at hj_pow
      have hint_lam : Integrable (fun y ↦ Real.exp (lam * |W_k y - W_m m y|)) μ :=
        integrable_exp_abs_of_lintegral_lt_top (hW_meas.sub (W_m m).continuous.measurable)
          (hj_pow.trans_lt ENNReal.ofReal_lt_top)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_lam (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hj_pow
      have hge1 : 1 ≤ ∫ y, Real.exp (lam * |W_k y - W_m m y|) ∂μ := by
        simpa using integral_mono (integrable_const (1 : ℝ)) hint_lam fun _ ↦
          Real.one_le_exp (mul_nonneg hlam.le (abs_nonneg _))
      have hle_exp : ∫ y, Real.exp (lam * |W_k y - W_m m y|) ∂μ ≤
          Real.exp (2 * lam / ((m : ℝ) + 1) ^ 2) := hj_pow.trans_eq <| by
        congr 1; field_simp
      exact ⟨Real.log_nonneg hge1,
        (Real.log_le_log (zero_lt_one.trans_le hge1) hle_exp).trans_eq (Real.log_exp _)⟩
    have htend_ub : Tendsto (fun m : ℕ ↦ 2 * lam / ((m : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
      have hinv : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop (show 2 ≠ 0 by norm_num)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_ub
      (eventually_atTop.2 ⟨M, fun m hm ↦ (hupper m hm).1⟩)
      (eventually_atTop.2 ⟨M, fun m hm ↦ (hupper m hm).2⟩)
  have hsub_u : ∀ δ : ℝ, 0 < δ → Tendsto (fun m : ℕ ↦ limsup (fun n : {n : ℕ // k ≤ n} ↦
      ((gibbsSpeed k n : ℝ) : EReal) * ENNReal.log (Measure.pi (fun _ : Fin n.1 ↦ (α : Measure S))
        {x | δ < |orderedUStatistic W_k x - orderedUStatistic (fun y ↦ W_m m y) x|})) atTop)
      atTop (𝓝 ⊥) := by
    intro δ hδ
    rw [EReal.tendsto_nhds_bot_iff_real]
    intro B
    set lam : ℝ := (max (-B) 0 + 2) / δ
    have hlam : 0 < lam := div_pos (by positivity) hδ
    have hlam_δ : -lam * δ ≤ B - 2 := by
      dsimp only [lam]; rw [neg_mul, div_mul_cancel₀ _ hδ.ne']
      linarith [le_max_left (-B) 0]
    set lam' : ℝ := (k : ℝ) * (deLaPenaConst k : ℝ) * lam
    have hlam' : 0 < lam' := mul_pos (mul_pos (Nat.cast_pos.2 (by omega))
      (Nat.cast_pos.2 (deLaPenaConst_pos k))) hlam
    have hlim' := (hlog lam' hlam').eventually (Iio_mem_nhds (show (0 : ℝ) < (k : ℝ) by positivity))
    filter_upwards [hlim'] with m hm
    have hbound_n : ∀ n : {n : ℕ // k ≤ n},
        ((gibbsSpeed k n : ℝ) : EReal) * ENNReal.log (Measure.pi (fun _ : Fin n.1 ↦ (α : Measure S))
          {x | δ < |orderedUStatistic W_k x - orderedUStatistic (fun y ↦ W_m m y) x|}) ≤
          ((-lam * δ : ℝ) : EReal) + ((k : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ y : Fin k → S,
            ENNReal.ofReal (Real.exp (lam' * |W_k y - W_m m y|)) ∂μ) := fun n ↦ by
      have hn_pos : (0 : ℝ) < (n.1 : ℝ) := Nat.cast_pos.2 (by have := n.2; omega)
      let μn := Measure.pi fun _ : Fin n.1 ↦ (α : Measure S)
      let A := {x : Fin n.1 → S |
        δ < |orderedUStatistic W_k x - orderedUStatistic (fun y ↦ W_m m y) x|}
      have hdiff_meas : Measurable (fun y ↦ |W_k y - W_m m y|) :=
        continuous_abs.measurable.comp (hW_meas.sub (W_m m).continuous.measurable)
      have hu_meas :
          Measurable (fun x : Fin n.1 → S ↦ orderedUStatistic (fun y ↦ |W_k y - W_m m y|) x) := by
        simp_rw [orderedUStatistic_def, smul_eq_mul]
        exact measurable_const.mul (Finset.measurable_sum _ fun e _ ↦
          hdiff_meas.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
      have hsub_set : A ⊆ {x : Fin n.1 → S | ENNReal.ofReal (Real.exp (lam * (n.1 : ℝ) * δ)) ≤
          ENNReal.ofReal (Real.exp
            (lam * (n.1 : ℝ) * orderedUStatistic (fun y ↦ |W_k y - W_m m y|) x))} :=
        fun x hx ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (hx.le.trans (abs_orderedUStatistic_sub_le W_k (W_m m) x))
          (mul_nonneg hlam.le hn_pos.le)))
      have hmarkov := (mul_le_mul_of_nonneg_left (measure_mono (μ := μn) hsub_set) bot_le).trans
        (mul_meas_ge_le_lintegral₀ (μ := μn) (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul hu_meas))).aemeasurable
          (ENNReal.ofReal (Real.exp (lam * (n.1 : ℝ) * δ))))
      have hinv : ENNReal.ofReal (Real.exp (-((n.1 : ℝ) * lam * δ))) *
          ENNReal.ofReal (Real.exp (lam * (n.1 : ℝ) * δ)) = 1 := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp [show -((n.1 : ℝ) * lam * δ) + lam * (n.1 : ℝ) * δ = 0 by ring]
      have hμn_le : μn A ≤ ENNReal.ofReal (Real.exp (-((n.1 : ℝ) * lam * δ))) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (lam * (n.1 : ℝ) *
            orderedUStatistic (fun y ↦ |W_k y - W_m m y|) x)) ∂μn := by
        calc
          μn A = ENNReal.ofReal (Real.exp (-((n.1 : ℝ) * lam * δ))) *
              (ENNReal.ofReal (Real.exp (lam * (n.1 : ℝ) * δ)) * μn A) := by
            rw [← mul_assoc, hinv, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left hmarkov bot_le
      have hlog_mono : ((gibbsSpeed k n : ℝ) : EReal) * ENNReal.log (μn A) ≤
          ((-lam * δ : ℝ) : EReal) + ((gibbsSpeed k n : ℝ) : EReal) * ENNReal.log
            (∫⁻ x, ENNReal.ofReal (Real.exp (lam * (n.1 : ℝ) *
              orderedUStatistic (fun y ↦ |W_k y - W_m m y|) x)) ∂μn) := by
        have hm := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hμn_le)
          (EReal.coe_nonneg.2 (gibbsSpeed k n).coe_nonneg)
        rw [ENNReal.log_mul_add, EReal.left_distrib_of_nonneg_of_ne_top
            (EReal.coe_nonneg.2 (gibbsSpeed k n).coe_nonneg) (EReal.coe_ne_top _),
          ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hm
        refine hm.trans_eq ?_
        congr 1
        rw [gibbsSpeed_apply, NNReal.coe_inv, NNReal.coe_natCast, ← EReal.coe_mul]
        congr 1
        field_simp
      have hWdiff_base : Integrable (fun y ↦ W_k y - W_m m y) μ :=
        integrable_of_exp_abs_lintegral_lt_top (hW_meas.sub (W_m m).continuous.measurable) <| by
          have hbd_pt : ∀ y, ENNReal.ofReal (Real.exp |W_k y - W_m m y|) ≤
              ENNReal.ofReal (Real.exp ‖W_m m‖) * ENNReal.ofReal (Real.exp (1 * |W_k y|)) :=
            fun y ↦ by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
              refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
              have hbd := BoundedContinuousFunction.norm_coe_le_norm (W_m m) y
              rw [Real.norm_eq_abs] at hbd
              linarith [abs_sub (W_k y) (W_m m y)]
          refine (lintegral_mono hbd_pt).trans_lt ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hexp 1 zero_lt_one)
      have hWdiff_int : Integrable (fun y ↦ |W_k y - W_m m y|) μ := hWdiff_base.abs
      have hlap := ereal_inv_mul_log_lintegral_exp_orderedUStatistic_le hk n.2 (α : Measure S)
        hdiff_meas hWdiff_int hlam
      refine hlog_mono.trans (add_le_add le_rfl ?_)
      rw [gibbsSpeed_apply, NNReal.coe_inv, NNReal.coe_natCast, EReal.coe_inv (n.1 : ℝ)]
      simpa only [lam', abs_abs] using hlap
    have hRHS_lt : ((-lam * δ : ℝ) : EReal) + ((k : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ y : Fin k → S,
        ENNReal.ofReal (Real.exp (lam' * |W_k y - W_m m y|)) ∂μ) < (B : EReal) := by
      have hint_lam' : Integrable (fun y ↦ Real.exp (lam' * |W_k y - W_m m y|)) μ :=
        integrable_exp_abs_of_lintegral_lt_top (hW_meas.sub (W_m m).continuous.measurable) <| by
          have hbd_pt : ∀ y, ENNReal.ofReal (Real.exp (lam' * |(W_k - ⇑(W_m m)) y|)) ≤
              ENNReal.ofReal (Real.exp (lam' * ‖W_m m‖)) *
                ENNReal.ofReal (Real.exp (lam' * |W_k y|)) := fun y ↦ by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            have hbd := BoundedContinuousFunction.norm_coe_le_norm (W_m m) y
            rw [Real.norm_eq_abs] at hbd
            have htri : |(W_k - ⇑(W_m m)) y| ≤ |W_k y| + ‖W_m m‖ :=
              (abs_sub (W_k y) ((W_m m) y)).trans (by linarith)
            nlinarith
          refine (lintegral_mono hbd_pt).trans_lt ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hexp lam' hlam')
      rw [← ofReal_integral_eq_lintegral_ofReal hint_lam' (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        ENNReal.log_ofReal_of_pos (integral_exp_pos hint_lam'), ← EReal.coe_inv (k : ℝ),
        ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
      have hmul_lt : (k : ℝ)⁻¹ * Real.log (∫ y, Real.exp (lam' * |W_k y - W_m m y|) ∂μ) < 1 := by
        rw [inv_mul_lt_iff₀ hk_pos, mul_one]; exact hm
      linarith
    exact ((limsup_le_limsup (Eventually.of_forall hbound_n)).trans_eq (limsup_const _)).trans_lt
      hRHS_lt
  refine ⟨W_m, hlog, hsub_u, fun δ hδ ↦ (hsub_u δ hδ).congr fun m ↦ ?_⟩
  have hmap : map (fun n : {n : ℕ // k ≤ n} ↦ ((gibbsSpeed k n : ℝ) : EReal) *
      ENNReal.log (Measure.pi (fun _ : Fin n.1 ↦ (α : Measure S))
        {x | δ < |orderedUStatistic W_k x - orderedUStatistic (fun y ↦ W_m m y) x|})) atTop =
      map (fun n : ℕ ↦ ((natInvSpeed n : ℝ) : EReal) *
        ENNReal.log (Measure.pi (fun _ : Fin n ↦ (α : Measure S))
          {x | δ < |orderedUStatistic W_k x - orderedUStatistic (fun y ↦ W_m m y) x|})) atTop := by
    rw [← map_val_atTop_subtype k, map_map]
    congr 1; ext n; simp [gibbsSpeed_apply, natInvSpeed_apply]
  simp only [limsup, hmap]

end Lemma36

/-! ### 2. Joint LDP for `(L_n, U_n(W^{(2)}), ..., U_n(W^{(N)}))` (Lemma 3.7) -/

section Lemma37

/-- Joint empirical measure and ordered `U`-statistic vector map
`x ↦ (L_n(x), (U_n(W^{(k)})(x))_{2 ≤ k ≤ N})`. -/
def jointEmpiricalUStatMap {S : Type*} [MeasurableSpace S] (N : ℕ)
    (W : (k : Finset.Icc 2 N) → (Fin k.1 → S) → ℝ) (n : {n : ℕ // N ≤ n}) [NeZero n.1]
    (x : Fin n.1 → S) : ProbabilityMeasure S × (Finset.Icc 2 N → ℝ) :=
  (empiricalMeasureOfFintype x, fun k ↦ orderedUStatistic (W k) x)

/-- Definitional expansion of `jointEmpiricalUStatMap`. -/
theorem jointEmpiricalUStatMap_def {S : Type*} [MeasurableSpace S] (N : ℕ)
    (W : (k : Finset.Icc 2 N) → (Fin k.1 → S) → ℝ) (n : {n : ℕ // N ≤ n}) [NeZero n.1]
    (x : Fin n.1 → S) :
    jointEmpiricalUStatMap N W n x =
      (empiricalMeasureOfFintype x, fun k ↦ orderedUStatistic (W k) x) := by rfl

/-- Pushforward law of `jointEmpiricalUStatMap` under `α^{⊗ n}`. -/
def jointEmpiricalUStatLaw {S : Type*} [MeasurableSpace S] (α : ProbabilityMeasure S) (N : ℕ)
    (W : (k : Finset.Icc 2 N) → (Fin k.1 → S) → ℝ) (n : {n : ℕ // N ≤ n}) :
    Measure (ProbabilityMeasure S × (Finset.Icc 2 N → ℝ)) :=
  if hn : 0 < n.1 then let : NeZero n.1 := ⟨hn.ne'⟩
    (Measure.pi fun _ : Fin n.1 ↦ (α : Measure S)).map (jointEmpiricalUStatMap N W n) else 0

/-- Definitional expansion of `jointEmpiricalUStatLaw`. -/
theorem jointEmpiricalUStatLaw_def {S : Type*} [MeasurableSpace S]
    (α : ProbabilityMeasure S) (N : ℕ)
    (W : (k : Finset.Icc 2 N) → (Fin k.1 → S) → ℝ) (n : {n : ℕ // N ≤ n}) :
    jointEmpiricalUStatLaw α N W n =
      if hn : 0 < n.1 then let : NeZero n.1 := ⟨hn.ne'⟩
        (Measure.pi fun _ : Fin n.1 ↦ (α : Measure S)).map (jointEmpiricalUStatMap N W n)
      else 0 := by rfl

/-- Unfolding `jointEmpiricalUStatLaw` when `n.1 ≠ 0`. -/
@[simp] theorem jointEmpiricalUStatLaw_eq_map {S : Type*} [MeasurableSpace S]
    (α : ProbabilityMeasure S) (N : ℕ) (W : (k : Finset.Icc 2 N) → (Fin k.1 → S) → ℝ)
    (n : {n : ℕ // N ≤ n}) [NeZero n.1] :
    jointEmpiricalUStatLaw α N W n =
      (Measure.pi fun _ : Fin n.1 ↦ (α : Measure S)).map (jointEmpiricalUStatMap N W n) := by
  simp [jointEmpiricalUStatLaw, Nat.pos_of_ne_zero (NeZero.ne n.1)]

/-- Joint rate functional Eq. (3.24): equals `sanovRate α ν` when
`z k = ∫ W^{(k)} dν^{⊗ k}` for all `2 ≤ k ≤ N`, and `∞` otherwise. -/
def jointUStatRate {S : Type*} [MeasurableSpace S] (α : ProbabilityMeasure S) {N : ℕ}
    (W : (k : Finset.Icc 2 N) → (Fin k.1 → S) → ℝ)
    (p : ProbabilityMeasure S × (Finset.Icc 2 N → ℝ)) : ℝ≥0∞ := by
  classical exact if (∀ k : Finset.Icc 2 N,
      p.2 k = ∫ y, W k y ∂(Measure.pi fun _ : Fin k.1 ↦ (p.1 : Measure S))) then
    sanovRate α p.1 else ∞

/-- Evaluation of `jointUStatRate` when all coordinates match the `ν^{⊗ k}` expectations. -/
theorem jointUStatRate_of_eq {S : Type*} [MeasurableSpace S] (α : ProbabilityMeasure S) {N : ℕ}
    (W : (k : Finset.Icc 2 N) → (Fin k.1 → S) → ℝ) {ν : ProbabilityMeasure S}
    {z : Finset.Icc 2 N → ℝ}
    (hz : ∀ k : Finset.Icc 2 N, z k = ∫ y, W k y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S))) :
    jointUStatRate α W (ν, z) = sanovRate α ν := by
  classical simp [jointUStatRate, hz]

/-- Evaluation of `jointUStatRate` outside the expectation graph. -/
theorem jointUStatRate_of_ne {S : Type*} [MeasurableSpace S] (α : ProbabilityMeasure S) {N : ℕ}
    (W : (k : Finset.Icc 2 N) → (Fin k.1 → S) → ℝ) {ν : ProbabilityMeasure S}
    {z : Finset.Icc 2 N → ℝ}
    (hz : ¬ ∀ k : Finset.Icc 2 N,
      z k = ∫ y, W k y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S))) :
    jointUStatRate α W (ν, z) = ∞ := by
  classical rw [jointUStatRate]; exact ite_eq_right hz

/-- Donsker–Varadhan `L^1(ν^{⊗ k})` approximation bound Eq. (3.27) for any measurable
`f : (Fin k → S) → ℝ` with finite `exp (lam * |f|)` moment under `α^{⊗ k}` and any `ν` with
`klDiv ν α < ∞`. -/
theorem integral_abs_sub_le_klDiv_add_log {S : Type*} [MeasurableSpace S] {k : ℕ}
    (α ν : ProbabilityMeasure S) {f : (Fin k → S) → ℝ} (hf_meas : Measurable f) {lam : ℝ}
    (hlam : 0 < lam)
    (hexp : ∫⁻ y, ENNReal.ofReal (Real.exp (lam * |f y|))
      ∂(Measure.pi fun _ : Fin k ↦ (α : Measure S)) < ∞)
    (hkl : klDiv (ν : Measure S) (α : Measure S) < ∞) :
    Integrable f (Measure.pi fun _ : Fin k ↦ (ν : Measure S)) ∧
      lam * ∫ y, |f y| ∂(Measure.pi fun _ : Fin k ↦ (ν : Measure S)) ≤
        (k : ℝ) * (klDiv (ν : Measure S) (α : Measure S)).toReal +
          Real.log (∫ y, Real.exp (lam * |f y|) ∂(Measure.pi fun _ : Fin k ↦ (α : Measure S))) := by
  let μ_ν := Measure.pi fun _ : Fin k ↦ (ν : Measure S)
  let μ_α := Measure.pi fun _ : Fin k ↦ (α : Measure S)
  have hexp_int := integrable_exp_abs_of_lintegral_lt_top hf_meas hexp
  have hkl_pi : klDiv μ_ν μ_α = (k : ℝ≥0∞) * klDiv (ν : Measure S) (α : Measure S) := by
    simpa [μ_ν, μ_α] using klDiv_pi_const (ι := Fin k) (ν : Measure S) (α : Measure S)
  have hkl_ne : klDiv μ_ν μ_α ≠ ∞ := hkl_pi ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) hkl.ne
  let g (M : ℕ) (y : Fin k → S) : ℝ := min (lam * |f y|) (M : ℝ)
  have hg_meas (M : ℕ) : Measurable (g M) :=
    ((continuous_abs.measurable.comp hf_meas).const_mul lam).min measurable_const
  have hg_le (M : ℕ) : ∫⁻ y, ENNReal.ofReal (g M y) ∂μ_ν ≤ ENNReal.ofReal
      ((k : ℝ) * (klDiv (ν : Measure S) (α : Measure S)).toReal +
        Real.log (∫ y, Real.exp (lam * |f y|) ∂μ_α)) := by
    have hg_nn (y) : 0 ≤ g M y := le_min (mul_nonneg hlam.le (abs_nonneg _)) M.cast_nonneg
    have hg_int : Integrable (g M) μ_ν := Integrable.of_bound (hg_meas M).aestronglyMeasurable M
      (ae_of_all _ fun y ↦ (Real.norm_of_nonneg (hg_nn y)).trans_le (min_le_right _ _))
    have heg_int : Integrable (fun y ↦ Real.exp (g M y)) μ_α :=
      Integrable.of_bound (Real.continuous_exp.measurable.comp (hg_meas M)).aestronglyMeasurable
        (Real.exp M) (ae_of_all _ fun y ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le
          (Real.exp_le_exp.2 (min_le_right _ _)))
    have hreal := (ENNReal.ofReal_le_iff_le_toReal hkl_ne).1
      (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hg_int heg_int)
    have hlog := Real.log_le_log (integral_exp_pos heg_int)
      (integral_mono heg_int hexp_int fun y ↦ Real.exp_le_exp.2 (min_le_left _ _))
    rw [hkl_pi, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsup : (fun y ↦ ENNReal.ofReal (lam * |f y|)) =
      fun y ↦ ⨆ M : ℕ, ENNReal.ofReal (g M y) := funext fun y ↦
    le_antisymm (let ⟨M, hM⟩ := exists_nat_ge (lam * |f y|)
      (by simp [g, min_eq_left hM] : _ ≤ ENNReal.ofReal (g M y)).trans
        (le_iSup (fun M : ℕ ↦ ENNReal.ofReal (g M y)) M))
      (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hlint_le : ∫⁻ y, ENNReal.ofReal (lam * |f y|) ∂μ_ν ≤ ENNReal.ofReal
      ((k : ℝ) * (klDiv (ν : Measure S) (α : Measure S)).toReal +
        Real.log (∫ y, Real.exp (lam * |f y|) ∂μ_α)) := by
    rw [hsup, lintegral_iSup (fun M ↦ (hg_meas M).ennreal_ofReal)
      (fun _ _ hm _ ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hm)))]
    exact iSup_le hg_le
  have hlint_abs_lt : ∫⁻ y, ENNReal.ofReal |f y| ∂μ_ν < ∞ := by
    have hb := hlint_le.trans_lt ENNReal.ofReal_lt_top
    simp_rw [ENNReal.ofReal_mul hlam.le] at hb
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hb
    exact lt_top_iff_ne_top.2 fun htop ↦ by
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hlam).ne'] at hb; exact lt_irrefl ∞ hb
  have hint : Integrable f μ_ν :=
    ⟨hf_meas.aestronglyMeasurable, by
      simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hlint_abs_lt⟩
  have hZ1 : 1 ≤ ∫ y, Real.exp (lam * |f y|) ∂μ_α :=
    (by simp : (1 : ℝ) = ∫ _ : Fin k → S, (1 : ℝ) ∂μ_α).trans_le
      (integral_mono (integrable_const 1) hexp_int fun _ ↦
        Real.one_le_exp (mul_nonneg hlam.le (abs_nonneg _)))
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.abs.const_mul lam)
    (ae_of_all _ fun _ ↦ mul_nonneg hlam.le (abs_nonneg _)), integral_const_mul] at hlint_le
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (mul_nonneg k.cast_nonneg ENNReal.toReal_nonneg) (Real.log_nonneg hZ1))).1 hlint_le⟩

private lemma measurable_jointEmpiricalUStatMap {S : Type*} [MeasurableSpace S] (N : ℕ)
    (W : (k : Finset.Icc 2 N) → (Fin k.1 → S) → ℝ)
    (hW_meas : ∀ k, Measurable (W k)) (n : {n : ℕ // N ≤ n}) [NeZero n.1] :
    Measurable (jointEmpiricalUStatMap N W n) := by
  refine measurable_empiricalMeasureOfFintype.prodMk (measurable_pi_iff.2 fun k ↦ ?_)
  simp_rw [orderedUStatistic_def, smul_eq_mul]
  exact measurable_const.mul (Finset.measurable_sum _ fun e _ ↦
    (hW_meas k).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _))

private lemma continuous_integral_pi_bcf {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (k : ℕ) (g : (Fin k → S) →ᵇ ℝ) :
    Continuous (fun ν : ProbabilityMeasure S ↦
      ∫ y : Fin k → S, g y ∂(Measure.pi fun _ : Fin k ↦ (ν : Measure S))) := by
  have h1 : Continuous (fun ν : ProbabilityMeasure S ↦ ProbabilityMeasure.pi fun _ : Fin k ↦ ν) :=
    ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ ↦ continuous_id)
  have h2 := ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
  exact (h2.comp h1).congr fun ν ↦ by
    dsimp only [Function.comp_apply]
    change ∫ y : Fin k → S, g y ∂((ProbabilityMeasure.pi fun _ ↦ ν).toMeasure) = _
    rw [ProbabilityMeasure.toMeasure_pi]

private lemma pi_empiricalMeasure_eq_inv_smul_sum_dirac {S : Type*} [MeasurableSpace S]
    (k n : ℕ) [NeZero n] (x : Fin n → S) :
    Measure.pi (fun _ : Fin k ↦
        ((empiricalMeasureOfFintype x : ProbabilityMeasure S) : Measure S)) =
      (((n ^ k : ℕ) : ℝ≥0∞))⁻¹ •
        ∑ a : Fin k → Fin n, Measure.dirac (fun r ↦ x (a r)) := by
  refine Measure.pi_eq
    (μ := fun _ : Fin k ↦ ((empiricalMeasureOfFintype x : ProbabilityMeasure S) : Measure S))
    (μ' := (((n ^ k : ℕ) : ℝ≥0∞))⁻¹ •
      ∑ a : Fin k → Fin n, Measure.dirac (fun r ↦ x (a r)))
    fun s hs ↦ ?_
  have hpow : ((((n ^ k : ℕ) : ℝ≥0∞))⁻¹) = ∏ _ : Fin k, ((n : ℝ≥0∞))⁻¹ := by
    rw [Finset.prod_const, Finset.card_fin, Nat.cast_pow, ENNReal.inv_pow]
  have hind (a : Fin k → Fin n) :
      (Set.univ.pi s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (fun r ↦ x (a r)) =
        ∏ r : Fin k, (s r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x (a r)) := by
    by_cases ha : ∀ r : Fin k, x (a r) ∈ s r
    · rw [Set.indicator_of_mem (Set.mem_univ_pi.2 ha)]
      exact (Finset.prod_eq_one fun r _ ↦
        Set.indicator_of_mem (ha r) (fun _ ↦ (1 : ℝ≥0∞))).symm
    · push Not at ha
      obtain ⟨r₀, hr₀⟩ := ha
      rw [Set.indicator_of_notMem fun hmem ↦ hr₀ (Set.mem_univ_pi.1 hmem r₀)]
      exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (Set.indicator_of_notMem hr₀ _)).symm
  have hsum_dirac : ∀ t : Finset (Fin k → Fin n),
      (∑ a ∈ t, Measure.dirac (fun r ↦ x (a r))) (Set.univ.pi s) =
        ∑ a ∈ t, (Measure.dirac (fun r ↦ x (a r))) (Set.univ.pi s) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
  have hsum : (∑ a : Fin k → Fin n, Measure.dirac (fun r ↦ x (a r))) (Set.univ.pi s) =
      ∑ a : Fin k → Fin n, ∏ r : Fin k, (s r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x (a r)) := by
    rw [hsum_dirac Finset.univ]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    exact hind a
  rw [smul_apply, smul_eq_mul, hsum, hpow,
    ← Fintype.prod_sum fun (r : Fin k) (i : Fin n) ↦
      (s r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x i), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [empiricalMeasureOfFintype_apply (hs r), Fintype.card_fin]
  rfl

private lemma integral_pi_empiricalMeasure_bcf {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {k n : ℕ} [NeZero n]
    (x : Fin n → S) (g : (Fin k → S) →ᵇ ℝ) :
    ∫ y : Fin k → S, g y ∂(Measure.pi fun _ : Fin k ↦
        (empiricalMeasureOfFintype x : Measure S)) =
      ((n ^ k : ℕ) : ℝ)⁻¹ * ∑ a : Fin k → Fin n, g (fun r ↦ x (a r)) := by
  rw [pi_empiricalMeasure_eq_inv_smul_sum_dirac,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  have hsum_int : ∀ t : Finset (Fin k → Fin n),
      (∫ y, g y ∂∑ a ∈ t, Measure.dirac (fun r ↦ x (a r))) =
        ∑ a ∈ t, g (fun r ↦ x (a r)) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have hfin_t : IsFiniteMeasure (∑ b ∈ t, Measure.dirac (fun r ↦ x (b r))) :=
        ⟨by simp⟩
      have hg1 : Integrable (fun y ↦ g y) (Measure.dirac (fun r ↦ x (a r))) :=
        Integrable.of_bound g.continuous.measurable.aestronglyMeasurable ‖g‖
          (ae_of_all _ g.norm_coe_le_norm)
      have hg2 : Integrable (fun y ↦ g y) (∑ b ∈ t, Measure.dirac (fun r ↦ x (b r))) :=
        Integrable.of_bound g.continuous.measurable.aestronglyMeasurable ‖g‖
          (ae_of_all _ g.norm_coe_le_norm)
      rw [Finset.sum_insert ha, integral_add_measure hg1 hg2,
        integral_dirac' _ _ g.continuous.stronglyMeasurable, ih, Finset.sum_insert ha]
  exact hsum_int Finset.univ

private lemma abs_orderedUStatistic_sub_integral_pi_empirical_le {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {k n : ℕ} [NeZero n]
    (x : Fin n → S) (g : (Fin k → S) →ᵇ ℝ) :
    |orderedUStatistic (fun y ↦ g y) x -
        ∫ y : Fin k → S, g y ∂(Measure.pi fun _ : Fin k ↦
          (empiricalMeasureOfFintype x : Measure S))| ≤
      2 * (1 - (Fintype.card (Fin k ↪ Fin n) : ℝ) / (n ^ k : ℕ)) * ‖g‖ := by
  rw [integral_pi_empiricalMeasure_bcf, orderedUStatistic_def, smul_eq_mul]
  let injSet : Finset (Fin k → Fin n) := Finset.univ.filter Function.Injective
  let eEquiv : (Fin k ↪ Fin n) ≃ injSet :=
    { toFun := fun e ↦ ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, e.injective⟩⟩
      invFun := fun a ↦ ⟨a.1, (Finset.mem_filter.1 a.2).2⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have hinj_sum : (∑ a ∈ injSet, g (fun r ↦ x (a r))) = ∑ e : Fin k ↪ Fin n, g (x ∘ e) := by
    refine (Finset.sum_bij (fun (e : Fin k ↪ Fin n) _ ↦ (e : Fin k → Fin n))
      (fun e _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, e.injective⟩)
      (fun _ _ _ _ h ↦ DFunLike.coe_injective h)
      (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.1 ha).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have hcard_inj : injSet.card = Fintype.card (Fin k ↪ Fin n) := by
    simpa [Fintype.card_coe] using (Fintype.card_congr eEquiv).symm
  have hcard_le : Fintype.card (Fin k ↪ Fin n) ≤ n ^ k := by
    rw [← hcard_inj, show n ^ k = (Finset.univ : Finset (Fin k → Fin n)).card by
      simp [Fintype.card_pi]]
    exact Finset.card_filter_le _ _
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k → Fin n))
    Function.Injective (fun a ↦ g (fun r ↦ x (a r)))
  set c : ℝ := (Fintype.card (Fin k ↪ Fin n) : ℝ)
  set N : ℝ := ((n ^ k : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.2 (pow_pos (NeZero.pos n) k)
  have hsum_eq : (∑ a : Fin k → Fin n, g (fun r ↦ x (a r))) =
      (∑ e : Fin k ↪ Fin n, g (x ∘ e)) +
        ∑ a ∈ Finset.univ.filter (fun b : Fin k → Fin n ↦ ¬ Function.Injective b),
          g (fun r ↦ x (a r)) := by rw [← hinj_sum, hsplit]
  by_cases hc0 : Fintype.card (Fin k ↪ Fin n) = 0
  · have he_empty : IsEmpty (Fin k ↪ Fin n) := Fintype.card_eq_zero_iff.1 hc0
    have hsum0 : (∑ e : Fin k ↪ Fin n, g (x ∘ e)) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ he_empty.elim e
    have hc_zero : c = 0 := by simp [c]
    rw [hsum0, hc_zero, zero_div, sub_zero, mul_one, mul_zero, zero_sub, abs_neg]
    have hle : |N⁻¹ * ∑ a : Fin k → Fin n, g (fun r ↦ x (a r))| ≤ ‖g‖ := by
      calc |N⁻¹ * ∑ a : Fin k → Fin n, g (fun r ↦ x (a r))|
          = N⁻¹ * |∑ a : Fin k → Fin n, g (fun r ↦ x (a r))| := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hN_pos.le)]
        _ ≤ N⁻¹ * ∑ a : Fin k → Fin n, |g (fun r ↦ x (a r))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 hN_pos.le)
        _ ≤ N⁻¹ * ∑ _ : Fin k → Fin n, ‖g‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ by
              simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm (fun r ↦ x (a r)))
              (inv_nonneg.2 hN_pos.le)
        _ = ‖g‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]
            change N⁻¹ * (N * ‖g‖) = ‖g‖
            rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    exact hle.trans (le_mul_of_one_le_left (norm_nonneg g) (by norm_num))
  · have hc_pos : 0 < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero hc0)
    have hdiff_eq : c⁻¹ * (∑ e : Fin k ↪ Fin n, g (x ∘ e)) -
          N⁻¹ * (∑ a : Fin k → Fin n, g (fun r ↦ x (a r))) =
        (1 - c / N) * (c⁻¹ * ∑ e : Fin k ↪ Fin n, g (x ∘ e)) -
          N⁻¹ * ∑ a ∈ Finset.univ.filter (fun b : Fin k → Fin n ↦ ¬ Function.Injective b),
            g (fun r ↦ x (a r)) := by
      rw [hsum_eq, mul_add, sub_add_eq_sub_sub]; congr 1
      have : (1 - c / N) * (c⁻¹ * ∑ e : Fin k ↪ Fin n, g (x ∘ e)) =
          c⁻¹ * ∑ e : Fin k ↪ Fin n, g (x ∘ e) - N⁻¹ * ∑ e : Fin k ↪ Fin n, g (x ∘ e) := by
        field_simp
      exact this.symm
    have h1 : |c⁻¹ * ∑ e : Fin k ↪ Fin n, g (x ∘ e)| ≤ ‖g‖ := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hc_pos.le)]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun e _ ↦ by
          simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm (x ∘ e)))
        (inv_nonneg.2 hc_pos.le)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hc_pos.ne', one_mul]
    have hcard_noninj :
        (Finset.univ.filter (fun b : Fin k → Fin n ↦ ¬ Function.Injective b)).card =
          n ^ k - Fintype.card (Fin k ↪ Fin n) := by
      have hsum_c := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k → Fin n)))
        (p := fun b : Fin k → Fin n ↦ Function.Injective b)
      rw [hcard_inj, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at hsum_c
      omega
    have h2 : |N⁻¹ * ∑ a ∈ Finset.univ.filter (fun b : Fin k → Fin n ↦ ¬ Function.Injective b),
        g (fun r ↦ x (a r))| ≤ (1 - c / N) * ‖g‖ := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hN_pos.le)]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ ↦ by
          simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm (fun r ↦ x (a r))))
        (inv_nonneg.2 hN_pos.le)).trans_eq ?_
      rw [Finset.sum_const, hcard_noninj, nsmul_eq_mul, Nat.cast_sub hcard_le, ← mul_assoc]
      change N⁻¹ * (N - c) * ‖g‖ = (1 - c / N) * ‖g‖
      congr 1; field_simp
    have h1cN : 0 ≤ 1 - c / N :=
      sub_nonneg.2 ((div_le_one hN_pos).2 (by
        change (Fintype.card (Fin k ↪ Fin n) : ℝ) ≤ ((n ^ k : ℕ) : ℝ)
        exact_mod_cast hcard_le))
    rw [hdiff_eq]
    calc |(1 - c / N) * (c⁻¹ * ∑ e : Fin k ↪ Fin n, g (x ∘ e)) -
            N⁻¹ * ∑ a ∈ Finset.univ.filter (fun b : Fin k → Fin n ↦ ¬ Function.Injective b),
              g (fun r ↦ x (a r))|
        ≤ |(1 - c / N) * (c⁻¹ * ∑ e : Fin k ↪ Fin n, g (x ∘ e))| +
            |N⁻¹ * ∑ a ∈ Finset.univ.filter (fun b : Fin k → Fin n ↦ ¬ Function.Injective b),
              g (fun r ↦ x (a r))| := abs_sub _ _
      _ ≤ (1 - c / N) * ‖g‖ + (1 - c / N) * ‖g‖ := by
          refine add_le_add ?_ h2
          rw [abs_mul, abs_of_nonneg h1cN]
          exact mul_le_mul_of_nonneg_left h1 h1cN
      _ = 2 * (1 - c / N) * ‖g‖ := by ring

private lemma pow_sub_le_descFactorial (k : ℕ) :
    ∀ n : ℕ, k ≤ n → (n - k) ^ k ≤ n.descFactorial k := by
  induction k with
  | zero => intro _ _; simp
  | succ m ih =>
    intro n hn
    rw [Nat.descFactorial_succ, pow_succ']
    refine Nat.mul_le_mul (by omega) ?_
    exact (Nat.pow_le_pow_left (by omega) m).trans (ih n (by omega))

private lemma tendsto_card_emb_div_pow (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (Fintype.card (Fin k ↪ Fin n) : ℝ) / (n ^ k : ℕ)) atTop (𝓝 1) := by
  have h1 : ∀ᶠ n : ℕ in atTop, ((n : ℝ) - k) ^ k / (n : ℝ) ^ k ≤
      (Fintype.card (Fin k ↪ Fin n) : ℝ) / (n ^ k : ℕ) ∧
      (Fintype.card (Fin k ↪ Fin n) : ℝ) / (n ^ k : ℕ) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hnk : k ≤ n := by omega
    have hn_pos : 0 < n := by omega
    have hcard_le : Fintype.card (Fin k ↪ Fin n) ≤ n ^ k := by
      simpa [Fintype.card_fun, Fintype.card_fin] using
        Fintype.card_le_of_injective
          (fun e : Fin k ↪ Fin n ↦ (e : Fin k → Fin n)) DFunLike.coe_injective
    have hcard_ge : (n - k) ^ k ≤ Fintype.card (Fin k ↪ Fin n) := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      exact pow_sub_le_descFactorial k n hnk
    have hpow_pos : (0 : ℝ) < ((n ^ k : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos hn_pos k)
    refine ⟨?_, (div_le_one hpow_pos).2 (by exact_mod_cast hcard_le)⟩
    have hsub : ((n : ℝ) - k) = ((n - k : ℕ) : ℝ) := by rw [Nat.cast_sub hnk]
    rw [hsub, ← Nat.cast_pow, Nat.cast_pow, ← Nat.cast_pow (α := ℝ) n k]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_ge) hpow_pos.le
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) - k) ^ k / (n : ℝ) ^ k) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ ((n : ℝ) - k) ^ k / (n : ℝ) ^ k) =ᶠ[atTop]
        fun n : ℕ ↦ (1 - (k : ℝ) / n) ^ k :=
      (eventually_ge_atTop 1).mono fun n hn ↦ by
        dsimp only
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        rw [← div_pow]; congr 1; field_simp
    refine Tendsto.congr' heq.symm ?_
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (k : ℝ) / n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (k : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    simpa only [one_pow] using hinv.pow k
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend tendsto_const_nhds
    (h1.mono fun _ h ↦ h.1) (h1.mono fun _ h ↦ h.2)

private lemma hasLDP_congr_measure {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ ν : ι → Measure X} {I : X → ℝ≥0∞}
    (h : μ =ᶠ[l] ν) (hldp : HasLDP l ε μ I) : HasLDP l ε ν I := by
  rw [hasLDP_iff_sInf_image] at hldp ⊢
  refine ⟨hldp.1, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · exact (hldp.2.1 G hG).trans_eq (liminf_congr (h.mono fun i hi ↦ by rw [hi]))
  · exact (limsup_congr (h.mono fun i hi ↦ by rw [hi])).symm.trans_le (hldp.2.2 F hF)

private lemma limsup_comp_le_limsup_of_tendsto {α β : Type*} {l₁ : Filter α} {l₂ : Filter β}
    (u : β → EReal) {g : α → β} (hg : Tendsto g l₁ l₂) :
    limsup (fun a ↦ u (g a)) l₁ ≤ limsup u l₂ := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact le_sInf fun a ha ↦ sInf_le (hg.eventually ha)

private lemma limsup_subtype_uStat_le {S : Type*} [MeasurableSpace S]
    (α : ProbabilityMeasure S) {N k : ℕ} (hkN : k ≤ N)
    (W_k W_m : (Fin k → S) → ℝ) (r : ℝ) :
    limsup (fun n : {n : ℕ // N ≤ n} ↦ ((gibbsSpeed N n : ℝ) : EReal) *
      ENNReal.log (Measure.pi (fun _ : Fin n.1 ↦ (α : Measure S))
        {x | r < |orderedUStatistic W_k x - orderedUStatistic W_m x|})) atTop ≤
      limsup (fun n : {n : ℕ // k ≤ n} ↦ ((gibbsSpeed k n : ℝ) : EReal) *
        ENNReal.log (Measure.pi (fun _ : Fin n.1 ↦ (α : Measure S))
          {x | r < |orderedUStatistic W_k x - orderedUStatistic W_m x|})) atTop := by
  let g : {n : ℕ // N ≤ n} → {n : ℕ // k ≤ n} := fun n ↦ ⟨n.1, hkN.trans n.2⟩
  have hg_tend : Tendsto g atTop atTop :=
    tendsto_atTop_atTop.2 fun m₀ ↦ ⟨⟨max N m₀.1, le_max_left _ _⟩,
      fun _ hn ↦ (le_max_right N m₀.1).trans hn⟩
  have hrew : (fun n : {n : ℕ // N ≤ n} ↦ ((gibbsSpeed N n : ℝ) : EReal) *
      ENNReal.log (Measure.pi (fun _ : Fin n.1 ↦ (α : Measure S))
        {x | r < |orderedUStatistic W_k x - orderedUStatistic W_m x|})) =
      fun n ↦ ((gibbsSpeed k (g n) : ℝ) : EReal) *
        ENNReal.log (Measure.pi (fun _ : Fin (g n).1 ↦ (α : Measure S))
          {x | r < |orderedUStatistic W_k x - orderedUStatistic W_m x|}) := by
    ext n; simp [g, gibbsSpeed_apply]
  rw [hrew]
  exact limsup_comp_le_limsup_of_tendsto (fun n : {n : ℕ // k ≤ n} ↦
    ((gibbsSpeed k n : ℝ) : EReal) *
      ENNReal.log (Measure.pi (fun _ : Fin n.1 ↦ (α : Measure S))
        {x | r < |orderedUStatistic W_k x - orderedUStatistic W_m x|})) hg_tend

/-- **Lemma 3.7 (`main.tex:588–655`)**: joint large deviation principle for
`(L_n, (U_n(W^{(k)}))_{2 ≤ k ≤ N})` under `α^{⊗ n}` at speed `gibbsSpeed N` on
`ProbabilityMeasure S × (Finset.Icc 2 N → ℝ)`, with good rate function `jointUStatRate α W`. -/
theorem hasLDP_jointEmpiricalUStat {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (α : ProbabilityMeasure S) {N : ℕ} (hN : 2 ≤ N)
    (W : (k : Finset.Icc 2 N) → (Fin k.1 → S) → ℝ)
    (hW_meas : ∀ k : Finset.Icc 2 N, Measurable (W k))
    (hexp : ∀ (k : Finset.Icc 2 N) (lam : ℝ), 0 < lam →
      ∫⁻ y : Fin k.1 → S, ENNReal.ofReal (Real.exp (lam * |W k y|))
        ∂(Measure.pi fun _ : Fin k.1 ↦ (α : Measure S)) < ∞) :
    IsGoodRateFunction (jointUStatRate α W) ∧
      HasLDP atTop (gibbsSpeed N) (jointEmpiricalUStatLaw α N W) (jointUStatRate α W) := by
  classical
  have hk2 (k : Finset.Icc 2 N) : 2 ≤ k.1 := (Finset.mem_Icc.1 k.2).1
  have hkN (k : Finset.Icc 2 N) : k.1 ≤ N := (Finset.mem_Icc.1 k.2).2
  have hIcc_ne : (Finset.univ : Finset (Finset.Icc 2 N)).Nonempty :=
    ⟨⟨2, Finset.mem_Icc.2 ⟨le_rfl, hN⟩⟩, Finset.mem_univ _⟩
  choose W_m hW_m_log hW_m_exp _ using fun k : Finset.Icc 2 N ↦
    exists_boundedContinuous_exp_uStat_approx α (hk2 k) (hW_meas k) (hexp k)
  let f : ProbabilityMeasure S → ProbabilityMeasure S × (Finset.Icc 2 N → ℝ) := fun ν ↦
    (ν, fun k ↦ ∫ y, W k y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)))
  let f_m : ℕ → ProbabilityMeasure S → ProbabilityMeasure S × (Finset.Icc 2 N → ℝ) := fun m ν ↦
    (ν, fun k ↦ ∫ y, W_m k m y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)))
  have hf_m_cont (m : ℕ) : Continuous (f_m m) :=
    continuous_id.prodMk (continuous_pi fun k ↦ continuous_integral_pi_bcf k.1 (W_m k m))
  have hunif : ∀ (c : ℝ≥0∞), c ≠ ∞ → ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ m ≥ M,
      ∀ ν : ProbabilityMeasure S, sanovRate α ν ≤ c →
        ∀ k : Finset.Icc 2 N,
          |∫ y, W_m k m y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)) -
            ∫ y, W k y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S))| < δ := by
    intro c hc δ hδ
    set lam : ℝ := ((N : ℝ) * c.toReal + 1) / (δ / 2)
    have hlam : 0 < lam := div_pos (by positivity) (half_pos hδ)
    have hM_k : ∀ k : Finset.Icc 2 N, ∃ M : ℕ, ∀ m ≥ M,
        Real.log (∫ y, Real.exp (lam * |W k y - W_m k m y|)
          ∂(Measure.pi fun _ : Fin k.1 ↦ (α : Measure S))) < 1 := fun k ↦
      eventually_atTop.1 ((hW_m_log k lam hlam).eventually (Iio_mem_nhds zero_lt_one))
    choose Mk hMk using hM_k
    refine ⟨Finset.univ.sup Mk, fun m hm ν hν k ↦ ?_⟩
    have hm_k : Mk k ≤ m := (Finset.le_sup (Finset.mem_univ k)).trans hm
    have hkl_lt : klDiv (ν : Measure S) (α : Measure S) < ∞ :=
      (sanovRate_def α ν ▸ hν).trans_lt hc.lt_top
    have hkl_toReal : (klDiv (ν : Measure S) (α : Measure S)).toReal ≤ c.toReal :=
      ENNReal.toReal_mono hc (sanovRate_def α ν ▸ hν)
    let μν := Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)
    have hdiff_meas : Measurable (fun y ↦ W_m k m y - W k y) :=
      (W_m k m).continuous.measurable.sub (hW_meas k)
    have hexp_diff : ∫⁻ y, ENNReal.ofReal (Real.exp (lam * |W_m k m y - W k y|))
        ∂(Measure.pi fun _ : Fin k.1 ↦ (α : Measure S)) < ∞ := by
      have hbd_pt : ∀ y, ENNReal.ofReal (Real.exp (lam * |W_m k m y - W k y|)) ≤
          ENNReal.ofReal (Real.exp (lam * ‖W_m k m‖)) *
            ENNReal.ofReal (Real.exp (lam * |W k y|)) := fun y ↦ by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hbd := BoundedContinuousFunction.norm_coe_le_norm (W_m k m) y
        rw [Real.norm_eq_abs] at hbd
        nlinarith [abs_sub (W_m k m y) (W k y)]
      refine (lintegral_mono hbd_pt).trans_lt ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hexp k lam hlam)
    obtain ⟨hdiff_int, hdv⟩ :=
      integral_abs_sub_le_klDiv_add_log α ν hdiff_meas hlam hexp_diff hkl_lt
    have hW_int : Integrable (W k) μν :=
      (integral_abs_sub_le_klDiv_add_log α ν (hW_meas k) hlam (hexp k lam hlam) hkl_lt).1
    have hWm_int : Integrable (fun y ↦ W_m k m y) μν :=
      Integrable.of_bound (W_m k m).continuous.measurable.aestronglyMeasurable ‖W_m k m‖
        (ae_of_all _ (W_m k m).norm_coe_le_norm)
    have hsub_eq : ∫ y, W_m k m y ∂μν - ∫ y, W k y ∂μν = ∫ y, (W_m k m y - W k y) ∂μν :=
      (integral_sub hWm_int hW_int).symm
    have hdv' : lam * ∫ y, |W_m k m y - W k y| ∂μν ≤ (N : ℝ) * c.toReal + 1 := by
      have hk_le : (k.1 : ℝ) * (klDiv (ν : Measure S) (α : Measure S)).toReal ≤
          (N : ℝ) * c.toReal :=
        mul_le_mul (Nat.cast_le.2 (hkN k)) hkl_toReal ENNReal.toReal_nonneg (Nat.cast_nonneg N)
      have hlog_eq : Real.log (∫ y, Real.exp (lam * |W_m k m y - W k y|)
          ∂(Measure.pi fun _ : Fin k.1 ↦ (α : Measure S))) < 1 := by
        simpa only [abs_sub_comm] using hMk k m hm_k
      linarith
    calc |∫ y, W_m k m y ∂μν - ∫ y, W k y ∂μν|
        = |∫ y, (W_m k m y - W k y) ∂μν| := by rw [hsub_eq]
      _ ≤ ∫ y, |W_m k m y - W k y| ∂μν := abs_integral_le_integral_abs
      _ ≤ ((N : ℝ) * c.toReal + 1) / lam := (le_div_iff₀' hlam).2 hdv'
      _ = δ / 2 := by dsimp only [lam]; field_simp
      _ < δ := half_lt_self hδ
  have hI_good : IsGoodRateFunction (jointUStatRate α W) := by
    have hsub_compact : ∀ c : ℝ≥0∞, c ≠ ∞ →
        IsCompact {p : ProbabilityMeasure S × (Finset.Icc 2 N → ℝ) | jointUStatRate α W p ≤ c} := by
      intro c hc
      let K : Set (ProbabilityMeasure S) := {ν | sanovRate α ν ≤ c}
      have hK_comp : IsCompact K := (isGoodRateFunction_sanovRate_polish α).isCompact_sublevel c hc
      have hf_cont : ContinuousOn f K := by
        refine continuousOn_id.prodMk (continuousOn_pi.2 fun k ↦ ?_)
        have htu : TendstoUniformlyOn (fun (m : ℕ) (ν : ProbabilityMeasure S) ↦
            ∫ y, W_m k m y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)))
            (fun ν ↦ ∫ y, W k y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S))) atTop K := by
          rw [Metric.tendstoUniformlyOn_iff]
          intro δ hδ
          obtain ⟨M, hM⟩ := hunif c hc δ hδ
          exact eventually_atTop.2 ⟨M, fun m hm ν hν ↦
            by simpa only [Real.dist_eq, abs_sub_comm] using hM m hm ν hν k⟩
        exact htu.continuousOn (Eventually.of_forall fun m ↦
          (continuous_integral_pi_bcf k.1 (W_m k m)).continuousOn).frequently
      have himg : {p : ProbabilityMeasure S × (Finset.Icc 2 N → ℝ) | jointUStatRate α W p ≤ c} =
          f '' K := by
        ext ⟨ν, z⟩
        simp only [mem_ofPred_eq, mem_image, K]
        constructor
        · intro hle
          by_cases hz : ∀ k, z k = ∫ y, W k y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S))
          · exact ⟨ν, by simpa [jointUStatRate_of_eq α W hz] using hle,
              Prod.ext rfl (funext hz).symm⟩
          · rw [jointUStatRate_of_ne α W hz] at hle; exact absurd (top_le_iff.1 hle) hc
        · rintro ⟨ν', hν', hEq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          rwa [jointUStatRate_of_eq α W (fun _ ↦ rfl)]
      rw [himg]
      exact hK_comp.image_of_continuousOn hf_cont
    refine ⟨lowerSemicontinuous_iff_isClosed_preimage.2 fun c ↦ ?_, hsub_compact⟩
    rcases eq_or_ne c ∞ with rfl | hc
    · simp
    · exact (hsub_compact c hc).isClosed
  let : PseudoMetricSpace S := TopologicalSpace.pseudoMetrizableSpacePseudoMetric S
  let : MeasurableSpace (LevyProkhorov (ProbabilityMeasure S)) :=
    borel (LevyProkhorov (ProbabilityMeasure S))
  have : BorelSpace (LevyProkhorov (ProbabilityMeasure S)) := ⟨rfl⟩
  have : SecondCountableTopology (LevyProkhorov (ProbabilityMeasure S)) :=
    (LevyProkhorov.probabilityMeasureHomeomorph (Ω := S)).symm.isEmbedding.secondCountableTopology
  let φ : ProbabilityMeasure S × (Finset.Icc 2 N → ℝ) ≃ₜ
      LevyProkhorov (ProbabilityMeasure S) × (Finset.Icc 2 N → ℝ) :=
    (LevyProkhorov.probabilityMeasureHomeomorph (Ω := S)).prodCongr (Homeomorph.refl _)
  have hε_lim : Tendsto (gibbsSpeed N) atTop (𝓝 0) := tendsto_gibbsSpeed_zero N
  have hε_pos : ∀ᶠ n in atTop, 0 < gibbsSpeed N n :=
    Eventually.of_forall fun n ↦ gibbsSpeed_pos (by omega) n
  let Y : (n : {n : ℕ // N ≤ n}) → (Fin n.1 → S) →
      LevyProkhorov (ProbabilityMeasure S) × (Finset.Icc 2 N → ℝ) := fun n x ↦
    let : NeZero n.1 := ⟨by have := n.2; omega⟩
    φ (jointEmpiricalUStatMap N W n x)
  let Z : ℕ → (n : {n : ℕ // N ≤ n}) → (Fin n.1 → S) →
      LevyProkhorov (ProbabilityMeasure S) × (Finset.Icc 2 N → ℝ) := fun m n x ↦
    let : NeZero n.1 := ⟨by have := n.2; omega⟩
    φ (f_m m (empiricalMeasureOfFintype x))
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦ by
    let : NeZero n.1 := ⟨by have := n.2; omega⟩
    exact φ.continuous.measurable.comp (measurable_jointEmpiricalUStatMap N W hW_meas n)
  have hZ_meas : ∀ m n, Measurable (Z m n) := fun m n ↦ by
    let : NeZero n.1 := ⟨by have := n.2; omega⟩
    exact (φ.continuous.comp (hf_m_cont m)).measurable.comp measurable_empiricalMeasureOfFintype
  let I_m : ℕ → LevyProkhorov (ProbabilityMeasure S) × (Finset.Icc 2 N → ℝ) → ℝ≥0∞ := fun m ↦
    contractedRate (φ ∘ f_m m) (sanovRate α)
  let J : LevyProkhorov (ProbabilityMeasure S) × (Finset.Icc 2 N → ℝ) → ℝ≥0∞ :=
    jointUStatRate α W ∘ φ.symm
  have hI_m_eq : ∀ m ν, I_m m (φ (f_m m ν)) = sanovRate α ν := fun m ν ↦ by
    have hinj : Function.Injective (φ ∘ f_m m) :=
      φ.injective.comp fun _ _ h ↦ (Prod.mk.inj h).1
    rw [show I_m m (φ (f_m m ν)) = contractedRate (φ ∘ f_m m) (sanovRate α) ((φ ∘ f_m m) ν) by rfl,
      contractedRate_apply]
    have hpre : (φ ∘ f_m m) ⁻¹' {(φ ∘ f_m m) ν} = {ν} := by ext τ; exact hinj.eq_iff
    rw [hpre, iInf_singleton]
  have hI_m_finite : ∀ m p c, I_m m p ≤ c → c ≠ ∞ →
      ∃ ν : ProbabilityMeasure S, p = φ (f_m m ν) ∧ sanovRate α ν ≤ c := fun m p c hle hc ↦ by
    have hp_ne : contractedRate (φ ∘ f_m m) (sanovRate α) p ≠ ∞ :=
      ne_top_of_le_ne_top hc hle
    obtain ⟨ν, hν_eq, hν_rate⟩ := (isGoodRateFunction_sanovRate_polish α).exists_eq_contractedRate
      (φ.continuous.comp (hf_m_cont m)) hp_ne
    exact ⟨ν, hν_eq.symm, hν_rate.symm ▸ hle⟩
  have hJ_good : IsGoodRateFunction J :=
    ⟨hI_good.lowerSemicontinuous.comp φ.symm.continuous, fun c hc ↦ by
      have himg : {p | J p ≤ c} = φ '' {q | jointUStatRate α W q ≤ c} := by
        ext p; constructor
        · intro hp; exact ⟨φ.symm p, hp, φ.apply_symm_apply p⟩
        · rintro ⟨q, hq, rfl⟩; simpa [J] using hq
      rw [himg]
      exact (hI_good.isCompact_sublevel c hc).image φ.continuous⟩
  have hLDP_m : ∀ m, HasLDP atTop (gibbsSpeed N)
      (fun n ↦ (Measure.pi fun _ : Fin n.1 ↦ (α : Measure S)).map (Z m n)) (I_m m) := fun m ↦ by
    have hpush := (hasLDP_empiricalMeasure_gibbsSpeed hN α).map
      (isGoodRateFunction_sanovRate_polish α) (φ.continuous.comp (hf_m_cont m))
    refine hasLDP_congr_measure (Eventually.of_forall fun n ↦ ?_) hpush
    let : NeZero n.1 := ⟨by have := n.2; omega⟩
    rw [piEmpiricalLaw_eq_map, Measure.map_map (φ.continuous.comp (hf_m_cont m)).measurable
      measurable_empiricalMeasureOfFintype]
    rfl
  have hgood_approx : IsExpGoodApprox atTop (gibbsSpeed N)
      (fun n : {n : ℕ // N ≤ n} ↦ Measure.pi fun _ : Fin n.1 ↦ (α : Measure S)) Y Z := by
    rw [isExpGoodApprox_iff_forall_lt]
    intro δ hδ B
    have hδ2 : 0 < δ / 2 := half_pos hδ
    have hδ_k : ∀ k : Finset.Icc 2 N, ∀ᶠ m : ℕ in atTop,
        limsup (fun n : {n : ℕ // N ≤ n} ↦ ((gibbsSpeed N n : ℝ) : EReal) *
          ENNReal.log (Measure.pi (fun _ : Fin n.1 ↦ (α : Measure S))
            {x | δ / 2 < |orderedUStatistic (W k) x - orderedUStatistic (W_m k m) x|})) atTop <
          (B : EReal) := fun k ↦
      (EReal.tendsto_nhds_bot_iff_real.1 (hW_m_exp k (δ / 2) hδ2) B).mono fun m hm ↦
        (limsup_subtype_uStat_le α (hkN k) (W k) (W_m k m) (δ / 2)).trans_lt hm
    filter_upwards [(Finset.eventually_all (Finset.univ : Finset (Finset.Icc 2 N))).2
      fun k _ ↦ hδ_k k] with m hm
    have hcov : ∀ᶠ n : {n : ℕ // N ≤ n} in atTop,
        {x : Fin n.1 → S | δ < dist (Y n x) (Z m n x)} ⊆
          ⋃ k : Finset.Icc 2 N, {x : Fin n.1 → S |
            δ / 2 < |orderedUStatistic (W k) x - orderedUStatistic (W_m k m) x|} := by
      have hcard_k : ∀ k : Finset.Icc 2 N, ∀ᶠ n : {n : ℕ // N ≤ n} in atTop,
          2 * (1 - (Fintype.card (Fin k.1 ↪ Fin n.1) : ℝ) / (n.1 ^ k.1 : ℕ)) *
            ‖W_m k m‖ ≤ δ / 2 :=
        fun k ↦ by
          have ht : Tendsto (fun n : {n : ℕ // N ≤ n} ↦
              (Fintype.card (Fin k.1 ↪ Fin n.1) : ℝ) / (n.1 ^ k.1 : ℕ)) atTop (𝓝 1) :=
            (tendsto_card_emb_div_pow k.1).comp (map_val_atTop_subtype N).le
          have h0 : Tendsto (fun n : {n : ℕ // N ≤ n} ↦
              2 * (1 - (Fintype.card (Fin k.1 ↪ Fin n.1) : ℝ) / (n.1 ^ k.1 : ℕ)) * ‖W_m k m‖)
              atTop (𝓝 0) := by
            simpa only [sub_self, mul_zero, zero_mul] using
              ((tendsto_const_nhds (x := (2 : ℝ))).mul
                ((tendsto_const_nhds (x := (1 : ℝ))).sub ht)).mul_const ‖W_m k m‖
          exact (h0.eventually (Iic_mem_nhds hδ2))
      filter_upwards [(Finset.eventually_all (Finset.univ : Finset (Finset.Icc 2 N))).2
        fun k _ ↦ hcard_k k] with n hn x hx
      let : NeZero n.1 := ⟨by have := n.2; omega⟩
      have hdist_eq : dist (Y n x) (Z m n x) =
          dist (fun k : Finset.Icc 2 N ↦ orderedUStatistic (W k) x)
            (fun k : Finset.Icc 2 N ↦ ∫ y, W_m k m y
              ∂(Measure.pi fun _ : Fin k.1 ↦ (empiricalMeasureOfFintype x : Measure S))) := by
        dsimp [Y, Z, φ, jointEmpiricalUStatMap, f_m]
        change max (dist _ _) (dist _ _) = _
        rw [dist_self, max_eq_right dist_nonneg]; rfl
      rw [mem_ofPred_eq, hdist_eq] at hx
      have hx_ex : ∃ k : Finset.Icc 2 N,
          δ < dist (orderedUStatistic (W k) x)
            (∫ y, W_m k m y ∂(Measure.pi fun _ : Fin k.1 ↦
              (empiricalMeasureOfFintype x : Measure S))) := by
        by_contra! hall
        exact hx.not_ge ((dist_pi_le_iff hδ.le).2 hall)
      obtain ⟨k, hk⟩ := hx_ex
      rw [mem_iUnion]
      refine ⟨k, ?_⟩
      have htri := abs_sub_le (orderedUStatistic (W k) x) (orderedUStatistic (W_m k m) x)
        (∫ y, W_m k m y ∂(Measure.pi fun _ : Fin k.1 ↦ (empiricalMeasureOfFintype x : Measure S)))
      have hu := abs_orderedUStatistic_sub_integral_pi_empirical_le x (W_m k m)
      have hn_k := hn k (Finset.mem_univ k)
      rw [Real.dist_eq] at hk
      change δ / 2 < |orderedUStatistic (W k) x - orderedUStatistic (W_m k m) x|
      linarith
    have hmeas_union : ∀ᶠ n : {n : ℕ // N ≤ n} in atTop,
        Measure.pi (fun _ : Fin n.1 ↦ (α : Measure S))
          {x | δ < dist (Y n x) (Z m n x)} ≤
          ∑ k : Finset.Icc 2 N, Measure.pi (fun _ : Fin n.1 ↦ (α : Measure S))
            {x | δ / 2 < |orderedUStatistic (W k) x - orderedUStatistic (W_m k m) x|} :=
      hcov.mono fun n hn ↦ by
        have hU : (⋃ k : Finset.Icc 2 N, {x : Fin n.1 → S |
            δ / 2 < |orderedUStatistic (W k) x - orderedUStatistic (W_m k m) x|}) =
            ⋃ k ∈ (Finset.univ : Finset (Finset.Icc 2 N)), {x : Fin n.1 → S |
              δ / 2 < |orderedUStatistic (W k) x - orderedUStatistic (W_m k m) x|} := by simp
        exact (measure_mono (hn.trans_eq hU)).trans (measure_biUnion_finset_le _ _)
    have hlim_sum : limsup (fun n : {n : ℕ // N ≤ n} ↦ ((gibbsSpeed N n : ℝ) : EReal) *
          ENNReal.log (Measure.pi (fun _ : Fin n.1 ↦ (α : Measure S))
            {x | δ < dist (Y n x) (Z m n x)})) atTop ≤
        Finset.univ.sup (fun k : Finset.Icc 2 N ↦
          limsup (fun n : {n : ℕ // N ≤ n} ↦ ((gibbsSpeed N n : ℝ) : EReal) *
            ENNReal.log (Measure.pi (fun _ : Fin n.1 ↦ (α : Measure S))
              {x | δ / 2 < |orderedUStatistic (W k) x -
                orderedUStatistic (W_m k m) x|})) atTop) := by
      refine (limsup_le_limsup (hmeas_union.mono fun n hn ↦ mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone hn) (EReal.coe_nonneg.2 (gibbsSpeed N n).coe_nonneg))).trans_eq ?_
      exact limsup_mul_log_finset_sum_of_nonempty hε_lim hIcc_ne _
    exact hlim_sum.trans_lt
      ((Finset.sup_lt_iff (EReal.bot_lt_coe B)).2 fun k hk ↦ hm k hk)
  have hexp_rate : expGoodApproxRate I_m = J := by
    ext p
    have hle : expGoodApproxRate I_m p ≤ J p := by
      rcases eq_or_ne (J p) ∞ with htop | hfin
      · simp [htop]
      obtain ⟨⟨ν₀, z₀⟩, hp_eq⟩ := φ.surjective p
      have hp_eq' : p = φ (ν₀, z₀) := hp_eq.symm
      have hj_eq : jointUStatRate α W (ν₀, z₀) = J p := by simp [J, hp_eq']
      by_cases hz : ∀ k, z₀ k = ∫ y, W k y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν₀ : Measure S))
      · rw [jointUStatRate_of_eq α W hz] at hj_eq
        have hsan : sanovRate α ν₀ ≠ ∞ := hj_eq ▸ hfin
        rw [expGoodApproxRate_apply]
        refine iSup₂_le fun δ hδ ↦ ?_
        have hm_tend : ∀ᶠ m : ℕ in atTop, φ (f_m m ν₀) ∈ Metric.ball p δ := by
          have hp_f : p = φ (ν₀, fun k ↦ ∫ y, W k y
              ∂(Measure.pi fun _ : Fin k.1 ↦ (ν₀ : Measure S))) :=
            hp_eq'.trans (congrArg φ (Prod.ext rfl (funext hz)))
          have hcont : ContinuousAt (fun z : Finset.Icc 2 N → ℝ ↦
              φ (ν₀, z)) (fun k ↦ ∫ y, W k y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν₀ : Measure S))) :=
            (φ.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
          have htend_z : Tendsto (fun m : ℕ ↦ fun k : Finset.Icc 2 N ↦
              ∫ y, W_m k m y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν₀ : Measure S))) atTop
              (𝓝 fun k ↦ ∫ y, W k y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν₀ : Measure S))) := by
            rw [tendsto_pi_nhds]; intro k
            rw [Metric.tendsto_atTop]; intro ε hε
            obtain ⟨M, hM⟩ := hunif (sanovRate α ν₀) hsan ε hε
            exact ⟨M, fun m hm ↦ by simpa only [Real.dist_eq] using hM m hm ν₀ le_rfl k⟩
          have hball : Metric.ball p δ ∈ 𝓝 (φ (ν₀, fun k ↦ ∫ y, W k y
              ∂(Measure.pi fun _ : Fin k.1 ↦ (ν₀ : Measure S)))) := by
            rw [← hp_f]; exact Metric.ball_mem_nhds p hδ
          exact (hcont.tendsto.comp htend_z).eventually hball
        refine (liminf_le_of_frequently_le' ?_).trans_eq hj_eq
        exact (hm_tend.frequently).mono fun m hm ↦ (biInf_le (I_m m) hm).trans_eq (hI_m_eq m ν₀)
      · rw [jointUStatRate_of_ne α W hz] at hj_eq; exact absurd hj_eq.symm hfin
    have hge : J p ≤ expGoodApproxRate I_m p := by
      refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.isOpen_iff.1
        (hJ_good.lowerSemicontinuous.isOpen_preimage r) p hr
      set δ : ℝ := δ₀ / 2
      have hδ_pos : 0 < δ := half_pos hδ₀_pos
      obtain ⟨M, hM⟩ := hunif r (lt_top_iff_ne_top.1 (hr.trans_le le_top)) δ hδ_pos
      rw [expGoodApproxRate_apply]
      refine le_iSup₂_of_le δ hδ_pos ?_
      refine le_liminf_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨M, fun m hm ↦ ?_⟩)
      refine le_iInf₂ fun y hy ↦ ?_
      by_contra! hy_lt
      obtain ⟨ν, rfl, hν⟩ := hI_m_finite m y r hy_lt.le (lt_top_iff_ne_top.1 (hr.trans_le le_top))
      have hdist_f : dist (φ (f_m m ν)) (φ (f ν)) < δ := by
        have hdeq : dist (φ (f_m m ν)) (φ (f ν)) =
            dist (fun k : Finset.Icc 2 N ↦
                ∫ y, W_m k m y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)))
              (fun k : Finset.Icc 2 N ↦
                ∫ y, W k y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S))) := by
          dsimp [φ, f_m, f]
          change max (dist _ _) (dist _ _) = _
          rw [dist_self, max_eq_right dist_nonneg]; rfl
        rw [hdeq, dist_pi_lt_iff hδ_pos]
        exact fun k ↦ by simpa only [Real.dist_eq] using hM m hm ν hν k
      have hf_ball : φ (f ν) ∈ Metric.ball p δ₀ := by
        rw [Metric.mem_ball] at hy ⊢
        have htri : dist (φ (f ν)) p ≤ dist (φ (f ν)) (φ (f_m m ν)) + dist (φ (f_m m ν)) p :=
          dist_triangle _ _ _
        rw [dist_comm (φ (f ν)) (φ (f_m m ν))] at htri
        dsimp only [δ] at hdist_f hy
        linarith
      have hJ_lt := hδ₀ hf_ball
      have hJ_le : J (φ (f ν)) ≤ r := by
        dsimp only [J, Function.comp_apply, f]
        rw [φ.symm_apply_apply, jointUStatRate_of_eq α W (fun _ ↦ rfl)]
        exact hν
      exact not_lt_of_ge hJ_le hJ_lt
    exact le_antisymm hle hge
  have hdom : ∀ F : Set (LevyProkhorov (ProbabilityMeasure S) × (Finset.Icc 2 N → ℝ)),
      IsClosed F →
        (⨅ p ∈ F, expGoodApproxRate I_m p) ≤ limsup (fun m : ℕ ↦ ⨅ p ∈ F, I_m m p) atTop := by
    intro F hF
    rw [hexp_rate]
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    have ha_top : a ≠ ∞ := lt_top_iff_ne_top.1 (ha.trans_le le_top)
    let K_a := {p : LevyProkhorov (ProbabilityMeasure S) × (Finset.Icc 2 N → ℝ) | J p ≤ a}
    have hK_a : IsCompact K_a := hJ_good.isCompact_sublevel a ha_top
    have hdisj : Disjoint K_a F := Set.disjoint_left.2 fun p hpK hpF ↦
      not_le_of_gt (ha.trans_le (biInf_le J hpF)) hpK
    obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K_a, ∀ y ∈ F, δ ≤ dist x y := by
      rcases K_a.eq_empty_or_nonempty with hKe | hKne
      · exact ⟨1, zero_lt_one, fun x hx ↦ (hKe ▸ hx).elim⟩
      · rcases F.eq_empty_or_nonempty with hFe | hFne
        · exact ⟨1, zero_lt_one, fun _ _ y hy ↦ (hFe ▸ hy).elim⟩
        · obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK_a.exists_isMinOn hKne
            (Metric.continuous_infDist_pt F).continuousOn
          have hx₀_pos : 0 < Metric.infDist x₀ F :=
            (hF.notMem_iff_infDist_pos hFne).1 (fun hx₀F ↦ hdisj.notMem_of_mem_left hx₀K hx₀F)
          exact ⟨Metric.infDist x₀ F, hx₀_pos, fun x hxK y hyF ↦
            (hx₀_min hxK).trans (Metric.infDist_le_dist_of_mem hyF)⟩
    obtain ⟨M, hM⟩ := hunif a ha_top δ hδ_pos
    refine le_limsup_of_frequently_le ((eventually_atTop.2 ⟨M, fun m hm ↦ ?_⟩).frequently)
      (by isBoundedDefault)
    refine le_iInf₂ fun y hyF ↦ ?_
    by_contra! hy_lt
    obtain ⟨ν, rfl, hν⟩ := hI_m_finite m y a hy_lt.le ha_top
    have hdist_f : dist (φ (f ν)) (φ (f_m m ν)) < δ := by
      have hdeq : dist (φ (f ν)) (φ (f_m m ν)) =
          dist (fun k : Finset.Icc 2 N ↦
              ∫ y, W k y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S)))
            (fun k : Finset.Icc 2 N ↦
              ∫ y, W_m k m y ∂(Measure.pi fun _ : Fin k.1 ↦ (ν : Measure S))) := by
        dsimp [φ, f_m, f]
        change max (dist _ _) (dist _ _) = _
        rw [dist_self, max_eq_right dist_nonneg]; rfl
      rw [hdeq, dist_pi_lt_iff hδ_pos]
      exact fun k ↦ by simpa only [Real.dist_eq, abs_sub_comm] using hM m hm ν hν k
    have hf_K : φ (f ν) ∈ K_a := by
      dsimp only [K_a, mem_ofPred_eq, J, Function.comp_apply, f]
      rw [φ.symm_apply_apply, jointUStatRate_of_eq α W (fun _ ↦ rfl)]
      exact hν
    exact not_lt_of_ge (hδ (φ (f ν)) hf_K (φ (f_m m ν)) hyF) hdist_f
  have hLDP_X := hasLDP_of_isExpGoodApprox_of_isGoodRateFunction hε_lim hε_pos hY_meas hZ_meas
    hgood_approx hLDP_m (hexp_rate ▸ hJ_good) hdom
  rw [hexp_rate] at hLDP_X
  have hLDP_map := hLDP_X.map hJ_good φ.symm.continuous
  have hrate_eq : contractedRate φ.symm J = jointUStatRate α W := by
    ext p
    rw [contractedRate_apply, show φ.symm ⁻¹' {p} = {φ p} by ext q; simp [φ.symm_apply_eq],
      iInf_singleton]
    simp [J]
  refine ⟨hI_good, ?_⟩
  rw [hrate_eq] at hLDP_map
  refine hasLDP_congr_measure (Eventually.of_forall fun n ↦ ?_) hLDP_map
  let : NeZero n.1 := ⟨by have := n.2; omega⟩
  rw [jointEmpiricalUStatLaw_eq_map, Measure.map_map φ.symm.continuous.measurable (hY_meas n)]
  congr 1

/-- `ℕ`-indexed form of `hasLDP_jointEmpiricalUStat` at speed `natInvSpeed`. -/
theorem hasLDP_jointEmpiricalUStat_natInvSpeed {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (α : ProbabilityMeasure S) {N : ℕ} (hN : 2 ≤ N)
    (W : (k : Finset.Icc 2 N) → (Fin k.1 → S) → ℝ)
    (hW_meas : ∀ k : Finset.Icc 2 N, Measurable (W k))
    (hexp : ∀ (k : Finset.Icc 2 N) (lam : ℝ), 0 < lam →
      ∫⁻ y : Fin k.1 → S, ENNReal.ofReal (Real.exp (lam * |W k y|))
        ∂(Measure.pi fun _ : Fin k.1 ↦ (α : Measure S)) < ∞) :
    IsGoodRateFunction (jointUStatRate α W) ∧
      HasLDP atTop natInvSpeed (fun n : ℕ ↦
        if hn : 0 < n then let : NeZero n := ⟨hn.ne'⟩
          (Measure.pi fun _ : Fin n ↦ (α : Measure S)).map
            (fun x : Fin n → S ↦ (empiricalMeasureOfFintype x, fun k ↦ orderedUStatistic (W k) x))
        else 0) (jointUStatRate α W) := by
  obtain ⟨hgood, hldp⟩ := hasLDP_jointEmpiricalUStat α hN W hW_meas hexp
  refine ⟨hgood, ?_⟩
  rw [← hasLDP_gibbsSpeed_iff_natInvSpeed]
  · exact hldp
  · intro n hn
    have hpos : 0 < n := (by omega : 0 < N).trans_le hn
    let : NeZero n := ⟨hpos.ne'⟩
    simp [jointEmpiricalUStatLaw, hpos]; rfl

end Lemma37

end Papers.arxiv_1804_02071
