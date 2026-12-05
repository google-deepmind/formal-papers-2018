module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Improved results on the
   oscillation of the modulus of the Rudin-Shapiro polynomials on the unit circle",
   arXiv:1802.02906, https://arxiv.org/abs/1802.02906, DOI: https://doi.org/10.1090/proc/14490.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Polynomial.Flat

import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-!
# Unit-Circle $L^q$-Means, Guarded Mahler Measure, and Jensen's Product Formula

This module formalizes the unit-circle $L^q$-mean, supremum mean, guarded Mahler measure, and
Jensen product-formula preliminaries of Section 1 (`main.tex`, lines 60–77) of Tamás Erdélyi,
*Improved results on the oscillation of the modulus of the Rudin-Shapiro polynomials on the unit
circle* (`arXiv:1802.02906`), proved from standard Lean axioms:
- **Lines 61–62**: open unit disk $D$ (`Metric.ball (0 : ℂ) 1`), unit circle $\partial D$
  (`Metric.sphere (0 : ℂ) 1`), and $[0, 2\pi] \twoheadrightarrow \partial D$
  (`image_exp_Icc_two_pi`).
- **Lines 63–69**: `circleLqMean` ($M_q(f)$), extended-Lebesgue-guarded `circleMahlerMeasure`
  ($M_0(f)$), `circleMahlerMeasure_eq_exp_integral_of_lint_lt_top`,
  `circleMahlerMeasure_eq_exp_integral`, and polynomial evaluation bridges.
- **Lines 70–71**: `circleSupMean` ($M_\infty(f)$), `isGreatest_circleSupMean`,
  $M_q(f) \le M_\infty(f)$, and $\lim_{q \to \infty} M_q(f) = M_\infty(f)$ for continuous $f$.
- **Lines 72–76**: Jensen's product formula (`mahlerMeasure_eq_prod_roots_Icc`,
  `circleMahlerMeasure_eq_prod_roots_Icc`, `mahlerMeasure_eq_prod_roots`,
  `circleMahlerMeasure_eq_prod_roots`).
-/

public section

namespace Papers.arxiv_1802_02906

open MeasureTheory Polynomial Set
open scoped ENNReal Real

/-! ### Unit Disk, Unit Circle, and Exponential Parametrization -/

private noncomputable abbrev expCircle (t : ℝ) : ℂ := Complex.exp (Complex.I * t)
private noncomputable abbrev circleMeas : Measure ℝ := volume.restrict (Ioc 0 (2 * π))

private lemma circleMap_zero_one_eq_exp (t : ℝ) : circleMap 0 1 t = expCircle t := by
  simp [expCircle, circleMap, mul_comm]
private lemma exp_I_mul_mem_sphere (t : ℝ) : expCircle t ∈ Metric.sphere (0 : ℂ) 1 :=
  circleMap_zero_one_eq_exp t ▸ circleMap_mem_sphere 0 zero_le_one t
private lemma continuous_exp_I_mul : Continuous expCircle :=
  (continuous_circleMap 0 1).congr circleMap_zero_one_eq_exp

/-- The open unit disk $\{z \in \mathbb{C} : |z| < 1\}$ coincides with `Metric.ball (0 : ℂ) 1`. -/
theorem setOf_norm_lt_one_eq_ball : {z : ℂ | ‖z‖ < 1} = Metric.ball (0 : ℂ) 1 := by ext; simp

/-- The unit circle $\{z \in \mathbb{C} : |z| = 1\}$ coincides with `Metric.sphere (0 : ℂ) 1`. -/
theorem setOf_norm_eq_one_eq_sphere : {z : ℂ | ‖z‖ = 1} = Metric.sphere (0 : ℂ) 1 := by ext; simp

/-- The exponential map $t \mapsto e^{it}$ maps $[0, 2\pi]$ surjectively onto the unit circle. -/
theorem image_exp_Icc_two_pi :
    (fun t : ℝ ↦ Complex.exp (Complex.I * t)) '' Icc 0 (2 * π) = Metric.sphere (0 : ℂ) 1 := by
  refine Subset.antisymm (by rintro _ ⟨t, _, rfl⟩; exact exp_I_mul_mem_sphere t) fun z hz ↦ ?_
  have hz_norm : ‖z‖ = 1 := by simpa using hz
  have hexp_arg : Complex.exp (z.arg * Complex.I) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z; rwa [hz_norm, Complex.ofReal_one, one_mul] at h
  have harg_mem := Complex.arg_mem_Ioc z
  by_cases harg : 0 ≤ z.arg
  · exact ⟨z.arg, ⟨harg, harg_mem.2.trans (by linarith [Real.pi_pos])⟩,
      by simpa [mul_comm] using hexp_arg⟩
  · refine ⟨z.arg + 2 * π, ⟨by linarith [harg_mem.1], by linarith⟩, ?_⟩
    calc Complex.exp (Complex.I * ↑(z.arg + 2 * π))
        = Complex.exp (↑z.arg * Complex.I) * Complex.exp (2 * ↑π * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
      _ = z := by rw [hexp_arg, Complex.exp_two_pi_mul_I, mul_one]

/-! ### Unit-Circle $L^q$-Means ($M_q(f)$) -/

/-- The unit-circle $L^q$-mean $M_q(f)$ of a function $f : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def circleLqMean (q : ℝ) (f : ℂ → ℂ) : ℝ :=
  ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), ‖f (Complex.exp (Complex.I * t))‖ ^ q) ^ q⁻¹

/-- Explicit interval-integral formula for `circleLqMean`. -/
theorem circleLqMean_def (q : ℝ) (f : ℂ → ℂ) : circleLqMean q f =
    ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), ‖f (Complex.exp (Complex.I * t))‖ ^ q) ^ q⁻¹ := by rfl

/-- Representation of `circleLqMean` via `Real.circleAverage` on the unit circle. -/
theorem circleLqMean_eq_circleAverage (q : ℝ) (f : ℂ → ℂ) :
    circleLqMean q f = (Real.circleAverage (fun z ↦ ‖f z‖ ^ q) 0 1) ^ q⁻¹ := by
  rw [circleLqMean_def, Real.circleAverage_def, smul_eq_mul]; simp only [circleMap_zero_one_eq_exp]

/-- The unit-circle $L^q$-mean is always nonnegative. -/
theorem circleLqMean_nonneg (q : ℝ) (f : ℂ → ℂ) : 0 ≤ circleLqMean q f :=
  circleLqMean_eq_circleAverage q f ▸ Real.rpow_nonneg
    (Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q) q⁻¹

/-- For polynomial evaluation $z \mapsto p(z)$, `circleLqMean q` agrees with `p.circleLpNorm q`. -/
@[simp] theorem circleLqMean_polynomial_eval (p : ℂ[X]) (q : ℝ) :
    circleLqMean q (fun z ↦ p.eval z) = p.circleLpNorm q := by
  rw [circleLqMean_eq_circleAverage, Polynomial.circleLpNorm_def]

/-! ### Unit-Circle Supremum Mean ($M_\infty(f)$) and $q \to \infty$ Limit -/

/-- The unit-circle supremum $M_\infty(f) = \sup_{t \in [0, 2\pi]} |f(e^{it})|$. -/
noncomputable def circleSupMean (f : ℂ → ℂ) : ℝ :=
  sSup ((fun t : ℝ ↦ ‖f (Complex.exp (Complex.I * t))‖) '' Icc 0 (2 * π))

/-- Explicit supremum formula for `circleSupMean` over $[0, 2\pi]$. -/
theorem circleSupMean_def (f : ℂ → ℂ) : circleSupMean f =
    sSup ((fun t : ℝ ↦ ‖f (Complex.exp (Complex.I * t))‖) '' Icc 0 (2 * π)) := by rfl

/-- `circleSupMean f` agrees with the supremum of $|f(z)|$ over the unit circle $|z| = 1$. -/
theorem circleSupMean_eq_sSup_sphere (f : ℂ → ℂ) :
    circleSupMean f = sSup ((fun z : ℂ ↦ ‖f z‖) '' Metric.sphere 0 1) := by
  rw [circleSupMean_def, ← image_exp_Icc_two_pi, image_image]

/-- The unit-circle supremum `circleSupMean f` is always nonnegative. -/
theorem circleSupMean_nonneg (f : ℂ → ℂ) : 0 ≤ circleSupMean f := by
  rw [circleSupMean_def]; exact Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; exact norm_nonneg _)

/-- For polynomial evaluation $z \mapsto p(z)$, `circleSupMean` agrees with `p.circleSupNorm`. -/
@[simp] theorem circleSupMean_polynomial_eval (p : ℂ[X]) :
    circleSupMean (fun z ↦ p.eval z) = p.circleSupNorm := by
  rw [circleSupMean_eq_sSup_sphere, Polynomial.circleSupNorm_def]

/-- When $f$ is continuous on the unit circle, $M_\infty(f)$ is attained as a maximum on
$[0, 2\pi]$. -/
theorem isGreatest_circleSupMean {f : ℂ → ℂ} (hf : ContinuousOn f (Metric.sphere (0 : ℂ) 1)) :
    IsGreatest ((fun t : ℝ ↦ ‖f (Complex.exp (Complex.I * t))‖) '' Icc 0 (2 * π))
      (circleSupMean f) := by
  have hK : IsCompact ((fun t : ℝ ↦ ‖f (expCircle t)‖) '' Icc 0 (2 * π)) :=
    isCompact_Icc.image (hf.comp_continuous continuous_exp_I_mul exp_I_mul_mem_sphere).norm
  rw [circleSupMean_def]
  exact ⟨hK.sSup_mem ((nonempty_Icc.mpr Real.two_pi_pos.le).image _),
    fun _ hx ↦ le_csSup hK.bddAbove hx⟩

/-- For every function $f$ continuous on the unit circle and $q > 0$, $M_q(f) \le M_\infty(f)$. -/
theorem circleLqMean_le_circleSupMean {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) 1)) {q : ℝ} (hq : 0 < q) :
    circleLqMean q f ≤ circleSupMean f := by
  have hgreat := isGreatest_circleSupMean hf
  have hint_q : CircleIntegrable (fun z : ℂ ↦ ‖f z‖ ^ q) 0 1 :=
    (circleIntegrable_def _ 0 1).mpr (((Real.continuous_rpow_const hq.le).comp
      (hf.comp_continuous (continuous_circleMap 0 1)
        (circleMap_mem_sphere 0 zero_le_one)).norm).intervalIntegrable 0 (2 * π))
  have havg : Real.circleAverage (fun z ↦ ‖f z‖ ^ q) 0 1 ≤ (circleSupMean f) ^ q := by
    refine Real.circleAverage_mono_on_of_le_circle hint_q fun z hz ↦ ?_
    rw [abs_one, ← image_exp_Icc_two_pi] at hz; rcases hz with ⟨t, ht, rfl⟩
    exact Real.rpow_le_rpow (norm_nonneg _) (hgreat.2 ⟨t, ht, rfl⟩) hq.le
  rw [circleLqMean_eq_circleAverage, ← Real.rpow_rpow_inv (circleSupMean_nonneg f) hq.ne']
  exact Real.rpow_le_rpow
    (Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
    havg (inv_nonneg.mpr hq.le)

/-- For every function $f$ continuous on the unit circle,
$\lim_{q \to \infty} M_q(f) = M_\infty(f)$. -/
theorem tendsto_circleLqMean_atTop_circleSupMean {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) 1)) :
    Filter.Tendsto (fun q : ℝ ↦ circleLqMean q f) Filter.atTop (nhds (circleSupMean f)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases ha0 : a < 0
    · exact Filter.Eventually.of_forall fun q ↦ ha0.trans_le (circleLqMean_nonneg q f)
    · push Not at ha0
      set m : ℝ := (a + circleSupMean f) / 2
      have ham : a < m := by dsimp only [m]; linarith
      have hm_pos : 0 < m := lt_of_le_of_lt ha0 ham
      obtain ⟨⟨t₀, _, ht₀_eq⟩, _⟩ := isGreatest_circleSupMean hf
      let g : ℝ → ℝ := fun θ ↦ ‖f (circleMap 0 1 (θ + t₀))‖
      have hg_cont : Continuous g :=
        (hf.comp_continuous ((continuous_circleMap 0 1).comp (continuous_id.add continuous_const))
          (fun θ ↦ circleMap_mem_sphere 0 zero_le_one (θ + t₀))).norm
      have hg0 : m < g 0 := by
        dsimp only [g, m]; rw [zero_add, circleMap_zero_one_eq_exp]; dsimp only at ht₀_eq; linarith
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuousAt_iff.mp hg_cont.continuousAt (g 0 - m) (sub_pos.mpr hg0)
      set δ' : ℝ := min (δ / 2) (2 * π)
      have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) Real.two_pi_pos
      have hg_ge : ∀ θ ∈ Icc (0 : ℝ) δ', m ≤ g θ := fun θ hθ ↦ by
        have hlt := hδ (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ.1]
          exact hθ.2.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)))
        rw [Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).1]
      have hlb : ∀ q : ℝ, 0 < q → (δ' / (2 * π)) ^ q⁻¹ * m ≤ circleLqMean q f := fun q hq ↦ by
        have hgq_cont : Continuous fun θ : ℝ ↦ g θ ^ q :=
          (Real.continuous_rpow_const hq.le).comp hg_cont
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals
          (hgq_cont.intervalIntegrable (μ := volume) 0 δ')
          (hgq_cont.intervalIntegrable (μ := volume) δ' (2 * π))).symm
        have hint_tail : 0 ≤ ∫ θ in δ'..(2 * π), g θ ^ q :=
          intervalIntegral.integral_nonneg (min_le_right _ _) fun _ _ ↦
            Real.rpow_nonneg (norm_nonneg _) q
        have hint_arc : δ' * m ^ q ≤ ∫ θ in (0 : ℝ)..δ', g θ ^ q := by
          simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
            intervalIntegral.integral_mono_on hδ'_pos.le (intervalIntegrable_const (c := m ^ q))
              (hgq_cont.intervalIntegrable (μ := volume) 0 δ') fun θ hθ ↦
                Real.rpow_le_rpow hm_pos.le (hg_ge θ hθ) hq.le
        have havg : (δ' / (2 * π)) * m ^ q ≤ Real.circleAverage (fun z ↦ ‖f z‖ ^ q) 0 1 := by
          rw [Real.circleAverage_eq_integral_add t₀, smul_eq_mul, div_mul_eq_mul_div,
            div_eq_inv_mul, mul_comm ((2 * π)⁻¹), mul_comm (δ' * m ^ q), hsplit]
          exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr Real.two_pi_pos.le)
        have hratio_nn : 0 ≤ δ' / (2 * π) := div_nonneg hδ'_pos.le Real.two_pi_pos.le
        rw [circleLqMean_eq_circleAverage, ← Real.rpow_rpow_inv hm_pos.le hq.ne',
          ← Real.mul_rpow hratio_nn (Real.rpow_nonneg hm_pos.le q)]
        exact Real.rpow_le_rpow (mul_nonneg hratio_nn (Real.rpow_nonneg hm_pos.le q))
          havg (inv_nonneg.mpr hq.le)
      have h1 : Filter.Tendsto (fun q : ℝ ↦ (δ' / (2 * π)) ^ q⁻¹) Filter.atTop (nhds 1) := by
        simpa only [Function.comp_def, Real.rpow_zero] using
          ((Real.continuous_const_rpow (div_pos hδ'_pos Real.two_pi_pos).ne').tendsto 0).comp
            tendsto_inv_atTop_zero
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
        (by simpa only [one_mul] using h1.mul_const m :
          Filter.Tendsto _ Filter.atTop (nhds m)).eventually (lt_mem_nhds ham)] with q hq hq_gt
      exact hq_gt.trans_le (hlb q hq)
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with q hq
    exact (circleLqMean_le_circleSupMean hf hq).trans_lt hb

/-- For every complex polynomial $p \in \mathbb{C}[X]$,
$\lim_{q \to \infty} M_q(p) = M_\infty(p)$. -/
theorem tendsto_circleLpNorm_atTop_circleSupNorm (p : ℂ[X]) :
    Filter.Tendsto (fun q : ℝ ↦ p.circleLpNorm q) Filter.atTop (nhds p.circleSupNorm) := by
  simpa only [circleLqMean_polynomial_eval, circleSupMean_polynomial_eval] using
    tendsto_circleLqMean_atTop_circleSupMean p.continuous.continuousOn

/-! ### Guarded Mahler Measure ($M_0(f)$) -/

/-- Extended-real normalized Lebesgue integral of $\log^+ |f(e^{it})|$ over $(0, 2\pi]$. -/
noncomputable def posLogLint (f : ℂ → ℂ) : ℝ≥0∞ := (ENNReal.ofReal (2 * π))⁻¹ *
  ∫⁻ t in Ioc (0 : ℝ) (2 * π), ENNReal.ofReal (Real.posLog ‖f (Complex.exp (Complex.I * t))‖)

/-- Explicit formula for `posLogLint`. -/
theorem posLogLint_def (f : ℂ → ℂ) : posLogLint f = (ENNReal.ofReal (2 * π))⁻¹ *
    ∫⁻ t in Ioc (0 : ℝ) (2 * π),
      ENNReal.ofReal (Real.posLog ‖f (Complex.exp (Complex.I * t))‖) := by rfl

/-- Extended-real normalized Lebesgue integral of $\log^- |f(e^{it})|$ over $(0, 2\pi]$, assigning
$+\infty$ at points where $f(e^{it}) = 0$. -/
noncomputable def negLogLint (f : ℂ → ℂ) : ℝ≥0∞ := (ENNReal.ofReal (2 * π))⁻¹ *
  ∫⁻ t in Ioc (0 : ℝ) (2 * π), if f (Complex.exp (Complex.I * t)) = 0 then ⊤
    else ENNReal.ofReal (Real.posLog ‖f (Complex.exp (Complex.I * t))‖⁻¹)

/-- Explicit formula for `negLogLint`. -/
theorem negLogLint_def (f : ℂ → ℂ) : negLogLint f = (ENNReal.ofReal (2 * π))⁻¹ *
    ∫⁻ t in Ioc (0 : ℝ) (2 * π), if f (Complex.exp (Complex.I * t)) = 0 then ⊤
      else ENNReal.ofReal (Real.posLog ‖f (Complex.exp (Complex.I * t))‖⁻¹) := by rfl

/-- The Mahler measure $M_0(f) = \exp\left(\frac{1}{2\pi}\int_0^{2\pi} \log|f(e^{it})|\,dt\right)$
of $f : \mathbb{C} \to \mathbb{C}$, guarded by extended-real logarithmic Lebesgue integrals so
$M_0(f) = 0$ whenever $f(e^{it}) = 0$ on a positive-measure set or $\int \log^-|f| = +\infty$. -/
noncomputable def circleMahlerMeasure (f : ℂ → ℂ) : ℝ :=
  if posLogLint f < ⊤ ∧ negLogLint f < ⊤ then
    Real.exp ((posLogLint f).toReal - (negLogLint f).toReal) else 0

/-- Explicit guarded formula for `circleMahlerMeasure`. -/
theorem circleMahlerMeasure_def (f : ℂ → ℂ) : circleMahlerMeasure f =
    if posLogLint f < ⊤ ∧ negLogLint f < ⊤ then
      Real.exp ((posLogLint f).toReal - (negLogLint f).toReal) else 0 := by rfl

/-- The unit-circle Mahler measure is always nonnegative. -/
theorem circleMahlerMeasure_nonneg (f : ℂ → ℂ) : 0 ≤ circleMahlerMeasure f := by
  rw [circleMahlerMeasure_def]; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]

private lemma ofReal_two_pi_ne_zero : ENNReal.ofReal (2 * π) ≠ 0 := by simp [Real.pi_pos]
private lemma inv_ofReal_two_pi_ne_zero : (ENNReal.ofReal (2 * π))⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
private lemma inv_ofReal_two_pi_ne_top : (ENNReal.ofReal (2 * π))⁻¹ ≠ ⊤ :=
  ENNReal.inv_ne_top.mpr ofReal_two_pi_ne_zero
private lemma measurable_posLog_inv : Measurable fun r : ℝ ↦ Real.posLog r⁻¹ :=
  Real.continuous_posLog.measurable.comp measurable_inv
private lemma lt_top_of_inv_two_pi_mul {a : ℝ≥0∞} (h : (ENNReal.ofReal (2 * π))⁻¹ * a < ⊤) :
    a < ⊤ := by
  by_contra ha; rw [not_lt_top_iff] at ha
  exact lt_irrefl ⊤ ((ENNReal.mul_top inv_ofReal_two_pi_ne_zero) ▸ ha ▸ h)

/-- The Mahler measure of the identically zero function is $0$. -/
@[simp] theorem circleMahlerMeasure_zero : circleMahlerMeasure (fun _ ↦ 0) = 0 := by
  have hneg : negLogLint (fun _ ↦ 0) = ⊤ := by
    rw [negLogLint_def]
    simp only [↓reduceIte, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    rw [ENNReal.top_mul ofReal_two_pi_ne_zero, ENNReal.mul_top inv_ofReal_two_pi_ne_zero]
  rw [circleMahlerMeasure_def, hneg]; simp

/-- When `posLogLint f < ⊤` and `negLogLint f < ⊤` for an a.e.-strongly-measurable circle
function $f$, $f(e^{it})$ is a.e. nonzero on $(0, 2\pi]$, $\log|f(e^{it})|$ is integrable on
$(0, 2\pi]$, and `circleMahlerMeasure f` equals
$\exp\left(\frac{1}{2\pi} \int_0^{2\pi} \log|f(e^{it})|\,dt\right)$. -/
theorem circleMahlerMeasure_eq_exp_integral_of_lint_lt_top {f : ℂ → ℂ}
    (hmeas : AEStronglyMeasurable (fun t : ℝ ↦ f (Complex.exp (Complex.I * t)))
      (volume.restrict (Ioc 0 (2 * π))))
    (hpos : posLogLint f < ⊤) (hneg : negLogLint f < ⊤) :
    (∀ᵐ (t : ℝ) ∂volume.restrict (Ioc 0 (2 * π)), f (Complex.exp (Complex.I * t)) ≠ 0) ∧
      Integrable (fun t : ℝ ↦ Real.log ‖f (Complex.exp (Complex.I * t))‖)
        (volume.restrict (Ioc 0 (2 * π))) ∧
      circleMahlerMeasure f =
        Real.exp ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π),
          Real.log ‖f (Complex.exp (Complex.I * t))‖) := by
  have hpos_lt := lt_top_of_inv_two_pi_mul hpos
  have hneg_lt := lt_top_of_inv_two_pi_mul hneg
  have hker_meas : AEMeasurable (fun t : ℝ ↦ if f (expCircle t) = 0 then (⊤ : ℝ≥0∞)
      else ENNReal.ofReal (Real.posLog ‖f (expCircle t)‖⁻¹)) circleMeas := by
    have hcomp : (fun t : ℝ ↦ if f (expCircle t) = 0 then (⊤ : ℝ≥0∞)
        else ENNReal.ofReal (Real.posLog ‖f (expCircle t)‖⁻¹)) =
        (fun r : ℝ ↦ if r = 0 then ⊤ else ENNReal.ofReal (Real.posLog r⁻¹)) ∘
          fun t : ℝ ↦ ‖f (expCircle t)‖ := by ext t; simp
    rw [hcomp]; exact (Measurable.ite (measurableSet_singleton 0) measurable_const
      (ENNReal.measurable_ofReal.comp measurable_posLog_inv)).comp_aemeasurable
      hmeas.norm.aemeasurable
  have hae_ne : ∀ᵐ (t : ℝ) ∂circleMeas, f (expCircle t) ≠ 0 := by
    filter_upwards [MeasureTheory.ae_lt_top' hker_meas hneg_lt.ne_top] with t ht h0
    simp [h0] at ht
  have hneg_congr : ∫⁻ t, ENNReal.ofReal (Real.posLog ‖f (expCircle t)‖⁻¹) ∂circleMeas =
      ∫⁻ t, (if f (expCircle t) = 0 then (⊤ : ℝ≥0∞)
        else ENNReal.ofReal (Real.posLog ‖f (expCircle t)‖⁻¹)) ∂circleMeas :=
    lintegral_congr_ae (hae_ne.mono fun _ ht ↦ by simp [ht])
  have hu_pos_m := Real.continuous_posLog.comp_aestronglyMeasurable hmeas.norm
  have hu_neg_m :=
    (measurable_posLog_inv.comp_aemeasurable hmeas.norm.aemeasurable).aestronglyMeasurable
  have hu_pos_int : Integrable (fun t : ℝ ↦ Real.posLog ‖f (expCircle t)‖) circleMeas :=
    ⟨hu_pos_m, by simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal Real.posLog_nonneg]
      using hpos_lt⟩
  have hu_neg_int : Integrable (fun t : ℝ ↦ Real.posLog ‖f (expCircle t)‖⁻¹) circleMeas :=
    ⟨hu_neg_m, by rw [HasFiniteIntegral]; simpa only [Real.eNorm_eq_ofReal Real.posLog_nonneg,
      hneg_congr] using hneg_lt⟩
  have hlog_eq : (fun t : ℝ ↦ Real.log ‖f (expCircle t)‖) =
      fun t : ℝ ↦ Real.posLog ‖f (expCircle t)‖ - Real.posLog ‖f (expCircle t)‖⁻¹ := by
    ext; exact Real.posLog_sub_posLog_inv.symm
  refine ⟨hae_ne, hlog_eq ▸ hu_pos_int.sub hu_neg_int, ?_⟩
  rw [circleMahlerMeasure_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨hpos, hneg⟩).elim,
    posLogLint_def, negLogLint_def, ← hneg_congr, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ Real.posLog_nonneg)
      hu_pos_m,
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ Real.posLog_nonneg)
      hu_neg_m,
    ← mul_sub, ← integral_sub hu_pos_int hu_neg_int, ← hlog_eq,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]

/-- When $f(e^{it})$ is a.e. strongly measurable and a.e. nonzero on $(0, 2\pi]$ and
$\log|f(e^{it})|$ is interval-integrable on $[0, 2\pi]$, `circleMahlerMeasure f` equals
$\exp\left(\frac{1}{2\pi} \int_0^{2\pi} \log|f(e^{it})|\,dt\right)$. -/
theorem circleMahlerMeasure_eq_exp_integral {f : ℂ → ℂ}
    (hmeas : AEStronglyMeasurable (fun t : ℝ ↦ f (Complex.exp (Complex.I * t)))
      (volume.restrict (Ioc 0 (2 * π))))
    (hne : ∀ᵐ (t : ℝ) ∂volume.restrict (Ioc 0 (2 * π)), f (Complex.exp (Complex.I * t)) ≠ 0)
    (hint : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖f (Complex.exp (Complex.I * t))‖)
      volume 0 (2 * π)) :
    circleMahlerMeasure f = Real.exp ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π),
      Real.log ‖f (Complex.exp (Complex.I * t))‖) := by
  have habs_lt : ∫⁻ t, ENNReal.ofReal |Real.log ‖f (expCircle t)‖| ∂circleMeas < ⊤ := by
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hint).2
  have hpos : posLogLint f < ⊤ := ENNReal.mul_lt_top inv_ofReal_two_pi_ne_top.lt_top
    ((lintegral_mono (μ := circleMeas) fun t ↦ ENNReal.ofReal_le_ofReal (by
      rw [Real.abs_log_eq_posLog_add_posLog_inv]
      linarith [Real.posLog_nonneg (x := ‖f (expCircle t)‖⁻¹)])).trans_lt habs_lt)
  have hneg : negLogLint f < ⊤ := ENNReal.mul_lt_top inv_ofReal_two_pi_ne_top.lt_top
    ((lintegral_mono_ae (μ := circleMeas) (hne.mono fun t ht ↦ by
      simp only [ht, ↓reduceIte]; exact ENNReal.ofReal_le_ofReal (by
        rw [Real.abs_log_eq_posLog_add_posLog_inv]
        linarith [Real.posLog_nonneg (x := ‖f (expCircle t)‖)]))).trans_lt habs_lt)
  exact (circleMahlerMeasure_eq_exp_integral_of_lint_lt_top hmeas hpos hneg).2.2

private lemma ae_eval_exp_ne_zero {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᵐ t : ℝ ∂circleMeas, p.eval (expCircle t) ≠ 0 := by
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]; refine Set.Finite.measure_zero ?_ _
  simp only [ne_eq, Set.compl_ofPred, Classical.not_imp, Decidable.not_not]
  refine Set.Finite.of_finite_image (f := circleMap 0 1) (p.roots.finite_toSet.subset ?_) ?_
  · rintro z ⟨t, ⟨_, heval⟩, rfl⟩
    exact (Polynomial.mem_roots hp).mpr (circleMap_zero_one_eq_exp t ▸ heval)
  · have hsub : {t | t ∈ Ioc 0 (2 * π) ∧ p.eval (expCircle t) = 0} ⊆ uIoc 0 (2 * π) := by
      rw [uIoc_of_le Real.two_pi_pos.le]; exact fun _ h ↦ h.1
    exact (injOn_circleMap_of_abs_sub_le one_ne_zero (by simp)).mono hsub

/-- For polynomial evaluation $z \mapsto p(z)$, `circleMahlerMeasure` agrees with
`p.mahlerMeasure`. -/
@[simp] theorem circleMahlerMeasure_polynomial_eval (p : ℂ[X]) :
    circleMahlerMeasure (fun z ↦ p.eval z) = p.mahlerMeasure := by
  by_cases hp : p = 0
  · subst hp; simp [Polynomial.mahlerMeasure_zero]
  · have hint : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖p.eval (expCircle t)‖)
        volume 0 (2 * π) := by
      simpa only [circleMap_zero_one_eq_exp] using p.intervalIntegrable_mahlerMeasure
    rw [circleMahlerMeasure_eq_exp_integral
      (p.continuous.comp continuous_exp_I_mul).aestronglyMeasurable (ae_eval_exp_ne_zero hp) hint,
      Polynomial.mahlerMeasure_def_of_ne_zero hp]
    simp only [circleMap_zero_one_eq_exp]

/-! ### Jensen's Product Formula for Factored Complex Polynomials -/

private lemma mahlerMeasure_C_mul_prod_X_sub_C {ι : Type*} (s : Finset ι) (c : ℂ) (z : ι → ℂ) :
    (Polynomial.C c * ∏ j ∈ s, (Polynomial.X - Polynomial.C (z j))).mahlerMeasure =
      ‖c‖ * ∏ j ∈ s, max 1 ‖z j‖ := by
  have hprod : ∀ g : ι → ℂ[X], (∏ j ∈ s, g j).mahlerMeasure = ∏ j ∈ s, (g j).mahlerMeasure := by
    intro g; change (s.val.map g).prod.mahlerMeasure = (s.val.map fun j ↦ (g j).mahlerMeasure).prod
    rw [Polynomial.prod_mahlerMeasure_eq_mahlerMeasure_prod, Multiset.map_map]; rfl
  simp [Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_const, hprod,
    Polynomial.mahlerMeasure_X_sub_C]

/-- **Jensen's product formula** indexed on $\{1, \dots, n\}$: for every factored complex
polynomial $f(z) = c \prod_{j=1}^n (z - z_j)$, $M_0(f) = |c| \prod_{j=1}^n \max\{1, |z_j|\}$. -/
theorem mahlerMeasure_eq_prod_roots_Icc {n : ℕ} {c : ℂ} {z : ℕ → ℂ} {f : ℂ[X]}
    (hf : f = Polynomial.C c * ∏ j ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C (z j))) :
    f.mahlerMeasure = ‖c‖ * ∏ j ∈ Finset.Icc 1 n, max 1 ‖z j‖ :=
  hf ▸ mahlerMeasure_C_mul_prod_X_sub_C (Finset.Icc 1 n) c z

/-- **Jensen's product formula** in circle-mean form `circleMahlerMeasure` indexed on
$\{1, \dots, n\}$. -/
theorem circleMahlerMeasure_eq_prod_roots_Icc {n : ℕ} {c : ℂ} {z : ℕ → ℂ} {f : ℂ[X]}
    (hf : f = Polynomial.C c * ∏ j ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C (z j))) :
    circleMahlerMeasure (fun w ↦ f.eval w) = ‖c‖ * ∏ j ∈ Finset.Icc 1 n, max 1 ‖z j‖ := by
  rw [circleMahlerMeasure_polynomial_eval]; exact mahlerMeasure_eq_prod_roots_Icc hf

/-- **Jensen's product formula** indexed on `Finset.range n`: if
$f(z) = c \prod_{j < n} (z - z_j)$, then $M_0(f) = |c| \prod_{j < n} \max\{1, |z_j|\}$. -/
theorem mahlerMeasure_eq_prod_roots {n : ℕ} {c : ℂ} {z : ℕ → ℂ} {f : ℂ[X]}
    (hf : f = Polynomial.C c * ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (z j))) :
    f.mahlerMeasure = ‖c‖ * ∏ j ∈ Finset.range n, max 1 ‖z j‖ :=
  hf ▸ mahlerMeasure_C_mul_prod_X_sub_C (Finset.range n) c z

/-- **Jensen's product formula** in circle-mean form `circleMahlerMeasure` indexed on
`Finset.range n`. -/
theorem circleMahlerMeasure_eq_prod_roots {n : ℕ} {c : ℂ} {z : ℕ → ℂ} {f : ℂ[X]}
    (hf : f = Polynomial.C c * ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (z j))) :
    circleMahlerMeasure (fun w ↦ f.eval w) = ‖c‖ * ∏ j ∈ Finset.range n, max 1 ‖z j‖ := by
  rw [circleMahlerMeasure_polynomial_eval]; exact mahlerMeasure_eq_prod_roots hf

end Papers.arxiv_1802_02906
