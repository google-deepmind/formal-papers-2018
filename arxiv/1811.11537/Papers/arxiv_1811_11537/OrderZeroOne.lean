module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Yuan, Guozhong Xiu, Bao Shi,
   "Equivalence of the Initialized Riemann-Liouville Derivatives and the Initialized Caputo
   Derivatives", arXiv:1811.11537 (v1), https://arxiv.org/abs/1811.11537v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1811_11537.DiffusiveFubini

/-!
# Equivalence of Initialized Fractional Derivatives for Order Between 0 and 1

Formalizes Section 3 (Eqs. (4)–(19)) of Jian Yuan, Guozhong Xiu, and Bao Shi, *Equivalence of the
Initialized Riemann-Liouville Derivatives and the Initialized Caputo Derivatives*
(`arXiv:1811.11537v1`):

- §3.1 (Eqs. (4)–(9)): frequency-distributed diffusive model and real Laplace transform of the
  initialized Riemann–Liouville derivative ${}_0^{RL} D_t^\alpha f(t)$ for $0 < \alpha < 1$;
- §3.2 (Eqs. (10)–(19)): frequency-distributed diffusive model, real Laplace transform, and
  integration by parts of the initialized Caputo derivative ${}_0^C D_t^\alpha f(t)$, yielding
  equality of Laplace transforms (Eq. (18)), pointwise equivalence for $t > 0$ via Lerch
  uniqueness (Eq. (19)), and the corollary on canonical `MeasureTheory` fractional derivatives.

## Main declarations

- `Papers.arxiv_1811_11537.rl_diffusive_model_order01`
- `Papers.arxiv_1811_11537.rl_laplace_eq7`
- `Papers.arxiv_1811_11537.rl_laplace_eq8`
- `Papers.arxiv_1811_11537.rl_laplace_eq9`
- `Papers.arxiv_1811_11537.caputo_diffusive_model_order01`
- `Papers.arxiv_1811_11537.caputo_laplace_eq12`
- `Papers.arxiv_1811_11537.caputo_laplace_eq13`
- `Papers.arxiv_1811_11537.caputo_laplace_eq14`
- `Papers.arxiv_1811_11537.initState_ibp_order01`
- `Papers.arxiv_1811_11537.caputo_init_integral_eq16`
- `Papers.arxiv_1811_11537.caputo_laplace_eq17`
- `Papers.arxiv_1811_11537.laplace_initializedRLDeriv_eq_caputo_order01`
- `Papers.arxiv_1811_11537.initializedRLDeriv_eq_initializedCaputoDeriv_order01`
- `Papers.arxiv_1811_11537.riemannLiouvilleDeriv_eq_caputoDeriv_composite_order01`
- `Papers.arxiv_1811_11537.initializedRLDeriv_eq_initializedCaputoDeriv_order01_of_contDiff`
- `Papers.arxiv_1811_11537.riemannLiouvilleDeriv_eq_caputoDeriv_composite_order01_of_contDiff`

## Source correspondence

`main.tex` (`arXiv:1811.11537v1`):
- §3.1 Eqs. (4)–(5) (lines 108–117): `rl_diffusive_model_order01`.
- §3.1 Eq. (7) (lines 123–128): `rl_laplace_eq7`.
- §3.1 Eq. (8) (lines 130–135): `rl_laplace_eq8`.
- §3.1 Eq. (9) (lines 139–146): `rl_laplace_eq9`.
- §3.2 Eqs. (10)–(11) (lines 151–161): `caputo_diffusive_model_order01`.
- §3.2 Eq. (12) (line 164): `caputo_laplace_eq12`.
- §3.2 Eq. (13) (lines 167–172): `caputo_laplace_eq13`.
- §3.2 Eq. (14) (lines 174–180): `caputo_laplace_eq14`.
- §3.2 Eq. (15) (lines 183–189): `initState_ibp_order01`.
- §3.2 Eq. (16) (lines 191–196): `caputo_init_integral_eq16`.
- §3.2 Eq. (17) (lines 198–200): `caputo_laplace_eq17`.
- §3.2 Eq. (18) (lines 202–204): `laplace_initializedRLDeriv_eq_caputo_order01`.
- §3.2 Eq. (19) (lines 206–209): `initializedRLDeriv_eq_initializedCaputoDeriv_order01`,
  `riemannLiouvilleDeriv_eq_caputoDeriv_composite_order01`.

## Formalization Notes

In `arXiv:1811.11537v1`, Section 3 contains several minor discrepancies resolved explicitly here
(see `README.md#formalization-notes`):
- Eqs. (4) and (11) (lines 111, 159) print $e^{-\omega\tau}$ in the initial-state integral instead
  of $e^{\omega\tau}$;
- Eq. (11) (line 158) writes $+f(t)$ instead of $+f'(t)$ in the Caputo diffusive ODE (subsequently
  transformed using $f'(t)$ in Eq. (12));
- Eqs. (6), (7), (12), and (13) write $Z_{RL}(\omega, t)$ or $Z_C(\omega, t)$ with $t$ in place of
  the Laplace variable $s$;
- Eq. (15) (lines 183–189) drops the boundary term at $\tau = -a$ and identifies
  $f_{\mathrm{in}}(0) = f(0)$ without stating $f_{\mathrm{in}}(-a) = 0$ and
  $f_{\mathrm{in}}(0) = f(0)$;
- Eq. (16) (line 194) omits the factor $\omega$ in the second integrand (restored in Eq. (17),
  line 199).
-/

public section

open Filter LaplaceTransform MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1811_11537

/-! ### Auxiliary Integrability and Spectral Helpers -/

private lemma continuous_initDiffusiveState0 {a : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-a) 0)) :
    Continuous (fun ω : ℝ ↦ initDiffusiveState0 a g ω) := by
  simpa only [initDiffusiveState_zero] using
    continuous_initDiffusiveState_omega (t := 0) (f := fun _ ↦ 0) ha hg continuous_const

private lemma integrableOn_diffusiveKernel_mul_initDiffusiveState0 {β a : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 ≤ a) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-a) 0)) :
    IntegrableOn (fun ω : ℝ ↦ diffusiveKernel β ω * initDiffusiveState0 a g ω) (Ioi 0) := by
  simpa only [initDiffusiveState_zero] using
    integrableOn_diffusiveKernel_mul_initDiffusiveState (t := 0) (f := fun _ ↦ 0)
      hβ0 hβ1 ha le_rfl hg continuous_const

private lemma integrableOn_diffusiveKernel_mul_initDiffusiveState0_div_add {β a s : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 ≤ a) (hs : 0 < s) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-a) 0)) :
    IntegrableOn
      (fun ω : ℝ ↦ diffusiveKernel β ω * initDiffusiveState0 a g ω / (s + ω)) (Ioi 0) := by
  have hbase := integrableOn_diffusiveKernel_mul_initDiffusiveState0 hβ0 hβ1 ha hg
  have hcont : ContinuousOn
      (fun ω : ℝ ↦ diffusiveKernel β ω * initDiffusiveState0 a g ω / (s + ω)) (Ioi 0) :=
    ((continuousOn_diffusiveKernel β).mul (continuous_initDiffusiveState0 ha hg).continuousOn).div
      (continuousOn_const.add continuousOn_id) fun ω hω ↦ by linarith [mem_Ioi.mp hω]
  refine (hbase.norm.const_mul s⁻¹).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω (hω : 0 < ω)
  have hsω : 0 < s + ω := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hsω, Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hs (by linarith)) (abs_nonneg _)

private lemma integrableOn_omega_mul_diffusiveKernel_mul_initDiffusiveState0_div_add {β a s : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 ≤ a) (hs : 0 < s) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-a) 0)) :
    IntegrableOn
      (fun ω : ℝ ↦ ω * diffusiveKernel β ω * initDiffusiveState0 a g ω / (s + ω)) (Ioi 0) := by
  have hbase := integrableOn_diffusiveKernel_mul_initDiffusiveState0 hβ0 hβ1 ha hg
  have hcont : ContinuousOn
      (fun ω : ℝ ↦ ω * diffusiveKernel β ω * initDiffusiveState0 a g ω / (s + ω)) (Ioi 0) :=
    ((continuousOn_id.mul (continuousOn_diffusiveKernel β)).mul
      (continuous_initDiffusiveState0 ha hg).continuousOn).div
      (continuousOn_const.add continuousOn_id) fun ω hω ↦ by linarith [mem_Ioi.mp hω]
  refine hbase.norm.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω (hω : 0 < ω)
  have hsω : 0 < s + ω := by linarith
  have hfrac : ω / (s + ω) ≤ 1 := (div_le_one hsω).mpr (by linarith)
  have hrew : ω * diffusiveKernel β ω * initDiffusiveState0 a g ω / (s + ω) =
      (ω / (s + ω)) * (diffusiveKernel β ω * initDiffusiveState0 a g ω) := by ring
  rw [hrew, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hω hsω), Real.norm_eq_abs]
  calc (ω / (s + ω)) * |diffusiveKernel β ω * initDiffusiveState0 a g ω|
      ≤ 1 * |diffusiveKernel β ω * initDiffusiveState0 a g ω| :=
        mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
    _ = |diffusiveKernel β ω * initDiffusiveState0 a g ω| := one_mul _

private lemma mul_rpow_neg_one_sub {α s : ℝ} (hs : 0 < s) :
    s * s ^ (-(1 - α)) = s ^ α := by
  calc s * s ^ (-(1 - α))
      = s ^ (1 : ℝ) * s ^ (-(1 - α)) := by rw [Real.rpow_one]
    _ = s ^ (1 + -(1 - α)) := (Real.rpow_add hs 1 (-(1 - α))).symm
    _ = s ^ α := by congr 1; ring

private lemma initializedRLDeriv_eq_diffusive_deriv {α a t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a) (ht : 0 < t)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ 1 f_in) (hf : ContDiff ℝ 1 f)
    (h_left : f_in (-a) = 0) (h_match : f_in 0 = f 0) :
    initializedRLDeriv α a f_in f t =
      ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (1 - α) ω * initDiffusiveState a (deriv f_in) (deriv f) ω t := by
  rw [initializedRLDeriv_def, ← iteratedDeriv_one]
  have h := iteratedDeriv_initializedRLIntegral_eq_diffusive (n := 1) (k := 1) le_rfl
    (β := 1 - α) (by linarith) (by linarith) ha ht hf_in hf
    (fun j hj ↦ by rw [Nat.lt_one_iff.mp hj, iteratedDeriv_zero]; exact h_left)
    (fun j hj ↦ by
      rw [Nat.lt_one_iff.mp hj, iteratedDeriv_zero, iteratedDeriv_zero]; exact h_match)
  simpa only [iteratedDeriv_one] using h

/-! ### Section 3.1: Initialized Riemann–Liouville Derivative ($0 < \alpha < 1$) -/

/-- Frequency-distributed diffusive model for the initialized Riemann–Liouville fractional
derivative of order $0 < \alpha < 1$:
${}_0^{RL} D_t^\alpha f(t) = \frac{\mathrm{d}}{\mathrm{d}t}
\int_0^\infty \mu_{1 - \alpha}(\omega) z_{RL}(\omega, t)\,\mathrm{d}\omega$ for $t > 0$. -/
theorem rl_diffusive_model_order01 {α a t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a) (ht : 0 < t)
    {f_in f : ℝ → ℝ} (hf_in : ContinuousOn f_in (Icc (-a) 0)) (hf : ContinuousOn f (Ici 0)) :
    initializedRLDeriv α a f_in f t =
      deriv (fun u ↦ ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (1 - α) ω * initDiffusiveState a f_in f ω u) t := by
  rw [initializedRLDeriv_def]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact lemma2_init_diffusive_repr_state (by linarith) (by linarith) ha hu
    hf_in (hf.mono Icc_subset_Ici_self)

/-- Laplace transform of the initialized Riemann–Liouville fractional derivative of order
$0 < \alpha < 1$ via the derivative rule and Fubini interchange on the diffusive representation:
$\mathcal{L}\{{}_0^{RL} D_t^\alpha f\}(s) =
s \int_0^\infty \mu_{1 - \alpha}(\omega) Z_{RL}(\omega, s)\,\mathrm{d}\omega -
\int_0^\infty \mu_{1 - \alpha}(\omega) z_{RL}(\omega, 0)\,\mathrm{d}\omega$. -/
theorem rl_laplace_eq7 {α a C c s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a) (hs : max c 0 < s)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ 1 f_in) (hf : ContDiff ℝ 1 f)
    (h_left : f_in (-a) = 0) (h_match : f_in 0 = f 0)
    (hbound : ∀ k ≤ 1, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initializedRLDeriv α a f_in f) s =
      s * (∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (1 - α) ω * realLaplaceTransform (initDiffusiveState a f_in f ω) s) -
      ∫ ω in Ioi (0 : ℝ), diffusiveKernel (1 - α) ω * initDiffusiveState0 a f_in ω := by
  have h_left' : ∀ j < 1, iteratedDeriv j f_in (-a) = 0 := fun j hj ↦ by
    rw [Nat.lt_one_iff.mp hj, iteratedDeriv_zero]; exact h_left
  have h_match' : ∀ j < 1, iteratedDeriv j f_in 0 = iteratedDeriv j f 0 := fun j hj ↦ by
    rw [Nat.lt_one_iff.mp hj, iteratedDeriv_zero, iteratedDeriv_zero]; exact h_match
  have hf_bound : ∀ t ≥ 0, |f t| ≤ C * Real.exp (c * t) := by
    simpa only [iteratedDeriv_zero] using hbound 0 (by norm_num)
  have hf'_bound : ∀ t ≥ 0, |deriv f t| ≤ C * Real.exp (c * t) := by
    simpa only [iteratedDeriv_one] using hbound 1 le_rfl
  have hdiff : ∀ t > 0, DifferentiableAt ℝ (initializedRLIntegral (1 - α) a f_in f) t := by
    intro t ht
    have h := differentiableAt_iteratedDeriv_initializedRLIntegral (n := 1) (k := 0) (by norm_num)
      (β := 1 - α) (by linarith) (by linarith) ha ht hf_in hf h_left' h_match'
    simpa only [iteratedDeriv_zero] using h
  have h0 : Tendsto (initializedRLIntegral (1 - α) a f_in f) (𝓝[>] 0)
      (𝓝 (∫ ω in Ioi (0 : ℝ), diffusiveKernel (1 - α) ω * initDiffusiveState0 a f_in ω)) := by
    have h := tendsto_iteratedDeriv_initializedRLIntegral_zero (n := 1) (k := 0) (by norm_num)
      (β := 1 - α) (by linarith) (by linarith) ha hf_in hf h_left' h_match'
    simpa only [iteratedDeriv_zero, initDiffusiveState_zero] using h
  have hh : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) * initializedRLIntegral (1 - α) a f_in f t) (Ioi 0) := by
    have hbase := integrableOn_exp_neg_mul_diffusiveIntegral (β := 1 - α) (by linarith)
      (by linarith) ha hs hf_in.continuous.continuousOn hf.continuous hf_bound
    refine IntegrableOn.congr_fun hbase (fun t ht ↦ ?_) measurableSet_Ioi
    rw [lemma2_init_diffusive_repr_state (by linarith) (by linarith) ha ht
      hf_in.continuous.continuousOn hf.continuous.continuousOn]
  have hh' : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) * deriv (initializedRLIntegral (1 - α) a f_in f) t)
      (Ioi 0) := by
    have hbase := integrableOn_exp_neg_mul_diffusiveIntegral (β := 1 - α) (by linarith)
      (by linarith) ha hs (hf_in.continuous_deriv le_rfl).continuousOn
      (hf.continuous_deriv le_rfl) hf'_bound
    refine IntegrableOn.congr_fun hbase (fun t ht ↦ ?_) measurableSet_Ioi
    rw [← initializedRLDeriv_def,
      initializedRLDeriv_eq_diffusive_deriv hα0 hα1 ha ht hf_in hf h_left h_match]
  have hfun : initializedRLDeriv α a f_in f = deriv (initializedRLIntegral (1 - α) a f_in f) :=
    funext (initializedRLDeriv_def α a f_in f)
  rw [hfun, realLaplaceTransform_deriv_of_tendsto hdiff h0 hh hh']
  have hlap_int : realLaplaceTransform (initializedRLIntegral (1 - α) a f_in f) s =
      ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (1 - α) ω * realLaplaceTransform (initDiffusiveState a f_in f ω) s := by
    rw [realLaplaceTransform_congr_Ioi (fun t ht ↦
        lemma2_init_diffusive_repr_state (by linarith) (by linarith) ha ht
          hf_in.continuous.continuousOn hf.continuous.continuousOn),
      realLaplaceTransform_diffusiveIntegral (by linarith) (by linarith) ha hs
        hf_in.continuous.continuousOn hf.continuous hf_bound]
  rw [hlap_int]

/-- Laplace transform of the initialized Riemann–Liouville fractional derivative of order
$0 < \alpha < 1$ after substituting the diffusive-state Laplace transform and splitting the
convergent $\omega$-integral. -/
theorem rl_laplace_eq8 {α a C c s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a) (hs : max c 0 < s)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ 1 f_in) (hf : ContDiff ℝ 1 f)
    (h_left : f_in (-a) = 0) (h_match : f_in 0 = f 0)
    (hbound : ∀ k ≤ 1, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initializedRLDeriv α a f_in f) s =
      s * realLaplaceTransform f s *
        (∫ ω in Ioi (0 : ℝ), diffusiveKernel (1 - α) ω / (s + ω)) +
      s * (∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (1 - α) ω * initDiffusiveState0 a f_in ω / (s + ω)) -
      ∫ ω in Ioi (0 : ℝ), diffusiveKernel (1 - α) ω * initDiffusiveState0 a f_in ω := by
  rw [rl_laplace_eq7 hα0 hα1 ha hs hf_in hf h_left h_match hbound]
  have hs_pos : 0 < s := lt_of_le_of_lt (le_max_right c 0) hs
  have hf_bound : ∀ t ≥ 0, |f t| ≤ C * Real.exp (c * t) := by
    simpa only [iteratedDeriv_zero] using hbound 0 (by norm_num)
  have hcongr : ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (1 - α) ω * realLaplaceTransform (initDiffusiveState a f_in f ω) s =
      ∫ ω in Ioi (0 : ℝ),
        (realLaplaceTransform f s * (diffusiveKernel (1 - α) ω / (s + ω)) +
          diffusiveKernel (1 - α) ω * initDiffusiveState0 a f_in ω / (s + ω)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ω hω ↦ ?_
    rw [realLaplaceTransform_initDiffusiveState hs hω hf.continuous hf_bound]
    ring
  have hI1 : IntegrableOn
      (fun ω : ℝ ↦ realLaplaceTransform f s * (diffusiveKernel (1 - α) ω / (s + ω))) (Ioi 0) :=
    (integrableOn_diffusiveKernel_div_add (by linarith) (by linarith) hs_pos).const_mul _
  have hI2 : IntegrableOn
      (fun ω : ℝ ↦ diffusiveKernel (1 - α) ω * initDiffusiveState0 a f_in ω / (s + ω)) (Ioi 0) :=
    integrableOn_diffusiveKernel_mul_initDiffusiveState0_div_add
      (by linarith) (by linarith) ha hs_pos hf_in.continuous.continuousOn
  rw [hcongr, integral_add hI1 hI2, integral_const_mul]
  ring

/-- Simplified Laplace transform of the initialized Riemann–Liouville fractional derivative of
order $0 < \alpha < 1$ after evaluating the Stieltjes spectral integral and combining the
initial-state terms:
$\mathcal{L}\{{}_0^{RL} D_t^\alpha f\}(s) =
s^\alpha F(s) - \int_0^\infty \frac{\omega \mu_{1 - \alpha}(\omega) z_{RL}(\omega, 0)}
{s + \omega}\,\mathrm{d}\omega$. -/
theorem rl_laplace_eq9 {α a C c s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a) (hs : max c 0 < s)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ 1 f_in) (hf : ContDiff ℝ 1 f)
    (h_left : f_in (-a) = 0) (h_match : f_in 0 = f 0)
    (hbound : ∀ k ≤ 1, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initializedRLDeriv α a f_in f) s =
      s ^ α * realLaplaceTransform f s -
        ∫ ω in Ioi (0 : ℝ),
          ω * diffusiveKernel (1 - α) ω * initDiffusiveState0 a f_in ω / (s + ω) := by
  rw [rl_laplace_eq8 hα0 hα1 ha hs hf_in hf h_left h_match hbound]
  have hs_pos : 0 < s := lt_of_le_of_lt (le_max_right c 0) hs
  rw [integral_diffusiveKernel_div_add (by linarith) (by linarith) hs_pos]
  have hpow :
      s * realLaplaceTransform f s * s ^ (-(1 - α)) = s ^ α * realLaplaceTransform f s := by
    calc s * realLaplaceTransform f s * s ^ (-(1 - α))
        = (s * s ^ (-(1 - α))) * realLaplaceTransform f s := by ring
      _ = s ^ α * realLaplaceTransform f s := by rw [mul_rpow_neg_one_sub hs_pos]
  have hI1 : IntegrableOn
      (fun ω : ℝ ↦ s * (diffusiveKernel (1 - α) ω * initDiffusiveState0 a f_in ω / (s + ω)))
      (Ioi 0) :=
    (integrableOn_diffusiveKernel_mul_initDiffusiveState0_div_add
      (by linarith) (by linarith) ha hs_pos hf_in.continuous.continuousOn).const_mul s
  have hI2 : IntegrableOn
      (fun ω : ℝ ↦ diffusiveKernel (1 - α) ω * initDiffusiveState0 a f_in ω) (Ioi 0) :=
    integrableOn_diffusiveKernel_mul_initDiffusiveState0
      (by linarith) (by linarith) ha hf_in.continuous.continuousOn
  have hcomb :
      s * (∫ ω in Ioi (0 : ℝ),
          diffusiveKernel (1 - α) ω * initDiffusiveState0 a f_in ω / (s + ω)) -
        ∫ ω in Ioi (0 : ℝ), diffusiveKernel (1 - α) ω * initDiffusiveState0 a f_in ω =
      -(∫ ω in Ioi (0 : ℝ),
        ω * diffusiveKernel (1 - α) ω * initDiffusiveState0 a f_in ω / (s + ω)) := by
    rw [← integral_const_mul, ← integral_sub hI1 hI2, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun ω (hω : 0 < ω) ↦ ?_
    have hsω : s + ω ≠ 0 := by linarith
    field_simp [hsω]
    ring
  rw [hpow]
  linarith

/-! ### Section 3.2: Initialized Caputo Derivative and Equivalence ($0 < \alpha < 1$) -/

/-- Frequency-distributed diffusive model for the initialized Caputo fractional derivative of
order $0 < \alpha < 1$:
${}_0^C D_t^\alpha f(t) =
\int_0^\infty \mu_{1 - \alpha}(\omega) z_C(\omega, t)\,\mathrm{d}\omega$ for $t > 0$. -/
theorem caputo_diffusive_model_order01 {α a t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a) (ht : 0 < t)
    {f_in f : ℝ → ℝ} (hf_in : ContinuousOn (deriv f_in) (Icc (-a) 0))
    (hf : ContinuousOn (deriv f) (Icc 0 t)) :
    initializedCaputoDeriv α a f_in f t =
      ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (1 - α) ω * initDiffusiveState a (deriv f_in) (deriv f) ω t := by
  rw [initializedCaputoDeriv_def]
  exact lemma2_init_diffusive_repr_state (by linarith) (by linarith) ha ht hf_in hf

/-- Laplace transform of the Caputo frequency-distributed state $z_C(\omega, t)$ driven by
$f'(t)$:
$Z_C(\omega, s) = \frac{s F(s) - f(0) + z_C(\omega, 0)}{s + \omega}$ for $\omega > 0$. -/
theorem caputo_laplace_eq12 {a C c s ω : ℝ}
    (hs : max c 0 < s) (hω : 0 < ω)
    {f_in f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hbound : ∀ k ≤ 1, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initDiffusiveState a (deriv f_in) (deriv f) ω) s =
      (s * realLaplaceTransform f s - f 0 + initDiffusiveState0 a (deriv f_in) ω) / (s + ω) := by
  have h := realLaplaceTransform_caputoDiffusiveState (n := 1) (a := a) (f_in := f_in)
    hs hω hf hbound
  simp only [iteratedDeriv_one, pow_one, Finset.sum_range_one, Nat.sub_self, pow_zero, one_mul,
    iteratedDeriv_zero] at h
  rw [h]
  ring

/-- Laplace transform of the initialized Caputo fractional derivative of order $0 < \alpha < 1$
via Fubini interchange on the diffusive representation:
$\mathcal{L}\{{}_0^C D_t^\alpha f\}(s) =
\int_0^\infty \mu_{1 - \alpha}(\omega) Z_C(\omega, s)\,\mathrm{d}\omega$. -/
theorem caputo_laplace_eq13 {α a C c s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a) (hs : max c 0 < s)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ 1 f_in) (hf : ContDiff ℝ 1 f)
    (hbound : ∀ k ≤ 1, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initializedCaputoDeriv α a f_in f) s =
      ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (1 - α) ω *
          realLaplaceTransform (initDiffusiveState a (deriv f_in) (deriv f) ω) s := by
  have hf'_bound : ∀ t ≥ 0, |deriv f t| ≤ C * Real.exp (c * t) := by
    simpa only [iteratedDeriv_one] using hbound 1 le_rfl
  rw [realLaplaceTransform_congr_Ioi
      (fun t ht ↦ caputo_diffusive_model_order01 hα0 hα1 ha ht
        (hf_in.continuous_deriv le_rfl).continuousOn (hf.continuous_deriv le_rfl).continuousOn),
    realLaplaceTransform_diffusiveIntegral (by linarith) (by linarith) ha hs
      (hf_in.continuous_deriv le_rfl).continuousOn (hf.continuous_deriv le_rfl) hf'_bound]

/-- Laplace transform of the initialized Caputo fractional derivative of order $0 < \alpha < 1$
after substituting the Caputo state transform and evaluating the Stieltjes spectral integrals:
$\mathcal{L}\{{}_0^C D_t^\alpha f\}(s) = s^\alpha F(s) +
\int_0^\infty \frac{\mu_{1 - \alpha}(\omega) z_C(\omega, 0)}{s + \omega}\,\mathrm{d}\omega -
s^{\alpha - 1} f(0)$. -/
theorem caputo_laplace_eq14 {α a C c s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a) (hs : max c 0 < s)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ 1 f_in) (hf : ContDiff ℝ 1 f)
    (hbound : ∀ k ≤ 1, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initializedCaputoDeriv α a f_in f) s =
      s ^ α * realLaplaceTransform f s +
        (∫ ω in Ioi (0 : ℝ),
          diffusiveKernel (1 - α) ω * initDiffusiveState0 a (deriv f_in) ω / (s + ω)) -
        s ^ (α - 1) * f 0 := by
  rw [caputo_laplace_eq13 hα0 hα1 ha hs hf_in hf hbound]
  have hs_pos : 0 < s := lt_of_le_of_lt (le_max_right c 0) hs
  have hcongr : ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (1 - α) ω *
          realLaplaceTransform (initDiffusiveState a (deriv f_in) (deriv f) ω) s =
      ∫ ω in Ioi (0 : ℝ),
        ((s * realLaplaceTransform f s * (diffusiveKernel (1 - α) ω / (s + ω)) +
            diffusiveKernel (1 - α) ω * initDiffusiveState0 a (deriv f_in) ω / (s + ω)) -
          f 0 * (diffusiveKernel (1 - α) ω / (s + ω))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ω hω ↦ ?_
    rw [caputo_laplace_eq12 hs hω hf hbound]
    ring
  have hI1 : IntegrableOn
      (fun ω : ℝ ↦ s * realLaplaceTransform f s * (diffusiveKernel (1 - α) ω / (s + ω)))
      (Ioi 0) :=
    (integrableOn_diffusiveKernel_div_add (by linarith) (by linarith) hs_pos).const_mul _
  have hI2 : IntegrableOn
      (fun ω : ℝ ↦ diffusiveKernel (1 - α) ω * initDiffusiveState0 a (deriv f_in) ω / (s + ω))
      (Ioi 0) :=
    integrableOn_diffusiveKernel_mul_initDiffusiveState0_div_add
      (by linarith) (by linarith) ha hs_pos (hf_in.continuous_deriv le_rfl).continuousOn
  have hI12 : IntegrableOn (fun ω : ℝ ↦
      s * realLaplaceTransform f s * (diffusiveKernel (1 - α) ω / (s + ω)) +
        diffusiveKernel (1 - α) ω * initDiffusiveState0 a (deriv f_in) ω / (s + ω)) (Ioi 0) :=
    hI1.add hI2
  have hI3 : IntegrableOn
      (fun ω : ℝ ↦ f 0 * (diffusiveKernel (1 - α) ω / (s + ω))) (Ioi 0) :=
    (integrableOn_diffusiveKernel_div_add (by linarith) (by linarith) hs_pos).const_mul _
  rw [hcongr, integral_sub hI12 hI3, integral_add hI1 hI2, integral_const_mul,
    integral_const_mul, integral_diffusiveKernel_div_add (by linarith) (by linarith) hs_pos]
  have hpow :
      s * realLaplaceTransform f s * s ^ (-(1 - α)) = s ^ α * realLaplaceTransform f s := by
    calc s * realLaplaceTransform f s * s ^ (-(1 - α))
        = (s * s ^ (-(1 - α))) * realLaplaceTransform f s := by ring
      _ = s ^ α * realLaplaceTransform f s := by rw [mul_rpow_neg_one_sub hs_pos]
  rw [hpow, show -(1 - α) = α - 1 by ring]
  ring

/-- Integration by parts relating the Caputo and Riemann–Liouville distributed initial states
under $f_{\mathrm{in}}(-a) = 0$ and $f_{\mathrm{in}}(0) = f(0)$:
$z_C(\omega, 0) = f(0) - \omega z_{RL}(\omega, 0)$. -/
theorem initState_ibp_order01 {a ω : ℝ} {f_in f : ℝ → ℝ}
    (hf_in : ContDiff ℝ 1 f_in) (h_left : f_in (-a) = 0) (h_match : f_in 0 = f 0) :
    initDiffusiveState0 a (deriv f_in) ω = f 0 - ω * initDiffusiveState0 a f_in ω := by
  rw [initDiffusiveState0_deriv_ibp a ω hf_in, h_left, h_match, mul_zero, sub_zero]

/-- Spectral integral of the Caputo distributed initial state obtained by integration by parts:
$\int_0^\infty \frac{\mu_{1 - \alpha}(\omega) z_C(\omega, 0)}{s + \omega}\,\mathrm{d}\omega =
s^{\alpha - 1} f(0) - \int_0^\infty \frac{\omega \mu_{1 - \alpha}(\omega) z_{RL}(\omega, 0)}
{s + \omega}\,\mathrm{d}\omega$. -/
theorem caputo_init_integral_eq16 {α a s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a) (hs : 0 < s)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ 1 f_in)
    (h_left : f_in (-a) = 0) (h_match : f_in 0 = f 0) :
    ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (1 - α) ω * initDiffusiveState0 a (deriv f_in) ω / (s + ω) =
      s ^ (α - 1) * f 0 -
        ∫ ω in Ioi (0 : ℝ),
          ω * diffusiveKernel (1 - α) ω * initDiffusiveState0 a f_in ω / (s + ω) := by
  have hcongr : ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (1 - α) ω * initDiffusiveState0 a (deriv f_in) ω / (s + ω) =
      ∫ ω in Ioi (0 : ℝ),
        (f 0 * (diffusiveKernel (1 - α) ω / (s + ω)) -
          ω * diffusiveKernel (1 - α) ω * initDiffusiveState0 a f_in ω / (s + ω)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ ?_
    rw [initState_ibp_order01 hf_in h_left h_match]
    ring
  have hI1 : IntegrableOn
      (fun ω : ℝ ↦ f 0 * (diffusiveKernel (1 - α) ω / (s + ω))) (Ioi 0) :=
    (integrableOn_diffusiveKernel_div_add (by linarith) (by linarith) hs).const_mul _
  have hI2 : IntegrableOn
      (fun ω : ℝ ↦ ω * diffusiveKernel (1 - α) ω * initDiffusiveState0 a f_in ω / (s + ω))
      (Ioi 0) :=
    integrableOn_omega_mul_diffusiveKernel_mul_initDiffusiveState0_div_add
      (by linarith) (by linarith) ha hs hf_in.continuous.continuousOn
  rw [hcongr, integral_sub hI1 hI2, integral_const_mul,
    integral_diffusiveKernel_div_add (by linarith) (by linarith) hs,
    show -(1 - α) = α - 1 by ring, mul_comm (f 0)]

/-- Simplified Laplace transform of the initialized Caputo fractional derivative of order
$0 < \alpha < 1$:
$\mathcal{L}\{{}_0^C D_t^\alpha f\}(s) =
s^\alpha F(s) - \int_0^\infty \frac{\omega \mu_{1 - \alpha}(\omega) z_{RL}(\omega, 0)}
{s + \omega}\,\mathrm{d}\omega$. -/
theorem caputo_laplace_eq17 {α a C c s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a) (hs : max c 0 < s)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ 1 f_in) (hf : ContDiff ℝ 1 f)
    (h_left : f_in (-a) = 0) (h_match : f_in 0 = f 0)
    (hbound : ∀ k ≤ 1, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initializedCaputoDeriv α a f_in f) s =
      s ^ α * realLaplaceTransform f s -
        ∫ ω in Ioi (0 : ℝ),
          ω * diffusiveKernel (1 - α) ω * initDiffusiveState0 a f_in ω / (s + ω) := by
  have hs_pos : 0 < s := lt_of_le_of_lt (le_max_right c 0) hs
  rw [caputo_laplace_eq14 hα0 hα1 ha hs hf_in hf hbound,
    caputo_init_integral_eq16 hα0 hα1 ha hs_pos hf_in h_left h_match]
  ring

/-- Equality of the real Laplace transforms of the initialized Riemann–Liouville and Caputo
fractional derivatives of order $0 < \alpha < 1$ for $s > \max(c, 0)$. -/
theorem laplace_initializedRLDeriv_eq_caputo_order01 {α a C c s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a) (hs : max c 0 < s)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ 1 f_in) (hf : ContDiff ℝ 1 f)
    (h_left : f_in (-a) = 0) (h_match : f_in 0 = f 0)
    (hbound : ∀ k ≤ 1, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initializedRLDeriv α a f_in f) s =
      realLaplaceTransform (initializedCaputoDeriv α a f_in f) s := by
  rw [rl_laplace_eq9 hα0 hα1 ha hs hf_in hf h_left h_match hbound,
    caputo_laplace_eq17 hα0 hα1 ha hs hf_in hf h_left h_match hbound]

/-- Pointwise equivalence of the initialized Riemann–Liouville and initialized Caputo fractional
derivatives of order $0 < \alpha < 1$ for all $t > 0$, deduced from equality of their real Laplace
transforms via Lerch Laplace uniqueness (`eqOn_of_realLaplaceTransform_eq`). -/
theorem initializedRLDeriv_eq_initializedCaputoDeriv_order01 {α a C c : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ 1 f_in) (hf : ContDiff ℝ 1 f)
    (h_left : f_in (-a) = 0) (h_match : f_in 0 = f 0)
    (hbound : ∀ k ≤ 1, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    ∀ t > 0, initializedRLDeriv α a f_in f t = initializedCaputoDeriv α a f_in f t := by
  let s₀ : ℝ := max c 0 + 1
  have hs₀ : max c 0 < s₀ := by dsimp [s₀]; linarith
  have hf'_bound : ∀ t ≥ 0, |deriv f t| ≤ C * Real.exp (c * t) := by
    simpa only [iteratedDeriv_one] using hbound 1 le_rfl
  have hcont_diff : ContinuousOn
      (fun t : ℝ ↦ ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (1 - α) ω * initDiffusiveState a (deriv f_in) (deriv f) ω t) (Ioi 0) :=
    (continuousOn_diffusiveIntegral (β := 1 - α) (by linarith) (by linarith) ha
      (hf_in.continuous_deriv le_rfl).continuousOn (hf.continuous_deriv le_rfl)).mono
      Ioi_subset_Ici_self
  have hcont_rl : ContinuousOn (initializedRLDeriv α a f_in f) (Ioi 0) :=
    hcont_diff.congr fun t ht ↦
      initializedRLDeriv_eq_diffusive_deriv hα0 hα1 ha ht hf_in hf h_left h_match
  have hcont_cap : ContinuousOn (initializedCaputoDeriv α a f_in f) (Ioi 0) :=
    hcont_diff.congr fun t ht ↦ caputo_diffusive_model_order01 hα0 hα1 ha ht
      (hf_in.continuous_deriv le_rfl).continuousOn (hf.continuous_deriv le_rfl).continuousOn
  have hint_diff : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s₀ * t) * ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (1 - α) ω * initDiffusiveState a (deriv f_in) (deriv f) ω t) (Ioi 0) :=
    integrableOn_exp_neg_mul_diffusiveIntegral (β := 1 - α) (by linarith) (by linarith) ha hs₀
      (hf_in.continuous_deriv le_rfl).continuousOn (hf.continuous_deriv le_rfl) hf'_bound
  have hint_rl : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s₀ * t) * initializedRLDeriv α a f_in f t) (Ioi 0) :=
    IntegrableOn.congr_fun hint_diff (fun t ht ↦ by
      rw [initializedRLDeriv_eq_diffusive_deriv hα0 hα1 ha ht hf_in hf h_left h_match])
      measurableSet_Ioi
  have hint_cap : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s₀ * t) * initializedCaputoDeriv α a f_in f t) (Ioi 0) :=
    IntegrableOn.congr_fun hint_diff (fun t ht ↦ by
      rw [caputo_diffusive_model_order01 hα0 hα1 ha ht
        (hf_in.continuous_deriv le_rfl).continuousOn (hf.continuous_deriv le_rfl).continuousOn])
      measurableSet_Ioi
  have heq := eqOn_of_realLaplaceTransform_eq (s₀ := s₀) hcont_rl hcont_cap hint_rl hint_cap
    fun s hs ↦ laplace_initializedRLDeriv_eq_caputo_order01 hα0 hα1 ha
      (lt_of_lt_of_le hs₀ hs) hf_in hf h_left h_match hbound
  intro t ht
  exact heq ht

/-- Corollary on canonical `MeasureTheory` fractional derivative carriers for order
$0 < \alpha < 1$: on the composite history function `compositeHistory a f_in f`, the left-sided
Riemann–Liouville and Caputo fractional derivatives anchored at $-a$ agree for all $t > 0$. -/
theorem riemannLiouvilleDeriv_eq_caputoDeriv_composite_order01 {α a C c t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a) (ht : 0 < t)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ 1 f_in) (hf : ContDiff ℝ 1 f)
    (h_left : f_in (-a) = 0) (h_match : f_in 0 = f 0)
    (hbound : ∀ k ≤ 1, ∀ τ ≥ 0, |iteratedDeriv k f τ| ≤ C * Real.exp (c * τ)) :
    MeasureTheory.riemannLiouvilleDeriv α (-a) (compositeHistory a f_in f) t =
      MeasureTheory.caputoDeriv α (-a) (compositeHistory a f_in f) t := by
  rw [← initializedRLDeriv_eq_riemannLiouvilleDeriv_composite hα1 ha ht
      hf_in.continuous.continuousOn hf.continuous.continuousOn,
    ← initializedCaputoDeriv_eq_caputoDeriv_composite hα1 ha ht
      (hf_in.continuous_deriv le_rfl).continuousOn
      (hf.continuous_deriv le_rfl).continuousOn]
  exact initializedRLDeriv_eq_initializedCaputoDeriv_order01 hα0 hα1 ha hf_in hf
    h_left h_match hbound t ht

/-- Pointwise equivalence of the initialized Riemann–Liouville and initialized Caputo fractional
derivatives of order $0 < \alpha < 1$ without an exponential growth hypothesis, proved directly by
differentiating under the diffusive integral sign. -/
theorem initializedRLDeriv_eq_initializedCaputoDeriv_order01_of_contDiff {α a : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ 1 f_in) (hf : ContDiff ℝ 1 f)
    (h_left : f_in (-a) = 0) (h_match : f_in 0 = f 0) :
    ∀ t > 0, initializedRLDeriv α a f_in f t = initializedCaputoDeriv α a f_in f t := by
  intro t ht
  rw [initializedRLDeriv_eq_diffusive_deriv hα0 hα1 ha ht hf_in hf h_left h_match,
    ← caputo_diffusive_model_order01 hα0 hα1 ha ht
      (hf_in.continuous_deriv le_rfl).continuousOn (hf.continuous_deriv le_rfl).continuousOn]

/-- Canonical-carrier equivalence of left-sided `MeasureTheory.riemannLiouvilleDeriv` and
`MeasureTheory.caputoDeriv` on `compositeHistory a f_in f` for order $0 < \alpha < 1$ without an
exponential growth hypothesis. -/
theorem riemannLiouvilleDeriv_eq_caputoDeriv_composite_order01_of_contDiff {α a t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a) (ht : 0 < t)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ 1 f_in) (hf : ContDiff ℝ 1 f)
    (h_left : f_in (-a) = 0) (h_match : f_in 0 = f 0) :
    MeasureTheory.riemannLiouvilleDeriv α (-a) (compositeHistory a f_in f) t =
      MeasureTheory.caputoDeriv α (-a) (compositeHistory a f_in f) t := by
  rw [← initializedRLDeriv_eq_riemannLiouvilleDeriv_composite hα1 ha ht
      hf_in.continuous.continuousOn hf.continuous.continuousOn,
    ← initializedCaputoDeriv_eq_caputoDeriv_composite hα1 ha ht
      (hf_in.continuous_deriv le_rfl).continuousOn
      (hf.continuous_deriv le_rfl).continuousOn]
  exact initializedRLDeriv_eq_initializedCaputoDeriv_order01_of_contDiff hα0 hα1 ha hf_in hf
    h_left h_match t ht

end Papers.arxiv_1811_11537
