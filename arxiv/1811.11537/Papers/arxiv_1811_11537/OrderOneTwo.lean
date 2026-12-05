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

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Equivalence of Initialized Riemann–Liouville and Caputo Derivatives for Order $1 < \alpha < 2$

Formalizes Section 4 (Eqs. (20)–(31)) of Jian Yuan, Guozhong Xiu, and Bao Shi, *Equivalence of
the Initialized Riemann-Liouville Derivatives and the Initialized Caputo Derivatives*
(`arXiv:1811.11537v1`), establishing the pointwise equivalence of the initialized
Riemann–Liouville and initialized Caputo fractional derivatives of order $1 < \alpha < 2$ via
their diffusive representations and real Laplace transforms:

- Section 4.1 (Eqs. (20)–(23)): diffusive model of ${}_0^{RL} D_t^\alpha f$, second-order Laplace
  transform identity, substitution of the state transform, and combination into a single
  convergent improper $\omega$-integral;
- Section 4.2 (Eqs. (24)–(31)): diffusive model of ${}_0^C D_t^\alpha f$, Laplace transform of the
  Caputo state, two-fold integration by parts of the distributed initial state, equality of real
  Laplace transforms, pointwise equivalence on $(0, \infty)$ via Lerch uniqueness, and the
  corollary on canonical `MeasureTheory` fractional derivative carriers.

## Main declarations

- `Papers.arxiv_1811_11537.rl_diffusive_model_order12`
- `Papers.arxiv_1811_11537.rl_laplace_eq21`
- `Papers.arxiv_1811_11537.rl_laplace_eq22`
- `Papers.arxiv_1811_11537.rl_laplace_eq23_combined`
- `Papers.arxiv_1811_11537.caputo_diffusive_model_order12`
- `Papers.arxiv_1811_11537.caputo_laplace_eq26`
- `Papers.arxiv_1811_11537.initState_ibp_order12`
- `Papers.arxiv_1811_11537.caputo_laplace_eq28`
- `Papers.arxiv_1811_11537.caputo_laplace_eq29_combined`
- `Papers.arxiv_1811_11537.laplace_initializedRLDeriv_eq_caputo_order12`
- `Papers.arxiv_1811_11537.initializedRLDeriv_eq_initializedCaputoDeriv_order12`
- `Papers.arxiv_1811_11537.riemannLiouvilleDerivOrder_eq_caputoDerivOrder_composite_order12`
- `Papers.arxiv_1811_11537.initializedRLDeriv_eq_initializedCaputoDeriv_order12_of_contDiff`
- `riemannLiouvilleDerivOrder_eq_caputo_composite_order12_of_contDiff`

## Source correspondence

`main.tex` (`arXiv:1811.11537v1`):
- §4.1 Eq. (20) (lines 219–221): `rl_diffusive_model_order12`.
- §4.1 Eq. (21) (lines 223–229): `rl_laplace_eq21`.
- §4.1 Eq. (22) (lines 231–236): `rl_laplace_eq22`.
- §4.1 Eq. (23) (lines 240–247): `rl_laplace_eq23_combined`.
- §4.2 Eqs. (24)–(25) (lines 253–262): `caputo_diffusive_model_order12`.
- §4.2 Eq. (26) (lines 264–266): `caputo_laplace_eq26`.
- §4.2 Eq. (27) (lines 269–276): `initState_ibp_order12`.
- §4.2 Eq. (28) (lines 278–280): `caputo_laplace_eq28`.
- §4.2 Eq. (29) (lines 283–292): `caputo_laplace_eq29_combined`.
- §4.2 Eq. (30) (lines 294–296): `laplace_initializedRLDeriv_eq_caputo_order12`.
- §4.2 Eq. (31) (lines 298–301): `initializedRLDeriv_eq_initializedCaputoDeriv_order12`,
  `riemannLiouvilleDerivOrder_eq_caputoDerivOrder_composite_order12`.

## Formalization Notes

In `arXiv:1811.11537v1`:
- Eq. (20) (line 220) and the first line of Eq. (21) (line 225) print $\mu_{1-\alpha}(\omega)$
  instead of $\mu_{2-\alpha}(\omega)$ (matching line 216 and lines 226–227).
- Eq. (22) (line 233) prints $s F(s)$ instead of $s^2 F(s)$ in the leading term.
- Eqs. (23) and (29) (lines 242–245, 287–290) split the convergent $\omega$-integral into two
  separately divergent integrals whenever $f(0) \neq 0$, because
  $\int_0^\infty \mu_{2-\alpha}(\omega)\,\mathrm{d}\omega = \infty$; here
  `rl_laplace_eq23_combined` and `caputo_laplace_eq29_combined` retain the single convergent
  combined integral.
- Eq. (27) (lines 270–275) drops boundary terms at $-a$ and equates
  $f_{\mathrm{in}}^{(k)}(0) = f^{(k)}(0)$ for $k < 2$ without stating those assumptions; see
  `README.md#formalization-notes`.
-/

public section

open Filter LaplaceTransform MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1811_11537

/-! ### Private Auxiliary Integrability and Algebraic Helpers -/

private lemma sq_mul_rpow_neg_two_sub {α s : ℝ} (hs : 0 < s) :
    s ^ 2 * s ^ (-(2 - α)) = s ^ α := by
  rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs]
  congr 1
  push_cast
  ring

private lemma continuous_initDiffusiveState0 {a : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-a) 0)) :
    Continuous (initDiffusiveState0 a g) := by
  have h := continuous_initDiffusiveState_omega (a := a) (t := 0) (f := fun _ ↦ 0)
    ha hg continuous_const
  simpa only [initDiffusiveState_zero] using h

private lemma integrableOn_diffusiveKernel_mul_initState0 {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : 0 ≤ a) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-a) 0)) :
    IntegrableOn (fun ω : ℝ ↦ diffusiveKernel β ω * initDiffusiveState0 a g ω) (Ioi 0) := by
  have h := integrableOn_diffusiveKernel_mul_initDiffusiveState (a := a) (t := 0) (f := fun _ ↦ 0)
    hβ0 hβ1 ha le_rfl hg continuous_const
  simpa only [initDiffusiveState_zero] using h

private lemma integrableOn_diffusiveKernel_mul_initState0_div_add {β a s : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 ≤ a) (hs : 0 < s) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-a) 0)) :
    IntegrableOn (fun ω : ℝ ↦ diffusiveKernel β ω * initDiffusiveState0 a g ω / (s + ω))
      (Ioi 0) := by
  have hbase := integrableOn_diffusiveKernel_mul_initState0 hβ0 hβ1 ha hg
  have hcont : ContinuousOn
      (fun ω : ℝ ↦ diffusiveKernel β ω * initDiffusiveState0 a g ω / (s + ω)) (Ioi 0) :=
    ((continuousOn_diffusiveKernel β).mul (continuous_initDiffusiveState0 ha hg).continuousOn).div
      (continuousOn_const.add continuousOn_id) fun ω (hω : 0 < ω) ↦ by linarith
  refine (hbase.norm.const_mul s⁻¹).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω (hω : 0 < ω)
  have hsum_pos : 0 < s + ω := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hsum_pos, div_eq_inv_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ hs (by linarith : s ≤ s + ω)) (abs_nonneg _)

/-! ### Section 4.1: Diffusive Model and Laplace Transform for Initialized RL Derivative -/

/-- Diffusive model of the initialized Riemann–Liouville derivative of order $1 < \alpha < 2$:
${}_0^{RL} D_t^\alpha f(t) = \frac{\mathrm{d}^2}{\mathrm{d}t^2} \int_0^\infty
\mu_{2-\alpha}(\omega) z_{RL}(\omega, t)\,\mathrm{d}\omega$ for $t > 0$. -/
theorem rl_diffusive_model_order12 {α a t : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ha : 0 ≤ a)
    (ht : 0 < t) {f_in f : ℝ → ℝ}
    (hf_in : ContinuousOn f_in (Icc (-a) 0)) (hf : ContinuousOn f (Ici 0)) :
    initializedRLDerivOrder 2 α a f_in f t =
      iteratedDeriv 2
        (fun u ↦ ∫ ω in Ioi (0 : ℝ), diffusiveKernel (2 - α) ω * initDiffusiveState a f_in f ω u)
        t := by
  rw [initializedRLDerivOrder_def, show ((2 : ℕ) : ℝ) - α = 2 - α by norm_num]
  refine Filter.EventuallyEq.iteratedDeriv_eq 2 ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact lemma2_init_diffusive_repr_state (by linarith) (by linarith) ha hu hf_in
    (hf.mono Icc_subset_Ici_self)

/-- Second-order Laplace transform of the initialized Riemann–Liouville derivative of order
$1 < \alpha < 2$ via Fubini interchange and right-hand limits at $t = 0^+$. -/
theorem rl_laplace_eq21 {α a C c s : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ha : 0 ≤ a)
    (hs : max c 0 < s) {f_in f : ℝ → ℝ}
    (hf_in : ContDiff ℝ 2 f_in) (hf : ContDiff ℝ 2 f)
    (h_left : ∀ k < 2, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < 2, iteratedDeriv k f_in 0 = iteratedDeriv k f 0)
    (hbound : ∀ k ≤ 2, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initializedRLDerivOrder 2 α a f_in f) s =
      s ^ 2 * (∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (2 - α) ω * realLaplaceTransform (initDiffusiveState a f_in f ω) s) -
      s * (∫ ω in Ioi (0 : ℝ), diffusiveKernel (2 - α) ω * initDiffusiveState0 a f_in ω) -
      ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (2 - α) ω * deriv (initDiffusiveState a f_in f ω) 0 := by
  have hβ0 : 0 < 2 - α := by linarith
  have hβ1 : 2 - α < 1 := by linarith
  have hfun_eq : initializedRLDerivOrder 2 α a f_in f =
      iteratedDeriv 2 (initializedRLIntegral (2 - α) a f_in f) := by
    ext t
    rw [initializedRLDerivOrder_def, show ((2 : ℕ) : ℝ) - α = 2 - α by norm_num]
  rw [hfun_eq]
  have hlap := realLaplaceTransform_iteratedDeriv_of_tendsto
    (h := initializedRLIntegral (2 - α) a f_in f) (s := s) 2
    (fun k ↦ ∫ ω in Ioi (0 : ℝ),
      diffusiveKernel (2 - α) ω * iteratedDeriv k (initDiffusiveState a f_in f ω) 0)
    (fun k hk t ht ↦ differentiableAt_iteratedDeriv_initializedRLIntegral hk hβ0 hβ1 ha ht
      hf_in hf h_left h_match)
    (fun k hk ↦ tendsto_iteratedDeriv_initializedRLIntegral_zero hk.le hβ0 hβ1 ha
      hf_in hf h_left h_match)
    (fun k hk ↦ by
      have hint_d := integrableOn_exp_neg_mul_diffusiveIntegral hβ0 hβ1 ha hs
        (hf_in.continuous_iteratedDeriv k (by exact_mod_cast hk)).continuousOn
        (hf.continuous_iteratedDeriv k (by exact_mod_cast hk)) (hbound k hk)
      exact IntegrableOn.congr_fun hint_d (fun t ht ↦ by
        rw [iteratedDeriv_initializedRLIntegral_eq_diffusive hk hβ0 hβ1 ha ht
          hf_in hf h_left h_match]) measurableSet_Ioi)
  rw [hlap]
  have h0_lap : realLaplaceTransform (initializedRLIntegral (2 - α) a f_in f) s =
      ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (2 - α) ω * realLaplaceTransform (initDiffusiveState a f_in f ω) s := by
    have hcongr : realLaplaceTransform (initializedRLIntegral (2 - α) a f_in f) s =
        realLaplaceTransform (fun t : ℝ ↦
          ∫ ω in Ioi (0 : ℝ), diffusiveKernel (2 - α) ω * initDiffusiveState a f_in f ω t) s :=
      realLaplaceTransform_congr_Ioi
        (fun t ht ↦ lemma2_init_diffusive_repr_state hβ0 hβ1 ha ht
          hf_in.continuous.continuousOn hf.continuous.continuousOn) s
    rw [hcongr]
    exact realLaplaceTransform_diffusiveIntegral hβ0 hβ1 ha hs
      hf_in.continuous.continuousOn hf.continuous
      (by simpa only [iteratedDeriv_zero] using hbound 0 (Nat.zero_le 2))
  rw [h0_lap, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [Nat.reduceSub, pow_one, pow_zero, one_mul, iteratedDeriv_zero, iteratedDeriv_one,
    initDiffusiveState_zero]
  ring

/-- Substitution of the diffusive-state Laplace transform into the second-order Laplace transform
of the initialized Riemann–Liouville derivative of order $1 < \alpha < 2$. -/
theorem rl_laplace_eq22 {α a C c s : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ha : 0 ≤ a)
    (hs : max c 0 < s) {f_in f : ℝ → ℝ}
    (hf_in : ContDiff ℝ 2 f_in) (hf : ContDiff ℝ 2 f)
    (h_left : ∀ k < 2, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < 2, iteratedDeriv k f_in 0 = iteratedDeriv k f 0)
    (hbound : ∀ k ≤ 2, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initializedRLDerivOrder 2 α a f_in f) s =
      s ^ 2 * realLaplaceTransform f s *
        (∫ ω in Ioi (0 : ℝ), diffusiveKernel (2 - α) ω / (s + ω)) +
      s ^ 2 * (∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (2 - α) ω * initDiffusiveState0 a f_in ω / (s + ω)) -
      s * (∫ ω in Ioi (0 : ℝ), diffusiveKernel (2 - α) ω * initDiffusiveState0 a f_in ω) -
      ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (2 - α) ω * deriv (initDiffusiveState a f_in f ω) 0 := by
  have hβ0 : 0 < 2 - α := by linarith
  have hβ1 : 2 - α < 1 := by linarith
  have hs_pos : 0 < s := lt_of_le_of_lt (le_max_right c 0) hs
  have hf_bound : ∀ t ≥ 0, |f t| ≤ C * Real.exp (c * t) := by
    simpa only [iteratedDeriv_zero] using hbound 0 (Nat.zero_le 2)
  rw [rl_laplace_eq21 hα1 hα2 ha hs hf_in hf h_left h_match hbound]
  have hsplit : ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (2 - α) ω * realLaplaceTransform (initDiffusiveState a f_in f ω) s =
      realLaplaceTransform f s * (∫ ω in Ioi (0 : ℝ), diffusiveKernel (2 - α) ω / (s + ω)) +
      ∫ ω in Ioi (0 : ℝ), diffusiveKernel (2 - α) ω * initDiffusiveState0 a f_in ω / (s + ω) := by
    have hint1 : IntegrableOn
        (fun ω : ℝ ↦ realLaplaceTransform f s * (diffusiveKernel (2 - α) ω / (s + ω))) (Ioi 0) :=
      (integrableOn_diffusiveKernel_div_add hβ0 hβ1 hs_pos).const_mul _
    have hint2 : IntegrableOn
        (fun ω : ℝ ↦ diffusiveKernel (2 - α) ω * initDiffusiveState0 a f_in ω / (s + ω))
        (Ioi 0) :=
      integrableOn_diffusiveKernel_mul_initState0_div_add hβ0 hβ1 ha hs_pos
        hf_in.continuous.continuousOn
    rw [← integral_const_mul, ← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun ω (hω : 0 < ω) ↦ ?_
    rw [realLaplaceTransform_initDiffusiveState hs hω hf.continuous hf_bound]
    ring
  rw [hsplit]
  ring

/-- Combined convergent improper integral representation of the Laplace transform of the
initialized Riemann–Liouville derivative of order $1 < \alpha < 2$:
$\mathcal{L}\{{}_0^{RL} D_t^\alpha f\}(s) = s^\alpha F(s) + \int_0^\infty \mu_{2-\alpha}(\omega)
\left(\frac{\omega^2 z_{RL}(\omega, 0)}{s + \omega} - f(0)\right)\,\mathrm{d}\omega$. -/
theorem rl_laplace_eq23_combined {α a C c s : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ha : 0 ≤ a)
    (hs : max c 0 < s) {f_in f : ℝ → ℝ}
    (hf_in : ContDiff ℝ 2 f_in) (hf : ContDiff ℝ 2 f)
    (h_left : ∀ k < 2, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < 2, iteratedDeriv k f_in 0 = iteratedDeriv k f 0)
    (hbound : ∀ k ≤ 2, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initializedRLDerivOrder 2 α a f_in f) s =
      s ^ α * realLaplaceTransform f s +
        ∫ ω in Ioi (0 : ℝ),
          diffusiveKernel (2 - α) ω *
            (ω ^ 2 * initDiffusiveState0 a f_in ω / (s + ω) - f 0) := by
  have hβ0 : 0 < 2 - α := by linarith
  have hβ1 : 2 - α < 1 := by linarith
  have hs_pos : 0 < s := lt_of_le_of_lt (le_max_right c 0) hs
  rw [rl_laplace_eq22 hα1 hα2 ha hs hf_in hf h_left h_match hbound,
    integral_diffusiveKernel_div_add hβ0 hβ1 hs_pos]
  have hlead : s ^ 2 * realLaplaceTransform f s * s ^ (-(2 - α)) =
      s ^ α * realLaplaceTransform f s := by
    calc s ^ 2 * realLaplaceTransform f s * s ^ (-(2 - α))
        = (s ^ 2 * s ^ (-(2 - α))) * realLaplaceTransform f s := by ring
      _ = s ^ α * realLaplaceTransform f s := by rw [sq_mul_rpow_neg_two_sub hs_pos]
  have hint1 : IntegrableOn
      (fun ω : ℝ ↦ s ^ 2 * (diffusiveKernel (2 - α) ω * initDiffusiveState0 a f_in ω / (s + ω)))
      (Ioi 0) :=
    (integrableOn_diffusiveKernel_mul_initState0_div_add hβ0 hβ1 ha hs_pos
      hf_in.continuous.continuousOn).const_mul (s ^ 2)
  have hint2 : IntegrableOn
      (fun ω : ℝ ↦ s * (diffusiveKernel (2 - α) ω * initDiffusiveState0 a f_in ω)) (Ioi 0) :=
    (integrableOn_diffusiveKernel_mul_initState0 hβ0 hβ1 ha
      hf_in.continuous.continuousOn).const_mul s
  have hint3 : IntegrableOn
      (fun ω : ℝ ↦ diffusiveKernel (2 - α) ω * deriv (initDiffusiveState a f_in f ω) 0)
      (Ioi 0) := by
    have hshift := integrableOn_diffusiveKernel_mul_initState0 hβ0 hβ1 ha
      (hf_in.continuous_iteratedDeriv 1 (by norm_num)).continuousOn
    refine IntegrableOn.congr_fun hshift (fun ω _ ↦ ?_) measurableSet_Ioi
    have h1 := iteratedDeriv_initDiffusiveState_eq_shift (n := 2) (k := 1) (by norm_num) a ω 0
      hf_in hf h_left h_match
    rw [iteratedDeriv_one, initDiffusiveState_zero] at h1
    rw [h1]
  have hcomb :
      s ^ 2 * (∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (2 - α) ω * initDiffusiveState0 a f_in ω / (s + ω)) -
      s * (∫ ω in Ioi (0 : ℝ), diffusiveKernel (2 - α) ω * initDiffusiveState0 a f_in ω) -
      ∫ ω in Ioi (0 : ℝ), diffusiveKernel (2 - α) ω * deriv (initDiffusiveState a f_in f ω) 0 =
      ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (2 - α) ω *
          (ω ^ 2 * initDiffusiveState0 a f_in ω / (s + ω) - f 0) := by
    have hint12 : IntegrableOn
        (fun ω : ℝ ↦
          s ^ 2 * (diffusiveKernel (2 - α) ω * initDiffusiveState0 a f_in ω / (s + ω)) -
            s * (diffusiveKernel (2 - α) ω * initDiffusiveState0 a f_in ω)) (Ioi 0) :=
      hint1.sub hint2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hint1 hint2,
      ← integral_sub hint12 hint3]
    refine setIntegral_congr_fun measurableSet_Ioi fun ω (hω : 0 < ω) ↦ ?_
    have hd0 : deriv (initDiffusiveState a f_in f ω) 0 =
        -ω * initDiffusiveState0 a f_in ω + f 0 := by
      have hd := (hasDerivAt_initDiffusiveState (a := a) (f_in := f_in) hf.continuous ω 0).deriv
      simpa only [initDiffusiveState_zero] using hd
    have hsω : s + ω ≠ 0 := by linarith
    rw [hd0]
    field_simp [hsω]
    ring
  rw [hlead]
  linarith

/-! ### Section 4.2: Diffusive Model, Laplace Transform, and Equivalence for Caputo Derivative -/

/-- Diffusive representation of the initialized Caputo fractional derivative of order
$1 < \alpha < 2$:
${}_0^C D_t^\alpha f(t) = \int_0^\infty \mu_{2-\alpha}(\omega) z_C(\omega, t)\,\mathrm{d}\omega$
for $t > 0$. -/
theorem caputo_diffusive_model_order12 {α a t : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ha : 0 ≤ a)
    (ht : 0 < t) {f_in f : ℝ → ℝ}
    (hf_in : ContinuousOn (iteratedDeriv 2 f_in) (Icc (-a) 0))
    (hf : ContinuousOn (iteratedDeriv 2 f) (Icc 0 t)) :
    initializedCaputoDerivOrder 2 α a f_in f t =
      ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (2 - α) ω *
          initDiffusiveState a (iteratedDeriv 2 f_in) (iteratedDeriv 2 f) ω t := by
  rw [initializedCaputoDerivOrder_def, show ((2 : ℕ) : ℝ) - α = 2 - α by norm_num]
  exact lemma2_init_diffusive_repr_state (by linarith) (by linarith) ha ht hf_in hf

/-- Laplace transform of the Caputo frequency-distributed state $z_C(\omega, t)$ driven by $f''$:
$Z_C(\omega, s) = \frac{s^2 F(s) - s f(0) - f'(0) + z_C(\omega, 0)}{s + \omega}$. -/
theorem caputo_laplace_eq26 {a C c s ω : ℝ} (hs : max c 0 < s) (hω : 0 < ω)
    {f_in f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hbound : ∀ k ≤ 2, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initDiffusiveState a (iteratedDeriv 2 f_in) (iteratedDeriv 2 f) ω) s =
      (s ^ 2 * realLaplaceTransform f s - s * f 0 - deriv f 0 +
        initDiffusiveState0 a (iteratedDeriv 2 f_in) ω) / (s + ω) := by
  rw [realLaplaceTransform_caputoDiffusiveState (n := 2) hs hω hf hbound,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [Nat.reduceSub, pow_one, pow_zero, one_mul, iteratedDeriv_zero, iteratedDeriv_one]
  ring

/-- Two-fold integration by parts for the Caputo distributed initial condition under boundary and
interface matching at $-a$ and $0$:
$z_C(\omega, 0) = f'(0) - \omega f(0) + \omega^2 z_{RL}(\omega, 0)$. -/
theorem initState_ibp_order12 (a ω : ℝ) {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ 2 f_in)
    (h_left : ∀ k < 2, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < 2, iteratedDeriv k f_in 0 = iteratedDeriv k f 0) :
    initDiffusiveState0 a (iteratedDeriv 2 f_in) ω =
      deriv f 0 - ω * f 0 + ω ^ 2 * initDiffusiveState0 a f_in ω := by
  rw [initDiffusiveState0_iteratedDeriv_ibp (n := 2) (k := 2) le_rfl a ω hf_in h_left h_match,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [Nat.reduceSub, pow_one, pow_zero, one_mul, iteratedDeriv_zero, iteratedDeriv_one]
  ring

/-- Caputo diffusive-state Laplace transform for order $1 < \alpha < 2$ after substituting the
two-fold integration-by-parts identity:
$Z_C(\omega, s) =
\frac{s^2 F(s) - (s + \omega) f(0) + \omega^2 z_{RL}(\omega, 0)}{s + \omega}$. -/
theorem caputo_laplace_eq28 {a C c s ω : ℝ} (hs : max c 0 < s) (hω : 0 < ω)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ 2 f_in) (hf : ContDiff ℝ 2 f)
    (h_left : ∀ k < 2, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < 2, iteratedDeriv k f_in 0 = iteratedDeriv k f 0)
    (hbound : ∀ k ≤ 2, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initDiffusiveState a (iteratedDeriv 2 f_in) (iteratedDeriv 2 f) ω) s =
      (s ^ 2 * realLaplaceTransform f s - (s + ω) * f 0 +
        ω ^ 2 * initDiffusiveState0 a f_in ω) / (s + ω) := by
  rw [caputo_laplace_eq26 hs hω hf hbound, initState_ibp_order12 a ω hf_in h_left h_match]
  ring

/-- Combined convergent improper integral representation of the Laplace transform of the
initialized Caputo derivative of order $1 < \alpha < 2$. -/
theorem caputo_laplace_eq29_combined {α a C c s : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ha : 0 ≤ a)
    (hs : max c 0 < s) {f_in f : ℝ → ℝ}
    (hf_in : ContDiff ℝ 2 f_in) (hf : ContDiff ℝ 2 f)
    (h_left : ∀ k < 2, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < 2, iteratedDeriv k f_in 0 = iteratedDeriv k f 0)
    (hbound : ∀ k ≤ 2, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initializedCaputoDerivOrder 2 α a f_in f) s =
      s ^ α * realLaplaceTransform f s +
        ∫ ω in Ioi (0 : ℝ),
          diffusiveKernel (2 - α) ω *
            (ω ^ 2 * initDiffusiveState0 a f_in ω / (s + ω) - f 0) := by
  have hβ0 : 0 < 2 - α := by linarith
  have hβ1 : 2 - α < 1 := by linarith
  have hs_pos : 0 < s := lt_of_le_of_lt (le_max_right c 0) hs
  have hcongr : realLaplaceTransform (initializedCaputoDerivOrder 2 α a f_in f) s =
      realLaplaceTransform (fun t : ℝ ↦
        ∫ ω in Ioi (0 : ℝ), diffusiveKernel (2 - α) ω *
          initDiffusiveState a (iteratedDeriv 2 f_in) (iteratedDeriv 2 f) ω t) s :=
    realLaplaceTransform_congr_Ioi
      (fun t ht ↦ caputo_diffusive_model_order12 hα1 hα2 ha ht
        (hf_in.continuous_iteratedDeriv 2 le_rfl).continuousOn
        (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn) s
  rw [hcongr, realLaplaceTransform_diffusiveIntegral hβ0 hβ1 ha hs
    (hf_in.continuous_iteratedDeriv 2 le_rfl).continuousOn
    (hf.continuous_iteratedDeriv 2 le_rfl) (hbound 2 le_rfl)]
  have hint1 : IntegrableOn
      (fun ω : ℝ ↦ (s ^ 2 * realLaplaceTransform f s) * (diffusiveKernel (2 - α) ω / (s + ω)))
      (Ioi 0) :=
    (integrableOn_diffusiveKernel_div_add hβ0 hβ1 hs_pos).const_mul _
  have hint2 : IntegrableOn
      (fun ω : ℝ ↦ diffusiveKernel (2 - α) ω *
        (ω ^ 2 * initDiffusiveState0 a f_in ω / (s + ω) - f 0)) (Ioi 0) := by
    have h2a := integrableOn_diffusiveKernel_mul_initState0_div_add hβ0 hβ1 ha hs_pos
      (hf_in.continuous_iteratedDeriv 2 le_rfl).continuousOn
    have h2b := (integrableOn_diffusiveKernel_div_add hβ0 hβ1 hs_pos).const_mul
      (-s * f 0 - deriv f 0)
    refine IntegrableOn.congr_fun (h2a.add h2b) (fun ω (hω : 0 < ω) ↦ ?_) measurableSet_Ioi
    have hsω : s + ω ≠ 0 := by linarith
    simp only [Pi.add_apply]
    rw [initState_ibp_order12 a ω hf_in h_left h_match]
    field_simp [hsω]
    ring
  have hsplit : ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (2 - α) ω *
          realLaplaceTransform
            (initDiffusiveState a (iteratedDeriv 2 f_in) (iteratedDeriv 2 f) ω) s =
      (∫ ω in Ioi (0 : ℝ),
        (s ^ 2 * realLaplaceTransform f s) * (diffusiveKernel (2 - α) ω / (s + ω))) +
      ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel (2 - α) ω *
          (ω ^ 2 * initDiffusiveState0 a f_in ω / (s + ω) - f 0) := by
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun ω (hω : 0 < ω) ↦ ?_
    have hsω : s + ω ≠ 0 := by linarith
    rw [caputo_laplace_eq28 hs hω hf_in hf h_left h_match hbound]
    field_simp [hsω]
    ring
  rw [hsplit, integral_const_mul, integral_diffusiveKernel_div_add hβ0 hβ1 hs_pos]
  congr 1
  calc s ^ 2 * realLaplaceTransform f s * s ^ (-(2 - α))
      = (s ^ 2 * s ^ (-(2 - α))) * realLaplaceTransform f s := by ring
    _ = s ^ α * realLaplaceTransform f s := by rw [sq_mul_rpow_neg_two_sub hs_pos]

/-- Equality of the real Laplace transforms of the initialized Riemann–Liouville and Caputo
fractional derivatives of order $1 < \alpha < 2$ for $s > \max(c, 0)$. -/
theorem laplace_initializedRLDeriv_eq_caputo_order12 {α a C c s : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ha : 0 ≤ a) (hs : max c 0 < s) {f_in f : ℝ → ℝ}
    (hf_in : ContDiff ℝ 2 f_in) (hf : ContDiff ℝ 2 f)
    (h_left : ∀ k < 2, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < 2, iteratedDeriv k f_in 0 = iteratedDeriv k f 0)
    (hbound : ∀ k ≤ 2, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initializedRLDerivOrder 2 α a f_in f) s =
      realLaplaceTransform (initializedCaputoDerivOrder 2 α a f_in f) s := by
  rw [rl_laplace_eq23_combined hα1 hα2 ha hs hf_in hf h_left h_match hbound,
    caputo_laplace_eq29_combined hα1 hα2 ha hs hf_in hf h_left h_match hbound]

/-- Pointwise equivalence of the initialized Riemann–Liouville and initialized Caputo fractional
derivatives of order $1 < \alpha < 2$ for all $t > 0$, deduced from equality of their real Laplace
transforms via Lerch uniqueness. -/
theorem initializedRLDeriv_eq_initializedCaputoDeriv_order12 {α a C c : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ha : 0 ≤ a) {f_in f : ℝ → ℝ}
    (hf_in : ContDiff ℝ 2 f_in) (hf : ContDiff ℝ 2 f)
    (h_left : ∀ k < 2, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < 2, iteratedDeriv k f_in 0 = iteratedDeriv k f 0)
    (hbound : ∀ k ≤ 2, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    ∀ t > 0, initializedRLDerivOrder 2 α a f_in f t =
      initializedCaputoDerivOrder 2 α a f_in f t := by
  have hβ0 : 0 < 2 - α := by linarith
  have hβ1 : 2 - α < 1 := by linarith
  let s₀ : ℝ := max c 0 + 1
  have hs₀ : max c 0 < s₀ := by dsimp [s₀]; linarith
  let D : ℝ → ℝ := fun t ↦ ∫ ω in Ioi (0 : ℝ),
    diffusiveKernel (2 - α) ω *
      initDiffusiveState a (iteratedDeriv 2 f_in) (iteratedDeriv 2 f) ω t
  have hD_cont : ContinuousOn D (Ioi 0) :=
    (continuousOn_diffusiveIntegral hβ0 hβ1 ha
      (hf_in.continuous_iteratedDeriv 2 le_rfl).continuousOn
      (hf.continuous_iteratedDeriv 2 le_rfl)).mono Ioi_subset_Ici_self
  have hD_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s₀ * t) * D t) (Ioi 0) :=
    integrableOn_exp_neg_mul_diffusiveIntegral hβ0 hβ1 ha hs₀
      (hf_in.continuous_iteratedDeriv 2 le_rfl).continuousOn
      (hf.continuous_iteratedDeriv 2 le_rfl) (hbound 2 le_rfl)
  have hRL_eq : EqOn (initializedRLDerivOrder 2 α a f_in f) D (Ioi 0) := fun t ht ↦ by
    rw [initializedRLDerivOrder_def, show ((2 : ℕ) : ℝ) - α = 2 - α by norm_num]
    exact iteratedDeriv_initializedRLIntegral_eq_diffusive (n := 2) (k := 2) le_rfl
      hβ0 hβ1 ha ht hf_in hf h_left h_match
  have hCap_eq : EqOn (initializedCaputoDerivOrder 2 α a f_in f) D (Ioi 0) := fun t ht ↦
    caputo_diffusive_model_order12 hα1 hα2 ha ht
      (hf_in.continuous_iteratedDeriv 2 le_rfl).continuousOn
      (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn
  have hRL_cont : ContinuousOn (initializedRLDerivOrder 2 α a f_in f) (Ioi 0) :=
    hD_cont.congr hRL_eq
  have hCap_cont : ContinuousOn (initializedCaputoDerivOrder 2 α a f_in f) (Ioi 0) :=
    hD_cont.congr hCap_eq
  have hRL_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s₀ * t) * initializedRLDerivOrder 2 α a f_in f t) (Ioi 0) :=
    IntegrableOn.congr_fun hD_int (fun t ht ↦ by rw [hRL_eq ht]) measurableSet_Ioi
  have hCap_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s₀ * t) * initializedCaputoDerivOrder 2 α a f_in f t) (Ioi 0) :=
    IntegrableOn.congr_fun hD_int (fun t ht ↦ by rw [hCap_eq ht]) measurableSet_Ioi
  have hlap : ∀ s ≥ s₀,
      realLaplaceTransform (initializedRLDerivOrder 2 α a f_in f) s =
        realLaplaceTransform (initializedCaputoDerivOrder 2 α a f_in f) s := fun s hs ↦
    laplace_initializedRLDeriv_eq_caputo_order12 hα1 hα2 ha (lt_of_lt_of_le hs₀ hs)
      hf_in hf h_left h_match hbound
  exact fun t ht ↦ eqOn_of_realLaplaceTransform_eq hRL_cont hCap_cont hRL_int hCap_int hlap ht

/-- Corollary on canonical `MeasureTheory` fractional derivative carriers: for $1 < \alpha < 2$
and $t > 0$, the left-sided Riemann–Liouville and Caputo fractional derivatives of order $\alpha$
anchored at $-a$ agree on `compositeHistory a f_in f`. -/
theorem riemannLiouvilleDerivOrder_eq_caputoDerivOrder_composite_order12 {α a C c : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ha : 0 ≤ a) {f_in f : ℝ → ℝ}
    (hf_in : ContDiff ℝ 2 f_in) (hf : ContDiff ℝ 2 f)
    (h_left : ∀ k < 2, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < 2, iteratedDeriv k f_in 0 = iteratedDeriv k f 0)
    (hbound : ∀ k ≤ 2, ∀ τ ≥ 0, |iteratedDeriv k f τ| ≤ C * Real.exp (c * τ)) :
    ∀ t > 0, riemannLiouvilleDerivOrder 2 α (-a) (compositeHistory a f_in f) t =
      caputoDerivOrder 2 α (-a) (compositeHistory a f_in f) t := by
  intro t ht
  rw [← initializedRLDerivOrder_eq_riemannLiouvilleDerivOrder_composite (n := 2)
      (by norm_num; exact hα2) ha ht hf_in.continuous.continuousOn hf.continuous.continuousOn,
    ← initializedCaputoDerivOrder_eq_caputoDerivOrder_composite (n := 2)
      (by norm_num; exact hα2) ha ht
      (hf_in.continuous_iteratedDeriv 2 le_rfl).continuousOn
      (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn]
  exact initializedRLDeriv_eq_initializedCaputoDeriv_order12 hα1 hα2 ha hf_in hf h_left h_match
    hbound t ht

/-- Pointwise equivalence of the initialized Riemann–Liouville and initialized Caputo fractional
derivatives of order $1 < \alpha < 2$ without an exponential growth hypothesis, proved directly by
differentiating under the diffusive integral sign. -/
theorem initializedRLDeriv_eq_initializedCaputoDeriv_order12_of_contDiff {α a : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ha : 0 ≤ a) {f_in f : ℝ → ℝ}
    (hf_in : ContDiff ℝ 2 f_in) (hf : ContDiff ℝ 2 f)
    (h_left : ∀ k < 2, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < 2, iteratedDeriv k f_in 0 = iteratedDeriv k f 0) :
    ∀ t > 0, initializedRLDerivOrder 2 α a f_in f t =
      initializedCaputoDerivOrder 2 α a f_in f t := by
  intro t ht
  rw [initializedRLDerivOrder_def, show ((2 : ℕ) : ℝ) - α = 2 - α by norm_num,
    iteratedDeriv_initializedRLIntegral_eq_diffusive (n := 2) (k := 2) le_rfl
      (by linarith) (by linarith) ha ht hf_in hf h_left h_match,
    ← caputo_diffusive_model_order12 hα1 hα2 ha ht
      (hf_in.continuous_iteratedDeriv 2 le_rfl).continuousOn
      (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn]

/-- Canonical-carrier equivalence of left-sided `MeasureTheory.riemannLiouvilleDerivOrder` and
`MeasureTheory.caputoDerivOrder` on `compositeHistory a f_in f` for order $1 < \alpha < 2$ without
an exponential growth hypothesis. -/
theorem riemannLiouvilleDerivOrder_eq_caputo_composite_order12_of_contDiff {α a : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ha : 0 ≤ a) {f_in f : ℝ → ℝ}
    (hf_in : ContDiff ℝ 2 f_in) (hf : ContDiff ℝ 2 f)
    (h_left : ∀ k < 2, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < 2, iteratedDeriv k f_in 0 = iteratedDeriv k f 0) :
    ∀ t > 0, riemannLiouvilleDerivOrder 2 α (-a) (compositeHistory a f_in f) t =
      caputoDerivOrder 2 α (-a) (compositeHistory a f_in f) t := by
  intro t ht
  rw [← initializedRLDerivOrder_eq_riemannLiouvilleDerivOrder_composite (n := 2)
      (by norm_num; exact hα2) ha ht hf_in.continuous.continuousOn hf.continuous.continuousOn,
    ← initializedCaputoDerivOrder_eq_caputoDerivOrder_composite (n := 2)
      (by norm_num; exact hα2) ha ht
      (hf_in.continuous_iteratedDeriv 2 le_rfl).continuousOn
      (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn]
  exact initializedRLDeriv_eq_initializedCaputoDeriv_order12_of_contDiff hα1 hα2 ha hf_in hf
    h_left h_match t ht

end Papers.arxiv_1811_11537
