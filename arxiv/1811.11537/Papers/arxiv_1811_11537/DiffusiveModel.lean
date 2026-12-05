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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1811_11537.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Diffusive Representation of Uninitialized and Initialized Fractional Integrals

Formalizes §2.3 (Lemmas 1 and 2) of Jian Yuan, Guozhong Xiu, and Bao Shi, *Equivalence of the
Initialized Riemann-Liouville Derivatives and the Initialized Caputo Derivatives*
(`arXiv:1811.11537v1`):

- uninitialized and initialized frequency-distributed ODE states $z_0(\omega, t)$ and
  $z(\omega, t)$, decay bounds, and scalar ODE uniqueness;
- Lemma 1: diffusive representation of the uninitialized Riemann–Liouville fractional integral
  ${}_0 d_t^{-\alpha} f(t)$;
- Lemma 2: diffusive representation of the initialized Riemann–Liouville fractional integral
  ${}_0 D_t^{-\alpha} f(t)$ with the corrected distributed initial condition
  $z(\omega, 0) = \int_{-a}^0 e^{\omega\tau} f_{\mathrm{in}}(\tau)\,\mathrm{d}\tau$.

## Main declarations

- `Papers.arxiv_1811_11537.uninitDiffusiveState`, `hasDerivAt_uninitDiffusiveState`
- `Papers.arxiv_1811_11537.initDiffusiveState0`, `abs_initDiffusiveState0_le`
- `Papers.arxiv_1811_11537.initDiffusiveState`, `hasDerivAt_initDiffusiveState`,
  `eq_initDiffusiveState_of_hasDerivAt`
- `Papers.arxiv_1811_11537.lemma1_uninit_diffusive_repr_state`,
  `Papers.arxiv_1811_11537.lemma1_uninit_diffusive_repr`
- `Papers.arxiv_1811_11537.initFunc_eq_diffusive_integral`,
  `Papers.arxiv_1811_11537.lemma2_init_diffusive_repr_state`,
  `Papers.arxiv_1811_11537.lemma2_init_diffusive_repr`

## Source correspondence

`main.tex` (`arXiv:1811.11537v1`):
- §2.3 Lemma 1 (lines 83–91): `uninitDiffusiveState`, `hasDerivAt_uninitDiffusiveState`,
  `lemma1_uninit_diffusive_repr_state`, `lemma1_uninit_diffusive_repr`.
- §2.3 Lemma 2 (lines 92–99): `initDiffusiveState0`, `initDiffusiveState`,
  `hasDerivAt_initDiffusiveState`, `initFunc_eq_diffusive_integral`,
  `lemma2_init_diffusive_repr_state`, `lemma2_init_diffusive_repr`.

## Formalization Notes

In `arXiv:1811.11537v1`, Lemma 2 (line 95) writes the distributed initial state as
$\int_{-a}^0 e^{-\omega\tau} f_{\mathrm{in}}(\tau)\,\mathrm{d}\tau$, whose sign in the exponent
causes divergence of the diffusive integral for $0 < t < a$. Here `initDiffusiveState0` uses the
corrected kernel $e^{\omega\tau} = e^{-\omega(0 - \tau)}$; see `README.md#formalization-notes` and
`ErrataWitnesses`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1811_11537

/-! ### Frequency-Distributed Diffusive State and ODE Uniqueness -/

/-- Uninitialized frequency-distributed state
$z_0(\omega, t) = \int_0^t e^{-\omega(t - \tau)} f(\tau)\,\mathrm{d}\tau$ solving
$\partial_t z_0(\omega, t) = -\omega z_0(\omega, t) + f(t)$ with $z_0(\omega, 0) = 0$. -/
noncomputable def uninitDiffusiveState (f : ℝ → ℝ) (ω t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, Real.exp (-ω * (t - τ)) * f τ

/-- Definitional unfolding of `uninitDiffusiveState`. -/
lemma uninitDiffusiveState_def (f : ℝ → ℝ) (ω t : ℝ) :
    uninitDiffusiveState f ω t = ∫ τ in (0 : ℝ)..t, Real.exp (-ω * (t - τ)) * f τ := by
  rw [uninitDiffusiveState]

@[simp] theorem uninitDiffusiveState_zero (f : ℝ → ℝ) (ω : ℝ) :
    uninitDiffusiveState f ω 0 = 0 := by
  rw [uninitDiffusiveState_def, intervalIntegral.integral_same]

/-- Factorization $z_0(\omega, t) = e^{-\omega t} \int_0^t e^{\omega \tau} f(\tau)\,
\mathrm{d}\tau$. -/
theorem uninitDiffusiveState_eq_exp_mul (f : ℝ → ℝ) (ω t : ℝ) :
    uninitDiffusiveState f ω t =
      Real.exp (-ω * t) * ∫ τ in (0 : ℝ)..t, Real.exp (ω * τ) * f τ := by
  rw [uninitDiffusiveState_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- The uninitialized diffusive state solves $\partial_t z_0(\omega, t) = -\omega z_0(\omega, t) +
f(t)$ for continuous $f$. -/
theorem hasDerivAt_uninitDiffusiveState {f : ℝ → ℝ} (hf : Continuous f) (ω t : ℝ) :
    HasDerivAt (fun s ↦ uninitDiffusiveState f ω s)
      (-ω * uninitDiffusiveState f ω t + f t) t := by
  have hfun : (fun s ↦ uninitDiffusiveState f ω s) =
      fun s ↦ Real.exp (-ω * s) * ∫ τ in (0 : ℝ)..s, Real.exp (ω * τ) * f τ :=
    funext (uninitDiffusiveState_eq_exp_mul f ω)
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-ω * s)) (-ω * Real.exp (-ω * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-ω)).exp
  have hcont : Continuous (fun τ : ℝ ↦ Real.exp (ω * τ) * f τ) := by fun_prop
  have h2 : HasDerivAt (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, Real.exp (ω * τ) * f τ)
      (Real.exp (ω * t) * f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
  convert h1.mul h2 using 1
  rw [uninitDiffusiveState_eq_exp_mul]
  have hexp : Real.exp (-ω * t) * Real.exp (ω * t) = 1 := by
    rw [← Real.exp_add, show -ω * t + ω * t = 0 by ring, Real.exp_zero]
  symm
  calc -ω * Real.exp (-ω * t) * (∫ τ in (0 : ℝ)..t, Real.exp (ω * τ) * f τ) +
        Real.exp (-ω * t) * (Real.exp (ω * t) * f t)
      = -ω * (Real.exp (-ω * t) * ∫ τ in (0 : ℝ)..t, Real.exp (ω * τ) * f τ) +
        (Real.exp (-ω * t) * Real.exp (ω * t)) * f t := by ring
    _ = -ω * (Real.exp (-ω * t) * ∫ τ in (0 : ℝ)..t, Real.exp (ω * τ) * f τ) + f t := by
        rw [hexp, one_mul]

/-- Distributed initial state at $t = 0$ (with the corrected exponent sign $e^{\omega\tau} =
e^{-\omega(0 - \tau)}$):
$z(\omega, 0) = \int_{-a}^0 e^{\omega\tau} f_{\mathrm{in}}(\tau)\,\mathrm{d}\tau$. -/
noncomputable def initDiffusiveState0 (a : ℝ) (f_in : ℝ → ℝ) (ω : ℝ) : ℝ :=
  ∫ τ in (-a)..(0 : ℝ), Real.exp (ω * τ) * f_in τ

/-- Definitional unfolding of `initDiffusiveState0`. -/
lemma initDiffusiveState0_def (a : ℝ) (f_in : ℝ → ℝ) (ω : ℝ) :
    initDiffusiveState0 a f_in ω = ∫ τ in (-a)..(0 : ℝ), Real.exp (ω * τ) * f_in τ := by
  rw [initDiffusiveState0]

@[simp] theorem initDiffusiveState0_zero_right (f_in : ℝ → ℝ) (ω : ℝ) :
    initDiffusiveState0 0 f_in ω = 0 := by
  rw [initDiffusiveState0_def, neg_zero, intervalIntegral.integral_same]

/-- Uniform decay bound $|z(\omega, 0)| \le M \min(a, \omega^{-1})$ for $\omega > 0$ when
$|f_{\mathrm{in}}(\tau)| \le M$ on $[-a, 0]$. -/
theorem abs_initDiffusiveState0_le {a M ω : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (hω : 0 < ω)
    {f_in : ℝ → ℝ} (hf_in : ContinuousOn f_in (Icc (-a) 0))
    (hbound : ∀ τ ∈ Icc (-a) 0, |f_in τ| ≤ M) :
    |initDiffusiveState0 a f_in ω| ≤ M * min a ω⁻¹ := by
  rw [initDiffusiveState0_def]
  have hexp_cont : Continuous (fun τ : ℝ ↦ Real.exp (ω * τ)) := by fun_prop
  have hint_exp : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (ω * τ) * M) volume (-a) 0 :=
    (hexp_cont.mul continuous_const).intervalIntegrable _ _
  have hint_f : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (ω * τ) * f_in τ) volume (-a) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    exact (hexp_cont.continuousOn.mul hf_in).integrableOn_Icc
  have habs : |∫ τ in (-a)..(0 : ℝ), Real.exp (ω * τ) * f_in τ| ≤
      ∫ τ in (-a)..(0 : ℝ), Real.exp (ω * τ) * M := by
    calc |∫ τ in (-a)..(0 : ℝ), Real.exp (ω * τ) * f_in τ|
        ≤ ∫ τ in (-a)..(0 : ℝ), |Real.exp (ω * τ) * f_in τ| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ τ in (-a)..(0 : ℝ), Real.exp (ω * τ) * M := by
          refine intervalIntegral.integral_mono_on (by linarith) hint_f.abs hint_exp fun τ hτ ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (hbound τ hτ) (Real.exp_pos _).le
  refine habs.trans ?_
  rw [mul_min_of_nonneg _ _ hM, le_min_iff]
  constructor
  · have hle1 : ∫ τ in (-a)..(0 : ℝ), Real.exp (ω * τ) * M ≤ ∫ _ in (-a)..(0 : ℝ), M := by
      refine intervalIntegral.integral_mono_on (by linarith) hint_exp
        intervalIntegrable_const fun τ hτ ↦ ?_
      have hexp1 : Real.exp (ω * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hω.le hτ.2)
      nlinarith
    simpa [sub_neg_eq_add, zero_add, mul_comm] using hle1
  · have hderiv : ∀ τ ∈ uIcc (-a) 0,
        HasDerivAt (fun x : ℝ ↦ Real.exp (ω * x) * (M * ω⁻¹)) (Real.exp (ω * τ) * M) τ := by
      intro τ _
      have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (ω * x)) (ω * Real.exp (ω * τ)) τ := by
        simpa [mul_comm] using ((hasDerivAt_id τ).const_mul ω).exp
      convert hd.mul_const (M * ω⁻¹) using 1
      field_simp [hω.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_exp]
    simp only [mul_zero, Real.exp_zero, one_mul]
    have hnn : 0 ≤ Real.exp (ω * (-a)) * (M * ω⁻¹) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg hM (inv_nonneg.mpr hω.le))
    linarith

/-- Initialized frequency-distributed state
$z(\omega, t) = e^{-\omega t} z(\omega, 0) + \int_0^t e^{-\omega(t - \tau)} f(\tau)\,\mathrm{d}\tau$
solving $\partial_t z(\omega, t) = -\omega z(\omega, t) + f(t)$ with distributed initial
condition $z(\omega, 0)$. -/
noncomputable def initDiffusiveState (a : ℝ) (f_in f : ℝ → ℝ) (ω t : ℝ) : ℝ :=
  Real.exp (-ω * t) * initDiffusiveState0 a f_in ω + uninitDiffusiveState f ω t

/-- Definitional unfolding of `initDiffusiveState`. -/
lemma initDiffusiveState_def (a : ℝ) (f_in f : ℝ → ℝ) (ω t : ℝ) :
    initDiffusiveState a f_in f ω t =
      Real.exp (-ω * t) * initDiffusiveState0 a f_in ω + uninitDiffusiveState f ω t := by
  rw [initDiffusiveState]

@[simp] theorem initDiffusiveState_zero (a : ℝ) (f_in f : ℝ → ℝ) (ω : ℝ) :
    initDiffusiveState a f_in f ω 0 = initDiffusiveState0 a f_in ω := by
  rw [initDiffusiveState_def, mul_zero, Real.exp_zero, one_mul, uninitDiffusiveState_zero, add_zero]

/-- The initialized diffusive state solves $\partial_t z(\omega, t) = -\omega z(\omega, t) + f(t)$
for continuous $f$. -/
theorem hasDerivAt_initDiffusiveState {a : ℝ} {f_in f : ℝ → ℝ} (hf : Continuous f) (ω t : ℝ) :
    HasDerivAt (fun s ↦ initDiffusiveState a f_in f ω s)
      (-ω * initDiffusiveState a f_in f ω t + f t) t := by
  have hfun : (fun s ↦ initDiffusiveState a f_in f ω s) =
      fun s ↦ Real.exp (-ω * s) * initDiffusiveState0 a f_in ω + uninitDiffusiveState f ω s :=
    funext (initDiffusiveState_def a f_in f ω)
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-ω * s) * initDiffusiveState0 a f_in ω)
      (-ω * (Real.exp (-ω * t) * initDiffusiveState0 a f_in ω)) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-ω * s)) (-ω * Real.exp (-ω * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-ω)).exp
    simpa [mul_assoc] using hd.mul_const (initDiffusiveState0 a f_in ω)
  convert h1.add (hasDerivAt_uninitDiffusiveState hf ω t) using 1
  rw [initDiffusiveState_def]; ring

/-- Uniqueness of solutions to the scalar diffusive ODE
$\partial_t z(t) = -\omega z(t) + f(t)$ on $[0, t]$ with initial condition $z(0) = z_0$. -/
theorem eq_initDiffusiveState_of_hasDerivAt {f z : ℝ → ℝ} {ω z₀ t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t))
    (hode : ∀ s ∈ Icc 0 t, HasDerivAt z (-ω * z s + f s) s) (hz0 : z 0 = z₀) :
    z t = Real.exp (-ω * t) * z₀ + uninitDiffusiveState f ω t := by
  have hderiv : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun u : ℝ ↦ Real.exp (ω * u) * z u) (Real.exp (ω * s) * f s) s := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (ω * u)) (ω * Real.exp (ω * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul ω).exp
    convert he.mul (hode s hs) using 1
    ring
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (ω * s)) := by fun_prop
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (ω * s) * f s) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact (hexp_cont.continuousOn.mul hf).integrableOn_Icc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [mul_zero, Real.exp_zero, one_mul, hz0] at hftc
  have hzt : Real.exp (ω * t) * z t = z₀ + ∫ s in (0 : ℝ)..t, Real.exp (ω * s) * f s := by
    linarith
  have hmul := congrArg (Real.exp (-ω * t) * ·) hzt
  have hexp : Real.exp (-ω * t) * Real.exp (ω * t) = 1 := by
    rw [← Real.exp_add, show -ω * t + ω * t = 0 by ring, Real.exp_zero]
  rw [← mul_assoc, hexp, one_mul, mul_add, ← uninitDiffusiveState_eq_exp_mul] at hmul
  exact hmul

/-! ### Lemmas 1 and 2: Diffusive Representations of Fractional Integrals -/

private lemma integrableOn_prod_diffusive_Ioo {α c d t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hdt : d ≤ t) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc c d)) :
    Integrable (Function.uncurry fun τ ω : ℝ ↦
      diffusiveKernel α ω * (Real.exp (-ω * (t - τ)) * g τ))
      ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioi 0))) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hmeas : AEStronglyMeasurable (Function.uncurry fun τ ω : ℝ ↦
      diffusiveKernel α ω * (Real.exp (-ω * (t - τ)) * g τ))
      ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioi 0))) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ diffusiveKernel α p.2)
        ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioi 0))) :=
      ((continuousOn_diffusiveKernel α).aestronglyMeasurable measurableSet_Ioi).comp_snd
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Real.exp (-p.2 * (t - p.1)))
        ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioi 0))) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1)
        ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioi 0))) :=
      ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).comp_fst
    exact h1.mul (h2.mul h3)
  rw [integrable_prod_iff hmeas]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hsub : 0 < t - τ := by linarith [hτ.2]
    exact IntegrableOn.congr_fun
      ((integrableOn_diffusiveKernel_mul_exp hα0 hα1 hsub).mul_const (g τ))
      (fun ω _ ↦ by dsimp [Function.uncurry]; ring) measurableSet_Ioi
  · have hrl : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (α - 1) / Real.Gamma α * max M 0)
        (Ioo c d) := by
      have hfull : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (α - 1) / Real.Gamma α * max M 0)
          (Ioo c t) := by
        simpa only [riemannLiouvilleIntegrable_iff, smul_eq_mul] using
          (continuousOn_const (c := max M 0)).riemannLiouvilleIntegrable hα0
      exact hfull.mono_set (Ioo_subset_Ioo_right hdt)
    refine hrl.mono' hmeas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hsub : 0 < t - τ := by linarith [hτ.2]
    have hnorm : ∀ ω ∈ Ioi (0 : ℝ),
        ‖diffusiveKernel α ω * (Real.exp (-ω * (t - τ)) * g τ)‖ ≤
          (diffusiveKernel α ω * Real.exp (-ω * (t - τ))) * max M 0 := by
      intro ω hω
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (diffusiveKernel_nonneg hα0 hα1 hω), abs_of_pos (Real.exp_pos _),
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((hM τ (Ioo_subset_Icc_self hτ)).trans (le_max_left _ _))
        (mul_nonneg (diffusiveKernel_nonneg hα0 hα1 hω) (Real.exp_pos _).le)
    have hint1 : IntegrableOn
        (fun ω : ℝ ↦ ‖diffusiveKernel α ω * (Real.exp (-ω * (t - τ)) * g τ)‖) (Ioi 0) :=
      IntegrableOn.congr_fun
        ((integrableOn_diffusiveKernel_mul_exp hα0 hα1 hsub).mul_const (g τ)).norm
        (fun ω _ ↦ by simp [mul_assoc]) measurableSet_Ioi
    have hint2 := (integrableOn_diffusiveKernel_mul_exp hα0 hα1 hsub).mul_const (max M 0)
    have hle := setIntegral_mono_on hint1 hint2 measurableSet_Ioi hnorm
    rw [integral_mul_const, integral_diffusiveKernel_mul_exp hα0 hα1 hsub] at hle
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hle

/-- Explicit diffusive representation of the uninitialized Riemann–Liouville fractional integral:
for $0 < \alpha < 1$ and $t > 0$,
${}_0 d_t^{-\alpha} f(t) = \int_0^\infty \mu_\alpha(\omega) z_0(\omega, t)\,\mathrm{d}\omega$. -/
theorem lemma1_uninit_diffusive_repr_state {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 t)) :
    riemannLiouvilleIntegral α 0 f t =
      ∫ ω in Ioi (0 : ℝ), diffusiveKernel α ω * uninitDiffusiveState f ω t := by
  have hprod := integrableOn_prod_diffusive_Ioo hα0 hα1 le_rfl hf
  have hswap := integral_integral_swap hprod
  have hright : ∫ ω in Ioi (0 : ℝ), diffusiveKernel α ω * uninitDiffusiveState f ω t =
      ∫ ω in Ioi (0 : ℝ), ∫ τ in Ioo 0 t,
        diffusiveKernel α ω * (Real.exp (-ω * (t - τ)) * f τ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ ?_
    rw [uninitDiffusiveState_def, intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  rw [hright, ← hswap, riemannLiouvilleIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  simp only [smul_eq_mul]
  have hpull : (fun ω : ℝ ↦ diffusiveKernel α ω * (Real.exp (-ω * (t - τ)) * f τ)) =
      fun ω ↦ (diffusiveKernel α ω * Real.exp (-ω * (t - τ))) * f τ := by
    ext ω; ring
  rw [hpull, integral_mul_const, integral_diffusiveKernel_mul_exp hα0 hα1 (sub_pos.mpr hτ.2)]

/-- Diffusive representation of the uninitialized Riemann–Liouville fractional integral: for any
solution $z(\omega, t)$ of $\partial_t z(\omega, t) = -\omega z(\omega, t) + f(t)$ with zero
initial condition $z(\omega, 0) = 0$,
${}_0 d_t^{-\alpha} f(t) = \int_0^\infty \mu_\alpha(\omega) z(\omega, t)\,\mathrm{d}\omega$. -/
theorem lemma1_uninit_diffusive_repr {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 t)) {z : ℝ → ℝ → ℝ}
    (hode : ∀ ω > 0, ∀ s ∈ Icc 0 t, HasDerivAt (z ω) (-ω * z ω s + f s) s)
    (hz0 : ∀ ω > 0, z ω 0 = 0) :
    riemannLiouvilleIntegral α 0 f t =
      ∫ ω in Ioi (0 : ℝ), diffusiveKernel α ω * z ω t := by
  rw [lemma1_uninit_diffusive_repr_state hα0 hα1 ht hf]
  refine setIntegral_congr_fun measurableSet_Ioi fun ω hω ↦ ?_
  have heq := eq_initDiffusiveState_of_hasDerivAt ht.le hf (hode ω hω) (hz0 ω hω)
  rw [mul_zero, zero_add] at heq
  rw [heq]

/-- Diffusive representation of the initialization function $\psi(t)$ for $0 < \alpha < 1$,
$a \ge 0$, and $t > 0$:
$\psi(t) = \int_0^\infty \mu_\alpha(\omega) e^{-\omega t} z(\omega, 0)\,\mathrm{d}\omega$. -/
theorem initFunc_eq_diffusive_integral {α a t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : 0 ≤ a) (ht : 0 < t) {f_in : ℝ → ℝ} (hf_in : ContinuousOn f_in (Icc (-a) 0)) :
    initFunc α a f_in t =
      ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel α ω * (Real.exp (-ω * t) * initDiffusiveState0 a f_in ω) := by
  have hprod := integrableOn_prod_diffusive_Ioo hα0 hα1 ht.le hf_in
  have hswap := integral_integral_swap hprod
  have hright : ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel α ω * (Real.exp (-ω * t) * initDiffusiveState0 a f_in ω) =
      ∫ ω in Ioi (0 : ℝ), ∫ τ in Ioo (-a) 0,
        diffusiveKernel α ω * (Real.exp (-ω * (t - τ)) * f_in τ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ ?_
    rw [initDiffusiveState0_def, intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    have hexp : Real.exp (-ω * t) * Real.exp (ω * τ) = Real.exp (-ω * (t - τ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc diffusiveKernel α ω * (Real.exp (-ω * t) * (Real.exp (ω * τ) * f_in τ))
        = diffusiveKernel α ω * ((Real.exp (-ω * t) * Real.exp (ω * τ)) * f_in τ) := by ring
      _ = diffusiveKernel α ω * (Real.exp (-ω * (t - τ)) * f_in τ) := by rw [hexp]
  rw [hright, ← hswap, initFunc_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  have hpull : (fun ω : ℝ ↦ diffusiveKernel α ω * (Real.exp (-ω * (t - τ)) * f_in τ)) =
      fun ω ↦ (diffusiveKernel α ω * Real.exp (-ω * (t - τ))) * f_in τ := by
    ext ω; ring
  rw [hpull, integral_mul_const, integral_diffusiveKernel_mul_exp hα0 hα1 (by linarith [hτ.2])]

/-- Explicit diffusive representation of the initialized Riemann–Liouville fractional integral: for
$0 < \alpha < 1$, $a \ge 0$, and $t > 0$,
${}_0 D_t^{-\alpha} f(t) = \int_0^\infty \mu_\alpha(\omega) z(\omega, t)\,\mathrm{d}\omega$. -/
theorem lemma2_init_diffusive_repr_state {α a t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : 0 ≤ a) (ht : 0 < t) {f_in f : ℝ → ℝ}
    (hf_in : ContinuousOn f_in (Icc (-a) 0)) (hf : ContinuousOn f (Icc 0 t)) :
    initializedRLIntegral α a f_in f t =
      ∫ ω in Ioi (0 : ℝ), diffusiveKernel α ω * initDiffusiveState a f_in f ω t := by
  have hint_u : IntegrableOn (fun ω : ℝ ↦ diffusiveKernel α ω * uninitDiffusiveState f ω t)
      (Ioi 0) := by
    have h1 := (integrableOn_prod_diffusive_Ioo hα0 hα1 le_rfl hf).integral_prod_right
    refine IntegrableOn.congr_fun h1 (fun ω _ ↦ ?_) measurableSet_Ioi
    rw [uninitDiffusiveState_def, intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    rfl
  have hint_i : IntegrableOn (fun ω : ℝ ↦
      diffusiveKernel α ω * (Real.exp (-ω * t) * initDiffusiveState0 a f_in ω)) (Ioi 0) := by
    have h1 := (integrableOn_prod_diffusive_Ioo hα0 hα1 ht.le hf_in).integral_prod_right
    refine IntegrableOn.congr_fun h1 (fun ω _ ↦ ?_) measurableSet_Ioi
    rw [initDiffusiveState0_def, intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    dsimp [Function.uncurry]
    have hexp : Real.exp (-ω * t) * Real.exp (ω * τ) = Real.exp (-ω * (t - τ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc diffusiveKernel α ω * (Real.exp (-ω * (t - τ)) * f_in τ)
        = diffusiveKernel α ω * ((Real.exp (-ω * t) * Real.exp (ω * τ)) * f_in τ) := by rw [hexp]
      _ = diffusiveKernel α ω * (Real.exp (-ω * t) * (Real.exp (ω * τ) * f_in τ)) := by ring
  rw [initializedRLIntegral_def, lemma1_uninit_diffusive_repr_state hα0 hα1 ht hf,
    initFunc_eq_diffusive_integral hα0 hα1 ha ht hf_in, add_comm, ← integral_add hint_i hint_u]
  refine setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ ?_
  rw [initDiffusiveState_def, mul_add]

/-- Diffusive representation of the initialized Riemann–Liouville fractional integral: for any
solution $z(\omega, t)$ of $\partial_t z(\omega, t) = -\omega z(\omega, t) + f(t)$ with
distributed initial condition
$z(\omega, 0) = \int_{-a}^0 e^{\omega\tau} f_{\mathrm{in}}(\tau)\,\mathrm{d}\tau$,
${}_0 D_t^{-\alpha} f(t) = \int_0^\infty \mu_\alpha(\omega) z(\omega, t)\,\mathrm{d}\omega$. -/
theorem lemma2_init_diffusive_repr {α a t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : 0 ≤ a) (ht : 0 < t) {f_in f : ℝ → ℝ}
    (hf_in : ContinuousOn f_in (Icc (-a) 0)) (hf : ContinuousOn f (Icc 0 t))
    {z : ℝ → ℝ → ℝ}
    (hode : ∀ ω > 0, ∀ s ∈ Icc 0 t, HasDerivAt (z ω) (-ω * z ω s + f s) s)
    (hz0 : ∀ ω > 0, z ω 0 = initDiffusiveState0 a f_in ω) :
    initializedRLIntegral α a f_in f t =
      ∫ ω in Ioi (0 : ℝ), diffusiveKernel α ω * z ω t := by
  rw [lemma2_init_diffusive_repr_state hα0 hα1 ha ht hf_in hf]
  refine setIntegral_congr_fun measurableSet_Ioi fun ω hω ↦ ?_
  rw [eq_initDiffusiveState_of_hasDerivAt ht.le hf (hode ω hω) (hz0 ω hω),
    initDiffusiveState_def]

end Papers.arxiv_1811_11537
