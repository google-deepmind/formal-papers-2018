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

public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Core Definitions and Canonical Carrier Bridges for Initialized Fractional Calculus

Defines the frequency-distributed diffusive kernel, the composite history function, the
initialization function, and the initialized Riemann–Liouville and Caputo fractional integrals
and derivatives of Jian Yuan, Guozhong Xiu, and Bao Shi, *Equivalence of the Initialized
Riemann-Liouville Derivatives and the Initialized Caputo Derivatives* (`arXiv:1811.11537v1`),
and bridges them directly to canonical `MeasureTheory` fractional calculus carriers.

## Main declarations

- `Papers.arxiv_1811_11537.diffusiveKernel`, `integral_diffusiveKernel_mul_exp`,
  `integral_diffusiveKernel_div_add`, `integrableOn_diffusiveKernel_mul_min_inv`
- `Papers.arxiv_1811_11537.compositeHistory`, `initFunc`, `initializedRLIntegral`,
  `initializedRLIntegral_eq_riemannLiouvilleIntegral_composite`
- `Papers.arxiv_1811_11537.initializedRLDeriv`, `initializedCaputoDeriv`,
  `initializedRLDerivOrder`, `initializedCaputoDerivOrder`
- `Papers.arxiv_1811_11537.initializedRLDerivOrder_eq_riemannLiouvilleDerivOrder_composite`,
  `Papers.arxiv_1811_11537.initializedCaputoDerivOrder_eq_caputoDerivOrder_composite`

## Source correspondence

`main.tex` (`arXiv:1811.11537v1`):
- §2.1 (lines 45–66, Eqs. (1)–(3)): `diffusiveKernel`, `integral_diffusiveKernel_mul_exp`,
  `integral_diffusiveKernel_div_add`.
- §2.2 (lines 68–81): `compositeHistory`, `initFunc`, `initializedRLIntegral`,
  `initializedRLIntegral_eq_riemannLiouvilleIntegral_composite`.
- §3–§5 operator definitions (lines 104, 149, 214, 251, 306, 374): `initializedRLDeriv`,
  `initializedCaputoDeriv`, `initializedRLDerivOrder`, `initializedCaputoDerivOrder` and bridges
  to canonical `MeasureTheory` fractional derivatives.

## Formalization Notes

None in the definitions contained in this module; see `README.md#formalization-notes` for
discrepancies in subsequent
sections.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1811_11537

/-! ### Diffusive Kernel and Spectral Identities -/

/-- Frequency-distributed diffusive weight
$\mu_\alpha(\omega) = \frac{\sin(\alpha\pi)}{\pi} \omega^{-\alpha}$ for $0 < \alpha < 1$. -/
noncomputable def diffusiveKernel (α ω : ℝ) : ℝ :=
  Real.sin (α * Real.pi) / Real.pi * ω ^ (-α)

/-- Definitional unfolding of `diffusiveKernel`. -/
lemma diffusiveKernel_def (α ω : ℝ) :
    diffusiveKernel α ω = Real.sin (α * Real.pi) / Real.pi * ω ^ (-α) := by
  rw [diffusiveKernel]

/-- Positivity of `diffusiveKernel α ω` for $0 < \alpha < 1$ and $\omega > 0$. -/
theorem diffusiveKernel_pos {α ω : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hω : 0 < ω) :
    0 < diffusiveKernel α ω := by
  rw [diffusiveKernel_def]
  have hsin : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  exact mul_pos (div_pos hsin Real.pi_pos) (Real.rpow_pos_of_pos hω _)

/-- Nonnegativity of `diffusiveKernel α ω` for $0 < \alpha < 1$ and $\omega > 0$. -/
theorem diffusiveKernel_nonneg {α ω : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hω : 0 < ω) :
    0 ≤ diffusiveKernel α ω :=
  (diffusiveKernel_pos hα0 hα1 hω).le

/-- Continuity of `diffusiveKernel α` on $(0, \infty)$. -/
theorem continuousOn_diffusiveKernel (α : ℝ) : ContinuousOn (diffusiveKernel α) (Ioi 0) := by
  have heq : diffusiveKernel α = fun ω ↦ Real.sin (α * Real.pi) / Real.pi * ω ^ (-α) :=
    funext (diffusiveKernel_def α)
  rw [heq]
  exact continuousOn_const.mul
    (ContinuousOn.rpow_const continuousOn_id fun ω hω ↦ Or.inl (mem_Ioi.mp hω).ne')

/-- Integrability of $\omega \mapsto \mu_\alpha(\omega) / (s + \omega)$ on $(0, \infty)$ for
$0 < \alpha < 1$ and $s > 0$. -/
theorem integrableOn_diffusiveKernel_div_add {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    IntegrableOn (fun ω : ℝ ↦ diffusiveKernel α ω / (s + ω)) (Ioi 0) := by
  have h := TauCeti.integrableOn_rpow_div_add (1 - α) s (by linarith) (by linarith) hs
  refine IntegrableOn.congr_fun (h.const_mul (Real.sin (α * Real.pi) / Real.pi))
    (fun ω _ ↦ ?_) measurableSet_Ioi
  rw [diffusiveKernel_def, show (1 - α) - 1 = -α by ring, add_comm s ω, mul_div_assoc]

/-- Stieltjes spectral identity
$\int_0^\infty \frac{\mu_\alpha(\omega)}{s + \omega}\,\mathrm{d}\omega = s^{-\alpha}$ for
$0 < \alpha < 1$ and $s > 0$. -/
theorem integral_diffusiveKernel_div_add {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    ∫ ω in Ioi (0 : ℝ), diffusiveKernel α ω / (s + ω) = s ^ (-α) := by
  have h1 : (fun ω : ℝ ↦ diffusiveKernel α ω / (s + ω)) =
      fun ω ↦ (Real.sin (α * Real.pi) / Real.pi) * (ω ^ ((1 - α) - 1) / (ω + s)) := by
    ext ω
    rw [diffusiveKernel_def, show (1 - α) - 1 = -α by ring, add_comm s ω, mul_div_assoc]
  rw [h1, integral_const_mul,
    TauCeti.integral_rpow_div_add (1 - α) s (by linarith) (by linarith) hs]
  have hsin_eq : Real.sin (Real.pi * (1 - α)) = Real.sin (α * Real.pi) := by
    rw [show Real.pi * (1 - α) = Real.pi - α * Real.pi by ring, Real.sin_pi_sub]
  have hsin_ne : Real.sin (α * Real.pi) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (by nlinarith [Real.pi_pos])).ne'
  rw [hsin_eq, show (1 - α) - 1 = -α by ring]
  field_simp [hsin_ne, Real.pi_pos.ne']

/-- Integrability of $\omega \mapsto \mu_\alpha(\omega) e^{-\omega u}$ on $(0, \infty)$ for
$0 < \alpha < 1$ and $u > 0$. -/
theorem integrableOn_diffusiveKernel_mul_exp {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) :
    IntegrableOn (fun ω : ℝ ↦ diffusiveKernel α ω * Real.exp (-ω * u)) (Ioi 0) := by
  have hdom : IntegrableOn (fun ω : ℝ ↦ u⁻¹ * (diffusiveKernel α ω / (u⁻¹ + ω))) (Ioi 0) :=
    (integrableOn_diffusiveKernel_div_add hα0 hα1 (inv_pos.mpr hu)).const_mul u⁻¹
  have hmeas : AEStronglyMeasurable (fun ω : ℝ ↦ diffusiveKernel α ω * Real.exp (-ω * u))
      (volume.restrict (Ioi 0)) :=
    ((continuousOn_diffusiveKernel α).aestronglyMeasurable measurableSet_Ioi).mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω (hω : 0 < ω)
  have hμ_nn : 0 ≤ diffusiveKernel α ω := diffusiveKernel_nonneg hα0 hα1 hω
  have hexp_le : Real.exp (-ω * u) ≤ (1 + ω * u)⁻¹ := by
    rw [show -ω * u = -(ω * u) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (ω * u)])
  have hdiv : u⁻¹ * (diffusiveKernel α ω / (u⁻¹ + ω)) =
      diffusiveKernel α ω * (1 + ω * u)⁻¹ := by
    have hne : u⁻¹ + ω ≠ 0 := by positivity
    have hne' : 1 + ω * u ≠ 0 := by positivity
    field_simp [hu.ne', hne, hne']
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hμ_nn (Real.exp_pos _).le), hdiv]
  exact mul_le_mul_of_nonneg_left hexp_le hμ_nn

/-- Laplace-exponential spectral identity
$\int_0^\infty \mu_\alpha(\omega) e^{-\omega u}\,\mathrm{d}\omega = u^{\alpha - 1} / \Gamma(\alpha)$
for $0 < \alpha < 1$ and $u > 0$. -/
theorem integral_diffusiveKernel_mul_exp {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) :
    ∫ ω in Ioi (0 : ℝ), diffusiveKernel α ω * Real.exp (-ω * u) =
      u ^ (α - 1) / Real.Gamma α := by
  have h1 : (fun ω : ℝ ↦ diffusiveKernel α ω * Real.exp (-ω * u)) =
      fun ω ↦ (Real.sin (α * Real.pi) / Real.pi) *
        (ω ^ ((1 - α) - 1) * Real.exp (-(u * ω))) := by
    ext ω
    rw [diffusiveKernel_def, show (1 - α) - 1 = -α by ring, show -(u * ω) = -ω * u by ring]
    ring
  rw [h1, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < 1 - α) hu]
  have hrefl := Real.Gamma_mul_Gamma_one_sub α
  have hsin_ne : Real.sin (α * Real.pi) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (by nlinarith [Real.pi_pos])).ne'
  have hgam_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hpow : (1 / u) ^ (1 - α) = u ^ (α - 1) := by
    rw [one_div, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]
    congr 1; ring
  rw [show Real.pi * α = α * Real.pi by ring] at hrefl
  have hgam_one_sub : Real.Gamma (1 - α) = Real.pi / (Real.sin (α * Real.pi) * Real.Gamma α) := by
    rw [eq_div_iff (mul_ne_zero hsin_ne hgam_ne)]
    have hmul := congrArg (· * Real.sin (α * Real.pi)) hrefl
    have hmul' : Real.Gamma α * Real.Gamma (1 - α) * Real.sin (α * Real.pi) = Real.pi := by
      rw [div_mul_cancel₀ _ hsin_ne] at hmul; exact hmul
    linarith
  rw [hpow, hgam_one_sub]
  field_simp [hsin_ne, hgam_ne, hpi_ne]

/-- Integrability of the dominating envelope
$\omega \mapsto \mu_\alpha(\omega) \min(C, \omega^{-1})$ on $(0, \infty)$ for $0 < \alpha < 1$
and $C \ge 0$. -/
theorem integrableOn_diffusiveKernel_mul_min_inv {α C : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hC : 0 ≤ C) :
    IntegrableOn (fun ω : ℝ ↦ diffusiveKernel α ω * min C ω⁻¹) (Ioi 0) := by
  have hdom : IntegrableOn
      (fun ω : ℝ ↦ (2 * C + 2) * (diffusiveKernel α ω / (1 + ω))) (Ioi 0) :=
    (integrableOn_diffusiveKernel_div_add hα0 hα1 one_pos).const_mul (2 * C + 2)
  have hmin_cont : ContinuousOn (fun ω : ℝ ↦ min C ω⁻¹) (Ioi 0) :=
    ContinuousOn.inf continuousOn_const
      (continuousOn_inv₀.mono fun ω hω ↦ (mem_Ioi.mp hω).ne')
  have hmeas : AEStronglyMeasurable (fun ω : ℝ ↦ diffusiveKernel α ω * min C ω⁻¹)
      (volume.restrict (Ioi 0)) :=
    ((continuousOn_diffusiveKernel α).aestronglyMeasurable measurableSet_Ioi).mul
      (hmin_cont.aestronglyMeasurable measurableSet_Ioi)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω (hω : 0 < ω)
  have hμ_nn : 0 ≤ diffusiveKernel α ω := diffusiveKernel_nonneg hα0 hα1 hω
  have hmin_nn : 0 ≤ min C ω⁻¹ := le_min hC (inv_nonneg.mpr hω.le)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hμ_nn hmin_nn),
    show (2 * C + 2) * (diffusiveKernel α ω / (1 + ω)) =
      diffusiveKernel α ω * ((2 * C + 2) / (1 + ω)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hμ_nn
  rw [le_div_iff₀ (by linarith)]
  by_cases hω1 : ω ≤ 1
  · calc min C ω⁻¹ * (1 + ω) ≤ C * (1 + ω) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      _ ≤ C * 2 := mul_le_mul_of_nonneg_left (by linarith) hC
      _ ≤ 2 * C + 2 := by linarith
  · push Not at hω1
    have hinv_le : ω⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hω1.le
    calc min C ω⁻¹ * (1 + ω) ≤ ω⁻¹ * (1 + ω) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ = ω⁻¹ + 1 := by field_simp [hω.ne']
      _ ≤ 2 := by linarith
      _ ≤ 2 * C + 2 := by linarith

/-! ### Composite History Function, Initialization Function, and Initialized Operators -/

/-- Composite history-plus-future function $v(t)$, vanishing for $t < -a$, equal to
$f_{\mathrm{in}}(t)$ on $[-a, 0]$, and equal to $f(t)$ for $t > 0$. -/
noncomputable def compositeHistory (a : ℝ) (f_in f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < -a then 0 else if t ≤ 0 then f_in t else f t

/-- Definitional unfolding of `compositeHistory`. -/
lemma compositeHistory_def (a : ℝ) (f_in f : ℝ → ℝ) (t : ℝ) :
    compositeHistory a f_in f t = if t < -a then 0 else if t ≤ 0 then f_in t else f t := by
  rw [compositeHistory]

@[simp] theorem compositeHistory_of_lt {a t : ℝ} (f_in f : ℝ → ℝ) (ht : t < -a) :
    compositeHistory a f_in f t = 0 := by
  rw [compositeHistory_def, ite_eq_left_iff]; exact fun h ↦ absurd ht h

theorem compositeHistory_of_mem_Icc {a t : ℝ} (f_in f : ℝ → ℝ) (ht : t ∈ Icc (-a) 0) :
    compositeHistory a f_in f t = f_in t := by
  rw [compositeHistory_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.1),
    ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]

theorem compositeHistory_of_pos {a t : ℝ} (ha : 0 ≤ a) (f_in f : ℝ → ℝ) (ht : 0 < t) :
    compositeHistory a f_in f t = f t := by
  rw [compositeHistory_def, ite_eq_right_iff.mpr fun h ↦ by linarith,
    ite_eq_right_iff.mpr fun h ↦ by linarith]

theorem compositeHistory_eqOn_Ioo_neg (a : ℝ) (f_in f : ℝ → ℝ) :
    EqOn (compositeHistory a f_in f) f_in (Ioo (-a) 0) := fun _ ht ↦
  compositeHistory_of_mem_Icc f_in f ⟨ht.1.le, ht.2.le⟩

theorem compositeHistory_eqOn_Ioi {a : ℝ} (ha : 0 ≤ a) (f_in f : ℝ → ℝ) :
    EqOn (compositeHistory a f_in f) f (Ioi 0) := fun _ ht ↦
  compositeHistory_of_pos ha f_in f ht

/-- Initialization function
$\psi(t) = \frac{1}{\Gamma(\alpha)} \int_{-a}^0 (t - \tau)^{\alpha - 1} f_{\mathrm{in}}(\tau)\,
\mathrm{d}\tau$ encoding the hereditary contribution of $[-a, 0]$ for $t > 0$. -/
noncomputable def initFunc (α a : ℝ) (f_in : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioo (-a) 0, ((t - τ) ^ (α - 1) / Real.Gamma α) * f_in τ

/-- Definitional unfolding of `initFunc`. -/
lemma initFunc_def (α a : ℝ) (f_in : ℝ → ℝ) (t : ℝ) :
    initFunc α a f_in t =
      ∫ τ in Ioo (-a) 0, ((t - τ) ^ (α - 1) / Real.Gamma α) * f_in τ := by
  rw [initFunc]

@[simp] theorem initFunc_zero_right (α : ℝ) (f_in : ℝ → ℝ) (t : ℝ) :
    initFunc α 0 f_in t = 0 := by
  rw [initFunc_def, neg_zero, Ioo_self, setIntegral_empty]

theorem initFunc_of_nonpos {α a : ℝ} (ha : a ≤ 0) (f_in : ℝ → ℝ) (t : ℝ) :
    initFunc α a f_in t = 0 := by
  rw [initFunc_def, Ioo_eq_empty_of_le (by linarith), setIntegral_empty]

/-- Initialized Riemann–Liouville fractional integral
${}_0 D_t^{-\alpha} f(t) = {}_0 d_t^{-\alpha} f(t) + \psi(t)$ of order $\alpha > 0$, built on the
canonical `MeasureTheory.riemannLiouvilleIntegral`. -/
noncomputable def initializedRLIntegral (α a : ℝ) (f_in f : ℝ → ℝ) (t : ℝ) : ℝ :=
  riemannLiouvilleIntegral α 0 f t + initFunc α a f_in t

/-- Definitional unfolding of `initializedRLIntegral`. -/
lemma initializedRLIntegral_def (α a : ℝ) (f_in f : ℝ → ℝ) (t : ℝ) :
    initializedRLIntegral α a f_in f t =
      riemannLiouvilleIntegral α 0 f t + initFunc α a f_in t := by
  rw [initializedRLIntegral]

private lemma integrableOn_initFunc_kernel {α a t : ℝ} (ht : 0 < t)
    {f_in : ℝ → ℝ} (hf_in : ContinuousOn f_in (Icc (-a) 0)) :
    IntegrableOn (fun τ : ℝ ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) * f_in τ) (Ioo (-a) 0) := by
  have hcont : ContinuousOn (fun τ : ℝ ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) * f_in τ)
      (Icc (-a) 0) := by
    refine ContinuousOn.mul (ContinuousOn.div_const ?_ _) hf_in
    exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun τ hτ ↦ Or.inl (by linarith [hτ.2])
  exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Bridge to canonical `MeasureTheory.riemannLiouvilleIntegral`: for $t > 0$ and $a \ge 0$,
the initialized Riemann–Liouville fractional integral equals the left-sided Riemann–Liouville
fractional integral anchored at $-a$ of the composite function `compositeHistory a f_in f`. -/
theorem initializedRLIntegral_eq_riemannLiouvilleIntegral_composite {α a t : ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (ht : 0 < t) {f_in f : ℝ → ℝ}
    (hf_in : ContinuousOn f_in (Icc (-a) 0)) (hf : ContinuousOn f (Icc 0 t)) :
    initializedRLIntegral α a f_in f t =
      riemannLiouvilleIntegral α (-a) (compositeHistory a f_in f) t := by
  rw [initializedRLIntegral_def, riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
    initFunc_def]
  simp only [smul_eq_mul]
  let g : ℝ → ℝ := fun τ ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) * compositeHistory a f_in f τ
  have hI1 : IntegrableOn g (Ioo (-a) 0) :=
    IntegrableOn.congr_fun (integrableOn_initFunc_kernel (α := α) ht hf_in)
      (fun τ hτ ↦ by simp only [g, compositeHistory_eqOn_Ioo_neg a f_in f hτ]) measurableSet_Ioo
  have hI2 : IntegrableOn g (Ioo 0 t) := by
    have hrl : IntegrableOn (fun τ : ℝ ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) * f τ) (Ioo 0 t) := by
      simpa only [riemannLiouvilleIntegrable_iff, smul_eq_mul] using
        hf.riemannLiouvilleIntegrable hα
    exact IntegrableOn.congr_fun hrl
      (fun τ hτ ↦ by simp only [g, compositeHistory_eqOn_Ioi ha f_in f hτ.1]) measurableSet_Ioo
  have hunion : Ioo (-a) t =ᵐ[volume] Ioo (-a) 0 ∪ Ioo 0 t := by
    have hsub : Ioo (-a) 0 ∪ Ioo 0 t ⊆ Ioo (-a) t :=
      union_subset (Ioo_subset_Ioo_right ht.le) (Ioo_subset_Ioo_left (by linarith))
    have hdiff : Ioo (-a) t \ (Ioo (-a) 0 ∪ Ioo 0 t) ⊆ ({0} : Set ℝ) := by
      intro τ ⟨hτ, hnot⟩
      rw [mem_singleton_iff]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot (Or.inl ⟨hτ.1, hlt⟩)
      · exact hnot (Or.inr ⟨hgt, hτ.2⟩)
    rw [ae_eq_set]
    exact ⟨measure_mono_null hdiff (measure_singleton 0),
      by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩
  have hdisj : Disjoint (Ioo (-a) 0) (Ioo 0 t) :=
    disjoint_left.mpr fun τ h1 h2 ↦ not_lt.mpr h1.2.le h2.1
  rw [setIntegral_congr_set hunion, setIntegral_union hdisj measurableSet_Ioo hI1 hI2]
  have hleft : ∫ τ in Ioo (-a) 0, g τ =
      ∫ τ in Ioo (-a) 0, ((t - τ) ^ (α - 1) / Real.Gamma α) * f_in τ :=
    setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
      simp only [g, compositeHistory_eqOn_Ioo_neg a f_in f hτ]
  have hright : ∫ τ in Ioo 0 t, g τ =
      ∫ τ in Ioo 0 t, ((t - τ) ^ (α - 1) / Real.Gamma α) * f τ :=
    setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
      simp only [g, compositeHistory_eqOn_Ioi ha f_in f hτ.1]
  rw [hleft, hright, add_comm]

/-- Initialized Riemann–Liouville fractional derivative of order $0 < \alpha < 1$:
${}_0^{RL} D_t^\alpha f(t) = \frac{\mathrm{d}}{\mathrm{d}t} {}_0 D_t^{\alpha - 1} f(t)$. -/
noncomputable def initializedRLDeriv (α a : ℝ) (f_in f : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (initializedRLIntegral (1 - α) a f_in f) t

/-- Definitional unfolding of `initializedRLDeriv`. -/
lemma initializedRLDeriv_def (α a : ℝ) (f_in f : ℝ → ℝ) (t : ℝ) :
    initializedRLDeriv α a f_in f t =
      deriv (initializedRLIntegral (1 - α) a f_in f) t := by
  rw [initializedRLDeriv]

/-- Initialized Caputo fractional derivative of order $0 < \alpha < 1$:
${}_0^C D_t^\alpha f(t) = {}_0 D_t^{\alpha - 1} f'(t)$ with history $f_{\mathrm{in}}'$. -/
noncomputable def initializedCaputoDeriv (α a : ℝ) (f_in f : ℝ → ℝ) (t : ℝ) : ℝ :=
  initializedRLIntegral (1 - α) a (deriv f_in) (deriv f) t

/-- Definitional unfolding of `initializedCaputoDeriv`. -/
lemma initializedCaputoDeriv_def (α a : ℝ) (f_in f : ℝ → ℝ) (t : ℝ) :
    initializedCaputoDeriv α a f_in f t =
      initializedRLIntegral (1 - α) a (deriv f_in) (deriv f) t := by
  rw [initializedCaputoDeriv]

/-- Initialized Riemann–Liouville fractional derivative of arbitrary order $n - 1 < \alpha < n$:
${}_0^{RL} D_t^\alpha f(t) = \frac{\mathrm{d}^n}{\mathrm{d}t^n} {}_0 D_t^{\alpha - n} f(t)$. -/
noncomputable def initializedRLDerivOrder (n : ℕ) (α a : ℝ) (f_in f : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv n (initializedRLIntegral ((n : ℝ) - α) a f_in f) t

/-- Definitional unfolding of `initializedRLDerivOrder`. -/
lemma initializedRLDerivOrder_def (n : ℕ) (α a : ℝ) (f_in f : ℝ → ℝ) (t : ℝ) :
    initializedRLDerivOrder n α a f_in f t =
      iteratedDeriv n (initializedRLIntegral ((n : ℝ) - α) a f_in f) t := by
  rw [initializedRLDerivOrder]

@[simp] theorem initializedRLDerivOrder_one (α a : ℝ) (f_in f : ℝ → ℝ) (t : ℝ) :
    initializedRLDerivOrder 1 α a f_in f t = initializedRLDeriv α a f_in f t := by
  rw [initializedRLDerivOrder_def, initializedRLDeriv_def, Nat.cast_one, iteratedDeriv_one]

/-- Initialized Caputo fractional derivative of arbitrary order $n - 1 < \alpha < n$:
${}_0^C D_t^\alpha f(t) = {}_0 D_t^{\alpha - n} f^{(n)}(t)$ with history $f_{\mathrm{in}}^{(n)}$. -/
noncomputable def initializedCaputoDerivOrder (n : ℕ) (α a : ℝ) (f_in f : ℝ → ℝ) (t : ℝ) : ℝ :=
  initializedRLIntegral ((n : ℝ) - α) a (iteratedDeriv n f_in) (iteratedDeriv n f) t

/-- Definitional unfolding of `initializedCaputoDerivOrder`. -/
lemma initializedCaputoDerivOrder_def (n : ℕ) (α a : ℝ) (f_in f : ℝ → ℝ) (t : ℝ) :
    initializedCaputoDerivOrder n α a f_in f t =
      initializedRLIntegral ((n : ℝ) - α) a (iteratedDeriv n f_in) (iteratedDeriv n f) t := by
  rw [initializedCaputoDerivOrder]

@[simp] theorem initializedCaputoDerivOrder_one (α a : ℝ) (f_in f : ℝ → ℝ) (t : ℝ) :
    initializedCaputoDerivOrder 1 α a f_in f t = initializedCaputoDeriv α a f_in f t := by
  rw [initializedCaputoDerivOrder_def, initializedCaputoDeriv_def, Nat.cast_one,
    iteratedDeriv_one, iteratedDeriv_one]

/-- Bridge from `initializedRLDerivOrder` to canonical `MeasureTheory.riemannLiouvilleDerivOrder`
on the composite history function `compositeHistory a f_in f` for $t > 0$. -/
theorem initializedRLDerivOrder_eq_riemannLiouvilleDerivOrder_composite {n : ℕ} {α a t : ℝ}
    (hα : α < (n : ℝ)) (ha : 0 ≤ a) (ht : 0 < t) {f_in f : ℝ → ℝ}
    (hf_in : ContinuousOn f_in (Icc (-a) 0)) (hf : ContinuousOn f (Ici 0)) :
    initializedRLDerivOrder n α a f_in f t =
      riemannLiouvilleDerivOrder n α (-a) (compositeHistory a f_in f) t := by
  rw [initializedRLDerivOrder_def, riemannLiouvilleDerivOrder_def]
  refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
  filter_upwards [Ioi_mem_nhds ht] with y hy
  exact initializedRLIntegral_eq_riemannLiouvilleIntegral_composite (by linarith) ha hy hf_in
    (hf.mono Icc_subset_Ici_self)

/-- Bridge from `initializedRLDeriv` to canonical `MeasureTheory.riemannLiouvilleDeriv` on
`compositeHistory a f_in f` for $t > 0$. -/
theorem initializedRLDeriv_eq_riemannLiouvilleDeriv_composite {α a t : ℝ}
    (hα : α < 1) (ha : 0 ≤ a) (ht : 0 < t) {f_in f : ℝ → ℝ}
    (hf_in : ContinuousOn f_in (Icc (-a) 0)) (hf : ContinuousOn f (Ici 0)) :
    initializedRLDeriv α a f_in f t =
      riemannLiouvilleDeriv α (-a) (compositeHistory a f_in f) t := by
  rw [← initializedRLDerivOrder_one, ← riemannLiouvilleDerivOrder_one]
  exact initializedRLDerivOrder_eq_riemannLiouvilleDerivOrder_composite
    (by simpa using hα) ha ht hf_in hf

/-- Bridge from `initializedCaputoDerivOrder` to canonical `MeasureTheory.caputoDerivOrder` on
`compositeHistory a f_in f` for $t > 0$. -/
theorem initializedCaputoDerivOrder_eq_caputoDerivOrder_composite {n : ℕ} {α a t : ℝ}
    (hα : α < (n : ℝ)) (ha : 0 ≤ a) (ht : 0 < t) {f_in f : ℝ → ℝ}
    (hf_in : ContinuousOn (iteratedDeriv n f_in) (Icc (-a) 0))
    (hf : ContinuousOn (iteratedDeriv n f) (Icc 0 t)) :
    initializedCaputoDerivOrder n α a f_in f t =
      caputoDerivOrder n α (-a) (compositeHistory a f_in f) t := by
  rw [initializedCaputoDerivOrder_def, caputoDerivOrder_def,
    initializedRLIntegral_eq_riemannLiouvilleIntegral_composite (by linarith) ha ht hf_in hf,
    riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  have hae : EqOn (compositeHistory a (iteratedDeriv n f_in) (iteratedDeriv n f))
      (iteratedDeriv n (compositeHistory a f_in f)) (Ioo (-a) t \ {0}) := by
    intro τ ⟨hτ, hne⟩
    rcases lt_or_gt_of_ne (mem_singleton_iff.not.mp hne) with hlt | hgt
    · rw [compositeHistory_eqOn_Ioo_neg a _ _ ⟨hτ.1, hlt⟩]
      symm
      refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
      filter_upwards [Ioo_mem_nhds hτ.1 hlt] with y hy
      exact compositeHistory_eqOn_Ioo_neg a f_in f hy
    · rw [compositeHistory_eqOn_Ioi ha _ _ hgt]
      symm
      refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact compositeHistory_eqOn_Ioi ha f_in f hy
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  have h0 : ∀ᵐ τ ∂volume, τ ≠ (0 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [h0] with τ hne hτ
  rw [hae ⟨hτ, hne⟩]

/-- Bridge from `initializedCaputoDeriv` to canonical `MeasureTheory.caputoDeriv` on
`compositeHistory a f_in f` for $t > 0$. -/
theorem initializedCaputoDeriv_eq_caputoDeriv_composite {α a t : ℝ}
    (hα : α < 1) (ha : 0 ≤ a) (ht : 0 < t) {f_in f : ℝ → ℝ}
    (hf_in : ContinuousOn (deriv f_in) (Icc (-a) 0))
    (hf : ContinuousOn (deriv f) (Icc 0 t)) :
    initializedCaputoDeriv α a f_in f t =
      caputoDeriv α (-a) (compositeHistory a f_in f) t := by
  rw [← initializedCaputoDerivOrder_one, ← caputoDerivOrder_one]
  refine initializedCaputoDerivOrder_eq_caputoDerivOrder_composite (by simpa using hα) ha ht ?_ ?_
  · simpa only [iteratedDeriv_one] using hf_in
  · simpa only [iteratedDeriv_one] using hf

end Papers.arxiv_1811_11537
