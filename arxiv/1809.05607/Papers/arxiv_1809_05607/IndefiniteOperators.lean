module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Stenger, "Indefinite Integration
   Operators Identities and their Approximations", arXiv:1809.05607v2,
   https://arxiv.org/abs/1809.05607. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.IntegralEquation.Compact
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Indefinite Integration Operators, Simplex Kernels, Spectra, and Numerical Ranges

This module formalizes Section 1 and Subsections 2.1–2.2 (together with the iterated simplex
formulas in Equation (2.11)) of Frank Stenger, *Indefinite Integration Operators Identities and
their Approximations* (`arXiv:1809.05607v2`), under standard Lean axioms.

For a finite interval $(a, b) \subseteq \mathbb{R}$, we construct both the pointwise interval
integration primitives
$$(\mathcal{J}^+ g)(x) = \int_a^x g(t)\,dt, \qquad (\mathcal{J}^- g)(x) = \int_x^b g(t)\,dt$$
and the corresponding bounded Hilbert–Schmidt operators on $L^2((a, b); \mathbb{C})$, establishing:
- fundamental-theorem inverse differentiation $\mp \frac{d}{dt}(\mathcal{J}^\mp g)(t) = g(t)$ and
  boundary-anchored left-inverse recovery;
- Cauchy–Dirichlet iterated simplex integral representations for $(\mathcal{J}^\mp)^{m + 1}$,
  Hilbert-space adjointness $(\mathcal{J}^+)^* = \mathcal{J}^-$, rank-one total integration
  $\mathcal{J}^+ + \mathcal{J}^-$, factorial operator-norm decay, zero spectral radius, and
  spectrum $\sigma(\mathcal{J}^\mp) = \{0\}$;
- nonnegativity of the real part of the numerical range
  $\mathrm{Re}\langle g, \mathcal{J}^\mp g\rangle = \frac{1}{2}\left|\int_a^b g(x)\,dx\right|^2$,
  strict resolvent coercivity of $\mathcal{J}^\mp + \delta I$ for $\delta > 0$, the $C^1$ boundary
  quadratic identity $\mathrm{Re}\int_a^b \overline{f'(x)}\,f(x)\,dx =
  \frac{1}{2}(|f(b)|^2 - |f(a)|^2)$ for $\mp(\mathcal{J}^\mp)^{-1} = \frac{d}{dx}$, and the
  Hilbert–Schmidt operator norm bound $\|\mathcal{J}^\mp\|_{L^2(a, b)} \le (b - a) / \sqrt{2}$.

## Main declarations

- `Papers.arxiv_1809_05607.indefIntPosFun`, `Papers.arxiv_1809_05607.indefIntNegFun`,
  `Papers.arxiv_1809_05607.hasDerivAt_indefIntPosFun`,
  `Papers.arxiv_1809_05607.hasDerivAt_indefIntNegFun`,
  `Papers.arxiv_1809_05607.indefIntPosFun_deriv_eq`,
  `Papers.arxiv_1809_05607.indefIntNegFun_neg_deriv_eq`,
  `Papers.arxiv_1809_05607.indefIntPosFun_iterate_succ_apply`,
  `Papers.arxiv_1809_05607.indefIntNegFun_iterate_succ_apply`: pointwise primitives, inverse
  differentiation, and iterated simplex formulas.
- `Papers.arxiv_1809_05607.intervalL2`, `Papers.arxiv_1809_05607.indefIntPosCLM`,
  `Papers.arxiv_1809_05607.indefIntNegCLM`, `Papers.arxiv_1809_05607.coeFn_indefIntPosCLM`,
  `Papers.arxiv_1809_05607.coeFn_indefIntNegCLM`,
  `Papers.arxiv_1809_05607.adjoint_indefIntPosCLM`,
  `Papers.arxiv_1809_05607.norm_indefIntPosCLM_pow_le`,
  `Papers.arxiv_1809_05607.spectralRadius_indefIntPosCLM`,
  `Papers.arxiv_1809_05607.spectrum_indefIntPosCLM`,
  `Papers.arxiv_1809_05607.spectrum_indefIntNegCLM`: bounded $L^2(a, b)$ operators, adjointness,
  factorial power bounds, zero spectral radius, and spectra.
- `Papers.arxiv_1809_05607.stengerNumericalRange`,
  `Papers.arxiv_1809_05607.re_inner_indefIntPosCLM_eq`,
  `Papers.arxiv_1809_05607.re_inner_indefIntNegCLM_eq`,
  `Papers.arxiv_1809_05607.numericalRange_indefIntPosCLM_subset_closedRightHalfPlane`,
  `Papers.arxiv_1809_05607.re_inner_indefIntPosCLM_add_smul_id_ge`,
  `Papers.arxiv_1809_05607.re_integral_conj_deriv_mul_eq`,
  `Papers.arxiv_1809_05607.norm_indefIntPosCLM_le`,
  `Papers.arxiv_1809_05607.norm_indefIntPosCLM_zero_le`: numerical ranges, strict shifted
  coercivity, inverse-operator boundary quadratic form, and norm bounds.

## Source correspondence

- Section 1, Equation (1.1): `indefIntPosFun`, `indefIntNegFun`, `indefIntPosCLM`,
  `indefIntNegCLM`.
- Subsection 2.1: `hasDerivAt_indefIntPosFun`, `hasDerivAt_indefIntNegFun`,
  `indefIntPosFun_deriv_eq`, `indefIntNegFun_neg_deriv_eq`.
- Subsection 2.2, Definition 2.1 & Equation (2.1): `stengerNumericalRange`,
  `stengerNumericalRange_eq_conj_numericalRange`, and `ContinuousLinearMap.numericalRange`.
- Subsection 2.2, Theorem 2.2(i) & Equation (2.2): `re_inner_indefIntPosCLM_eq`,
  `re_inner_indefIntNegCLM_eq`, `numericalRange_indefIntPosCLM_subset_closedRightHalfPlane`,
  `numericalRange_indefIntNegCLM_subset_closedRightHalfPlane`,
  `stengerNumericalRange_indefIntPosCLM_subset_closedRightHalfPlane`,
  `stengerNumericalRange_indefIntNegCLM_subset_closedRightHalfPlane`.
- Subsection 2.2, Theorem 2.2(ii): `re_integral_conj_deriv_mul_eq`,
  `re_integral_conj_mul_deriv_eq`, `re_integral_inv_indefIntPosFun_eq`,
  `re_integral_neg_inv_indefIntNegFun_eq`.
- Subsection 2.2, Theorem 2.3 & Equations (2.3)–(2.4): `norm_indefIntPosKernelL2`,
  `norm_indefIntPosCLM_le`, `norm_indefIntNegCLM_le`, `norm_indefIntPosCLM_zero_le`,
  `norm_indefIntNegCLM_zero_le`.
- Subsection 2.4, Equation (2.11) (iterated simplex kernels): `indefIntPosFun_iterate_succ_apply`,
  `indefIntNegFun_iterate_succ_apply`, `coeFn_indefIntPosCLM_pow_succ`,
  `coeFn_indefIntNegCLM_pow_succ`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace ComplexConjugate

namespace Papers.arxiv_1809_05607

/-! ### 1. Pointwise Indefinite Integration Operators and Inverse Differentiation -/

/-- Forward pointwise indefinite integration primitive $(\mathcal{J}^+ g)(x) = \int_a^x g(t)\,dt$
anchored at the left endpoint $a \in \mathbb{R}$. -/
def indefIntPosFun (a : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ := ∫ t in a..x, g t

theorem indefIntPosFun_def (a : ℝ) (g : ℝ → ℂ) :
    indefIntPosFun a g = fun x ↦ ∫ t in a..x, g t := rfl

@[simp, grind =]
theorem indefIntPosFun_apply (a : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    indefIntPosFun a g x = ∫ t in a..x, g t := rfl

/-- Backward pointwise indefinite integration primitive $(\mathcal{J}^- g)(x) = \int_x^b g(t)\,dt$
anchored at the right endpoint $b \in \mathbb{R}$. -/
def indefIntNegFun (b : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ := ∫ t in x..b, g t

theorem indefIntNegFun_def (b : ℝ) (g : ℝ → ℂ) :
    indefIntNegFun b g = fun x ↦ ∫ t in x..b, g t := rfl

@[simp, grind =]
theorem indefIntNegFun_apply (b : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    indefIntNegFun b g x = ∫ t in x..b, g t := rfl

@[grind =]
theorem indefIntPosFun_same (a : ℝ) (g : ℝ → ℂ) : indefIntPosFun a g a = 0 := by simp

@[grind =]
theorem indefIntNegFun_same (b : ℝ) (g : ℝ → ℂ) : indefIntNegFun b g b = 0 := by simp

theorem indefIntNegFun_eq_neg_indefIntPosFun (b : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    indefIntNegFun b g x = -indefIntPosFun b g x := by
  simp [intervalIntegral.integral_symm b x]

/-- Adding the forward and backward primitives at any point $x$ recovers $\int_a^b g(t)\,dt$. -/
theorem indefIntPosFun_add_indefIntNegFun {a b x : ℝ} {g : ℝ → ℂ}
    (hax : IntervalIntegrable g volume a x) (hxb : IntervalIntegrable g volume x b) :
    indefIntPosFun a g x + indefIntNegFun b g x = ∫ t in a..b, g t :=
  intervalIntegral.integral_add_adjacent_intervals hax hxb

/-- Differentiating $\mathcal{J}^+ g$ at a continuity point $x$ recovers $+g(x)$. -/
theorem hasDerivAt_indefIntPosFun {a x : ℝ} {g : ℝ → ℂ}
    (hmeas : StronglyMeasurableAtFilter g (𝓝 x) volume)
    (hint : IntervalIntegrable g volume a x) (hcont : ContinuousAt g x) :
    HasDerivAt (indefIntPosFun a g) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right hint hmeas hcont

/-- Differentiating $\mathcal{J}^- g$ at a continuity point $x$ recovers $-g(x)$. -/
theorem hasDerivAt_indefIntNegFun {b x : ℝ} {g : ℝ → ℂ}
    (hmeas : StronglyMeasurableAtFilter g (𝓝 x) volume)
    (hint : IntervalIntegrable g volume x b) (hcont : ContinuousAt g x) :
    HasDerivAt (indefIntNegFun b g) (-g x) x := by
  rw [funext (indefIntNegFun_eq_neg_indefIntPosFun b g)]
  exact (hasDerivAt_indefIntPosFun hmeas hint.symm hcont).neg

/-- For $g$ continuous on $[a, b]$ and $x \in (a, b)$, $\frac{d}{dx}(\mathcal{J}^+ g)(x) = g(x)$. -/
theorem deriv_indefIntPosFun_of_continuousOn {a b x : ℝ} {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Ioo a b) :
    deriv (indefIntPosFun a g) x = g x :=
  (hasDerivAt_indefIntPosFun
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Icc_self) x hx)
    (hg.mono (uIcc_subset_Icc ⟨le_rfl, (hx.1.trans hx.2).le⟩
      (Ioo_subset_Icc_self hx))).intervalIntegrable
    (hg.continuousAt (Icc_mem_nhds hx.1 hx.2))).deriv

/-- For $g$ continuous on $[a, b]$ and $x \in (a, b)$,
$-\frac{d}{dx}(\mathcal{J}^- g)(x) = g(x)$. -/
theorem neg_deriv_indefIntNegFun_of_continuousOn {a b x : ℝ} {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Ioo a b) :
    -deriv (indefIntNegFun b g) x = g x := by
  rw [(hasDerivAt_indefIntNegFun
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Icc_self) x hx)
    (hg.mono (uIcc_subset_Icc (Ioo_subset_Icc_self hx)
      ⟨(hx.1.trans hx.2).le, le_rfl⟩)).intervalIntegrable
    (hg.continuousAt (Icc_mem_nhds hx.1 hx.2))).deriv, neg_neg]

/-- Left-inverse recovery for $\mathcal{J}^+$ when $G(a) = 0$. -/
theorem indefIntPosFun_deriv_eq {a x : ℝ} {G G' : ℝ → ℂ}
    (hderiv : ∀ t ∈ uIcc a x, HasDerivAt G (G' t) t)
    (hint : IntervalIntegrable G' volume a x) (hGa : G a = 0) :
    indefIntPosFun a G' x = G x := by
  rw [indefIntPosFun_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hGa,
    sub_zero]

/-- Left-inverse recovery for $\mathcal{J}^-$ when $G(b) = 0$. -/
theorem indefIntNegFun_neg_deriv_eq {b x : ℝ} {G G' : ℝ → ℂ}
    (hderiv : ∀ t ∈ uIcc x b, HasDerivAt G (G' t) t)
    (hint : IntervalIntegrable G' volume x b) (hGb : G b = 0) :
    indefIntNegFun b (fun t ↦ -G' t) x = G x := by
  rw [indefIntNegFun_apply, intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hGb, zero_sub, neg_neg]

/-! ### 2. Iterated Simplex Formulas for Pointwise Primitives -/

/-- **Cauchy–Dirichlet iterated simplex formula for $\mathcal{J}^+$**: for $a \le x$, every
interval-integrable $g$ on $[a, x]$, and every $m \in \mathbb{N}$,
$((\mathcal{J}^+)^{m + 1} g)(x) = \int_a^x \frac{(x - t)^m}{m!}\,g(t)\,dt$. -/
theorem indefIntPosFun_iterate_succ_apply {a x : ℝ} (hax : a ≤ x) {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume a x) (m : ℕ) :
    (indefIntPosFun a)^[m + 1] g x =
      ∫ t in a..x, (((x - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * g t := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply' (indefIntPosFun a) (m + 1) g, indefIntPosFun_apply]
    have hcongr : ∫ y in a..x, (indefIntPosFun a)^[m + 1] g y =
        ∫ y in a..x, ∫ t in a..y, (((y - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * g t := by
      rw [intervalIntegral.integral_of_le hax, intervalIntegral.integral_of_le hax]
      refine setIntegral_congr_ae measurableSet_Ioc
        (.of_forall fun y hy ↦ ih hy.1.le (hg.mono_set ?_))
      rw [uIcc_of_le hy.1.le, uIcc_of_le hax]; exact Icc_subset_Icc_right hy.2
    rw [hcongr]
    set μ := volume.restrict (Ioc a x)
    have hfin : IsFiniteMeasure μ :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    let H : ℝ → ℝ → ℂ := fun y t ↦
      if t ≤ y then (((y - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * g t else 0
    have hK_meas : Measurable fun p : ℝ × ℝ ↦
        if p.2 ≤ p.1 then (((p.1 - p.2) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) else 0 :=
      Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        (Complex.measurable_ofReal.comp
          (((measurable_fst.sub measurable_snd).pow_const m).div_const _))
        measurable_const
    have hg_int : Integrable g μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hax).1 hg
    have hprod_int : Integrable H.uncurry (μ.prod μ) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦
          ((x - a) ^ m / (m.factorial : ℝ)) * ‖g p.2‖) (μ.prod μ) :=
        (integrable_const ((x - a) ^ m / (m.factorial : ℝ))).mul_prod hg_int.norm
      have hmeas : AEStronglyMeasurable H.uncurry (μ.prod μ) := by
        have heq : H.uncurry = fun p : ℝ × ℝ ↦
            (if p.2 ≤ p.1 then (((p.1 - p.2) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) else 0) * g p.2 := by
          ext ⟨y, t⟩; dsimp [H]; split_ifs <;> simp
        exact heq ▸ hK_meas.aestronglyMeasurable.mul (hg_int.aestronglyMeasurable.comp_snd)
      have hae_mem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Ioc a x ∧ p.2 ∈ Ioc a x :=
        ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually
          (ae_restrict_mem measurableSet_Ioc)).and
          ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually
            (ae_restrict_mem measurableSet_Ioc))
      refine Integrable.mono' hdom hmeas (hae_mem.mono fun p ⟨hy, ht⟩ ↦ ?_)
      dsimp only [H, Function.uncurry]; split_ifs with hty
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.2 hty) _) (Nat.cast_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (sub_nonneg.2 hty) (by linarith [hy.2, ht.1]) m)
            (Nat.cast_nonneg _)) (norm_nonneg _)
      · rw [norm_zero]
        exact mul_nonneg (div_nonneg (pow_nonneg (sub_nonneg.2 hax) _) (Nat.cast_nonneg _))
          (norm_nonneg _)
    have hL : ∫ y in a..x, ∫ t in a..y, (((y - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * g t =
        ∫ y, ∫ t, H y t ∂μ ∂μ := by
      rw [intervalIntegral.integral_of_le hax]
      refine setIntegral_congr_ae measurableSet_Ioc (.of_forall fun y hy ↦ ?_)
      rw [intervalIntegral.integral_of_le hy.1.le]
      have hfun : H y = (Iic y).indicator
          (fun t ↦ (((y - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * g t) := by
        ext t; simp [H, Set.indicator, mem_Iic]
      have hset : Ioc a x ∩ Iic y = Ioc a y :=
        Set.ext fun t ↦ ⟨fun ⟨⟨hat, _⟩, hty⟩ ↦ ⟨hat, hty⟩,
          fun ⟨hat, hty⟩ ↦ ⟨⟨hat, hty.trans hy.2⟩, hty⟩⟩
      rw [hfun, setIntegral_indicator measurableSet_Iic, hset]
    have hR : ∫ t, ∫ y, H y t ∂μ ∂μ =
        ∫ t in a..x, (((x - t) ^ (m + 1) / ((m + 1).factorial : ℝ) : ℝ) : ℂ) * g t := by
      rw [intervalIntegral.integral_of_le hax]
      refine setIntegral_congr_ae measurableSet_Ioc (.of_forall fun t ht ↦ ?_)
      have hfun : (fun y ↦ H y t) = (Ici t).indicator
          (fun y ↦ (((y - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * g t) := by
        ext y; simp [H, Set.indicator, mem_Ici]
      have hset : Ioc a x ∩ Ici t = Icc t x :=
        Set.ext fun y ↦ ⟨fun ⟨⟨_, hyx⟩, hty⟩ ↦ ⟨hty, hyx⟩,
          fun ⟨hty, hyx⟩ ↦ ⟨⟨ht.1.trans_le hty, hyx⟩, hty⟩⟩
      rw [hfun, setIntegral_indicator measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_mul_const]
      congr 1; rw [intervalIntegral.integral_ofReal]; congr 1; rw [intervalIntegral.integral_div]
      have hsh := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ m) t (a := t) (b := x)
      simp only [sub_self] at hsh
      rw [hsh, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, Nat.factorial_succ]
      push_cast; field_simp
    rw [hL, MeasureTheory.integral_integral_swap hprod_int, hR]

/-- **Cauchy–Dirichlet iterated simplex formula for $\mathcal{J}^-$**: for $x \le b$, every
interval-integrable $g$ on $[x, b]$, and every $m \in \mathbb{N}$,
$((\mathcal{J}^-)^{m + 1} g)(x) = \int_x^b \frac{(t - x)^m}{m!}\,g(t)\,dt$. -/
theorem indefIntNegFun_iterate_succ_apply {x b : ℝ} (hxb : x ≤ b) {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume x b) (m : ℕ) :
    (indefIntNegFun b)^[m + 1] g x =
      ∫ t in x..b, (((t - x) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * g t := by
  have hrev : ∀ (k : ℕ) (u : ℝ),
      (indefIntNegFun b)^[k] g u = (indefIntPosFun (-b))^[k] (fun s ↦ g (-s)) (-u) := by
    intro k; induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [Function.iterate_succ_apply' (indefIntNegFun b),
        Function.iterate_succ_apply' (indefIntPosFun (-b)),
        indefIntNegFun_apply, indefIntPosFun_apply,
        ← intervalIntegral.integral_comp_neg
          (fun s ↦ (indefIntPosFun (-b))^[k] (fun r ↦ g (-r)) s) (a := u) (b := b)]
      exact intervalIntegral.integral_congr fun s _ ↦ ih s
  have hg_neg : IntervalIntegrable (fun s ↦ g (-s)) volume (-b) (-x) :=
    (IntervalIntegrable.iff_comp_neg (by simp)).mp hg.symm
  rw [hrev (m + 1) x, indefIntPosFun_iterate_succ_apply (neg_le_neg hxb) hg_neg m,
    ← intervalIntegral.integral_comp_neg
      (fun s ↦ (((-x - s) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * g (-s)) (a := x) (b := b)]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp [add_comm (-x) t, sub_eq_add_neg]

/-! ### 3. Bounded $L^2(a, b)$ Indefinite Integration Operators -/

/-- Restricted Lebesgue measure on the open interval $(a, b) \subseteq \mathbb{R}$. -/
abbrev intervalMeasure (a b : ℝ) : Measure ℝ := volume.restrict (Ioo a b)

theorem intervalMeasure_def (a b : ℝ) : intervalMeasure a b = volume.restrict (Ioo a b) := rfl

private instance instIsFiniteMeasureIntervalMeasure (a b : ℝ) :
    IsFiniteMeasure (intervalMeasure a b) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

/-- The complex Hilbert space $L^2((a, b); \mathbb{C})$ with respect to Lebesgue measure on
$(a, b)$. -/
abbrev intervalL2 (a b : ℝ) : Type := Lp ℂ 2 (volume.restrict (Ioo a b))

private lemma ae_mem_interval (a b : ℝ) : ∀ᵐ x ∂intervalMeasure a b, x ∈ Ioo a b :=
  ae_restrict_mem measurableSet_Ioo

private lemma ae_mem_interval_prod (a b : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure a b).prod (intervalMeasure a b)),
      p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a b :=
  ((Measure.quasiMeasurePreserving_fst (μ := intervalMeasure a b)
    (ν := intervalMeasure a b)).tendsto_ae.eventually (ae_mem_interval a b)).and
    ((Measure.quasiMeasurePreserving_snd (μ := intervalMeasure a b)
      (ν := intervalMeasure a b)).tendsto_ae.eventually (ae_mem_interval a b))

private lemma integral_intervalMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (g : ℝ → E) :
    ∫ x, g x ∂intervalMeasure a b = ∫ x in a..b, g x := by
  rw [intervalMeasure, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma integral_indicator_Iic_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (g : ℝ → E) {x : ℝ} (hx : x ∈ Ioo a b) :
    ∫ t, (if t ≤ x then g t else 0) ∂intervalMeasure a b = ∫ t in a..x, g t := by
  have hfun : (fun t ↦ if t ≤ x then g t else 0) = (Iic x).indicator g := by
    ext t; simp [Set.indicator, mem_Iic]
  have hset : Ioo a b ∩ Iic x = Ioc a x :=
    Set.ext fun t ↦ ⟨fun ⟨⟨hat, _⟩, htx⟩ ↦ ⟨hat, htx⟩,
      fun ⟨hat, htx⟩ ↦ ⟨⟨hat, htx.trans_lt hx.2⟩, htx⟩⟩
  rw [hfun, intervalMeasure, setIntegral_indicator measurableSet_Iic, hset,
    ← intervalIntegral.integral_of_le hx.1.le]

private lemma integral_indicator_Ici_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (g : ℝ → E) {x : ℝ} (hx : x ∈ Ioo a b) :
    ∫ t, (if x ≤ t then g t else 0) ∂intervalMeasure a b = ∫ t in x..b, g t := by
  have hfun : (fun t ↦ if x ≤ t then g t else 0) = (Ici x).indicator g := by
    ext t; simp [Set.indicator, mem_Ici]
  have hset : Ioo a b ∩ Ici x = Ico x b :=
    Set.ext fun t ↦ ⟨fun ⟨⟨_, htb⟩, hxt⟩ ↦ ⟨hxt, htb⟩,
      fun ⟨hxt, htb⟩ ↦ ⟨⟨hx.1.trans_le hxt, htb⟩, hxt⟩⟩
  rw [hfun, intervalMeasure, setIntegral_indicator measurableSet_Ici, hset,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.2.le]

private lemma integral_intervalSimplex_pow {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    ∫ p : ℝ × ℝ, (if p.2 ≤ p.1 then (p.1 - p.2) ^ m else 0)
      ∂((intervalMeasure a b).prod (intervalMeasure a b)) =
      (b - a) ^ (m + 2) / ((m + 1 : ℝ) * (m + 2)) := by
  have hmeas : Measurable fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then (p.1 - p.2) ^ m else 0 :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      ((measurable_fst.sub measurable_snd).pow_const m) measurable_const
  have hint : Integrable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then (p.1 - p.2) ^ m else 0)
      ((intervalMeasure a b).prod (intervalMeasure a b)) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((b - a) ^ m) ?_
    filter_upwards [ae_mem_interval_prod a b] with p ⟨hp1, hp2⟩
    split_ifs with hle
    · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.2 hle) _)]
      exact pow_le_pow_left₀ (sub_nonneg.2 hle) (by linarith [hp1.2, hp2.1]) m
    · rw [norm_zero]; exact pow_nonneg (sub_nonneg.2 hab) _
  rw [integral_prod _ hint]
  have hslice : (fun x ↦ ∫ y, (if y ≤ x then (x - y) ^ m else 0) ∂intervalMeasure a b) =ᵐ[
      intervalMeasure a b] fun x ↦ (x - a) ^ (m + 1) / (m + 1 : ℝ) := by
    filter_upwards [ae_mem_interval a b] with x hx
    rw [integral_indicator_Iic_interval (fun y ↦ (x - y) ^ m) hx]
    have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ m) x (a := a) (b := x)
    simp only [sub_self] at hsub
    rw [hsub, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
  rw [integral_congr_ae hslice, integral_intervalMeasure hab, intervalIntegral.integral_div]
  have hsh := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (m + 1)) a (a := a) (b := b)
  simp only [sub_self] at hsh
  rw [hsh, integral_pow, zero_pow (Nat.succ_ne_zero (m + 1)), sub_zero]
  push_cast; field_simp; ring

private lemma norm_sq_lp_eq_integral_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h : ∀ x, ⟪f x, f x⟫_ℂ = ((‖f x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, integral_congr_ae (.of_forall h)]
  have hre : Complex.re (∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ) = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    have hof : ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) :=
      _root_.integral_ofReal
    rw [hof, Complex.ofReal_re]
  exact hre

private lemma eq_zero_intervalL2_of_le {a b : ℝ} (hba : b ≤ a) (g : intervalL2 a b) : g = 0 := by
  rw [← norm_eq_zero]
  have hsq : ‖g‖ ^ 2 = 0 := by
    rw [norm_sq_lp_eq_integral_norm_sq]
    have hzero : ∫ x, ‖g x‖ ^ 2 ∂(volume.restrict (Ioo a b)) =
        ∫ x, ‖g x‖ ^ 2 ∂(0 : Measure ℝ) := by
      congr 1; rw [Ioo_eq_empty hba.not_gt]; simp
    exact hzero.trans (MeasureTheory.integral_zero_measure _)
  nlinarith [norm_nonneg g]

theorem memLp_indefIntPosKernel (a b : ℝ) :
    MemLp (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then (1 : ℂ) else 0) 2
      ((intervalMeasure a b).prod (intervalMeasure a b)) :=
  MemLp.of_bound (Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
    measurable_const).aestronglyMeasurable 1 (.of_forall fun _ ↦ by split_ifs <;> simp)

theorem memLp_indefIntNegKernel (a b : ℝ) :
    MemLp (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then (1 : ℂ) else 0) 2
      ((intervalMeasure a b).prod (intervalMeasure a b)) :=
  MemLp.of_bound (Measurable.ite (measurableSet_le measurable_fst measurable_snd) measurable_const
    measurable_const).aestronglyMeasurable 1 (.of_forall fun _ ↦ by split_ifs <;> simp)

/-- Causal forward triangle $L^2$ kernel $(x, t) \mapsto \mathbf{1}_{\{t \le x\}}$ on $(a, b)^2$. -/
def indefIntPosKernelL2 (a b : ℝ) :
    Lp ℂ 2 ((intervalMeasure a b).prod (intervalMeasure a b)) :=
  (memLp_indefIntPosKernel a b).toLp (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then (1 : ℂ) else 0)

theorem indefIntPosKernelL2_def (a b : ℝ) :
    indefIntPosKernelL2 a b =
      (memLp_indefIntPosKernel a b).toLp (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then (1 : ℂ) else 0) := rfl

/-- Backward triangle $L^2$ kernel $(x, t) \mapsto \mathbf{1}_{\{x \le t\}}$ on $(a, b)^2$. -/
def indefIntNegKernelL2 (a b : ℝ) :
    Lp ℂ 2 ((intervalMeasure a b).prod (intervalMeasure a b)) :=
  (memLp_indefIntNegKernel a b).toLp (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then (1 : ℂ) else 0)

theorem indefIntNegKernelL2_def (a b : ℝ) :
    indefIntNegKernelL2 a b =
      (memLp_indefIntNegKernel a b).toLp (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then (1 : ℂ) else 0) := rfl

theorem coeFn_indefIntPosKernelL2 (a b : ℝ) :
    (indefIntPosKernelL2 a b : ℝ × ℝ → ℂ) =ᵐ[(intervalMeasure a b).prod (intervalMeasure a b)]
      fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then (1 : ℂ) else 0 :=
  (memLp_indefIntPosKernel a b).coeFn_toLp

theorem coeFn_indefIntNegKernelL2 (a b : ℝ) :
    (indefIntNegKernelL2 a b : ℝ × ℝ → ℂ) =ᵐ[(intervalMeasure a b).prod (intervalMeasure a b)]
      fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then (1 : ℂ) else 0 :=
  (memLp_indefIntNegKernel a b).coeFn_toLp

@[simp, grind =]
theorem adjointKernelL2_indefIntPosKernelL2 (a b : ℝ) :
    adjointKernelL2 (indefIntPosKernelL2 a b) = indefIntNegKernelL2 a b := by
  refine adjointKernelL2_eq_iff.2 ?_
  filter_upwards [(Measure.measurePreserving_swap (μ := intervalMeasure a b)
      (ν := intervalMeasure a b)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_indefIntPosKernelL2 a b),
    coeFn_indefIntNegKernelL2 a b] with q hswap hneg
  have hswap' : indefIntPosKernelL2 a b q.swap = if q.1 ≤ q.2 then (1 : ℂ) else 0 := hswap
  change starRingEnd ℂ (indefIntPosKernelL2 a b q.swap) = indefIntNegKernelL2 a b q
  rw [hswap', hneg]; split_ifs <;> simp

@[simp, grind =]
theorem adjointKernelL2_indefIntNegKernelL2 (a b : ℝ) :
    adjointKernelL2 (indefIntNegKernelL2 a b) = indefIntPosKernelL2 a b := by
  rw [← adjointKernelL2_indefIntPosKernelL2, adjointKernelL2_adjointKernelL2]

/-- **Forward bounded indefinite integration operator**
$\mathcal{J}^+ \colon L^2((a, b); \mathbb{C}) \to L^2((a, b); \mathbb{C})$. -/
def indefIntPosCLM (a b : ℝ) : intervalL2 a b →L[ℂ] intervalL2 a b :=
  hilbertSchmidtIntegralCLM (indefIntPosKernelL2 a b)

theorem indefIntPosCLM_def (a b : ℝ) :
    indefIntPosCLM a b = hilbertSchmidtIntegralCLM (indefIntPosKernelL2 a b) := rfl

/-- **Backward bounded indefinite integration operator**
$\mathcal{J}^- \colon L^2((a, b); \mathbb{C}) \to L^2((a, b); \mathbb{C})$. -/
def indefIntNegCLM (a b : ℝ) : intervalL2 a b →L[ℂ] intervalL2 a b :=
  hilbertSchmidtIntegralCLM (indefIntNegKernelL2 a b)

theorem indefIntNegCLM_def (a b : ℝ) :
    indefIntNegCLM a b = hilbertSchmidtIntegralCLM (indefIntNegKernelL2 a b) := rfl

theorem isCompactOperator_indefIntPosCLM (a b : ℝ) :
    IsCompactOperator (indefIntPosCLM a b) :=
  isCompactOperator_hilbertSchmidtIntegralCLM _

theorem isCompactOperator_indefIntNegCLM (a b : ℝ) :
    IsCompactOperator (indefIntNegCLM a b) :=
  isCompactOperator_hilbertSchmidtIntegralCLM _

/-- **Hilbert-space adjointness**: $(\mathcal{J}^+)^* = \mathcal{J}^-$. -/
@[simp, grind =]
theorem adjoint_indefIntPosCLM (a b : ℝ) :
    (indefIntPosCLM a b).adjoint = indefIntNegCLM a b := by
  rw [indefIntPosCLM_def, indefIntNegCLM_def, adjoint_hilbertSchmidtIntegralCLM,
    adjointKernelL2_indefIntPosKernelL2]

@[simp, grind =]
theorem adjoint_indefIntNegCLM (a b : ℝ) :
    (indefIntNegCLM a b).adjoint = indefIntPosCLM a b := by
  rw [← adjoint_indefIntPosCLM, ContinuousLinearMap.adjoint_adjoint]

/-- Almost-everywhere evaluation of $\mathcal{J}^+ g$ as $x \mapsto \int_a^x g(t)\,dt$. -/
theorem coeFn_indefIntPosCLM (a b : ℝ) (g : intervalL2 a b) :
    (indefIntPosCLM a b g : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] indefIntPosFun a g := by
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (indefIntPosKernelL2 a b) g,
    Measure.ae_ae_of_ae_prod (coeFn_indefIntPosKernelL2 a b), ae_mem_interval a b]
    with x hJx hKx hx
  rw [indefIntPosCLM_def, hJx, indefIntPosFun_apply, ← integral_indicator_Iic_interval g hx]
  exact integral_congr_ae (hKx.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht]; split_ifs <;> simp)

/-- Almost-everywhere evaluation of $\mathcal{J}^- g$ as $x \mapsto \int_x^b g(t)\,dt$. -/
theorem coeFn_indefIntNegCLM (a b : ℝ) (g : intervalL2 a b) :
    (indefIntNegCLM a b g : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] indefIntNegFun b g := by
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (indefIntNegKernelL2 a b) g,
    Measure.ae_ae_of_ae_prod (coeFn_indefIntNegKernelL2 a b), ae_mem_interval a b]
    with x hJx hKx hx
  rw [indefIntNegCLM_def, hJx, indefIntNegFun_apply, ← integral_indicator_Ici_interval g hx]
  exact integral_congr_ae (hKx.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht]; split_ifs <;> simp)

/-- **Rank-one sum identity**: $\mathcal{J}^+ + \mathcal{J}^-$ has constant-$1$ kernel on
$(a, b)^2$. -/
theorem indefIntPosCLM_add_indefIntNegCLM (a b : ℝ) :
    indefIntPosCLM a b + indefIntNegCLM a b =
      hilbertSchmidtIntegralCLM
        (Lp.const 2 ((intervalMeasure a b).prod (intervalMeasure a b)) (1 : ℂ)) := by
  rw [indefIntPosCLM_def, indefIntNegCLM_def, ← map_add]; congr 1
  have hm_ne : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    Set.compl_ofPred (fun p : ℝ × ℝ ↦ p.1 = p.2) ▸
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hdiag : ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure a b).prod (intervalMeasure a b)), p.1 ≠ p.2 := by
    rw [Measure.ae_prod_iff_ae_ae hm_ne]
    refine .of_forall fun x ↦ ?_
    rw [eventually_iff, mem_ae_iff, (Set.ext fun y ↦ by simp [eq_comm] : {y : ℝ | x ≠ y}ᶜ = {x})]
    exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ {x}).trans_eq Real.volume_singleton)
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (indefIntPosKernelL2 a b) (indefIntNegKernelL2 a b),
    coeFn_indefIntPosKernelL2 a b, coeFn_indefIntNegKernelL2 a b,
    Lp.coeFn_const 2 ((intervalMeasure a b).prod (intervalMeasure a b)) (1 : ℂ), hdiag]
    with p hadd hpos hneg h1 hne
  rw [hadd, Pi.add_apply, hpos, hneg, h1, Function.const_apply]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [not_le.2 hlt, hlt.le]
  · simp [not_le.2 hgt, hgt.le]

theorem coeFn_indefIntPosCLM_add_indefIntNegCLM {a b : ℝ} (hab : a ≤ b) (g : intervalL2 a b) :
    ((indefIntPosCLM a b + indefIntNegCLM a b) g : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)]
      fun _ ↦ ∫ t in a..b, g t := by
  rw [indefIntPosCLM_add_indefIntNegCLM]
  set μ₂ := (intervalMeasure a b).prod (intervalMeasure a b)
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (Lp.const 2 μ₂ (1 : ℂ)) g,
    Measure.ae_ae_of_ae_prod (Lp.coeFn_const 2 μ₂ (1 : ℂ))] with x hTx h1x
  rw [hTx, ← integral_intervalMeasure hab]
  exact integral_congr_ae (h1x.mono fun t ht ↦ by
    change Lp.const 2 μ₂ (1 : ℂ) (x, t) * g t = g t
    rw [ht, Function.const_apply, one_mul])

/-! ### 4. Iterated $L^2$ Simplex Kernels, Factorial Norm Decay, and Spectra -/

theorem coeFn_iteratedKernelL2_indefIntPosKernelL2 (a b : ℝ) (m : ℕ) :
    (iteratedKernelL2 (indefIntPosKernelL2 a b) m : ℝ × ℝ → ℂ) =ᵐ[
      (intervalMeasure a b).prod (intervalMeasure a b)]
      fun p ↦ if p.2 ≤ p.1 then (((p.1 - p.2) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) else 0 := by
  set μ := intervalMeasure a b
  induction m with
  | zero => filter_upwards [coeFn_indefIntPosKernelL2 a b] with p hp; simpa using hp
  | succ m ih =>
    have hf : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), ∀ᵐ z ∂μ,
        indefIntPosKernelL2 a b (p.1, z) = if z ≤ p.1 then (1 : ℂ) else 0 :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually
        (Measure.ae_ae_of_ae_prod (coeFn_indefIntPosKernelL2 a b))
    have hs : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), ∀ᵐ z ∂μ,
        iteratedKernelL2 (indefIntPosKernelL2 a b) m (z, p.2) =
          if p.2 ≤ z then (((z - p.2) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) else 0 :=
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually
        (Measure.ae_ae_of_ae_prod <|
          (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp ih)
    filter_upwards [coeFn_compKernelL2 (indefIntPosKernelL2 a b)
      (iteratedKernelL2 (indefIntPosKernelL2 a b) m), hf, hs, ae_mem_interval_prod a b]
      with p hcomp hp1 hp2 ⟨hx, hy⟩
    change compKernelL2 (indefIntPosKernelL2 a b)
      (iteratedKernelL2 (indefIntPosKernelL2 a b) m) p = _
    rw [hcomp]
    have hint : ∫ z, indefIntPosKernelL2 a b (p.1, z) *
        iteratedKernelL2 (indefIntPosKernelL2 a b) m (z, p.2) ∂μ =
        ∫ z, (((if p.2 ≤ z ∧ z ≤ p.1 then (z - p.2) ^ m / (m.factorial : ℝ) else 0 : ℝ)) : ℂ)
          ∂μ := integral_congr_ae ((hp1.and hp2).mono fun z ⟨hz1, hz2⟩ ↦ by
      dsimp only at hz1 hz2 ⊢; rw [hz1, hz2]
      by_cases h1 : p.2 ≤ z <;> by_cases h2 : z ≤ p.1 <;> simp [h1, h2])
    rw [hint]
    have hof : ∫ z, (((if p.2 ≤ z ∧ z ≤ p.1 then (z - p.2) ^ m / (m.factorial : ℝ) else 0 : ℝ)) :
        ℂ) ∂μ = ((∫ z, (if p.2 ≤ z ∧ z ≤ p.1 then (z - p.2) ^ m / (m.factorial : ℝ) else 0) ∂μ :
        ℝ) : ℂ) := _root_.integral_ofReal
    rw [hof]
    split_ifs with hle
    · congr 1
      have hfun : (fun z : ℝ ↦ if p.2 ≤ z ∧ z ≤ p.1 then (z - p.2) ^ m / (m.factorial : ℝ)
          else 0) = (Icc p.2 p.1).indicator (fun z ↦ (z - p.2) ^ m / (m.factorial : ℝ)) := by
        ext z; simp [Set.indicator, mem_Icc]
      have hset : Ioo a b ∩ Icc p.2 p.1 = Icc p.2 p.1 :=
        inter_eq_right.2 (fun z hz ↦ ⟨hy.1.trans_le hz.1, hz.2.trans_lt hx.2⟩)
      rw [hfun, setIntegral_indicator measurableSet_Icc, hset,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_div]
      have hsh := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ m) p.2
        (a := p.2) (b := p.1)
      simp only [sub_self] at hsh
      rw [hsh, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, Nat.factorial_succ]
      field_simp; push_cast; ring
    · have hzero : (fun z : ℝ ↦
          if p.2 ≤ z ∧ z ≤ p.1 then (z - p.2) ^ m / (m.factorial : ℝ) else 0) = fun _ ↦ 0 := by
        ext z; simp only [ite_eq_right_iff]; exact fun ⟨h1, h2⟩ ↦ absurd (h1.trans h2) hle
      rw [hzero, MeasureTheory.integral_zero, Complex.ofReal_zero]

/-- Almost-everywhere simplex evaluation of $(\mathcal{J}^+)^{m + 1}$ on
$L^2((a, b); \mathbb{C})$. -/
theorem coeFn_indefIntPosCLM_pow_succ (a b : ℝ) (g : intervalL2 a b) (m : ℕ) :
    (((indefIntPosCLM a b) ^ (m + 1)) g : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ ∫ t in a..x, (((x - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * g t := by
  rw [indefIntPosCLM_def, ← hilbertSchmidtIntegralCLM_iteratedKernelL2]
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM
      (iteratedKernelL2 (indefIntPosKernelL2 a b) m) g,
    Measure.ae_ae_of_ae_prod (coeFn_iteratedKernelL2_indefIntPosKernelL2 a b m),
    ae_mem_interval a b] with x hTx hKx hx
  rw [hTx, ← integral_indicator_Iic_interval
    (fun t ↦ (((x - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * g t) hx]
  exact integral_congr_ae (hKx.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht]; split_ifs <;> simp)

theorem norm_iteratedKernelL2_indefIntPosKernelL2_sq {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    ‖iteratedKernelL2 (indefIntPosKernelL2 a b) m‖ ^ 2 =
      (b - a) ^ (2 * m + 2) / (((2 * m + 1 : ℝ) * (2 * m + 2)) * (m.factorial : ℝ) ^ 2) := by
  set μ₂ := (intervalMeasure a b).prod (intervalMeasure a b)
  rw [norm_sq_lp_eq_integral_norm_sq]
  have hae : (fun p : ℝ × ℝ ↦ ‖iteratedKernelL2 (indefIntPosKernelL2 a b) m p‖ ^ 2) =ᵐ[μ₂]
      fun p : ℝ × ℝ ↦ (1 / (m.factorial : ℝ) ^ 2) *
        (if p.2 ≤ p.1 then (p.1 - p.2) ^ (2 * m) else 0) := by
    filter_upwards [coeFn_iteratedKernelL2_indefIntPosKernelL2 a b m] with p hp
    rw [hp]; split_ifs with hle
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg
        (pow_nonneg (sub_nonneg.2 hle) _) (Nat.cast_nonneg _)), div_pow, ← pow_mul, mul_comm 2 m]
      ring
    · simp
  rw [integral_congr_ae hae, integral_const_mul, integral_intervalSimplex_pow hab (2 * m)]
  push_cast; field_simp

/-- **Factorial operator-norm bound for powers of $\mathcal{J}^+$**:
$\|(\mathcal{J}^+)^n\| \le (b - a)^n / n!$ for $a \le b$. -/
theorem norm_indefIntPosCLM_pow_le {a b : ℝ} (hab : a ≤ b) :
    ∀ n : ℕ, ‖(indefIntPosCLM a b) ^ n‖ ≤ (b - a) ^ n / (n.factorial : ℝ)
  | 0 => by
    rw [pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  | n + 1 => by
    rw [indefIntPosCLM_def, ← hilbertSchmidtIntegralCLM_iteratedKernelL2]
    refine (norm_hilbertSchmidtIntegralCLM_apply_le _).trans ?_
    have hba : 0 ≤ b - a := sub_nonneg.2 hab
    have hsq : ‖iteratedKernelL2 (indefIntPosKernelL2 a b) n‖ ^ 2 ≤
        ((b - a) ^ (n + 1) / ((n + 1).factorial : ℝ)) ^ 2 := by
      rw [norm_iteratedKernelL2_indefIntPosKernelL2_sq hab n, div_pow, ← pow_mul,
        mul_comm (n + 1) 2, Nat.mul_add]
      refine div_le_div_of_nonneg_left (pow_nonneg hba _) (by positivity) ?_
      rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by push_cast; nlinarith) (sq_nonneg _)
    simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (div_nonneg (pow_nonneg hba _)
      (Nat.cast_nonneg _))] using sq_le_sq.1 hsq

private lemma adjoint_pow_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) : ∀ n : ℕ, T.adjoint ^ n = (T ^ n).adjoint
  | 0 => by rw [pow_zero, pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  | n + 1 => by
    rw [pow_succ', pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.adjoint_comp, adjoint_pow_clm T n]

/-- **Factorial operator-norm bound for powers of $\mathcal{J}^-$**:
$\|(\mathcal{J}^-)^n\| \le (b - a)^n / n!$ for $a \le b$. -/
theorem norm_indefIntNegCLM_pow_le {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    ‖(indefIntNegCLM a b) ^ n‖ ≤ (b - a) ^ n / (n.factorial : ℝ) := by
  rw [← adjoint_indefIntPosCLM, adjoint_pow_clm, ContinuousLinearMap.adjoint.norm_map]
  exact norm_indefIntPosCLM_pow_le hab n

private lemma spectrum_subset_zero_of_pow_factorial_bound {a b : ℝ}
    (T : intervalL2 a b →L[ℂ] intervalL2 a b)
    (hpow : a ≤ b → ∀ n : ℕ, ‖T ^ n‖ ≤ (b - a) ^ n / (n.factorial : ℝ)) :
    spectrum ℂ T ⊆ {0} := by
  intro μ hμ; rw [mem_singleton_iff]; by_contra hne
  rcases lt_or_ge b a with hba | hab
  · have hsub : Subsingleton (intervalL2 a b) :=
      ⟨fun f g ↦ (eq_zero_intervalL2_of_le hba.le f).trans (eq_zero_intervalL2_of_le hba.le g).symm⟩
    exact hμ (isUnit_of_subsingleton _)
  · have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hne
    have h1_le : ‖(1 : intervalL2 a b →L[ℂ] intervalL2 a b)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    have hμn : ∀ n : ℕ, ‖μ‖ ^ n ≤ (b - a) ^ n / (n.factorial : ℝ) := fun n ↦ by
      calc ‖μ‖ ^ n = ‖μ ^ n‖ := (norm_pow μ n).symm
        _ ≤ ‖T ^ n‖ * ‖(1 : intervalL2 a b →L[ℂ] intervalL2 a b)‖ :=
            spectrum.norm_le_norm_mul_of_mem (spectrum.pow_mem_pow T n hμ)
        _ ≤ ((b - a) ^ n / (n.factorial : ℝ)) * 1 :=
            mul_le_mul (hpow hab n) h1_le (norm_nonneg _)
              (div_nonneg (pow_nonneg (sub_nonneg.2 hab) _) (Nat.cast_nonneg _))
        _ = (b - a) ^ n / (n.factorial : ℝ) := mul_one _
    set R : ℝ := 2 * ((b - a) / ‖μ‖)
    have hR : 0 ≤ R := by have := sub_nonneg.2 hab; positivity
    let N : ℕ := ⌊Real.exp R⌋₊ + 1
    have hN_gt : Real.exp R < (N : ℝ) := by dsimp [N]; exact_mod_cast Nat.lt_floor_add_one _
    have h2N : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast N.lt_two_pow_self.le
    have hfac := (le_div_iff₀ (Nat.cast_pos.mpr N.factorial_pos)).mp (hμn N)
    have h1_div : 1 ≤ ((b - a) / ‖μ‖) ^ N / (N.factorial : ℝ) := by
      rw [div_pow, div_div, one_le_div (by positivity)]; linarith
    have hRN : (2 : ℝ) ^ N ≤ Real.exp R := by
      calc (2 : ℝ) ^ N ≤ (2 : ℝ) ^ N * (((b - a) / ‖μ‖) ^ N / (N.factorial : ℝ)) :=
            le_mul_of_one_le_right (by positivity) h1_div
        _ = R ^ N / (N.factorial : ℝ) := by simp only [R, mul_pow]; ring
        _ ≤ Real.exp R := Real.pow_div_factorial_le_exp R hR N
    linarith

theorem spectrum_indefIntPosCLM_subset_zero (a b : ℝ) :
    spectrum ℂ (indefIntPosCLM a b) ⊆ {0} :=
  spectrum_subset_zero_of_pow_factorial_bound _ fun hab ↦ norm_indefIntPosCLM_pow_le hab

theorem spectrum_indefIntNegCLM_subset_zero (a b : ℝ) :
    spectrum ℂ (indefIntNegCLM a b) ⊆ {0} :=
  spectrum_subset_zero_of_pow_factorial_bound _ fun hab ↦ norm_indefIntNegCLM_pow_le hab

/-- **Zero spectral radius (quasinilpotency) of $\mathcal{J}^+$** on $L^2((a, b); \mathbb{C})$. -/
@[simp, grind =]
theorem spectralRadius_indefIntPosCLM (a b : ℝ) :
    spectralRadius ℂ (indefIntPosCLM a b) = 0 := by
  rw [spectralRadius_eq_of_unital]
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun μ hμ ↦ ?_)
  rw [mem_singleton_iff.mp (spectrum_indefIntPosCLM_subset_zero a b hμ)]; simp

/-- **Zero spectral radius (quasinilpotency) of $\mathcal{J}^-$** on $L^2((a, b); \mathbb{C})$. -/
@[simp, grind =]
theorem spectralRadius_indefIntNegCLM (a b : ℝ) :
    spectralRadius ℂ (indefIntNegCLM a b) = 0 := by
  rw [spectralRadius_eq_of_unital]
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun μ hμ ↦ ?_)
  rw [mem_singleton_iff.mp (spectrum_indefIntNegCLM_subset_zero a b hμ)]; simp

theorem not_finiteDimensional_intervalL2 {a b : ℝ} (hab : a < b) :
    ¬ FiniteDimensional ℂ (intervalL2 a b) :=
  L2.not_finiteDimensional_restrict_of_isOpen volume isOpen_Ioo
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩

theorem nontrivial_intervalL2 {a b : ℝ} (hab : a < b) :
    Nontrivial (intervalL2 a b) := by
  by_contra h; rw [not_nontrivial_iff_subsingleton] at h
  exact not_finiteDimensional_intervalL2 hab inferInstance

/-- **Spectrum of $\mathcal{J}^+$**: for $a < b$, $\sigma_{\mathbb{C}}(\mathcal{J}^+) = \{0\}$. -/
@[simp, grind =]
theorem spectrum_indefIntPosCLM {a b : ℝ} (hab : a < b) :
    spectrum ℂ (indefIntPosCLM a b) = {0} := by
  refine Subset.antisymm (spectrum_indefIntPosCLM_subset_zero a b) (singleton_subset_iff.2 ?_)
  rw [spectrum.zero_mem_iff]; rintro ⟨u, hu⟩
  have hid : (indefIntPosCLM a b).comp (↑u⁻¹ : intervalL2 a b →L[ℂ] intervalL2 a b) =
      ContinuousLinearMap.id ℂ (intervalL2 a b) := by
    rw [← ContinuousLinearMap.mul_def, ← hu, u.mul_inv]; rfl
  have hc : IsCompactOperator (↑(ContinuousLinearMap.id ℂ (intervalL2 a b))) := by
    rw [← hid]; exact (isCompactOperator_indefIntPosCLM a b).comp_clm _
  exact not_finiteDimensional_intervalL2 hab (FiniteDimensional.of_isCompactOperator_id hc)

/-- **Spectrum of $\mathcal{J}^-$**: for $a < b$, $\sigma_{\mathbb{C}}(\mathcal{J}^-) = \{0\}$. -/
@[simp, grind =]
theorem spectrum_indefIntNegCLM {a b : ℝ} (hab : a < b) :
    spectrum ℂ (indefIntNegCLM a b) = {0} := by
  refine Subset.antisymm (spectrum_indefIntNegCLM_subset_zero a b) (singleton_subset_iff.2 ?_)
  rw [spectrum.zero_mem_iff]; rintro ⟨u, hu⟩
  have hid : (indefIntNegCLM a b).comp (↑u⁻¹ : intervalL2 a b →L[ℂ] intervalL2 a b) =
      ContinuousLinearMap.id ℂ (intervalL2 a b) := by
    rw [← ContinuousLinearMap.mul_def, ← hu, u.mul_inv]; rfl
  have hc : IsCompactOperator (↑(ContinuousLinearMap.id ℂ (intervalL2 a b))) := by
    rw [← hid]; exact (isCompactOperator_indefIntNegCLM a b).comp_clm _
  exact not_finiteDimensional_intervalL2 hab (FiniteDimensional.of_isCompactOperator_id hc)

theorem isUnit_indefIntPosCLM_add_smul_one (a b : ℝ) {z : ℂ} (hz : z ≠ 0) :
    IsUnit (indefIntPosCLM a b + z • (1 : intervalL2 a b →L[ℂ] intervalL2 a b)) := by
  have hu := spectrum.notMem_iff.mp fun h ↦
    neg_ne_zero.mpr hz (mem_singleton_iff.mp (spectrum_indefIntPosCLM_subset_zero a b h))
  simpa [Algebra.algebraMap_eq_smul_one, neg_smul, sub_eq_add_neg, add_comm] using hu.neg

theorem isUnit_indefIntNegCLM_add_smul_one (a b : ℝ) {z : ℂ} (hz : z ≠ 0) :
    IsUnit (indefIntNegCLM a b + z • (1 : intervalL2 a b →L[ℂ] intervalL2 a b)) := by
  have hu := spectrum.notMem_iff.mp fun h ↦
    neg_ne_zero.mpr hz (mem_singleton_iff.mp (spectrum_indefIntNegCLM_subset_zero a b h))
  simpa [Algebra.algebraMap_eq_smul_one, neg_smul, sub_eq_add_neg, add_comm] using hu.neg

theorem isUnit_one_add_smul_indefIntPosCLM (a b : ℝ) (z : ℂ) :
    IsUnit ((1 : intervalL2 a b →L[ℂ] intervalL2 a b) + z • indefIntPosCLM a b) := by
  by_cases hz : z = 0
  · subst hz
    have h0 : (1 : intervalL2 a b →L[ℂ] intervalL2 a b) + (0 : ℂ) • indefIntPosCLM a b = 1 :=
      ContinuousLinearMap.ext fun g ↦ by simp
    rw [h0]; exact isUnit_one
  · have hz_u : IsUnit (z • (1 : intervalL2 a b →L[ℂ] intervalL2 a b)) := by
      have hu := (IsUnit.mk0 z hz).map (algebraMap ℂ (intervalL2 a b →L[ℂ] intervalL2 a b))
      rwa [Algebra.algebraMap_eq_smul_one] at hu
    have hu : IsUnit ((z • (1 : intervalL2 a b →L[ℂ] intervalL2 a b)) *
        (indefIntPosCLM a b + z⁻¹ • (1 : intervalL2 a b →L[ℂ] intervalL2 a b))) :=
      hz_u.mul (isUnit_indefIntPosCLM_add_smul_one a b (inv_ne_zero hz))
    have heq : (z • (1 : intervalL2 a b →L[ℂ] intervalL2 a b)) *
        (indefIntPosCLM a b + z⁻¹ • (1 : intervalL2 a b →L[ℂ] intervalL2 a b)) =
        (1 : intervalL2 a b →L[ℂ] intervalL2 a b) + z • indefIntPosCLM a b :=
      ContinuousLinearMap.ext fun g ↦ by
        simp [smul_inv_smul₀ hz, add_comm]
    exact heq ▸ hu

theorem isUnit_one_add_smul_indefIntNegCLM (a b : ℝ) (z : ℂ) :
    IsUnit ((1 : intervalL2 a b →L[ℂ] intervalL2 a b) + z • indefIntNegCLM a b) := by
  by_cases hz : z = 0
  · subst hz
    have h0 : (1 : intervalL2 a b →L[ℂ] intervalL2 a b) + (0 : ℂ) • indefIntNegCLM a b = 1 :=
      ContinuousLinearMap.ext fun g ↦ by simp
    rw [h0]; exact isUnit_one
  · have hz_u : IsUnit (z • (1 : intervalL2 a b →L[ℂ] intervalL2 a b)) := by
      have hu := (IsUnit.mk0 z hz).map (algebraMap ℂ (intervalL2 a b →L[ℂ] intervalL2 a b))
      rwa [Algebra.algebraMap_eq_smul_one] at hu
    have hu : IsUnit ((z • (1 : intervalL2 a b →L[ℂ] intervalL2 a b)) *
        (indefIntNegCLM a b + z⁻¹ • (1 : intervalL2 a b →L[ℂ] intervalL2 a b))) :=
      hz_u.mul (isUnit_indefIntNegCLM_add_smul_one a b (inv_ne_zero hz))
    have heq : (z • (1 : intervalL2 a b →L[ℂ] intervalL2 a b)) *
        (indefIntNegCLM a b + z⁻¹ • (1 : intervalL2 a b →L[ℂ] intervalL2 a b)) =
        (1 : intervalL2 a b →L[ℂ] intervalL2 a b) + z • indefIntNegCLM a b :=
      ContinuousLinearMap.ext fun g ↦ by
        simp [smul_inv_smul₀ hz, add_comm]
    exact heq ▸ hu

@[simp, grind =]
theorem spectrum_indefIntPosCLM_add_smul_one {a b : ℝ} (hab : a < b) (z : ℂ) :
    spectrum ℂ (indefIntPosCLM a b + z • (1 : intervalL2 a b →L[ℂ] intervalL2 a b)) = {z} := by
  ext w; simp only [spectrum.mem_iff, mem_singleton_iff]
  have heq : algebraMap ℂ (intervalL2 a b →L[ℂ] intervalL2 a b) w -
      (indefIntPosCLM a b + z • 1) = -(indefIntPosCLM a b + (z - w) • 1) :=
    ContinuousLinearMap.ext fun g ↦ by
      simp [Algebra.algebraMap_eq_smul_one, sub_smul]; abel
  rw [heq]
  refine ⟨fun hnu ↦ by_contra fun hwz ↦
      hnu (isUnit_indefIntPosCLM_add_smul_one a b (sub_ne_zero.2 (Ne.symm hwz))).neg,
    fun hwz hu ↦ ?_⟩
  subst hwz
  have h0 : -(indefIntPosCLM a b + (w - w) • (1 : intervalL2 a b →L[ℂ] intervalL2 a b)) =
      -indefIntPosCLM a b := ContinuousLinearMap.ext fun g ↦ by simp
  rw [h0] at hu
  have hmem : (0 : ℂ) ∈ spectrum ℂ (indefIntPosCLM a b) := by
    rw [spectrum_indefIntPosCLM hab]; simp
  rw [spectrum.zero_mem_iff] at hmem; exact hmem ((IsUnit.neg_iff _).mp hu)

@[simp, grind =]
theorem spectrum_indefIntNegCLM_add_smul_one {a b : ℝ} (hab : a < b) (z : ℂ) :
    spectrum ℂ (indefIntNegCLM a b + z • (1 : intervalL2 a b →L[ℂ] intervalL2 a b)) = {z} := by
  ext w; simp only [spectrum.mem_iff, mem_singleton_iff]
  have heq : algebraMap ℂ (intervalL2 a b →L[ℂ] intervalL2 a b) w -
      (indefIntNegCLM a b + z • 1) = -(indefIntNegCLM a b + (z - w) • 1) :=
    ContinuousLinearMap.ext fun g ↦ by
      simp [Algebra.algebraMap_eq_smul_one, sub_smul]; abel
  rw [heq]
  refine ⟨fun hnu ↦ by_contra fun hwz ↦
      hnu (isUnit_indefIntNegCLM_add_smul_one a b (sub_ne_zero.2 (Ne.symm hwz))).neg,
    fun hwz hu ↦ ?_⟩
  subst hwz
  have h0 : -(indefIntNegCLM a b + (w - w) • (1 : intervalL2 a b →L[ℂ] intervalL2 a b)) =
      -indefIntNegCLM a b := ContinuousLinearMap.ext fun g ↦ by simp
  rw [h0] at hu
  have hmem : (0 : ℂ) ∈ spectrum ℂ (indefIntNegCLM a b) := by
    rw [spectrum_indefIntNegCLM hab]; simp
  rw [spectrum.zero_mem_iff] at hmem; exact hmem ((IsUnit.neg_iff _).mp hu)

/-! ### 5. Numerical Ranges, Strict Coercivity, Inverse Quadratic Form, and Norm Bounds -/

/-- Numerical range in the left-paired inner-product convention
$\{\langle T f, f\rangle_{\mathbb{C}} : \|f\| = 1\}$. -/
def stengerNumericalRange {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) : Set ℂ :=
  {z : ℂ | ∃ f : E, ‖f‖ = 1 ∧ ⟪T f, f⟫_ℂ = z}

theorem stengerNumericalRange_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) : stengerNumericalRange T = {z : ℂ | ∃ f : E, ‖f‖ = 1 ∧ ⟪T f, f⟫_ℂ = z} := rfl

@[simp, grind =]
theorem mem_stengerNumericalRange_iff {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] {T : E →L[ℂ] E} {z : ℂ} :
    z ∈ stengerNumericalRange T ↔ ∃ f : E, ‖f‖ = 1 ∧ ⟪T f, f⟫_ℂ = z := Iff.rfl

theorem stengerNumericalRange_eq_conj_numericalRange {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →L[ℂ] E) :
    stengerNumericalRange T = starRingEnd ℂ '' T.numericalRange := by
  ext z
  simp only [mem_stengerNumericalRange_iff, ContinuousLinearMap.mem_numericalRange_iff, mem_image]
  exact ⟨fun ⟨f, hf, hz⟩ ↦ ⟨⟪f, T f⟫_ℂ, ⟨f, hf, rfl⟩, by rw [← hz, inner_conj_symm]⟩,
    fun ⟨_, ⟨f, hf, rfl⟩, hz⟩ ↦ ⟨f, hf, by rw [← hz, inner_conj_symm]⟩⟩

theorem stengerNumericalRange_eq_numericalRange_adjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) :
    stengerNumericalRange T = T.adjoint.numericalRange := by
  rw [ContinuousLinearMap.numericalRange_adjoint, stengerNumericalRange_eq_conj_numericalRange]
  rfl

/-- **Real-part quadratic identity for $\mathcal{J}^+$**:
$\mathrm{Re}\langle g, \mathcal{J}^+ g\rangle_{\mathbb{C}} =
\frac{1}{2}\left\|\int_a^b g(x)\,dx\right\|^2$ for $a \le b$. -/
theorem re_inner_indefIntPosCLM_eq {a b : ℝ} (hab : a ≤ b) (g : intervalL2 a b) :
    Complex.re ⟪g, indefIntPosCLM a b g⟫_ℂ = (1 / 2 : ℝ) * ‖∫ x in a..b, g x‖ ^ 2 := by
  set μ := intervalMeasure a b
  set Iab : ℂ := ∫ x in a..b, g x
  have hsum_inner : ⟪g, (indefIntPosCLM a b + indefIntNegCLM a b) g⟫_ℂ =
      ((‖Iab‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪g x, (indefIntPosCLM a b + indefIntNegCLM a b) g x⟫_ℂ) =ᵐ[μ]
        fun x ↦ starRingEnd ℂ (g x) * Iab := by
      filter_upwards [coeFn_indefIntPosCLM_add_indefIntNegCLM hab g] with x hx
      rw [hx, RCLike.inner_apply, mul_comm]
    rw [integral_congr_ae hae, integral_mul_const]
    have hconj_int : ∫ x, starRingEnd ℂ (g x) ∂μ = starRingEnd ℂ Iab := by
      have hc := (RCLike.conjLIE.toLinearIsometry.integral_comp_comm (fun x ↦ g x) (μ := μ))
      change (∫ x, starRingEnd ℂ (g x) ∂μ) = starRingEnd ℂ (∫ x, g x ∂μ) at hc
      rw [hc, integral_intervalMeasure hab]
    rw [hconj_int, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsplit : ⟪g, (indefIntPosCLM a b + indefIntNegCLM a b) g⟫_ℂ =
      ⟪g, indefIntPosCLM a b g⟫_ℂ + starRingEnd ℂ ⟪g, indefIntPosCLM a b g⟫_ℂ := by
    rw [add_apply, inner_add_right, ← adjoint_indefIntPosCLM,
      ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  have hre := congrArg Complex.re (hsplit.symm.trans hsum_inner)
  simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re] at hre
  linarith

theorem re_inner_indefIntPosCLM_left_eq {a b : ℝ} (hab : a ≤ b) (g : intervalL2 a b) :
    Complex.re ⟪indefIntPosCLM a b g, g⟫_ℂ = (1 / 2 : ℝ) * ‖∫ x in a..b, g x‖ ^ 2 := by
  rw [← inner_conj_symm, Complex.conj_re, re_inner_indefIntPosCLM_eq hab g]

/-- **Real-part quadratic identity for $\mathcal{J}^-$**:
$\mathrm{Re}\langle g, \mathcal{J}^- g\rangle_{\mathbb{C}} =
\frac{1}{2}\left\|\int_a^b g(x)\,dx\right\|^2$ for $a \le b$. -/
theorem re_inner_indefIntNegCLM_eq {a b : ℝ} (hab : a ≤ b) (g : intervalL2 a b) :
    Complex.re ⟪g, indefIntNegCLM a b g⟫_ℂ = (1 / 2 : ℝ) * ‖∫ x in a..b, g x‖ ^ 2 := by
  rw [← adjoint_indefIntPosCLM, ContinuousLinearMap.adjoint_inner_right,
    re_inner_indefIntPosCLM_left_eq hab g]

theorem re_inner_indefIntNegCLM_left_eq {a b : ℝ} (hab : a ≤ b) (g : intervalL2 a b) :
    Complex.re ⟪indefIntNegCLM a b g, g⟫_ℂ = (1 / 2 : ℝ) * ‖∫ x in a..b, g x‖ ^ 2 := by
  rw [← inner_conj_symm, Complex.conj_re, re_inner_indefIntNegCLM_eq hab g]

/-- **Numerical range of $\mathcal{J}^+$ in the closed right half-plane**. -/
theorem numericalRange_indefIntPosCLM_subset_closedRightHalfPlane (a b : ℝ) :
    (indefIntPosCLM a b).numericalRange ⊆ {z : ℂ | 0 ≤ z.re} := by
  intro z hz
  obtain ⟨g, hg, rfl⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp hz
  rcases lt_or_ge b a with hba | hab
  · rw [eq_zero_intervalL2_of_le hba.le g, norm_zero] at hg; exact absurd hg zero_ne_one
  · rw [Set.mem_ofPred_eq, re_inner_indefIntPosCLM_eq hab g]; positivity

/-- **Numerical range of $\mathcal{J}^-$ in the closed right half-plane**. -/
theorem numericalRange_indefIntNegCLM_subset_closedRightHalfPlane (a b : ℝ) :
    (indefIntNegCLM a b).numericalRange ⊆ {z : ℂ | 0 ≤ z.re} := by
  intro z hz
  obtain ⟨g, hg, rfl⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp hz
  rcases lt_or_ge b a with hba | hab
  · rw [eq_zero_intervalL2_of_le hba.le g, norm_zero] at hg; exact absurd hg zero_ne_one
  · rw [Set.mem_ofPred_eq, re_inner_indefIntNegCLM_eq hab g]; positivity

theorem stengerNumericalRange_indefIntPosCLM_subset_closedRightHalfPlane (a b : ℝ) :
    stengerNumericalRange (indefIntPosCLM a b) ⊆ {z : ℂ | 0 ≤ z.re} := by
  rw [stengerNumericalRange_eq_numericalRange_adjoint, adjoint_indefIntPosCLM]
  exact numericalRange_indefIntNegCLM_subset_closedRightHalfPlane a b

theorem stengerNumericalRange_indefIntNegCLM_subset_closedRightHalfPlane (a b : ℝ) :
    stengerNumericalRange (indefIntNegCLM a b) ⊆ {z : ℂ | 0 ≤ z.re} := by
  rw [stengerNumericalRange_eq_numericalRange_adjoint, adjoint_indefIntNegCLM]
  exact numericalRange_indefIntPosCLM_subset_closedRightHalfPlane a b

/-- **Strict coercivity of $\mathcal{J}^+ + \delta I$** for $a \le b$. -/
theorem re_inner_indefIntPosCLM_add_smul_id_ge {a b : ℝ} (hab : a ≤ b) (δ : ℝ)
    (g : intervalL2 a b) :
    δ * ‖g‖ ^ 2 ≤
      Complex.re ⟪g, (indefIntPosCLM a b +
        (δ : ℂ) • ContinuousLinearMap.id ℂ (intervalL2 a b)) g⟫_ℂ := by
  rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right,
    Complex.add_re, re_inner_indefIntPosCLM_eq hab g, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  linarith [show 0 ≤ (1 / 2 : ℝ) * ‖∫ x in a..b, g x‖ ^ 2 by positivity]

/-- **Strict coercivity of $\mathcal{J}^- + \delta I$** for $a \le b$. -/
theorem re_inner_indefIntNegCLM_add_smul_id_ge {a b : ℝ} (hab : a ≤ b) (δ : ℝ)
    (g : intervalL2 a b) :
    δ * ‖g‖ ^ 2 ≤
      Complex.re ⟪g, (indefIntNegCLM a b +
        (δ : ℂ) • ContinuousLinearMap.id ℂ (intervalL2 a b)) g⟫_ℂ := by
  rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right,
    Complex.add_re, re_inner_indefIntNegCLM_eq hab g, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  linarith [show 0 ≤ (1 / 2 : ℝ) * ‖∫ x in a..b, g x‖ ^ 2 by positivity]

theorem mul_norm_le_norm_indefIntPosCLM_add_smul_one {a b : ℝ} (hab : a ≤ b) (δ : ℝ)
    (g : intervalL2 a b) :
    δ * ‖g‖ ≤ ‖(indefIntPosCLM a b + (δ : ℂ) • (1 : intervalL2 a b →L[ℂ] intervalL2 a b)) g‖ := by
  by_cases hg : g = 0
  · simp [hg]
  · have hpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hcoer := re_inner_indefIntPosCLM_add_smul_id_ge hab δ g
    have hcs : Complex.re ⟪g, (indefIntPosCLM a b +
        (δ : ℂ) • ContinuousLinearMap.id ℂ (intervalL2 a b)) g⟫_ℂ ≤
        ‖g‖ * ‖(indefIntPosCLM a b +
          (δ : ℂ) • (1 : intervalL2 a b →L[ℂ] intervalL2 a b)) g‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm g _)
    nlinarith

theorem mul_norm_le_norm_indefIntNegCLM_add_smul_one {a b : ℝ} (hab : a ≤ b) (δ : ℝ)
    (g : intervalL2 a b) :
    δ * ‖g‖ ≤ ‖(indefIntNegCLM a b + (δ : ℂ) • (1 : intervalL2 a b →L[ℂ] intervalL2 a b)) g‖ := by
  by_cases hg : g = 0
  · simp [hg]
  · have hpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hcoer := re_inner_indefIntNegCLM_add_smul_id_ge hab δ g
    have hcs : Complex.re ⟪g, (indefIntNegCLM a b +
        (δ : ℂ) • ContinuousLinearMap.id ℂ (intervalL2 a b)) g⟫_ℂ ≤
        ‖g‖ * ‖(indefIntNegCLM a b +
          (δ : ℂ) • (1 : intervalL2 a b →L[ℂ] intervalL2 a b)) g‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm g _)
    nlinarith

private lemma re_integral_conj_deriv_aux {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf'_cont : ContinuousOn f' (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    Complex.re (∫ x in a..b, starRingEnd ℂ (f' x) * f x) =
      (1 / 2 : ℝ) * (‖f b‖ ^ 2 - ‖f a‖ ^ 2) := by
  have hint_c : IntervalIntegrable (fun x ↦ starRingEnd ℂ (f' x) * f x) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact ((continuous_star.comp_continuousOn hf'_cont).mul hf_cont).integrableOn_Icc
  have hint_re : IntervalIntegrable (fun x ↦ Complex.reCLM (starRingEnd ℂ (f' x) * f x))
      volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact Complex.reCLM.integrable_comp
      ((continuous_star.comp_continuousOn hf'_cont).mul hf_cont).integrableOn_Icc
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint_c
  change (∫ x in a..b, Complex.reCLM (starRingEnd ℂ (f' x) * f x)) =
    Complex.re (∫ x in a..b, starRingEnd ℂ (f' x) * f x) at hcomm
  rw [← hcomm]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    ((hf_cont.norm.pow 2).const_mul (1 / 2 : ℝ))
    (fun x hx ↦ by
      have hd := hderiv x hx
      have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
      have him_d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd
      have hsq_eq : (fun t ↦ (1 / 2 : ℝ) * ‖f t‖ ^ 2) =
          fun t ↦ (1 / 2 : ℝ) * ((f t).re ^ 2 + (f t).im ^ 2) := by
        ext t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      change HasDerivWithinAt (fun t ↦ (1 / 2 : ℝ) * ‖f t‖ ^ 2) _ (Ioi x) x
      rw [hsq_eq]
      have hd' : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ((f t).re ^ 2 + (f t).im ^ 2))
          (Complex.re (starRingEnd ℂ (f' x) * f x)) x := by
        have hsum : HasDerivAt (fun y ↦ (f y).re ^ 2 + (f y).im ^ 2)
            (2 * (f x).re ^ 1 * (f' x).re + 2 * (f x).im ^ 1 * (f' x).im) x :=
          (hre_d.fun_pow 2).add (him_d.fun_pow 2)
        convert hsum.const_mul (1 / 2 : ℝ) using 1
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      exact hd'.hasDerivWithinAt)
    hint_re
  rw [hftc]; dsimp; ring

/-- **Boundary quadratic identity for $\mp(\mathcal{J}^\mp)^{-1} = \frac{d}{dx}$**: for $a \le b$
and $f \in C^1([a, b]; \mathbb{C})$,
$\mathrm{Re}\int_a^b \overline{f'(x)}\,f(x)\,dx = \frac{1}{2}(\|f(b)\|^2 - \|f(a)\|^2)$. -/
theorem re_integral_conj_deriv_mul_eq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    Complex.re (∫ x in a..b, starRingEnd ℂ (deriv f x) * f x) =
      (1 / 2 : ℝ) * (‖f b‖ ^ 2 - ‖f a‖ ^ 2) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let f' : ℝ → ℂ := derivWithin f (Icc a b)
    have hf'_cont : ContinuousOn f' (Icc a b) :=
      hf.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
    have hb_ne : ∀ᵐ x ∂volume, x ≠ b := by
      rw [eventually_iff, mem_ae_iff, (Set.ext fun x ↦ by simp : {x : ℝ | x ≠ b}ᶜ = {b})]
      exact Real.volume_singleton
    have hcongr : ∫ x in a..b, starRingEnd ℂ (deriv f x) * f x =
        ∫ x in a..b, starRingEnd ℂ (f' x) * f x := by
      refine intervalIntegral.integral_congr_ae (hb_ne.mono fun x hxb hx ↦ ?_)
      rw [Set.uIoc_of_le hab] at hx
      have hx_oo : x ∈ Ioo a b := ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
      have hd : f' x = deriv f x :=
        ((hf.differentiableOn one_ne_zero x
          (Ioo_subset_Icc_self hx_oo)).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hx_oo.1 hx_oo.2)).deriv.symm
      rw [hd]
    rw [hcongr]
    exact re_integral_conj_deriv_aux hab hf.continuousOn hf'_cont fun x hx ↦
      (hf.differentiableOn one_ne_zero x
        (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

theorem re_integral_conj_mul_deriv_eq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    Complex.re (∫ x in a..b, starRingEnd ℂ (f x) * deriv f x) =
      (1 / 2 : ℝ) * (‖f b‖ ^ 2 - ‖f a‖ ^ 2) := by
  let conjCLM : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hint : IntervalIntegrable (fun x ↦ starRingEnd ℂ (deriv f x) * f x) volume a b := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · let f' : ℝ → ℂ := derivWithin f (Icc a b)
      have hf'_cont : ContinuousOn f' (Icc a b) :=
        hf.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
      have hint' : IntervalIntegrable (fun x ↦ starRingEnd ℂ (f' x) * f x) volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
        exact ((continuous_star.comp_continuousOn hf'_cont).mul hf.continuousOn).integrableOn_Icc
      have hb_ne : ∀ᵐ x ∂volume, x ≠ b := by
        rw [eventually_iff, mem_ae_iff, (Set.ext fun x ↦ by simp : {x : ℝ | x ≠ b}ᶜ = {b})]
        exact Real.volume_singleton
      refine hint'.congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      exact hb_ne.mono fun x hxb hx ↦ by
        rw [Set.uIoc_of_le hab] at hx
        have hx_oo : x ∈ Ioo a b := ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
        have hd : f' x = deriv f x :=
          ((hf.differentiableOn one_ne_zero x
            (Ioo_subset_Icc_self hx_oo)).hasDerivWithinAt.hasDerivAt
            (Icc_mem_nhds hx_oo.1 hx_oo.2)).deriv.symm
        rw [hd]
  have hcomm : ∫ x in a..b, starRingEnd ℂ (f x) * deriv f x =
      conjCLM (∫ x in a..b, starRingEnd ℂ (deriv f x) * f x) := by
    convert conjCLM.intervalIntegral_comp_comm hint using 2 with x
    simp [conjCLM, mul_comm]
  rw [hcomm]
  change (starRingEnd ℂ (∫ x in a..b, starRingEnd ℂ (deriv f x) * f x)).re = _
  rw [Complex.conj_re, re_integral_conj_deriv_mul_eq hab hf]

/-- Specialization of the inverse quadratic form to $G = \mathcal{J}^+ g$ ($G(a) = 0$). -/
theorem re_integral_inv_indefIntPosFun_eq {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc a b)) :
    Complex.re (∫ x in a..b, starRingEnd ℂ (g x) * indefIntPosFun a g x) =
      (1 / 2 : ℝ) * ‖indefIntPosFun a g b‖ ^ 2 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  have hG_cont : ContinuousOn (indefIntPosFun a g) (Icc a b) := by
    refine Metric.continuousOn_iff.2 fun x hx ε hε ↦ ⟨ε / (M + 1), by positivity, fun y hy hxy ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : indefIntPosFun a g y - indefIntPosFun a g x = ∫ t in x..y, g t := by
      simp only [indefIntPosFun_apply]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg.mono (uIcc_subset_Icc ⟨le_rfl, hab⟩ hx)).intervalIntegrable
        (hg.mono (uIcc_subset_Icc hx hy)).intervalIntegrable, add_sub_cancel_left]
    rw [hsub]
    have hbd : ‖∫ t in x..y, g t‖ ≤ M * |y - x| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
        hM t (uIcc_subset_Icc hx hy (Set.uIoc_subset_uIcc ht))
    rw [Real.dist_eq] at hxy
    calc ‖∫ t in x..y, g t‖ ≤ (M + 1) * |y - x| := hbd.trans (by nlinarith [abs_nonneg (y - x)])
      _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  rw [re_integral_conj_deriv_aux hab hG_cont hg fun x hx ↦
    hasDerivAt_indefIntPosFun
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Icc_self) x hx)
      (hg.mono (uIcc_subset_Icc ⟨le_rfl, hab⟩ (Ioo_subset_Icc_self hx))).intervalIntegrable
      (hg.continuousAt (Icc_mem_nhds hx.1 hx.2)),
    indefIntPosFun_same, norm_zero, zero_pow two_ne_zero, sub_zero]

/-- Specialization of the inverse quadratic form to $G = \mathcal{J}^- g$ ($G(b) = 0$,
$G' = -g$). -/
theorem re_integral_neg_inv_indefIntNegFun_eq {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc a b)) :
    Complex.re (∫ x in a..b, starRingEnd ℂ (-g x) * indefIntNegFun b g x) =
      -(1 / 2 : ℝ) * ‖indefIntNegFun b g a‖ ^ 2 := by
  have hg_neg : ContinuousOn (fun s ↦ g (-s)) (Icc (-b) (-a)) :=
    hg.comp continuous_neg.continuousOn fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hpos := re_integral_inv_indefIntPosFun_eq (neg_le_neg hab) hg_neg
  have hcomp := intervalIntegral.integral_comp_neg
    (fun s ↦ starRingEnd ℂ (g (-s)) * indefIntPosFun (-b) (fun r ↦ g (-r)) s) (a := a) (b := b)
  have hJ : ∀ u : ℝ, indefIntPosFun (-b) (fun r ↦ g (-r)) (-u) = indefIntNegFun b g u := fun u ↦ by
    rw [indefIntPosFun_apply, indefIntNegFun_apply,
      ← intervalIntegral.integral_comp_neg (fun r ↦ g (-r)) (a := u) (b := b)]
    simp only [neg_neg]
  have heq : (∫ x in a..b, starRingEnd ℂ (-g x) * indefIntNegFun b g x) =
      -(∫ s in (-b)..(-a), starRingEnd ℂ (g (-s)) * indefIntPosFun (-b) (fun r ↦ g (-r)) s) := by
    rw [← hcomp, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp only [neg_neg, hJ x, map_neg, neg_mul]
  rw [heq, Complex.neg_re, hpos, hJ a, neg_mul]

theorem norm_indefIntPosKernelL2_sq {a b : ℝ} (hab : a ≤ b) :
    ‖indefIntPosKernelL2 a b‖ ^ 2 = (b - a) ^ 2 / 2 := by
  simpa using norm_iteratedKernelL2_indefIntPosKernelL2_sq hab 0

@[simp, grind =]
theorem norm_indefIntPosKernelL2 {a b : ℝ} (hab : a ≤ b) :
    ‖indefIntPosKernelL2 a b‖ = (b - a) / Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_indefIntPosKernelL2_sq hab,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (sub_nonneg.2 hab)]

@[simp, grind =]
theorem norm_indefIntNegKernelL2 {a b : ℝ} (hab : a ≤ b) :
    ‖indefIntNegKernelL2 a b‖ = (b - a) / Real.sqrt 2 := by
  rw [← adjointKernelL2_indefIntPosKernelL2, LinearIsometryEquiv.norm_map,
    norm_indefIntPosKernelL2 hab]

/-- **Operator norm bound for $\mathcal{J}^+$ on $L^2((a, b); \mathbb{C})$**:
$\|\mathcal{J}^+\| \le (b - a) / \sqrt{2}$ for $a \le b$. -/
theorem norm_indefIntPosCLM_le {a b : ℝ} (hab : a ≤ b) :
    ‖indefIntPosCLM a b‖ ≤ (b - a) / Real.sqrt 2 :=
  (norm_hilbertSchmidtIntegralCLM_apply_le (indefIntPosKernelL2 a b)).trans_eq
    (norm_indefIntPosKernelL2 hab)

/-- **Operator norm bound for $\mathcal{J}^-$ on $L^2((a, b); \mathbb{C})$**:
$\|\mathcal{J}^-\| \le (b - a) / \sqrt{2}$ for $a \le b$. -/
theorem norm_indefIntNegCLM_le {a b : ℝ} (hab : a ≤ b) :
    ‖indefIntNegCLM a b‖ ≤ (b - a) / Real.sqrt 2 :=
  (norm_hilbertSchmidtIntegralCLM_apply_le (indefIntNegKernelL2 a b)).trans_eq
    (norm_indefIntNegKernelL2 hab)

theorem norm_indefIntPosCLM_zero_le {b : ℝ} (hb : 0 < b) :
    ‖indefIntPosCLM 0 b‖ ≤ b / Real.sqrt 2 := by simpa using norm_indefIntPosCLM_le hb.le

theorem norm_indefIntNegCLM_zero_le {b : ℝ} (hb : 0 < b) :
    ‖indefIntNegCLM 0 b‖ ≤ b / Real.sqrt 2 := by simpa using norm_indefIntNegCLM_le hb.le

end Papers.arxiv_1809_05607
