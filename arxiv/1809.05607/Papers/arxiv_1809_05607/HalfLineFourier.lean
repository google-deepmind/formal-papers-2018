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

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Half-Line Fourier Transforms, Half-Plane Cauchy Integrals, and Inner-Product Identities

This module formalizes Subsection 2.3 (together with the half-plane Cauchy integral formulas in
Equation (2.11)) of Frank Stenger, *Indefinite Integration Operators Identities and their
Approximations* (`arXiv:1809.05607v2`), under standard Lean axioms.

For functions $f \colon \mathbb{R} \to \mathbb{C}$ supported or integrated on $(0, \infty)$, we
define the upper and lower half-plane Fourier–Laplace transforms
$$\widehat{f^+}(z) = \int_0^\infty f(y)\,e^{i z y}\,dy, \qquad
  \widehat{f^-}(z) = \int_0^\infty f(y)\,e^{-i z y}\,dy$$
and prove:
- complex differentiability of $\widehat{f^+}$ on $\{\mathrm{Im}\,z > 0\}$ and $\widehat{f^-}$ on
  $\{\mathrm{Im}\,z < 0\}$ under either $f \in L^1(0, \infty)$ or $f \in L^2(0, \infty)$;
- Plancherel–Parseval identities $\int_{\mathbb{R}} \overline{\widehat{f^\mp}(x)}\,
  \widehat{g^\mp}(x)\,dx = 2\pi \int_0^\infty \overline{f(y)}\,g(y)\,dy$ and half-plane Cauchy
  integral representations
  $\widehat{f^\mp}(z) = \mp\frac{1}{2\pi i}\int_{\mathbb{R}} \frac{\widehat{f^\mp}(t)}{t - z}\,dt$
  for $\mp \mathrm{Im}\,z > 0$;
- Fourier inversion $\frac{1}{2\pi}\int_{\mathbb{R}} \widehat{f^\mp}(y)\,e^{\pm i x y}\,dy = f(x)$
  for $x > 0$ at continuity points;
- real-line and half-line inner-product evaluations for $\pm i \frac{d}{dx} \widehat{f^\mp}$,
  including the exact real and imaginary parts on $(0, \infty)$ for real-valued signals.

## Main declarations

- `Papers.arxiv_1809_05607.halfLineFourierPos`, `Papers.arxiv_1809_05607.halfLineFourierNeg`:
  upper and lower half-line Fourier transforms on $(0, \infty)$.
- `Papers.arxiv_1809_05607.differentiableOn_halfLineFourierPos_of_integrableOn`,
  `Papers.arxiv_1809_05607.differentiableOn_halfLineFourierNeg_of_integrableOn`,
  `Papers.arxiv_1809_05607.differentiableOn_halfLineFourierPos_of_memLp`,
  `Papers.arxiv_1809_05607.differentiableOn_halfLineFourierNeg_of_memLp`: upper and lower
  half-plane holomorphy under $L^1(0, \infty)$ or $L^2(0, \infty)$ hypotheses.
- `Papers.arxiv_1809_05607.integral_conj_halfLineFourierPos_mul`,
  `Papers.arxiv_1809_05607.integral_conj_halfLineFourierNeg_mul`,
  `Papers.arxiv_1809_05607.halfLineFourierPos_cauchy_integral`,
  `Papers.arxiv_1809_05607.halfLineFourierNeg_cauchy_integral`: Plancherel–Parseval identities
  and half-plane Cauchy integral representations.
- `Papers.arxiv_1809_05607.fourier_inversion_halfLineFourierPos`,
  `Papers.arxiv_1809_05607.fourier_inversion_halfLineFourierNeg`,
  `Papers.arxiv_1809_05607.integral_conj_mul_I_deriv_halfLineFourierPos_eq`,
  `Papers.arxiv_1809_05607.integral_conj_mul_I_deriv_halfLineFourierNeg_eq`,
  `Papers.arxiv_1809_05607.integral_Ioi_conj_mul_I_deriv_halfLineFourier_eq`: Fourier inversion
  and whole-line / half-line inner-product identities for $\pm i \frac{d}{dx} \widehat{f^\mp}$.

## Source correspondence

- Subsection 2.3, Equation (2.5): `halfLineFourierPos`, `halfLineFourierNeg`,
  `fourier_inversion_halfLineFourierPos`, `fourier_inversion_halfLineFourierNeg`,
  `counterexample_halfLineFourierPos_unflipped_sign`.
- Subsection 2.3, Theorem 2.4 & Equations (2.6)–(2.8):
  `integral_conj_mul_I_deriv_halfLineFourierPos_eq`,
  `integral_conj_mul_I_deriv_halfLineFourierNeg_eq`,
  `integral_conj_neg_I_deriv_halfLineFourierPos_eq`,
  `integral_conj_neg_I_deriv_halfLineFourierNeg_eq`,
  `integral_Ioi_conj_mul_I_deriv_halfLineFourier_eq`,
  `counterexample_halfLineFourier_im_mixed_sign`.
- Subsection 2.4, Equation (2.11) (half-plane Cauchy integrals):
  `halfLineFourierPos_cauchy_integral`, `halfLineFourierNeg_cauchy_integral`.

## Formalization notes

1. **Inverse Fourier exponential sign in Equation (2.5) (`arXiv:1809.05607v2`, line 294)**:
   With $\widehat{f^\mp}(y) = \int_{\mathbb{R}^+} f^\mp(x)\,e^{\mp i x y}\,dx$, the inverse
   integral on $(0, \infty)$ carries the opposite sign $e^{\pm i x y}$ (as used later in Equation
   (2.12), line 480) rather than $e^{\mp i x y}$; integrating against $e^{\mp i x y}$ evaluates the
   zero-extended function at $-x < 0$ and therefore vanishes on $(0, \infty)$
   (`counterexample_halfLineFourierPos_unflipped_sign`, `fourier_inversion_halfLineFourierPos`,
   `fourier_inversion_halfLineFourierNeg`).
2. **Mixed-sign imaginary part in Theorem 2.4, Equation (2.6) (`arXiv:1809.05607v2`, line 314)**:
   Because $(\mathcal{J}^-)^{-1} G = -G'$ and $(\mathcal{J}^+)^{-1} G = +G'$, both signs of the
   operator $\mp i (\mathcal{J}^\mp)^{-1}$ equal $+i \frac{d}{dx}$. On $(0, \infty)$ for a
   real-valued $f$ with conjugate-symmetric transform, the imaginary part of
   $(+i \frac{d}{dx} F^\pm, F^\pm)_{L^2(0, \infty)}$ remains $+\frac{i}{2}(\int_0^\infty f)^2$ for
   both $F^+$ and $F^-$ (and vanishes on $L^2(\mathbb{R})$), whereas the negated operator
   $\pm i (\mathcal{J}^\mp)^{-1} = -i \frac{d}{dx}$ flips the sign of both real and imaginary parts
   (`counterexample_halfLineFourier_im_mixed_sign`,
   `integral_Ioi_conj_mul_I_deriv_halfLineFourier_eq`,
   `integral_conj_mul_I_deriv_halfLineFourierPos_eq`,
   `integral_conj_mul_I_deriv_halfLineFourierNeg_eq`).
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace ComplexConjugate FourierTransform

namespace Papers.arxiv_1809_05607

/-- Upper half-plane half-line Fourier transform
$\widehat{f^+}(z) = \int_0^\infty f(y)\,e^{i z y}\,dy$. -/
def halfLineFourierPos (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), f y * Complex.exp (Complex.I * z * y)

theorem halfLineFourierPos_def (f : ℝ → ℂ) :
    halfLineFourierPos f = fun z ↦ ∫ y in Ioi (0 : ℝ), f y * Complex.exp (Complex.I * z * y) := rfl

@[simp, grind =]
theorem halfLineFourierPos_apply (f : ℝ → ℂ) (z : ℂ) :
    halfLineFourierPos f z = ∫ y in Ioi (0 : ℝ), f y * Complex.exp (Complex.I * z * y) := rfl

/-- Lower half-plane half-line Fourier transform
$\widehat{f^-}(z) = \int_0^\infty f(y)\,e^{-i z y}\,dy$. -/
def halfLineFourierNeg (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), f y * Complex.exp (-Complex.I * z * y)

theorem halfLineFourierNeg_def (f : ℝ → ℂ) :
    halfLineFourierNeg f =
      fun z ↦ ∫ y in Ioi (0 : ℝ), f y * Complex.exp (-Complex.I * z * y) := rfl

@[simp, grind =]
theorem halfLineFourierNeg_apply (f : ℝ → ℂ) (z : ℂ) :
    halfLineFourierNeg f z = ∫ y in Ioi (0 : ℝ), f y * Complex.exp (-Complex.I * z * y) := rfl

theorem halfLineFourierNeg_eq_halfLineFourierPos_neg (f : ℝ → ℂ) (z : ℂ) :
    halfLineFourierNeg f z = halfLineFourierPos f (-z) := by simp [mul_neg]

@[grind =]
theorem halfLineFourierPos_zero (f : ℝ → ℂ) :
    halfLineFourierPos f 0 = ∫ y in Ioi (0 : ℝ), f y := by simp

@[grind =]
theorem halfLineFourierNeg_zero (f : ℝ → ℂ) :
    halfLineFourierNeg f 0 = ∫ y in Ioi (0 : ℝ), f y := by simp

private lemma norm_cexp_I_mul_ofReal (z : ℂ) (y : ℝ) :
    ‖Complex.exp (Complex.I * z * y)‖ = Real.exp (-z.im * y) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]

/-- Closed-form half-line Laplace–Fourier integral $\int_0^\infty e^{-\alpha y}\,dy = \alpha^{-1}$
for $\mathrm{Re}\,\alpha > 0$. -/
private lemma integral_Ioi_cexp_neg_mul {α : ℂ} (hα : 0 < α.re) :
    ∫ y in Ioi (0 : ℝ), Complex.exp (-α * y) = α⁻¹ := by
  have hα_ne : α ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hα; exact lt_irrefl 0 hα
  have hd : ∀ y ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -α⁻¹ * Complex.exp (-α * t)) (Complex.exp (-α * y)) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -α * (t : ℂ)) (-α) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-α)
    convert h1.cexp.const_mul (-α⁻¹) using 1; field_simp [hα_ne]
  have hint : IntegrableOn (fun y : ℝ ↦ Complex.exp (-α * y)) (Ioi 0) volume :=
    Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0)
      (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (-α * y)).aestronglyMeasurable
      (.of_forall fun y ↦ by rw [Complex.norm_exp]; simp [Complex.mul_re])
  have htend : Tendsto (fun t : ℝ ↦ -α⁻¹ * Complex.exp (-α * t)) atTop (𝓝 0) := by
    rw [← mul_zero (-α⁻¹)]; refine Tendsto.const_mul (-α⁻¹) ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ ↦ ‖Complex.exp (-α * t)‖) = fun t : ℝ ↦ Real.exp (-α.re * t) := by
      ext t; rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hnorm]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htend]; simp

theorem halfLineFourierPos_exp_neg_mul {c : ℝ} {z : ℂ} (hz : -c < z.im) :
    halfLineFourierPos (fun y ↦ (Real.exp (-c * y) : ℂ)) z = ((c : ℂ) - Complex.I * z)⁻¹ := by
  have heq : ∀ y : ℝ, (Real.exp (-c * y) : ℂ) * Complex.exp (Complex.I * z * y) =
      Complex.exp (-((c : ℂ) - Complex.I * z) * y) := fun y ↦ by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
    simp only [Complex.ofReal_neg, Complex.ofReal_mul]; ring
  simp_rw [halfLineFourierPos_apply, heq]
  exact integral_Ioi_cexp_neg_mul (by simp; linarith)

theorem halfLineFourierPos_exp_neg {z : ℂ} (hz : -1 < z.im) :
    halfLineFourierPos (fun y ↦ (Real.exp (-y) : ℂ)) z = (1 - Complex.I * z)⁻¹ := by
  simpa using halfLineFourierPos_exp_neg_mul (c := 1) (by linarith)

theorem halfLineFourierNeg_exp_neg {z : ℂ} (hz : z.im < 1) :
    halfLineFourierNeg (fun y ↦ (Real.exp (-y) : ℂ)) z = (1 + Complex.I * z)⁻¹ := by
  rw [halfLineFourierNeg_eq_halfLineFourierPos_neg, halfLineFourierPos_exp_neg (by simp; linarith)]
  simp [sub_neg_eq_add]

private lemma differentiableOn_halfLineFourierPos_aux {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hdom : ∀ c : ℝ, 0 < c → IntegrableOn (fun y : ℝ ↦ ‖f y‖ * Real.exp (-c * y)) (Ioi 0) volume) :
    DifferentiableOn ℂ (halfLineFourierPos f) {z : ℂ | 0 < z.im} := by
  intro z₀ hz₀; rw [Set.mem_ofPred_eq] at hz₀
  let c : ℝ := z₀.im / 4
  have hc : 0 < c := by dsimp [c]; positivity
  let s : Set ℂ := {z : ℂ | 2 * c < z.im}
  have hs_nhds : s ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (by rw [Set.mem_ofPred_eq]; dsimp [c]; linarith)
  let F : ℂ → ℝ → ℂ := fun z y ↦ f y * Complex.exp (Complex.I * z * y)
  let F' : ℂ → ℝ → ℂ := fun z y ↦ f y * (Complex.I * y * Complex.exp (Complex.I * z * y))
  have hF_int : Integrable (F z₀) (volume.restrict (Ioi 0)) := by
    refine Integrable.mono' (hdom c hc)
      (hf_meas.mul (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (Complex.I * z₀ * y)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Set.mem_Ioi] at hy; dsimp [F]; rw [norm_mul, norm_cexp_I_mul_ofReal]
    have hcz : c ≤ z₀.im := by dsimp [c]; linarith
    gcongr
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := F) (F' := F') (bound := fun y ↦ c⁻¹ * (‖f y‖ * Real.exp (-c * y))) hs_nhds
    (.of_forall fun z ↦ hf_meas.mul
      (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (Complex.I * z * y)).aestronglyMeasurable)
    hF_int
    (hf_meas.mul (by fun_prop : Continuous fun y : ℝ ↦
      Complex.I * y * Complex.exp (Complex.I * z₀ * y)).aestronglyMeasurable)
    ?_ ((hdom c hc).const_mul c⁻¹) ?_).2).differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy z hz
    rw [Set.mem_Ioi] at hy; rw [Set.mem_ofPred_eq] at hz; dsimp [F']
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hy, norm_cexp_I_mul_ofReal]
    have hcy : y * Real.exp (-2 * c * y) ≤ c⁻¹ * Real.exp (-c * y) := by
      have hexp : c * y ≤ Real.exp (c * y) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (c * y))
      calc y * Real.exp (-2 * c * y)
          ≤ (c⁻¹ * Real.exp (c * y)) * Real.exp (-2 * c * y) :=
            mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hc).mpr hexp) (Real.exp_pos _).le
        _ = c⁻¹ * Real.exp (-c * y) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    calc ‖f y‖ * (y * Real.exp (-z.im * y))
        ≤ ‖f y‖ * (y * Real.exp (-2 * c * y)) := by gcongr; nlinarith
      _ ≤ ‖f y‖ * (c⁻¹ * Real.exp (-c * y)) := mul_le_mul_of_nonneg_left hcy (norm_nonneg _)
      _ = c⁻¹ * (‖f y‖ * Real.exp (-c * y)) := by ring
  · refine .of_forall fun y z _ ↦ ?_
    dsimp [F, F']
    have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * w * y) (Complex.I * y) z := by
      simpa [mul_assoc, mul_comm] using ((hasDerivAt_id z).const_mul Complex.I).mul_const (y : ℂ)
    convert hlin.cexp.const_mul (f y) using 1; ring

/-- **Upper half-plane holomorphy of $\widehat{f^+}$** for $f \in L^1(0, \infty)$. -/
theorem differentiableOn_halfLineFourierPos_of_integrableOn {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi 0) volume) :
    DifferentiableOn ℂ (halfLineFourierPos f) {z : ℂ | 0 < z.im} :=
  differentiableOn_halfLineFourierPos_aux hf.aestronglyMeasurable fun c hc ↦
    Integrable.mono' hf.norm
      (hf.norm.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-c * y)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hy])))

/-- **Upper half-plane holomorphy of $\widehat{f^+}$** for $f \in L^2(0, \infty)$. -/
theorem differentiableOn_halfLineFourierPos_of_memLp {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    DifferentiableOn ℂ (halfLineFourierPos f) {z : ℂ | 0 < z.im} :=
  differentiableOn_halfLineFourierPos_aux hf.aestronglyMeasurable fun c hc ↦ by
    have hexp_L2 : MemLp (fun y : ℝ ↦ Real.exp (-c * y)) 2 (volume.restrict (Ioi 0)) := by
      refine (memLp_two_iff_integrable_sq
        (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-c * y)).aestronglyMeasurable).2 ?_
      have heq : (fun y : ℝ ↦ Real.exp (-c * y) ^ 2) = fun y : ℝ ↦ Real.exp ((-2 * c) * y) := by
        ext y; rw [sq, ← Real.exp_add]; ring_nf
      rw [heq]; exact integrableOn_exp_mul_Ioi (by linarith) 0
    exact hf.norm.integrable_mul hexp_L2

/-- **Lower half-plane holomorphy of $\widehat{f^-}$** for $f \in L^1(0, \infty)$. -/
theorem differentiableOn_halfLineFourierNeg_of_integrableOn {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi 0) volume) :
    DifferentiableOn ℂ (halfLineFourierNeg f) {z : ℂ | z.im < 0} := by
  rw [funext (halfLineFourierNeg_eq_halfLineFourierPos_neg f)]
  exact (differentiableOn_halfLineFourierPos_of_integrableOn hf).comp
    differentiable_neg.differentiableOn fun z hz ↦ by
    simp only [Set.mem_ofPred_eq, Complex.neg_im, Left.neg_pos_iff] at hz ⊢; exact hz

/-- **Lower half-plane holomorphy of $\widehat{f^-}$** for $f \in L^2(0, \infty)$. -/
theorem differentiableOn_halfLineFourierNeg_of_memLp {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    DifferentiableOn ℂ (halfLineFourierNeg f) {z : ℂ | z.im < 0} := by
  rw [funext (halfLineFourierNeg_eq_halfLineFourierPos_neg f)]
  exact (differentiableOn_halfLineFourierPos_of_memLp hf).comp
    differentiable_neg.differentiableOn fun z hz ↦ by
    simp only [Set.mem_ofPred_eq, Complex.neg_im, Left.neg_pos_iff] at hz ⊢; exact hz

private lemma halfLineFourierNeg_eq_fourier (f : ℝ → ℂ) (x : ℝ) :
    halfLineFourierNeg f x = 𝓕 ((Ioi (0 : ℝ)).indicator f) (x / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have hfun : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * (x / (2 * Real.pi))) * Complex.I) •
      (Ioi (0 : ℝ)).indicator f v) =
      (Ioi (0 : ℝ)).indicator (fun v ↦ f v * Complex.exp (-Complex.I * x * v)) := by
    ext v
    by_cases hv : v ∈ Ioi (0 : ℝ)
    · simp only [hv, indicator_of_mem, smul_eq_mul, mul_comm _ (f v)]
      congr 2; push_cast; field_simp [hpi]
    · simp [hv]
  rw [hfun, integral_indicator measurableSet_Ioi, halfLineFourierNeg_apply]

private lemma halfLineFourierPos_eq_fourierInv (f : ℝ → ℂ) (x : ℝ) :
    halfLineFourierPos f x = 𝓕⁻ ((Ioi (0 : ℝ)).indicator f) (x / (2 * Real.pi)) := by
  rw [Real.fourierInv_eq_fourier_neg, ← neg_div, ← halfLineFourierNeg_eq_fourier,
    halfLineFourierNeg_eq_halfLineFourierPos_neg, ← Complex.ofReal_neg, neg_neg]

private lemma continuous_halfLineFourierNeg_real {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi 0) volume) : Continuous fun x : ℝ ↦ halfLineFourierNeg f x := by
  have hG : Integrable ((Ioi (0 : ℝ)).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioi).2 hf
  have hcont : Continuous (𝓕 ((Ioi (0 : ℝ)).indicator f)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hG
  have hfn : (fun x : ℝ ↦ halfLineFourierNeg f x) =
      fun x : ℝ ↦ 𝓕 ((Ioi (0 : ℝ)).indicator f) (x / (2 * Real.pi)) :=
    funext (halfLineFourierNeg_eq_fourier f)
  rw [hfn]
  exact hcont.comp (continuous_id.div_const _)

private lemma continuous_halfLineFourierPos_real {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi 0) volume) : Continuous fun x : ℝ ↦ halfLineFourierPos f x := by
  have hfn : (fun x : ℝ ↦ halfLineFourierPos f x) =
      (fun x : ℝ ↦ halfLineFourierNeg f x) ∘ Neg.neg := by
    ext x; dsimp only [Function.comp_apply]
    rw [halfLineFourierNeg_eq_halfLineFourierPos_neg, Complex.ofReal_neg, neg_neg]
  rw [hfn]
  exact (continuous_halfLineFourierNeg_real hf).comp continuous_neg

/-- Half-line Parseval identity for $\widehat{f^-}$ on $L^1(0, \infty) \cap L^2(0, \infty)$. -/
theorem integral_conj_halfLineFourierNeg_mul {g₁ g₂ : ℝ → ℂ}
    (hg₁_int : IntegrableOn g₁ (Ioi 0) volume) (hg₁_L2 : MemLp g₁ 2 (volume.restrict (Ioi 0)))
    (hg₂_int : IntegrableOn g₂ (Ioi 0) volume) (hg₂_L2 : MemLp g₂ 2 (volume.restrict (Ioi 0))) :
    MemLp (fun x : ℝ ↦ halfLineFourierNeg g₁ x) 2 volume ∧
      Integrable (fun x : ℝ ↦ starRingEnd ℂ (halfLineFourierNeg g₁ x) *
        halfLineFourierNeg g₂ x) volume ∧
      ∫ x : ℝ, starRingEnd ℂ (halfLineFourierNeg g₁ x) * halfLineFourierNeg g₂ x =
        (2 * Real.pi : ℂ) * ∫ y in Ioi (0 : ℝ), starRingEnd ℂ (g₁ y) * g₂ y := by
  set G₁ : ℝ → ℂ := (Ioi (0 : ℝ)).indicator g₁
  set G₂ : ℝ → ℂ := (Ioi (0 : ℝ)).indicator g₂
  have hG₁_int : Integrable G₁ volume := (integrable_indicator_iff measurableSet_Ioi).2 hg₁_int
  have hG₂_int : Integrable G₂ volume := (integrable_indicator_iff measurableSet_Ioi).2 hg₂_int
  have hG₁_L2 : MemLp G₁ 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2 hg₁_L2
  have hG₂_L2 : MemLp G₂ 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2 hg₂_L2
  have hFG₁_L2 : MemLp (𝓕 G₁) 2 volume := hG₁_int.memLp_fourier_two hG₁_L2
  have hFG₂_L2 : MemLp (𝓕 G₂) 2 volume := hG₂_int.memLp_fourier_two hG₂_L2
  have h2pi : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hN₁_L2 : MemLp (fun x : ℝ ↦ halfLineFourierNeg g₁ x) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      (continuous_halfLineFourierNeg_real hg₁_int).aestronglyMeasurable).2 ?_
    have h := ((memLp_two_iff_integrable_sq_norm hFG₁_L2.aestronglyMeasurable).1
      hFG₁_L2).comp_mul_left' (inv_ne_zero h2pi.ne')
    exact h.congr (.of_forall fun x ↦ by
      dsimp only; rw [halfLineFourierNeg_eq_fourier, div_eq_inv_mul])
  have hN₂_L2 : MemLp (fun x : ℝ ↦ halfLineFourierNeg g₂ x) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      (continuous_halfLineFourierNeg_real hg₂_int).aestronglyMeasurable).2 ?_
    have h := ((memLp_two_iff_integrable_sq_norm hFG₂_L2.aestronglyMeasurable).1
      hFG₂_L2).comp_mul_left' (inv_ne_zero h2pi.ne')
    exact h.congr (.of_forall fun x ↦ by
      dsimp only; rw [halfLineFourierNeg_eq_fourier, div_eq_inv_mul])
  have hprod_int : Integrable (fun x : ℝ ↦ starRingEnd ℂ (halfLineFourierNeg g₁ x) *
      halfLineFourierNeg g₂ x) volume := by
    have hconj : MemLp (fun x : ℝ ↦ starRingEnd ℂ (halfLineFourierNeg g₁ x)) 2 volume :=
      (memLp_two_iff_integrable_sq_norm
        (continuous_star.comp_aestronglyMeasurable hN₁_L2.aestronglyMeasurable)).2 <| by
        simpa using (memLp_two_iff_integrable_sq_norm hN₁_L2.aestronglyMeasurable).1 hN₁_L2
    exact hconj.integrable_mul hN₂_L2
  refine ⟨hN₁_L2, hprod_int, ?_⟩
  have hplanch := Lp.inner_fourier_eq (hG₁_L2.toLp G₁) (hG₂_L2.toLp G₂)
  rw [L2.inner_def, L2.inner_def] at hplanch
  have hL : ∫ x : ℝ, ⟪(𝓕 (hG₁_L2.toLp G₁) : Lp ℂ 2 volume) x,
      (𝓕 (hG₂_L2.toLp G₂) : Lp ℂ 2 volume) x⟫_ℂ =
      ∫ x : ℝ, starRingEnd ℂ (𝓕 G₁ x) * 𝓕 G₂ x := by
    refine integral_congr_ae ?_
    filter_upwards [hG₁_int.coeFn_fourier_toLp hG₁_L2, hG₂_int.coeFn_fourier_toLp hG₂_L2]
      with x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply, mul_comm]
  have hR : ∫ y : ℝ, ⟪(hG₁_L2.toLp G₁) y, (hG₂_L2.toLp G₂) y⟫_ℂ =
      ∫ y in Ioi (0 : ℝ), starRingEnd ℂ (g₁ y) * g₂ y := by
    have hc : ∫ y : ℝ, ⟪(hG₁_L2.toLp G₁) y, (hG₂_L2.toLp G₂) y⟫_ℂ =
        ∫ y : ℝ, (Ioi (0 : ℝ)).indicator (fun y ↦ starRingEnd ℂ (g₁ y) * g₂ y) y := by
      refine integral_congr_ae ?_
      filter_upwards [hG₁_L2.coeFn_toLp, hG₂_L2.coeFn_toLp] with y hy₁ hy₂
      rw [hy₁, hy₂, RCLike.inner_apply, mul_comm]
      by_cases hy : y ∈ Ioi (0 : ℝ) <;> simp [G₁, G₂, hy]
    rw [hc, integral_indicator measurableSet_Ioi]
  have hsub : ∫ x : ℝ, starRingEnd ℂ (halfLineFourierNeg g₁ x) * halfLineFourierNeg g₂ x =
      (2 * Real.pi : ℝ) • ∫ u : ℝ, starRingEnd ℂ (𝓕 G₁ u) * 𝓕 G₂ u := by
    have hcomp := Measure.integral_comp_inv_mul_left
      (fun u : ℝ ↦ starRingEnd ℂ (𝓕 G₁ u) * 𝓕 G₂ u) (2 * Real.pi)
    rw [abs_of_pos h2pi] at hcomp
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans hcomp
    rw [halfLineFourierNeg_eq_fourier, halfLineFourierNeg_eq_fourier, div_eq_inv_mul]
  rw [hsub, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    hL.symm.trans (hplanch.trans hR)]

/-- Half-line Parseval identity for $\widehat{f^+}$ on $L^1(0, \infty) \cap L^2(0, \infty)$. -/
theorem integral_conj_halfLineFourierPos_mul {g₁ g₂ : ℝ → ℂ}
    (hg₁_int : IntegrableOn g₁ (Ioi 0) volume) (hg₁_L2 : MemLp g₁ 2 (volume.restrict (Ioi 0)))
    (hg₂_int : IntegrableOn g₂ (Ioi 0) volume) (hg₂_L2 : MemLp g₂ 2 (volume.restrict (Ioi 0))) :
    MemLp (fun x : ℝ ↦ halfLineFourierPos g₁ x) 2 volume ∧
      Integrable (fun x : ℝ ↦ starRingEnd ℂ (halfLineFourierPos g₁ x) *
        halfLineFourierPos g₂ x) volume ∧
      ∫ x : ℝ, starRingEnd ℂ (halfLineFourierPos g₁ x) * halfLineFourierPos g₂ x =
        (2 * Real.pi : ℂ) * ∫ y in Ioi (0 : ℝ), starRingEnd ℂ (g₁ y) * g₂ y := by
  obtain ⟨hN₁, hprod, heq⟩ := integral_conj_halfLineFourierNeg_mul hg₁_int hg₁_L2 hg₂_int hg₂_L2
  have hpos_eq : ∀ (g : ℝ → ℂ) (x : ℝ), halfLineFourierPos g x = halfLineFourierNeg g (-x : ℝ) :=
    fun g x ↦ by rw [halfLineFourierNeg_eq_halfLineFourierPos_neg, Complex.ofReal_neg, neg_neg]
  have hP₁ : MemLp (fun x : ℝ ↦ halfLineFourierPos g₁ x) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      (continuous_halfLineFourierPos_real hg₁_int).aestronglyMeasurable).2 ?_
    have h := ((memLp_two_iff_integrable_sq_norm hN₁.aestronglyMeasurable).1
      hN₁).comp_mul_left' (by norm_num : (-1 : ℝ) ≠ 0)
    exact h.congr (.of_forall fun x ↦ by dsimp only; rw [hpos_eq, neg_one_mul])
  have hprodP : Integrable (fun x : ℝ ↦ starRingEnd ℂ (halfLineFourierPos g₁ x) *
      halfLineFourierPos g₂ x) volume := by
    refine (hprod.comp_mul_left' (by norm_num : (-1 : ℝ) ≠ 0)).congr (.of_forall fun x ↦ ?_)
    dsimp only; rw [hpos_eq, hpos_eq, neg_one_mul]
  refine ⟨hP₁, hprodP, ?_⟩
  have hcomp := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ starRingEnd ℂ (halfLineFourierNeg g₁ u) * halfLineFourierNeg g₂ u) (-1 : ℝ)
  have hcongr : ∫ x : ℝ, starRingEnd ℂ (halfLineFourierPos g₁ x) * halfLineFourierPos g₂ x =
      ∫ x : ℝ, (fun u : ℝ ↦ starRingEnd ℂ (halfLineFourierNeg g₁ u) * halfLineFourierNeg g₂ u)
        ((-1 : ℝ) * x) := integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [hpos_eq, hpos_eq, neg_one_mul])
  rw [hcongr, hcomp]; simpa using heq

/-- **Upper half-plane Cauchy integral representation**: for
$f \in L^1(0, \infty) \cap L^2(0, \infty)$ and $z \in \mathbb{C}$ with $\mathrm{Im}\,z > 0$,
$\widehat{f^+}(z) = \frac{1}{2\pi i}\int_{\mathbb{R}} \frac{\widehat{f^+}(t)}{t - z}\,dt$. -/
theorem halfLineFourierPos_cauchy_integral {f : ℝ → ℂ}
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf_L2 : MemLp f 2 (volume.restrict (Ioi 0)))
    {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun t : ℝ ↦ halfLineFourierPos f t / ((t : ℂ) - z)) volume ∧
      (1 / (2 * Real.pi * Complex.I)) *
        ∫ t : ℝ, halfLineFourierPos f t / ((t : ℂ) - z) = halfLineFourierPos f z := by
  let g₁ : ℝ → ℂ := fun y ↦ Complex.exp (-Complex.I * starRingEnd ℂ z * y)
  have hexp_re : ∀ y : ℝ, (-Complex.I * starRingEnd ℂ z * y).re = -z.im * y := fun y ↦ by
    simp [Complex.mul_re]
  have hg₁_int : IntegrableOn g₁ (Ioi 0) volume :=
    Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0)
      (by fun_prop : Continuous g₁).aestronglyMeasurable
      (.of_forall fun y ↦ by dsimp [g₁]; rw [Complex.norm_exp, hexp_re])
  have hg₁_L2 : MemLp g₁ 2 (volume.restrict (Ioi 0)) := by
    refine (memLp_two_iff_integrable_sq_norm
      (by fun_prop : Continuous g₁).aestronglyMeasurable).2 ?_
    have heq : (fun y : ℝ ↦ ‖g₁ y‖ ^ 2) = fun y : ℝ ↦ Real.exp ((-2 * z.im) * y) := by
      ext y; dsimp [g₁]; rw [Complex.norm_exp, hexp_re, sq, ← Real.exp_add]; ring_nf
    rw [heq]; exact integrableOn_exp_mul_Ioi (by linarith) 0
  have hg₁_ft : ∀ t : ℝ, starRingEnd ℂ (halfLineFourierPos g₁ t) =
      -Complex.I / ((t : ℂ) - z) := fun t ↦ by
    set α : ℂ := Complex.I * (starRingEnd ℂ z - t)
    have hgt : halfLineFourierPos g₁ t = α⁻¹ := by
      have heq : ∀ y : ℝ, g₁ y * Complex.exp (Complex.I * t * y) =
          Complex.exp (-α * y) := fun y ↦ by
        dsimp [g₁, α]; rw [← Complex.exp_add]; congr 1; ring
      simp_rw [halfLineFourierPos_apply, heq]
      exact integral_Ioi_cexp_neg_mul (by simp [α, Complex.mul_re, hz])
    have htz : (t : ℂ) - z ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im (sub_eq_zero.mp h); simp at him; linarith
    have hconj : starRingEnd ℂ α = Complex.I * ((t : ℂ) - z) := by
      dsimp [α]; rw [map_mul, map_sub, Complex.conj_I, RingHomCompTriple.comp_apply,
        RingHom.id_apply, Complex.conj_ofReal]; ring
    rw [hgt, map_inv₀, hconj]
    field_simp [htz, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  obtain ⟨_, hprod_int, hparseval⟩ :=
    integral_conj_halfLineFourierPos_mul hg₁_int hg₁_L2 hf_int hf_L2
  simp_rw [hg₁_ft] at hprod_int hparseval
  have hint_div : Integrable (fun t : ℝ ↦ halfLineFourierPos f t / ((t : ℂ) - z)) volume :=
    (hprod_int.const_mul Complex.I).congr (.of_forall fun t ↦ by
      dsimp only; rw [div_mul_eq_mul_div, ← mul_div_assoc, ← mul_assoc, mul_neg,
        Complex.I_mul_I, neg_neg, one_mul])
  refine ⟨hint_div, ?_⟩
  have hRHS : ∫ y in Ioi (0 : ℝ), starRingEnd ℂ (g₁ y) * f y = halfLineFourierPos f z :=
    setIntegral_congr_ae measurableSet_Ioi (.of_forall fun y _ ↦ by
      dsimp [g₁]; rw [← Complex.exp_conj]; simp [mul_comm])
  have hLHS : ∫ t : ℝ, -Complex.I / ((t : ℂ) - z) * halfLineFourierPos f t =
      -Complex.I * ∫ t : ℝ, halfLineFourierPos f t / ((t : ℂ) - z) := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [hLHS, hRHS] at hparseval
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have hint_eq : ∫ t : ℝ, halfLineFourierPos f t / ((t : ℂ) - z) =
      Complex.I * ((2 * Real.pi : ℂ) * halfLineFourierPos f z) := by
    calc ∫ t : ℝ, halfLineFourierPos f t / ((t : ℂ) - z)
        = Complex.I * (-Complex.I * ∫ t : ℝ, halfLineFourierPos f t / ((t : ℂ) - z)) := by
          rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      _ = Complex.I * ((2 * Real.pi : ℂ) * halfLineFourierPos f z) := by rw [hparseval]
  rw [hint_eq]; field_simp [h2pi_ne, Complex.I_ne_zero]

/-- **Lower half-plane Cauchy integral representation**: for
$f \in L^1(0, \infty) \cap L^2(0, \infty)$ and $z \in \mathbb{C}$ with $\mathrm{Im}\,z < 0$,
$\widehat{f^-}(z) = -\frac{1}{2\pi i}\int_{\mathbb{R}} \frac{\widehat{f^-}(t)}{t - z}\,dt$. -/
theorem halfLineFourierNeg_cauchy_integral {f : ℝ → ℂ}
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf_L2 : MemLp f 2 (volume.restrict (Ioi 0)))
    {z : ℂ} (hz : z.im < 0) :
    Integrable (fun t : ℝ ↦ halfLineFourierNeg f t / ((t : ℂ) - z)) volume ∧
      -(1 / (2 * Real.pi * Complex.I)) *
        ∫ t : ℝ, halfLineFourierNeg f t / ((t : ℂ) - z) = halfLineFourierNeg f z := by
  have hz' : 0 < (-z).im := by simp; linarith
  obtain ⟨hint, heq⟩ := halfLineFourierPos_cauchy_integral hf_int hf_L2 hz'
  have hfun : ∀ t : ℝ, halfLineFourierNeg f t / ((t : ℂ) - z) =
      -(halfLineFourierPos f ((-t : ℝ) : ℂ) / (((-t : ℝ) : ℂ) - (-z))) := fun t ↦ by
    rw [halfLineFourierNeg_eq_halfLineFourierPos_neg, Complex.ofReal_neg]
    have hd : (t : ℂ) - z = -((-t : ℂ) - (-z)) := by ring
    rw [hd, div_neg]
  have hint' : Integrable (fun t : ℝ ↦ halfLineFourierNeg f t / ((t : ℂ) - z)) volume :=
    ((hint.comp_mul_left' (by norm_num : (-1 : ℝ) ≠ 0)).neg).congr
      (.of_forall fun t ↦ by
        change -(halfLineFourierPos f ↑(-1 * t) / (↑(-1 * t) - -z)) =
          halfLineFourierNeg f ↑t / (↑t - z)
        rw [neg_one_mul, ← hfun t])
  refine ⟨hint', ?_⟩
  have hcomp := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ halfLineFourierPos f u / ((u : ℂ) - (-z))) (-1 : ℝ)
  have hcomp' : ∫ t : ℝ, halfLineFourierPos f ↑(-t) / (↑(-t) - -z) =
      ∫ u : ℝ, halfLineFourierPos f ↑u / (↑u - -z) := by
    have heq1 : (fun t : ℝ ↦ halfLineFourierPos f ↑(-t) / (↑(-t) - -z)) =
        fun t : ℝ ↦ halfLineFourierPos f ↑(-1 * t) / (↑(-1 * t) - -z) := by
      ext t; simp
    rw [heq1, hcomp]; simp
  have hint_neg : ∫ t : ℝ, halfLineFourierNeg f t / ((t : ℂ) - z) =
      -(∫ u : ℝ, halfLineFourierPos f u / ((u : ℂ) - (-z))) := by
    simp_rw [hfun]; rw [integral_neg, hcomp']
  rw [hint_neg, mul_neg, neg_mul, neg_neg, heq, ← halfLineFourierNeg_eq_halfLineFourierPos_neg]

private lemma fourier_fourierInv_indicator_eval {f : ℝ → ℂ}
    (hf_int : IntegrableOn f (Ioi 0) volume)
    (hhat_int : Integrable (fun y : ℝ ↦ halfLineFourierPos f y) volume)
    {x : ℝ} (hcont : ContinuousAt ((Ioi (0 : ℝ)).indicator f) x) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ y : ℝ, halfLineFourierPos f y * Complex.exp (-Complex.I * x * y) =
      (Ioi (0 : ℝ)).indicator f x := by
  let G : ℝ → ℂ := (Ioi (0 : ℝ)).indicator f
  have hG_int : Integrable G volume := (integrable_indicator_iff measurableSet_Ioi).2 hf_int
  have h2pi : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hFinv_int : Integrable (𝓕⁻ G) volume := by
    refine (hhat_int.comp_mul_left' h2pi.ne').congr (.of_forall fun u ↦ ?_)
    dsimp only [G]; rw [halfLineFourierPos_eq_fourierInv]; field_simp [h2pi.ne']
  have hFG_int : Integrable (𝓕 G) volume := by
    have h := hFinv_int.comp_mul_left' (by norm_num : (-1 : ℝ) ≠ 0)
    exact h.congr (.of_forall fun u ↦ by
      dsimp only; rw [Real.fourierInv_eq_fourier_neg, neg_one_mul, neg_neg])
  have hinv := hG_int.fourier_fourierInv_eq hFG_int hcont
  have hsub : ∫ y : ℝ, halfLineFourierPos f y * Complex.exp (-Complex.I * x * y) =
      (2 * Real.pi : ℝ) • 𝓕 (𝓕⁻ G) x := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hcomp := Measure.integral_comp_inv_mul_left
      (fun u : ℝ ↦ Complex.exp (↑(-2 * Real.pi * u * x) * Complex.I) • 𝓕⁻ G u) (2 * Real.pi)
    rw [abs_of_pos h2pi] at hcomp
    refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans hcomp
    dsimp only [G]; rw [halfLineFourierPos_eq_fourierInv, div_eq_inv_mul, smul_eq_mul, mul_comm]
    congr 2; push_cast
    have h2pi_c : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi.ne'
    field_simp [h2pi_c]
  rw [hsub, Complex.real_smul, hinv]
  have h2pi_c : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi.ne'
  change (1 / (2 * Real.pi : ℂ)) * (((2 * Real.pi : ℝ) : ℂ) * G x) = G x
  calc (1 / (2 * Real.pi : ℂ)) * (((2 * Real.pi : ℝ) : ℂ) * G x)
      = (1 / (2 * Real.pi : ℂ)) * ((2 * Real.pi : ℂ) * G x) := by push_cast; rfl
    _ = G x := by field_simp [h2pi_c]

/-- **Half-line Fourier inversion for $\widehat{f^+}$**: if $f \in L^1(0, \infty)$ is continuous
at $x > 0$ and $\widehat{f^+} \in L^1(\mathbb{R})$, then
$\frac{1}{2\pi}\int_{\mathbb{R}} \widehat{f^+}(y)\,e^{-i x y}\,dy = f(x)$. -/
theorem fourier_inversion_halfLineFourierPos {f : ℝ → ℂ}
    (hf_int : IntegrableOn f (Ioi 0) volume)
    (hhat_int : Integrable (fun y : ℝ ↦ halfLineFourierPos f y) volume)
    {x : ℝ} (hx : 0 < x) (hcont : ContinuousAt f x) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ y : ℝ, halfLineFourierPos f y * Complex.exp (-Complex.I * x * y) = f x := by
  have hG_cont : ContinuousAt ((Ioi (0 : ℝ)).indicator f) x :=
    hcont.congr (eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ (indicator_of_mem hy f).symm)
  rw [fourier_fourierInv_indicator_eval hf_int hhat_int hG_cont, indicator_of_mem hx]

/-- **Half-line Fourier inversion for $\widehat{f^-}$**: if $f \in L^1(0, \infty)$ is continuous
at $x > 0$ and $\widehat{f^-} \in L^1(\mathbb{R})$, then
$\frac{1}{2\pi}\int_{\mathbb{R}} \widehat{f^-}(y)\,e^{i x y}\,dy = f(x)$. -/
theorem fourier_inversion_halfLineFourierNeg {f : ℝ → ℂ}
    (hf_int : IntegrableOn f (Ioi 0) volume)
    (hhat_int : Integrable (fun y : ℝ ↦ halfLineFourierNeg f y) volume)
    {x : ℝ} (hx : 0 < x) (hcont : ContinuousAt f x) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ y : ℝ, halfLineFourierNeg f y * Complex.exp (Complex.I * x * y) = f x := by
  have hpos_int : Integrable (fun y : ℝ ↦ halfLineFourierPos f y) volume :=
    (hhat_int.comp_mul_left' (by norm_num : (-1 : ℝ) ≠ 0)).congr (.of_forall fun y ↦ by
      dsimp only; rw [halfLineFourierNeg_eq_halfLineFourierPos_neg, neg_one_mul,
        Complex.ofReal_neg, neg_neg])
  rw [← fourier_inversion_halfLineFourierPos hf_int hpos_int hx hcont]
  congr 1
  have hcomp := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ halfLineFourierPos f u * Complex.exp (-Complex.I * x * u)) (-1 : ℝ)
  have hcongr : ∫ y : ℝ, halfLineFourierNeg f y * Complex.exp (Complex.I * x * y) =
      ∫ y : ℝ, (fun u : ℝ ↦ halfLineFourierPos f u * Complex.exp (-Complex.I * x * u))
        ((-1 : ℝ) * y) := integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [halfLineFourierNeg_eq_halfLineFourierPos_neg, neg_one_mul, Complex.ofReal_neg]
    congr 2; ring)
  rw [hcongr, hcomp]; simp

/-- For $f(y) = e^{-y} - e^{-2y}$ on $(0, \infty)$ and $x = 1 > 0$, both $f$ and $\widehat{f^+}$
are integrable and continuous, yet integrating $\widehat{f^+}(y)$ against the unflipped kernel
$e^{+i x y}$ yields $0$, whereas $f(1) = e^{-1} - e^{-2} \ne 0$. -/
theorem counterexample_halfLineFourierPos_unflipped_sign :
    ∃ (f : ℝ → ℂ) (x : ℝ), 0 < x ∧ ContinuousAt f x ∧
      IntegrableOn f (Ioi 0) volume ∧
      Integrable (fun y : ℝ ↦ halfLineFourierPos f y) volume ∧
      (1 / (2 * Real.pi : ℂ)) *
        (∫ y : ℝ, halfLineFourierPos f y * Complex.exp (Complex.I * x * y)) = 0 ∧
      f x ≠ 0 := by
  let f : ℝ → ℂ := fun y ↦ (Real.exp (-y) : ℂ) - (Real.exp (-2 * y) : ℂ)
  have hf_int : IntegrableOn f (Ioi 0) volume := by
    have h1 : IntegrableOn (fun y : ℝ ↦ (Real.exp (-1 * y) : ℂ)) (Ioi 0) volume :=
      Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (by norm_num) 0)
    have h2 : IntegrableOn (fun y : ℝ ↦ (Real.exp (-2 * y) : ℂ)) (Ioi 0) volume :=
      Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (by norm_num) 0)
    exact (h1.sub h2).congr_fun (fun y _ ↦ by simp [f]) measurableSet_Ioi
  have hft : ∀ y : ℝ, halfLineFourierPos f y =
      ((1 - Complex.I * y) * ((2 : ℂ) - Complex.I * y))⁻¹ := fun y ↦ by
    have hbd : ∀ c : ℝ, c < 0 → Integrable (fun t : ℝ ↦ (Real.exp (c * t) : ℂ) *
        Complex.exp (Complex.I * y * t)) (volume.restrict (Ioi 0)) := fun c hc ↦
      Integrable.mono' (integrableOn_exp_mul_Ioi hc 0)
        (by fun_prop : Continuous fun t : ℝ ↦
          (Real.exp (c * t) : ℂ) * Complex.exp (Complex.I * y * t)).aestronglyMeasurable
        (.of_forall fun t ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            norm_cexp_I_mul_ofReal]; simp)
    have hsplit : halfLineFourierPos f y =
        halfLineFourierPos (fun t ↦ (Real.exp (-t) : ℂ)) y -
          halfLineFourierPos (fun t ↦ (Real.exp (-2 * t) : ℂ)) y := by
      simp only [halfLineFourierPos_apply, f, sub_mul]
      exact integral_sub (by simpa using hbd (-1) (by norm_num)) (hbd (-2) (by norm_num))
    rw [hsplit, halfLineFourierPos_exp_neg (by simp),
      halfLineFourierPos_exp_neg_mul (c := 2) (by simp)]
    have hn1 : (1 : ℂ) - Complex.I * y ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    have hn2 : (2 : ℂ) - Complex.I * y ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    push_cast; field_simp [hn1, hn2]; ring
  have hhat_int : Integrable (fun y : ℝ ↦ halfLineFourierPos f y) volume := by
    simp_rw [hft]
    refine Integrable.mono' integrable_inv_one_add_sq
      (Continuous.aestronglyMeasurable ?_) (.of_forall fun y ↦ ?_)
    · refine Continuous.inv₀ (by fun_prop) fun y h ↦ ?_
      rcases mul_eq_zero.mp h with h1 | h2 <;>
        (have := congrArg Complex.re ‹_›; simp at this)
    · rw [norm_inv, norm_mul]
      have h1 : 1 + y ^ 2 ≤ ‖(1 : ℂ) - Complex.I * y‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have h1' : Real.sqrt (1 + y ^ 2) ≤ ‖(1 : ℂ) - Complex.I * y‖ :=
        (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (norm_nonneg _))
      have h2 : 1 + y ^ 2 ≤ ‖(2 : ℂ) - Complex.I * y‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; linarith
      have h2' : Real.sqrt (1 + y ^ 2) ≤ ‖(2 : ℂ) - Complex.I * y‖ :=
        (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (norm_nonneg _))
      exact inv_anti₀ (by positivity) <|
        (Real.mul_self_sqrt (by positivity)).symm.trans_le
          (mul_le_mul h1' h2' (Real.sqrt_nonneg _) (norm_nonneg _))
  refine ⟨f, 1, one_pos, (by fun_prop : Continuous f).continuousAt, hf_int, hhat_int, ?_, ?_⟩
  · have hG_cont : ContinuousAt ((Ioi (0 : ℝ)).indicator f) (-1) :=
      (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℂ)) (-1)).congr
        (eventually_of_mem (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)) fun y hy ↦
          (indicator_of_notMem (not_lt.mpr (Set.mem_Iio.mp hy).le) f).symm)
    have heval := fourier_fourierInv_indicator_eval hf_int hhat_int hG_cont
    rw [indicator_of_notMem (by simp)] at heval
    convert heval using 3
    ext y; congr 2; push_cast; ring
  · dsimp [f]; intro h
    have hre := congrArg Complex.re (sub_eq_zero.mp h)
    simp only [Complex.ofReal_re] at hre
    exact (Real.exp_strictMono (by norm_num : (-2 : ℝ) * 1 < -1)).ne' hre

/-- Differentiating $\widehat{f^+}$ along the real axis under $y f(y) \in L^1(0, \infty)$. -/
theorem hasDerivAt_halfLineFourierPos_real {f : ℝ → ℂ}
    (hf_int : IntegrableOn f (Ioi 0) volume)
    (hyf_int : IntegrableOn (fun y : ℝ ↦ (y : ℂ) * f y) (Ioi 0) volume) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ halfLineFourierPos f t)
      (Complex.I * halfLineFourierPos (fun y : ℝ ↦ (y : ℂ) * f y) x) x := by
  let F : ℝ → ℝ → ℂ := fun t y ↦ f y * Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))
  let F' : ℝ → ℝ → ℂ := fun t y ↦
    Complex.I * ((y : ℂ) * f y * Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)))
  have hF_int : Integrable (F x) (volume.restrict (Ioi 0)) :=
    Integrable.mono' hf_int.norm
      (hf_int.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun y : ℝ ↦
          Complex.exp (Complex.I * (x : ℂ) * (y : ℂ))).aestronglyMeasurable)
      (.of_forall fun y ↦ by dsimp [F]; rw [norm_mul, norm_cexp_I_mul_ofReal]; simp)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (μ := volume.restrict (Ioi 0)) (F := F) (F' := F') (s := univ)
    (bound := fun y : ℝ ↦ ‖(y : ℂ) * f y‖) Filter.univ_mem
    (.of_forall fun t ↦ hf_int.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))).aestronglyMeasurable)
    hF_int
    ((hyf_int.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ))).aestronglyMeasurable).const_mul Complex.I)
    (.of_forall fun y t _ ↦ by
      dsimp [F']
      rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_cexp_I_mul_ofReal]; simp)
    hyf_int.norm
    (.of_forall fun y t _ ↦ by
      dsimp [F, F']
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) * (y : ℂ))
          (Complex.I * (y : ℂ)) t := by
        simpa [mul_assoc, mul_comm] using
          ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).mul_const (y : ℂ)
      convert hlin.cexp.const_mul (f y) using 1; ring)).2
  simpa [F', integral_const_mul, halfLineFourierPos_apply] using hd

/-- Differentiating $\widehat{f^-}$ along the real axis under $y f(y) \in L^1(0, \infty)$. -/
theorem hasDerivAt_halfLineFourierNeg_real {f : ℝ → ℂ}
    (hf_int : IntegrableOn f (Ioi 0) volume)
    (hyf_int : IntegrableOn (fun y : ℝ ↦ (y : ℂ) * f y) (Ioi 0) volume) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ halfLineFourierNeg f t)
      (-Complex.I * halfLineFourierNeg (fun y : ℝ ↦ (y : ℂ) * f y) x) x := by
  have heq : (fun t : ℝ ↦ halfLineFourierNeg f t) =
      (fun u : ℝ ↦ halfLineFourierPos f (u : ℂ)) ∘ Neg.neg := by
    ext t; dsimp only [Function.comp_apply]
    rw [halfLineFourierNeg_eq_halfLineFourierPos_neg, Complex.ofReal_neg]
  rw [heq]
  have hpos : HasDerivAt (fun u : ℝ ↦ halfLineFourierPos f (u : ℂ))
      (Complex.I * halfLineFourierPos (fun y : ℝ ↦ (y : ℂ) * f y) (-x : ℝ)) (-x) :=
    hasDerivAt_halfLineFourierPos_real hf_int hyf_int (-x)
  have hneg : HasDerivAt (Neg.neg : ℝ → ℝ) (-1) x := hasDerivAt_neg x
  have hd : HasDerivAt ((fun u : ℝ ↦ halfLineFourierPos f (u : ℂ)) ∘ Neg.neg)
      ((-1 : ℝ) • (Complex.I * halfLineFourierPos (fun y : ℝ ↦ (y : ℂ) * f y) (-x : ℝ))) x :=
    HasDerivAt.scomp x hpos hneg
  convert hd using 1
  rw [halfLineFourierNeg_eq_halfLineFourierPos_neg, Complex.ofReal_neg, neg_one_smul]; ring

/-- **Whole-line inner-product evaluation for $+i \frac{d}{dx}\widehat{f^+}$**. -/
theorem integral_conj_mul_I_deriv_halfLineFourierPos_eq {f : ℝ → ℂ}
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf_L2 : MemLp f 2 (volume.restrict (Ioi 0)))
    (hyf_int : IntegrableOn (fun y : ℝ ↦ (y : ℂ) * f y) (Ioi 0) volume)
    (hyf_L2 : MemLp (fun y : ℝ ↦ (y : ℂ) * f y) 2 (volume.restrict (Ioi 0))) :
    ∫ x : ℝ, starRingEnd ℂ (Complex.I * deriv (fun t : ℝ ↦ halfLineFourierPos f t) x) *
      halfLineFourierPos f x =
      -(2 * Real.pi : ℂ) * ∫ y in Ioi (0 : ℝ), (y : ℂ) * ((‖f y‖ ^ 2 : ℝ) : ℂ) := by
  have hderiv : ∀ x : ℝ, deriv (fun t : ℝ ↦ halfLineFourierPos f t) x =
      Complex.I * halfLineFourierPos (fun y : ℝ ↦ (y : ℂ) * f y) x := fun x ↦
    (hasDerivAt_halfLineFourierPos_real hf_int hyf_int x).deriv
  have hcongr : (fun x : ℝ ↦
      starRingEnd ℂ (Complex.I * deriv (fun t : ℝ ↦ halfLineFourierPos f t) x) *
        halfLineFourierPos f x) =
      fun x : ℝ ↦ -(starRingEnd ℂ (halfLineFourierPos (fun y : ℝ ↦ (y : ℂ) * f y) x) *
        halfLineFourierPos f x) := by
    ext x; rw [hderiv x, ← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg, neg_mul]
  rw [hcongr, integral_neg,
    (integral_conj_halfLineFourierPos_mul hyf_int hyf_L2 hf_int hf_L2).2.2, neg_mul]
  congr 2
  refine setIntegral_congr_ae measurableSet_Ioi (.of_forall fun y _ ↦ ?_)
  rw [map_mul, Complex.conj_ofReal, mul_assoc, mul_comm (starRingEnd ℂ (f y)),
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Whole-line inner-product evaluation for $+i \frac{d}{dx}\widehat{f^-}$**. -/
theorem integral_conj_mul_I_deriv_halfLineFourierNeg_eq {f : ℝ → ℂ}
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf_L2 : MemLp f 2 (volume.restrict (Ioi 0)))
    (hyf_int : IntegrableOn (fun y : ℝ ↦ (y : ℂ) * f y) (Ioi 0) volume)
    (hyf_L2 : MemLp (fun y : ℝ ↦ (y : ℂ) * f y) 2 (volume.restrict (Ioi 0))) :
    ∫ x : ℝ, starRingEnd ℂ (Complex.I * deriv (fun t : ℝ ↦ halfLineFourierNeg f t) x) *
      halfLineFourierNeg f x =
      (2 * Real.pi : ℂ) * ∫ y in Ioi (0 : ℝ), (y : ℂ) * ((‖f y‖ ^ 2 : ℝ) : ℂ) := by
  have hderiv : ∀ x : ℝ, deriv (fun t : ℝ ↦ halfLineFourierNeg f t) x =
      -Complex.I * halfLineFourierNeg (fun y : ℝ ↦ (y : ℂ) * f y) x := fun x ↦
    (hasDerivAt_halfLineFourierNeg_real hf_int hyf_int x).deriv
  have hcongr : (fun x : ℝ ↦
      starRingEnd ℂ (Complex.I * deriv (fun t : ℝ ↦ halfLineFourierNeg f t) x) *
        halfLineFourierNeg f x) =
      fun x : ℝ ↦ starRingEnd ℂ (halfLineFourierNeg (fun y : ℝ ↦ (y : ℂ) * f y) x) *
        halfLineFourierNeg f x := by
    ext x
    have hI : Complex.I * (-Complex.I * halfLineFourierNeg (fun y : ℝ ↦ (y : ℂ) * f y) x) =
        halfLineFourierNeg (fun y : ℝ ↦ (y : ℂ) * f y) x := by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [hderiv x, hI]
  rw [hcongr, (integral_conj_halfLineFourierNeg_mul hyf_int hyf_L2 hf_int hf_L2).2.2]
  congr 1
  refine setIntegral_congr_ae measurableSet_Ioi (.of_forall fun y _ ↦ ?_)
  rw [map_mul, Complex.conj_ofReal, mul_assoc, mul_comm (starRingEnd ℂ (f y)),
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Negated-operator counterpart for $-i \frac{d}{dx}\widehat{f^+}$ on $L^2(\mathbb{R})$. -/
theorem integral_conj_neg_I_deriv_halfLineFourierPos_eq {f : ℝ → ℂ}
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf_L2 : MemLp f 2 (volume.restrict (Ioi 0)))
    (hyf_int : IntegrableOn (fun y : ℝ ↦ (y : ℂ) * f y) (Ioi 0) volume)
    (hyf_L2 : MemLp (fun y : ℝ ↦ (y : ℂ) * f y) 2 (volume.restrict (Ioi 0))) :
    ∫ x : ℝ, starRingEnd ℂ (-Complex.I * deriv (fun t : ℝ ↦ halfLineFourierPos f t) x) *
      halfLineFourierPos f x =
      (2 * Real.pi : ℂ) * ∫ y in Ioi (0 : ℝ), (y : ℂ) * ((‖f y‖ ^ 2 : ℝ) : ℂ) := by
  have heq : (fun x : ℝ ↦
      starRingEnd ℂ (-Complex.I * deriv (fun t : ℝ ↦ halfLineFourierPos f t) x) *
        halfLineFourierPos f x) =
      fun x ↦ -(starRingEnd ℂ (Complex.I * deriv (fun t : ℝ ↦ halfLineFourierPos f t) x) *
        halfLineFourierPos f x) := by ext x; simp [neg_mul]
  rw [heq, integral_neg, integral_conj_mul_I_deriv_halfLineFourierPos_eq hf_int hf_L2
    hyf_int hyf_L2]
  ring

/-- Negated-operator counterpart for $-i \frac{d}{dx}\widehat{f^-}$ on $L^2(\mathbb{R})$. -/
theorem integral_conj_neg_I_deriv_halfLineFourierNeg_eq {f : ℝ → ℂ}
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf_L2 : MemLp f 2 (volume.restrict (Ioi 0)))
    (hyf_int : IntegrableOn (fun y : ℝ ↦ (y : ℂ) * f y) (Ioi 0) volume)
    (hyf_L2 : MemLp (fun y : ℝ ↦ (y : ℂ) * f y) 2 (volume.restrict (Ioi 0))) :
    ∫ x : ℝ, starRingEnd ℂ (-Complex.I * deriv (fun t : ℝ ↦ halfLineFourierNeg f t) x) *
      halfLineFourierNeg f x =
      -(2 * Real.pi : ℂ) * ∫ y in Ioi (0 : ℝ), (y : ℂ) * ((‖f y‖ ^ 2 : ℝ) : ℂ) := by
  have heq : (fun x : ℝ ↦
      starRingEnd ℂ (-Complex.I * deriv (fun t : ℝ ↦ halfLineFourierNeg f t) x) *
        halfLineFourierNeg f x) =
      fun x ↦ -(starRingEnd ℂ (Complex.I * deriv (fun t : ℝ ↦ halfLineFourierNeg f t) x) *
        halfLineFourierNeg f x) := by ext x; simp [neg_mul]
  rw [heq, integral_neg, integral_conj_mul_I_deriv_halfLineFourierNeg_eq hf_int hf_L2
    hyf_int hyf_L2]
  ring

/-- **Half-line $(0, \infty)$ inner-product formula for $+i \frac{d}{dx}\widehat{f^\pm}$ of a
real-valued signal $f \colon \mathbb{R} \to \mathbb{R}$**: on $(0, \infty)$,
$$\int_0^\infty \overline{i \frac{d}{dx}\widehat{f^\pm}(x)}\,\widehat{f^\pm}(x)\,dx =
  \mp\pi \int_0^\infty y f(y)^2\,dy + \frac{i}{2}\left(\int_0^\infty f(y)\,dy\right)^2.$$ -/
theorem integral_Ioi_conj_mul_I_deriv_halfLineFourier_eq {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioi 0) volume) (hf_L2 : MemLp f 2 (volume.restrict (Ioi 0)))
    (hyf_int : IntegrableOn (fun y : ℝ ↦ y * f y) (Ioi 0) volume)
    (hyf_L2 : MemLp (fun y : ℝ ↦ y * f y) 2 (volume.restrict (Ioi 0))) :
    let fc : ℝ → ℂ := fun y ↦ (f y : ℂ)
    (∫ x in Ioi (0 : ℝ),
        starRingEnd ℂ (Complex.I * deriv (fun t : ℝ ↦ halfLineFourierPos fc t) x) *
          halfLineFourierPos fc x =
      -(Real.pi : ℂ) * (∫ y in Ioi (0 : ℝ), ((y * f y ^ 2 : ℝ) : ℂ)) +
        (Complex.I / 2) * ((∫ y in Ioi (0 : ℝ), f y : ℝ) : ℂ) ^ 2) ∧
    (∫ x in Ioi (0 : ℝ),
        starRingEnd ℂ (Complex.I * deriv (fun t : ℝ ↦ halfLineFourierNeg fc t) x) *
          halfLineFourierNeg fc x =
      (Real.pi : ℂ) * (∫ y in Ioi (0 : ℝ), ((y * f y ^ 2 : ℝ) : ℂ)) +
        (Complex.I / 2) * ((∫ y in Ioi (0 : ℝ), f y : ℝ) : ℂ) ^ 2) := by
  intro fc
  have hfc_int : IntegrableOn fc (Ioi 0) volume := Complex.ofRealCLM.integrable_comp hf_int
  have hfc_L2 : MemLp fc 2 (volume.restrict (Ioi 0)) :=
    (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_L2.aestronglyMeasurable)).2 <| by
      simpa [fc] using (memLp_two_iff_integrable_sq hf_L2.aestronglyMeasurable).1 hf_L2
  have hyfc_eq : (fun y : ℝ ↦ (y : ℂ) * fc y) = fun y : ℝ ↦ ((y * f y : ℝ) : ℂ) := by
    ext y; simp [fc]
  have hyfc_int : IntegrableOn (fun y : ℝ ↦ (y : ℂ) * fc y) (Ioi 0) volume := by
    rw [hyfc_eq]; exact Complex.ofRealCLM.integrable_comp hyf_int
  have hyfc_L2 : MemLp (fun y : ℝ ↦ (y : ℂ) * fc y) 2 (volume.restrict (Ioi 0)) := by
    rw [hyfc_eq]
    refine (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hyf_L2.aestronglyMeasurable)).2 ?_
    refine ((memLp_two_iff_integrable_sq hyf_L2.aestronglyMeasurable).1 hyf_L2).congr
      (.of_forall fun y ↦ ?_)
    dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hconj_symm : ∀ x : ℝ,
      starRingEnd ℂ (halfLineFourierPos fc x) = halfLineFourierPos fc (-x) := fun x ↦ by
    simp only [halfLineFourierPos_apply, fc, ← _root_.integral_conj]
    refine setIntegral_congr_ae measurableSet_Ioi (.of_forall fun y _ ↦ ?_)
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2; simp
  let Fp : ℝ → ℂ := fun t ↦ halfLineFourierPos fc t
  let Fn : ℝ → ℂ := fun t ↦ halfLineFourierNeg fc t
  have hFp_deriv : ∀ x : ℝ, deriv Fp x =
      Complex.I * halfLineFourierPos (fun y : ℝ ↦ (y : ℂ) * fc y) x := fun x ↦
    (hasDerivAt_halfLineFourierPos_real hfc_int hyfc_int x).deriv
  have hHp_int : Integrable (fun x : ℝ ↦ starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x) volume := by
    have h := (integral_conj_halfLineFourierPos_mul hyfc_int hyfc_L2 hfc_int hfc_L2).2.1.neg
    exact h.congr (.of_forall fun x ↦ by
      change -(starRingEnd ℂ (halfLineFourierPos (fun y : ℝ ↦ (y : ℂ) * fc y) x) * Fp x) =
        starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x
      rw [hFp_deriv x, ← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg, neg_mul])
  have hFp_zero : Fp 0 = ((∫ y in Ioi (0 : ℝ), f y : ℝ) : ℂ) := by
    change halfLineFourierPos fc (0 : ℂ) = _
    rw [halfLineFourierPos_zero]
    exact _root_.integral_ofReal
  have hFp_tendsto : Tendsto Fp atTop (𝓝 0) := by
    have hfreq : Tendsto (fun x : ℝ ↦ -(x / (2 * Real.pi))) atTop (cocompact ℝ) :=
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const
        (mul_pos two_pos Real.pi_pos))).mono_right atBot_le_cocompact
    have hrl := (Real.tendsto_integral_exp_smul_cocompact ((Ioi (0 : ℝ)).indicator fc)).comp hfreq
    refine hrl.congr fun x ↦ ?_
    dsimp only [Function.comp_apply, Fp]
    rw [halfLineFourierPos_eq_fourierInv, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq]
  have hnorm_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖Fp t‖ ^ 2)
      (Complex.re (starRingEnd ℂ (deriv Fp x) * Fp x)) x := fun x ↦ by
    have hd : HasDerivAt Fp (deriv Fp x) x :=
      (hasDerivAt_halfLineFourierPos_real hfc_int hyfc_int x).differentiableAt.hasDerivAt
    have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
    have him_d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd
    have hsq_eq : (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖Fp t‖ ^ 2) =
        fun t ↦ (1 / 2 : ℝ) * ((Fp t).re ^ 2 + (Fp t).im ^ 2) := by
      ext t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hsq_eq]
    have hsum : HasDerivAt (fun y ↦ (Fp y).re ^ 2 + (Fp y).im ^ 2)
        (2 * (Fp x).re ^ 1 * (deriv Fp x).re + 2 * (Fp x).im ^ 1 * (deriv Fp x).im) x :=
      (hre_d.fun_pow 2).add (him_d.fun_pow 2)
    convert hsum.const_mul (1 / 2 : ℝ) using 1
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have him_eq : ∀ x : ℝ, (starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x).im =
      -(Complex.re (starRingEnd ℂ (deriv Fp x) * Fp x)) := fun x ↦ by
    have h1 : starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x =
        -Complex.I * (starRingEnd ℂ (deriv Fp x) * Fp x) := by
      rw [map_mul, Complex.conj_I]; ring
    rw [h1]; simp [Complex.mul_im]
  have him_int : ∫ x in Ioi (0 : ℝ), (starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x).im =
      (1 / 2 : ℝ) * (∫ y in Ioi (0 : ℝ), f y) ^ 2 := by
    have hint_im : IntegrableOn
        (fun x : ℝ ↦ Complex.re (starRingEnd ℂ (deriv Fp x) * Fp x)) (Ioi 0) volume :=
      (Complex.imCLM.integrable_comp hHp_int.integrableOn).neg.congr
        (.of_forall fun x ↦ by
          dsimp only; rw [Pi.neg_apply, Complex.imCLM_apply, him_eq x, neg_neg])
    have hcongr_im : ∫ x in Ioi (0 : ℝ), (starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x).im =
        -(∫ x in Ioi (0 : ℝ), Complex.re (starRingEnd ℂ (deriv Fp x) * Fp x)) := by
      simp_rw [him_eq]; exact integral_neg _
    have htend_sq : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖Fp t‖ ^ 2) atTop (𝓝 0) := by
      simpa using (((continuous_norm.tendsto 0).comp hFp_tendsto).pow 2).const_mul (1 / 2 : ℝ)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x _ ↦ hnorm_deriv x) hint_im htend_sq
    rw [hcongr_im, hftc, hFp_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  have hre_even : ∀ x : ℝ,
      (starRingEnd ℂ (Complex.I * deriv Fp (-x)) * Fp (-x)).re =
        (starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x).re := fun x ↦ by
    have hconj_yf : ∀ u : ℝ,
        starRingEnd ℂ (halfLineFourierPos (fun y : ℝ ↦ (y : ℂ) * fc y) u) =
          halfLineFourierPos (fun y : ℝ ↦ (y : ℂ) * fc y) (-u) := fun u ↦ by
      simp only [halfLineFourierPos_apply, fc, ← _root_.integral_conj]
      refine setIntegral_congr_ae measurableSet_Ioi (.of_forall fun y _ ↦ ?_)
      rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2; simp
    have hL : starRingEnd ℂ (Complex.I * deriv Fp (-x)) * Fp (-x) =
        -(halfLineFourierPos (fun y : ℝ ↦ (y : ℂ) * fc y) x * starRingEnd ℂ (Fp x)) := by
      rw [hFp_deriv (-x), ← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg, neg_mul,
        Complex.ofReal_neg, ← hconj_yf x, RingHomCompTriple.comp_apply, RingHom.id_apply]
      congr 2
      change halfLineFourierPos fc ((-x : ℝ) : ℂ) = starRingEnd ℂ (halfLineFourierPos fc x)
      rw [Complex.ofReal_neg, hconj_symm x]
    have hR : starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x =
        -(starRingEnd ℂ (halfLineFourierPos (fun y : ℝ ↦ (y : ℂ) * fc y) x) * Fp x) := by
      rw [hFp_deriv x, ← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg, neg_mul]
    rw [hL, hR, Complex.neg_re, Complex.neg_re, neg_inj]
    have hstar : halfLineFourierPos (fun y : ℝ ↦ (y : ℂ) * fc y) x * starRingEnd ℂ (Fp x) =
        starRingEnd ℂ
          (starRingEnd ℂ (halfLineFourierPos (fun y : ℝ ↦ (y : ℂ) * fc y) x) * Fp x) := by
      simp
    rw [hstar, Complex.conj_re]
  have hre_int : ∫ x in Ioi (0 : ℝ), (starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x).re =
      -Real.pi * ∫ y in Ioi (0 : ℝ), y * f y ^ 2 := by
    let g_re : ℝ → ℝ := fun x ↦ (starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x).re
    have hg_int : Integrable g_re volume := Complex.reCLM.integrable_comp hHp_int
    have hwhole : ∫ x : ℝ, g_re x = 2 * ∫ x in Ioi (0 : ℝ), g_re x := by
      have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hg_int
      have hic : ∫ x in (Ioi (0 : ℝ))ᶜ, g_re x = ∫ x in Ioi (0 : ℝ), g_re x := by
        rw [compl_Ioi, ← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
        exact setIntegral_congr_ae measurableSet_Ioi (.of_forall fun x _ ↦ hre_even x)
      rw [← hsplit, hic]; ring
    have hwhole_val := congrArg Complex.re
      (integral_conj_mul_I_deriv_halfLineFourierPos_eq hfc_int hfc_L2 hyfc_int hyfc_L2)
    have hL_re : (∫ x : ℝ, starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x).re = ∫ x : ℝ, g_re x :=
      (Complex.reCLM.integral_comp_comm hHp_int).symm
    have hR_re : (-(2 * Real.pi : ℂ) *
        ∫ y in Ioi (0 : ℝ), (y : ℂ) * ((‖fc y‖ ^ 2 : ℝ) : ℂ)).re =
        -(2 * Real.pi) * ∫ y in Ioi (0 : ℝ), y * f y ^ 2 := by
      have hy_eq : (fun y : ℝ ↦ (y : ℂ) * ((‖fc y‖ ^ 2 : ℝ) : ℂ)) =
          fun y : ℝ ↦ ((y * f y ^ 2 : ℝ) : ℂ) := by
        ext y; simp [fc, Complex.norm_real, sq_abs]
      have hof : ∫ y in Ioi (0 : ℝ), ((y * f y ^ 2 : ℝ) : ℂ) =
          ((∫ y in Ioi (0 : ℝ), y * f y ^ 2 : ℝ) : ℂ) := _root_.integral_ofReal
      rw [hy_eq, hof]
      simp [Complex.mul_re]
    linarith [hL_re.symm.trans (hwhole_val.trans hR_re)]
  have hof_yf2 : ∫ y in Ioi (0 : ℝ), ((y * f y ^ 2 : ℝ) : ℂ) =
      ((∫ y in Ioi (0 : ℝ), y * f y ^ 2 : ℝ) : ℂ) := _root_.integral_ofReal
  have hPos_val : ∫ x in Ioi (0 : ℝ), starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x =
      -(Real.pi : ℂ) * (∫ y in Ioi (0 : ℝ), ((y * f y ^ 2 : ℝ) : ℂ)) +
        (Complex.I / 2) * ((∫ y in Ioi (0 : ℝ), f y : ℝ) : ℂ) ^ 2 := by
    apply Complex.ext
    · have hc := (Complex.reCLM.integral_comp_comm
        (hHp_int.integrableOn (s := Ioi (0 : ℝ)))).symm
      change (∫ x in Ioi (0 : ℝ), starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x).re =
        ∫ x in Ioi (0 : ℝ), (starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x).re at hc
      rw [hc, hre_int, hof_yf2]
      simp [Complex.mul_re, sq]
    · have hc := (Complex.imCLM.integral_comp_comm
        (hHp_int.integrableOn (s := Ioi (0 : ℝ)))).symm
      change (∫ x in Ioi (0 : ℝ), starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x).im =
        ∫ x in Ioi (0 : ℝ), (starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x).im at hc
      rw [hc, him_int, hof_yf2]
      simp [Complex.mul_im, sq]
  refine ⟨hPos_val, ?_⟩
  have hFn_eq_conj : ∀ t : ℝ, Fn t = starRingEnd ℂ (Fp t) := fun t ↦ by
    change halfLineFourierNeg fc (t : ℂ) = starRingEnd ℂ (halfLineFourierPos fc (t : ℂ))
    rw [halfLineFourierNeg_eq_halfLineFourierPos_neg, hconj_symm t]
  have hFn_deriv_conj : ∀ x : ℝ, deriv Fn x = starRingEnd ℂ (deriv Fp x) := fun x ↦ by
    have hd : HasDerivAt Fn (starRingEnd ℂ (deriv Fp x)) x := by
      rw [funext hFn_eq_conj]
      exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_halfLineFourierPos_real hfc_int hyfc_int x).differentiableAt.hasDerivAt
    exact hd.deriv
  have hpoint : (fun x : ℝ ↦ starRingEnd ℂ (Complex.I * deriv Fn x) * Fn x) =
      fun x : ℝ ↦ -(starRingEnd ℂ (starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x)) := by
    have hc : ∀ x : ℝ, starRingEnd ℂ (Complex.I * deriv Fn x) * Fn x =
        -(starRingEnd ℂ (starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x)) := fun x ↦ by
      rw [hFn_deriv_conj x, hFn_eq_conj x]
      calc starRingEnd ℂ (Complex.I * starRingEnd ℂ (deriv Fp x)) * starRingEnd ℂ (Fp x)
          = -Complex.I * deriv Fp x * starRingEnd ℂ (Fp x) := by
            simp only [map_mul, Complex.conj_I, RingHomCompTriple.comp_apply, RingHom.id_apply]
        _ = -(Complex.I * deriv Fp x * starRingEnd ℂ (Fp x)) := by ring
        _ = -(starRingEnd ℂ (starRingEnd ℂ (Complex.I * deriv Fp x) * Fp x)) := by
            simp [map_mul, Complex.conj_I]
    exact funext hc
  rw [hpoint, integral_neg, _root_.integral_conj, hPos_val, hof_yf2]
  have hI2 : Complex.I / (2 : ℂ) = ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hI2]
  apply Complex.ext
  · simp [Complex.mul_re, sq]
  · simp [Complex.mul_im, sq]

/-- For $f(y) = e^{-y}$ on $(0, \infty)$, both half-line inner products
$\int_0^\infty \overline{i \frac{d}{dx}\widehat{f^\pm}(x)}\,\widehat{f^\pm}(x)\,dx$ have imaginary
part $+\frac{1}{2} \ne -\frac{1}{2}$. -/
theorem counterexample_halfLineFourier_im_mixed_sign :
    let f : ℝ → ℝ := fun y ↦ Real.exp (-y)
    let fc : ℝ → ℂ := fun y ↦ (f y : ℂ)
    IntegrableOn f (Ioi 0) volume ∧
      MemLp f 2 (volume.restrict (Ioi 0)) ∧
      IntegrableOn (fun y : ℝ ↦ y * f y) (Ioi 0) volume ∧
      MemLp (fun y : ℝ ↦ y * f y) 2 (volume.restrict (Ioi 0)) ∧
      (∫ x in Ioi (0 : ℝ),
        starRingEnd ℂ (Complex.I * deriv (fun t : ℝ ↦ halfLineFourierPos fc t) x) *
          halfLineFourierPos fc x).im = 1 / 2 ∧
      (∫ x in Ioi (0 : ℝ),
        starRingEnd ℂ (Complex.I * deriv (fun t : ℝ ↦ halfLineFourierNeg fc t) x) *
          halfLineFourierNeg fc x).im = 1 / 2 ∧
      (∫ x in Ioi (0 : ℝ),
        starRingEnd ℂ (Complex.I * deriv (fun t : ℝ ↦ halfLineFourierPos fc t) x) *
          halfLineFourierPos fc x).im ≠ -(1 / 2 : ℝ) * (∫ y in Ioi (0 : ℝ), f y) ^ 2 := by
  dsimp only
  have hf_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-y)) (Ioi 0) volume := by
    simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  have hf_L2 : MemLp (fun y : ℝ ↦ Real.exp (-y)) 2 (volume.restrict (Ioi 0)) := by
    refine (memLp_two_iff_integrable_sq
      (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-y)).aestronglyMeasurable).2 ?_
    have heq : (fun y : ℝ ↦ Real.exp (-y) ^ 2) = fun y : ℝ ↦ Real.exp ((-2 : ℝ) * y) := by
      ext y; rw [sq, ← Real.exp_add]; ring_nf
    rw [heq]; exact integrableOn_exp_mul_Ioi (by norm_num) 0
  have hy_le : ∀ y ∈ Ioi (0 : ℝ), y * Real.exp (-y) ≤ 2 * Real.exp (-(1 / 2 : ℝ) * y) := by
    intro y _
    have hexp : (1 / 2 : ℝ) * y ≤ Real.exp ((1 / 2 : ℝ) * y) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    calc y * Real.exp (-y)
        ≤ (2 * Real.exp ((1 / 2 : ℝ) * y)) * Real.exp (-y) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * y) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hyf_int : IntegrableOn (fun y : ℝ ↦ y * Real.exp (-y)) (Ioi 0) volume :=
    Integrable.mono' ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul 2)
      (by fun_prop : Continuous fun y : ℝ ↦ y * Real.exp (-y)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos hy (Real.exp_pos _))]; exact hy_le y hy)
  have hyf_L2 : MemLp (fun y : ℝ ↦ y * Real.exp (-y)) 2 (volume.restrict (Ioi 0)) := by
    refine (memLp_two_iff_integrable_sq
      (by fun_prop : Continuous fun y : ℝ ↦ y * Real.exp (-y)).aestronglyMeasurable).2 ?_
    refine Integrable.mono'
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul 4)
      (by fun_prop : Continuous fun y : ℝ ↦ (y * Real.exp (-y)) ^ 2).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc (y * Real.exp (-y)) ^ 2 ≤ (2 * Real.exp (-(1 / 2 : ℝ) * y)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hy.le (Real.exp_pos _).le) (hy_le y hy) 2
      _ = 4 * Real.exp ((-1 : ℝ) * y) := by
          rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf
  have hval : ∫ y in Ioi (0 : ℝ), Real.exp (-y) = 1 := by
    simpa using integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  have hof : ∫ y in Ioi (0 : ℝ), ((y * Real.exp (-y) ^ 2 : ℝ) : ℂ) =
      ((∫ y in Ioi (0 : ℝ), y * Real.exp (-y) ^ 2 : ℝ) : ℂ) := _root_.integral_ofReal
  obtain ⟨hP, hN⟩ := integral_Ioi_conj_mul_I_deriv_halfLineFourier_eq hf_int hf_L2 hyf_int hyf_L2
  refine ⟨hf_int, hf_L2, hyf_int, hyf_L2, ?_, ?_, ?_⟩
  · rw [hP, hval, hof]; simp
  · rw [hN, hval, hof]; simp
  · rw [hP, hval, hof]; norm_num

end Papers.arxiv_1809_05607
