module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Jolany, "An identity for the
   infinite sum $\sum_{n=0}^\infty\frac{1}{(n!)^3}$", arXiv:1809.10607 (v1),
   https://arxiv.org/abs/1809.10607. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_10607.HadamardIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Double-Integral Identity for $\alpha(x, 3) = \sum_{n=0}^\infty \frac{x^n}{(n!)^3}$

This module formalizes the main result (Section 2) of Hassan Jolany, *An identity for the infinite
sum $\sum_{n=0}^\infty \frac{1}{(n!)^3}$* (`arXiv:1809.10607v1`):
1. Applying the Hadamard-product Bessel–Parseval circle integral to $f(z) = e^z$ and
   $g(z) = \frac{1}{2\pi} \int_0^{2\pi} e^{(z+1)\cos t} \cos((z-1)\sin t)\,dt$ at $u = x$, $v = 1$
   yields the complex double-integral representation of $\alpha(x, 3)$.
2. Separating both factors of the integrand into real and imaginary trigonometric-hyperbolic parts
   and taking real parts yields the real double-integral difference identity for
   $\alpha(x, 3) = \sum_{n=0}^\infty \frac{x^n}{(n!)^3}$ for all $x \in \mathbb{R}$, and in
   particular the title identity for $\sum_{n=0}^\infty \frac{1}{(n!)^3}$ at $x = 1$.

## Main declarations

* `Papers.arxiv_1809_10607.alpha_three_complex_double_integral`,
  `Papers.arxiv_1809_10607.tsum_pow_div_factorial_cube_eq_complex_double_integral`:
  complex double-integral identity for $\alpha(x, 3)$.
* `Papers.arxiv_1809_10607.exp_mul_cexp_mul_exp_cos_eq`:
  polar-exponential decomposition of $e^{x e^{is}} e^{(e^{-is} + 1)\cos t}$.
* `Papers.arxiv_1809_10607.cos_cexp_neg_sub_one_mul_sin_eq`:
  trigonometric-hyperbolic decomposition of $\cos((e^{-is} - 1)\sin t)$.
* `Papers.arxiv_1809_10607.alpha_three_eq_double_integral_sub`,
  `Papers.arxiv_1809_10607.tsum_pow_div_factorial_cube_eq_double_integral_sub`:
  main real double-integral difference identity for $\alpha(x, 3)$.
* `Papers.arxiv_1809_10607.tsum_inv_factorial_cube_eq_double_integral_sub`:
  title identity for $\sum_{n=0}^\infty \frac{1}{(n!)^3}$ ($x = 1$).

## Source correspondence

* `main.tex` (`arXiv:1809.10607v1`):
  - Section 2 (`main.tex:71-73`): `alpha_three_complex_double_integral_dt_ds`,
    `alpha_three_complex_double_integral`,
    `tsum_pow_div_factorial_cube_eq_complex_double_integral`.
  - Section 2 (`main.tex:75`): `exp_mul_cexp_mul_exp_cos_eq`.
  - Section 2 (`main.tex:77-78`): `cos_cexp_neg_sub_one_mul_sin_eq`.
  - Section 2 (`main.tex:80-87`): `alpha_three_eq_double_integral_sub`,
    `tsum_pow_div_factorial_cube_eq_double_integral_sub`,
    `alpha_three_eq_double_integral_sub_swapped`,
    `tsum_inv_factorial_cube_eq_double_integral_sub`.
-/

public section

noncomputable section

namespace Papers.arxiv_1809_10607

open MeasureTheory
open scoped ENNReal Nat Real

/-! ### Integrand definitions and joint continuity / integrability on $[0, 2\pi]^2$ -/

/-- Complex kernel $e^{x e^{is}} e^{(e^{-is} + 1)\cos t} \cos((e^{-is} - 1)\sin t)$ appearing in
the order-$3$ double circle integral. -/
def alphaThreeComplexKernel (x s t : ℝ) : ℂ :=
  Complex.exp ((x : ℂ) * Complex.exp (Complex.I * (s : ℂ))) *
    Complex.exp ((Complex.exp (-Complex.I * (s : ℂ)) + 1) * (Real.cos t : ℂ)) *
    Complex.cos ((Complex.exp (-Complex.I * (s : ℂ)) - 1) * (Real.sin t : ℂ))

/-- Unfolding identity for `alphaThreeComplexKernel`. -/
theorem alphaThreeComplexKernel_def (x s t : ℝ) :
    alphaThreeComplexKernel x s t =
      Complex.exp ((x : ℂ) * Complex.exp (Complex.I * (s : ℂ))) *
        Complex.exp ((Complex.exp (-Complex.I * (s : ℂ)) + 1) * (Real.cos t : ℂ)) *
        Complex.cos ((Complex.exp (-Complex.I * (s : ℂ)) - 1) * (Real.sin t : ℂ)) := by
  rfl

/-- First real double-integral kernel
$e^{x\cos s + \cos s \cos t + \cos t} \cos(x\sin s - \sin s \cos t) \cos(\cos s \sin t - \sin t)
\cosh(\sin s \sin t)$. -/
def alphaThreeCosCoshKernel (x s t : ℝ) : ℝ :=
  Real.exp (x * Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
    Real.cos (x * Real.sin s - Real.sin s * Real.cos t) *
    Real.cos (Real.cos s * Real.sin t - Real.sin t) *
    Real.cosh (Real.sin s * Real.sin t)

/-- Unfolding identity for `alphaThreeCosCoshKernel`. -/
theorem alphaThreeCosCoshKernel_def (x s t : ℝ) :
    alphaThreeCosCoshKernel x s t =
      Real.exp (x * Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
        Real.cos (x * Real.sin s - Real.sin s * Real.cos t) *
        Real.cos (Real.cos s * Real.sin t - Real.sin t) *
        Real.cosh (Real.sin s * Real.sin t) := by
  rfl

/-- Second real double-integral kernel
$e^{x\cos s + \cos s \cos t + \cos t} \sin(x\sin s - \sin s \cos t) \sin(\cos s \sin t - \sin t)
\sinh(\sin s \sin t)$. -/
def alphaThreeSinSinhKernel (x s t : ℝ) : ℝ :=
  Real.exp (x * Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
    Real.sin (x * Real.sin s - Real.sin s * Real.cos t) *
    Real.sin (Real.cos s * Real.sin t - Real.sin t) *
    Real.sinh (Real.sin s * Real.sin t)

/-- Unfolding identity for `alphaThreeSinSinhKernel`. -/
theorem alphaThreeSinSinhKernel_def (x s t : ℝ) :
    alphaThreeSinSinhKernel x s t =
      Real.exp (x * Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
        Real.sin (x * Real.sin s - Real.sin s * Real.cos t) *
        Real.sin (Real.cos s * Real.sin t - Real.sin t) *
        Real.sinh (Real.sin s * Real.sin t) := by
  rfl

private lemma continuous_uncurry_alphaThreeComplexKernel (x : ℝ) :
    Continuous (Function.uncurry (alphaThreeComplexKernel x)) := by
  have hs : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  have ht_cos : Continuous (fun p : ℝ × ℝ ↦ (Real.cos p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)
  have ht_sin : Continuous (fun p : ℝ × ℝ ↦ (Real.sin p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)
  have hexp_pos : Continuous (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (p.1 : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul hs)
  have hexp_neg : Continuous (fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * (p.1 : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul hs)
  change Continuous fun p : ℝ × ℝ ↦
    Complex.exp ((x : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ))) *
      Complex.exp ((Complex.exp (-Complex.I * (p.1 : ℂ)) + 1) * (Real.cos p.2 : ℂ)) *
      Complex.cos ((Complex.exp (-Complex.I * (p.1 : ℂ)) - 1) * (Real.sin p.2 : ℂ))
  exact ((Complex.continuous_exp.comp (continuous_const.mul hexp_pos)).mul
    (Complex.continuous_exp.comp ((hexp_neg.add continuous_const).mul ht_cos))).mul
    (Complex.continuous_cos.comp ((hexp_neg.sub continuous_const).mul ht_sin))

private lemma continuous_uncurry_alphaThreeCosCoshKernel (x : ℝ) :
    Continuous (Function.uncurry (alphaThreeCosCoshKernel x)) := by
  change Continuous fun p : ℝ × ℝ ↦
    Real.exp (x * Real.cos p.1 + Real.cos p.1 * Real.cos p.2 + Real.cos p.2) *
      Real.cos (x * Real.sin p.1 - Real.sin p.1 * Real.cos p.2) *
      Real.cos (Real.cos p.1 * Real.sin p.2 - Real.sin p.2) *
      Real.cosh (Real.sin p.1 * Real.sin p.2)
  fun_prop

private lemma continuous_uncurry_alphaThreeSinSinhKernel (x : ℝ) :
    Continuous (Function.uncurry (alphaThreeSinSinhKernel x)) := by
  change Continuous fun p : ℝ × ℝ ↦
    Real.exp (x * Real.cos p.1 + Real.cos p.1 * Real.cos p.2 + Real.cos p.2) *
      Real.sin (x * Real.sin p.1 - Real.sin p.1 * Real.cos p.2) *
      Real.sin (Real.cos p.1 * Real.sin p.2 - Real.sin p.2) *
      Real.sinh (Real.sin p.1 * Real.sin p.2)
  fun_prop

private lemma integrableOn_square_of_continuous {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → ℝ → E} (hF : Continuous (Function.uncurry F)) :
    IntegrableOn (Function.uncurry F)
      (Set.uIoc 0 (2 * Real.pi) ×ˢ Set.uIoc 0 (2 * Real.pi)) :=
  (hF.continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

/-- Joint product-measure integrability of `alphaThreeCosCoshKernel x` on
$(0, 2\pi] \times (0, 2\pi]$. -/
theorem integrableOn_alphaThreeCosCoshKernel (x : ℝ) :
    IntegrableOn (Function.uncurry (alphaThreeCosCoshKernel x))
      (Set.uIoc 0 (2 * Real.pi) ×ˢ Set.uIoc 0 (2 * Real.pi)) :=
  integrableOn_square_of_continuous (continuous_uncurry_alphaThreeCosCoshKernel x)

/-- Joint product-measure integrability of `alphaThreeSinSinhKernel x` on
$(0, 2\pi] \times (0, 2\pi]$. -/
theorem integrableOn_alphaThreeSinSinhKernel (x : ℝ) :
    IntegrableOn (Function.uncurry (alphaThreeSinSinhKernel x))
      (Set.uIoc 0 (2 * Real.pi) ×ˢ Set.uIoc 0 (2 * Real.pi)) :=
  integrableOn_square_of_continuous (continuous_uncurry_alphaThreeSinSinhKernel x)

/-! ### Complex double-integral representation of $\alpha(x, 3)$ -/

private lemma hasFPowerSeriesOnBall_exp_one :
    HasFPowerSeriesOnBall Complex.exp
      (FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ ↦ (1 : ℂ) / (n ! : ℂ))) 0 ⊤ := by
  have h := hasFPowerSeriesOnBall_complexAlpha (s := 1) le_rfl
  simp only [complexAlpha_one, complexAlphaSeries_def, pow_one] at h
  exact h

/-- **Iterated complex circle integral for $\alpha(x, 3)$ ($dt$ inner, $ds$ outer).** For every
$x \in \mathbb{R}$,
$\alpha(x, 3) = \frac{1}{4\pi^2} \int_0^{2\pi} \left(\int_0^{2\pi} e^{x e^{is}}
e^{(e^{-is}+1)\cos t} \cos((e^{-is}-1)\sin t)\,dt\right) ds$. -/
theorem alpha_three_complex_double_integral_dt_ds (x : ℝ) :
    (alpha x 3 : ℂ) =
      (1 / (4 * Real.pi ^ 2) : ℂ) *
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            Complex.exp ((x : ℂ) * Complex.exp (Complex.I * (s : ℂ))) *
              Complex.exp ((Complex.exp (-Complex.I * (s : ℂ)) + 1) * (Real.cos t : ℂ)) *
              Complex.cos ((Complex.exp (-Complex.I * (s : ℂ)) - 1) * (Real.sin t : ℂ)) := by
  have hg : HasFPowerSeriesOnBall (fun z : ℂ ↦ complexAlpha z 2)
      (FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ ↦ (1 : ℂ) / ((n ! : ℂ) ^ 2))) 0 ⊤ := by
    simpa [complexAlphaSeries_def] using hasFPowerSeriesOnBall_complexAlpha (s := 2) (by decide)
  have hhad := hasSum_hadamard_circle_integral_complex
    hasFPowerSeriesOnBall_exp_one hg (u := (x : ℂ)) (v := 1) (by simp) (by simp)
  have halpha : HasSum
      (fun n : ℕ ↦ ((1 : ℂ) / (n ! : ℂ)) * ((1 : ℂ) / ((n ! : ℂ) ^ 2)) * ((x : ℂ) * 1) ^ n)
      (alpha x 3 : ℂ) := by
    rw [← complexAlpha_ofReal (by decide) x]
    refine (hasSum_complexAlpha (s := 3) (by decide) (x : ℂ)).congr_fun fun n ↦ ?_
    ring
  rw [halpha.unique hhad]
  have hpull : ∀ s : ℝ,
      Complex.exp ((x : ℂ) * Complex.exp (Complex.I * (s : ℂ))) *
          complexAlpha (1 * Complex.exp (-Complex.I * (s : ℂ))) 2 =
        (1 / (2 * Real.pi) : ℂ) *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            Complex.exp ((x : ℂ) * Complex.exp (Complex.I * (s : ℂ))) *
              Complex.exp ((Complex.exp (-Complex.I * (s : ℂ)) + 1) * (Real.cos t : ℂ)) *
              Complex.cos ((Complex.exp (-Complex.I * (s : ℂ)) - 1) * (Real.sin t : ℂ)) := by
    intro s
    rw [one_mul, complexAlpha_two_eq_integral, ← mul_assoc,
      mul_comm (Complex.exp ((x : ℂ) * Complex.exp (Complex.I * (s : ℂ))))
        (1 / (2 * Real.pi) : ℂ),
      mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  simp_rw [hpull, intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi]
  norm_num

/-- **Complex double-integral identity for $\alpha(x, 3)$ ($ds\,dt$ order).** For every
$x \in \mathbb{R}$,
$\alpha(x, 3) = \frac{1}{4\pi^2} \int_0^{2\pi} \int_0^{2\pi} e^{x e^{is}} e^{(e^{-is}+1)\cos t}
\cos((e^{-is}-1)\sin t)\,ds\,dt$. -/
theorem alpha_three_complex_double_integral (x : ℝ) :
    (alpha x 3 : ℂ) =
      (1 / (4 * Real.pi ^ 2) : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi),
            Complex.exp ((x : ℂ) * Complex.exp (Complex.I * (s : ℂ))) *
              Complex.exp ((Complex.exp (-Complex.I * (s : ℂ)) + 1) * (Real.cos t : ℂ)) *
              Complex.cos ((Complex.exp (-Complex.I * (s : ℂ)) - 1) * (Real.sin t : ℂ)) := by
  rw [alpha_three_complex_double_integral_dt_ds x]
  refine congrArg ((1 / (4 * Real.pi ^ 2) : ℂ) * ·) ?_
  have hswap := intervalIntegral_intervalIntegral_swap
    (integrableOn_square_of_continuous (continuous_uncurry_alphaThreeComplexKernel x))
  refine (intervalIntegral.integral_congr fun s _ ↦
    intervalIntegral.integral_congr fun t _ ↦ (alphaThreeComplexKernel_def x s t).symm).trans
    (hswap.trans (intervalIntegral.integral_congr fun t _ ↦
      intervalIntegral.integral_congr fun s _ ↦ alphaThreeComplexKernel_def x s t))

/-- **Unfolded series form of the complex double-integral identity.** For every $x \in \mathbb{R}$,
$\sum_{n=0}^\infty \frac{x^n}{(n!)^3} = \frac{1}{4\pi^2} \int_0^{2\pi} \int_0^{2\pi}
e^{x e^{is}} e^{(e^{-is}+1)\cos t} \cos((e^{-is}-1)\sin t)\,ds\,dt$. -/
theorem tsum_pow_div_factorial_cube_eq_complex_double_integral (x : ℝ) :
    ((∑' n : ℕ, x ^ n / ((n ! : ℝ) ^ 3) : ℝ) : ℂ) =
      (1 / (4 * Real.pi ^ 2) : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi),
            Complex.exp ((x : ℂ) * Complex.exp (Complex.I * (s : ℂ))) *
              Complex.exp ((Complex.exp (-Complex.I * (s : ℂ)) + 1) * (Real.cos t : ℂ)) *
              Complex.cos ((Complex.exp (-Complex.I * (s : ℂ)) - 1) * (Real.sin t : ℂ)) := by
  simpa [alpha_def] using alpha_three_complex_double_integral x

/-! ### Polar-exponential and trigonometric-hyperbolic factor decompositions -/

/-- **Polar-exponential decomposition.** For all $x, s, t \in \mathbb{R}$,
$e^{x e^{is}} e^{(e^{-is} + 1)\cos t} = e^{x\cos s + \cos s \cos t + \cos t}
(\cos(x\sin s - \sin s \cos t) + i \sin(x\sin s - \sin s \cos t))$. -/
theorem exp_mul_cexp_mul_exp_cos_eq (x s t : ℝ) :
    Complex.exp ((x : ℂ) * Complex.exp (Complex.I * (s : ℂ))) *
        Complex.exp ((Complex.exp (-Complex.I * (s : ℂ)) + 1) * (Real.cos t : ℂ)) =
      (Real.exp (x * Real.cos s + Real.cos s * Real.cos t + Real.cos t) : ℂ) *
        ((Real.cos (x * Real.sin s - Real.sin s * Real.cos t) : ℂ) +
          Complex.I * (Real.sin (x * Real.sin s - Real.sin s * Real.cos t) : ℂ)) := by
  have hpos : Complex.exp (Complex.I * (s : ℂ)) =
      (Real.cos s : ℂ) + Complex.I * (Real.sin s : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [mul_comm]
  have hneg : Complex.exp (-Complex.I * (s : ℂ)) =
      (Real.cos s : ℂ) - Complex.I * (Real.sin s : ℂ) := by
    have hs : -Complex.I * (s : ℂ) = ((-s : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hs, Complex.exp_mul_I]
    simp [sub_eq_add_neg, mul_comm]
  rw [← Complex.exp_add, hpos, hneg]
  have harg : (x : ℂ) * ((Real.cos s : ℂ) + Complex.I * (Real.sin s : ℂ)) +
      ((Real.cos s : ℂ) - Complex.I * (Real.sin s : ℂ) + 1) * (Real.cos t : ℂ) =
      ((x * Real.cos s + Real.cos s * Real.cos t + Real.cos t : ℝ) : ℂ) +
        ((x * Real.sin s - Real.sin s * Real.cos t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  ring

/-- **Trigonometric-hyperbolic cosine decomposition.** For all $s, t \in \mathbb{R}$,
$\cos((e^{-is} - 1)\sin t) = \cos(\cos s \sin t - \sin t)\cosh(\sin s \sin t) +
i \sin(\cos s \sin t - \sin t)\sinh(\sin s \sin t)$. -/
theorem cos_cexp_neg_sub_one_mul_sin_eq (s t : ℝ) :
    Complex.cos ((Complex.exp (-Complex.I * (s : ℂ)) - 1) * (Real.sin t : ℂ)) =
      ((Real.cos (Real.cos s * Real.sin t - Real.sin t) *
          Real.cosh (Real.sin s * Real.sin t) : ℝ) : ℂ) +
        Complex.I *
          ((Real.sin (Real.cos s * Real.sin t - Real.sin t) *
            Real.sinh (Real.sin s * Real.sin t) : ℝ) : ℂ) := by
  have hneg : Complex.exp (-Complex.I * (s : ℂ)) =
      (Real.cos s : ℂ) - Complex.I * (Real.sin s : ℂ) := by
    have hs : -Complex.I * (s : ℂ) = ((-s : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hs, Complex.exp_mul_I]
    simp [sub_eq_add_neg, mul_comm]
  rw [hneg]
  let p : ℝ := Real.cos s * Real.sin t - Real.sin t
  let q : ℝ := Real.sin s * Real.sin t
  have harg : ((Real.cos s : ℂ) - Complex.I * (Real.sin s : ℂ) - 1) * (Real.sin t : ℂ) =
      (p : ℂ) - (q : ℂ) * Complex.I := by
    simp only [p, q]
    push_cast
    ring
  rw [harg, Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Complex.ofReal_mul,
    Complex.ofReal_mul]
  ring

private lemma alphaThreeComplexKernel_re_eq (x s t : ℝ) :
    (alphaThreeComplexKernel x s t).re =
      alphaThreeCosCoshKernel x s t - alphaThreeSinSinhKernel x s t := by
  rw [alphaThreeComplexKernel_def, exp_mul_cexp_mul_exp_cos_eq, cos_cexp_neg_sub_one_mul_sin_eq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, alphaThreeCosCoshKernel_def,
    alphaThreeSinSinhKernel_def]
  ring

private lemma re_intervalIntegral {a b : ℝ} {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, f t).re = ∫ t in a..b, (f t).re := by
  simpa using (Complex.reCLM.intervalIntegral_comp_comm hf).symm

private lemma intervalIntegrable_outer_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → ℝ → E} (hK : Continuous (Function.uncurry K)) :
    IntervalIntegrable (fun t : ℝ ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), K s t)
      volume 0 (2 * Real.pi) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t s ↦ K s t)
    (hK.comp (continuous_snd.prodMk continuous_fst)) 0 (2 * Real.pi)).intervalIntegrable
    0 (2 * Real.pi)

private lemma intervalIntegrable_inner_kernel {E : Type*} [NormedAddCommGroup E]
    {K : ℝ → ℝ → E} (hK : Continuous (Function.uncurry K)) (t : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ K s t) volume 0 (2 * Real.pi) :=
  (hK.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 (2 * Real.pi)

/-! ### Main real double-integral identity for $\alpha(x, 3)$ -/

/-- **Main real double-integral identity for $\alpha(x, 3)$.** For every $x \in \mathbb{R}$,
\begin{align*}
\alpha(x, 3) &= \frac{1}{4\pi^2} \int_0^{2\pi} \int_0^{2\pi}
  e^{x\cos s + \cos s \cos t + \cos t} \cos(x\sin s - \sin s \cos t)
  \cos(\cos s \sin t - \sin t) \cosh(\sin s \sin t)\,ds\,dt \\
&\quad - \frac{1}{4\pi^2} \int_0^{2\pi} \int_0^{2\pi}
  e^{x\cos s + \cos s \cos t + \cos t} \sin(x\sin s - \sin s \cos t)
  \sin(\cos s \sin t - \sin t) \sinh(\sin s \sin t)\,ds\,dt.
\end{align*} -/
theorem alpha_three_eq_double_integral_sub (x : ℝ) :
    alpha x 3 =
      (1 / (4 * Real.pi ^ 2)) *
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi),
            Real.exp (x * Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
              Real.cos (x * Real.sin s - Real.sin s * Real.cos t) *
              Real.cos (Real.cos s * Real.sin t - Real.sin t) *
              Real.cosh (Real.sin s * Real.sin t)) -
      (1 / (4 * Real.pi ^ 2)) *
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi),
            Real.exp (x * Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
              Real.sin (x * Real.sin s - Real.sin s * Real.cos t) *
              Real.sin (Real.cos s * Real.sin t - Real.sin t) *
              Real.sinh (Real.sin s * Real.sin t)) := by
  have hc_ker : (alpha x 3 : ℂ) =
      ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi), alphaThreeComplexKernel x s t := by
    have h1 : ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) = (1 / (4 * Real.pi ^ 2) : ℂ) := by
      push_cast; rfl
    rw [h1, alpha_three_complex_double_integral x]
    exact congrArg ((1 / (4 * Real.pi ^ 2) : ℂ) * ·)
      (intervalIntegral.integral_congr fun t _ ↦
        intervalIntegral.integral_congr fun s _ ↦ (alphaThreeComplexKernel_def x s t).symm)
  have hc := congrArg Complex.re hc_ker
  rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hc
  have hK := continuous_uncurry_alphaThreeComplexKernel x
  have hC := continuous_uncurry_alphaThreeCosCoshKernel x
  have hS := continuous_uncurry_alphaThreeSinSinhKernel x
  rw [re_intervalIntegral (intervalIntegrable_outer_kernel hK)] at hc
  have h_inner : ∀ t : ℝ,
      (∫ s in (0 : ℝ)..(2 * Real.pi), alphaThreeComplexKernel x s t).re =
        (∫ s in (0 : ℝ)..(2 * Real.pi), alphaThreeCosCoshKernel x s t) -
          ∫ s in (0 : ℝ)..(2 * Real.pi), alphaThreeSinSinhKernel x s t := by
    intro t
    rw [re_intervalIntegral (intervalIntegrable_inner_kernel hK t),
      intervalIntegral.integral_congr fun s _ ↦ alphaThreeComplexKernel_re_eq x s t,
      intervalIntegral.integral_sub (intervalIntegrable_inner_kernel hC t)
        (intervalIntegrable_inner_kernel hS t)]
  rw [intervalIntegral.integral_congr fun t _ ↦ h_inner t,
    intervalIntegral.integral_sub (intervalIntegrable_outer_kernel hC)
      (intervalIntegrable_outer_kernel hS),
    mul_sub] at hc
  have h_unfold1 :
      (∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi), alphaThreeCosCoshKernel x s t) =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi),
            Real.exp (x * Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
              Real.cos (x * Real.sin s - Real.sin s * Real.cos t) *
              Real.cos (Real.cos s * Real.sin t - Real.sin t) *
              Real.cosh (Real.sin s * Real.sin t) :=
    intervalIntegral.integral_congr fun t _ ↦
      intervalIntegral.integral_congr fun s _ ↦ alphaThreeCosCoshKernel_def x s t
  have h_unfold2 :
      (∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi), alphaThreeSinSinhKernel x s t) =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi),
            Real.exp (x * Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
              Real.sin (x * Real.sin s - Real.sin s * Real.cos t) *
              Real.sin (Real.cos s * Real.sin t - Real.sin t) *
              Real.sinh (Real.sin s * Real.sin t) :=
    intervalIntegral.integral_congr fun t _ ↦
      intervalIntegral.integral_congr fun s _ ↦ alphaThreeSinSinhKernel_def x s t
  rwa [h_unfold1, h_unfold2] at hc

/-- **Unfolded series form of the main real double-integral identity.** For every
$x \in \mathbb{R}$, $\sum_{n=0}^\infty \frac{x^n}{(n!)^3}$ equals the difference of the two
normalized trigonometric-hyperbolic double integrals on $[0, 2\pi]^2$. -/
theorem tsum_pow_div_factorial_cube_eq_double_integral_sub (x : ℝ) :
    (∑' n : ℕ, x ^ n / ((n ! : ℝ) ^ 3)) =
      (1 / (4 * Real.pi ^ 2)) *
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi),
            Real.exp (x * Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
              Real.cos (x * Real.sin s - Real.sin s * Real.cos t) *
              Real.cos (Real.cos s * Real.sin t - Real.sin t) *
              Real.cosh (Real.sin s * Real.sin t)) -
      (1 / (4 * Real.pi ^ 2)) *
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi),
            Real.exp (x * Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
              Real.sin (x * Real.sin s - Real.sin s * Real.cos t) *
              Real.sin (Real.cos s * Real.sin t - Real.sin t) *
              Real.sinh (Real.sin s * Real.sin t)) := by
  simpa [alpha_def] using alpha_three_eq_double_integral_sub x

/-- **Fubini-swapped (`dt` inner, `ds` outer) form of the real double-integral identity.** -/
theorem alpha_three_eq_double_integral_sub_swapped (x : ℝ) :
    alpha x 3 =
      (1 / (4 * Real.pi ^ 2)) *
        (∫ s in (0 : ℝ)..(2 * Real.pi),
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            Real.exp (x * Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
              Real.cos (x * Real.sin s - Real.sin s * Real.cos t) *
              Real.cos (Real.cos s * Real.sin t - Real.sin t) *
              Real.cosh (Real.sin s * Real.sin t)) -
      (1 / (4 * Real.pi ^ 2)) *
        (∫ s in (0 : ℝ)..(2 * Real.pi),
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            Real.exp (x * Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
              Real.sin (x * Real.sin s - Real.sin s * Real.cos t) *
              Real.sin (Real.cos s * Real.sin t - Real.sin t) *
              Real.sinh (Real.sin s * Real.sin t)) := by
  rw [alpha_three_eq_double_integral_sub x]
  have h1 := (intervalIntegral_intervalIntegral_swap (integrableOn_alphaThreeCosCoshKernel x)).symm
  have h2 := (intervalIntegral_intervalIntegral_swap (integrableOn_alphaThreeSinSinhKernel x)).symm
  have h1_l :
      (∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi),
            Real.exp (x * Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
              Real.cos (x * Real.sin s - Real.sin s * Real.cos t) *
              Real.cos (Real.cos s * Real.sin t - Real.sin t) *
              Real.cosh (Real.sin s * Real.sin t)) =
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            Real.exp (x * Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
              Real.cos (x * Real.sin s - Real.sin s * Real.cos t) *
              Real.cos (Real.cos s * Real.sin t - Real.sin t) *
              Real.cosh (Real.sin s * Real.sin t) := by
    refine (intervalIntegral.integral_congr fun t _ ↦
      intervalIntegral.integral_congr fun s _ ↦ (alphaThreeCosCoshKernel_def x s t).symm).trans
      (h1.trans (intervalIntegral.integral_congr fun s _ ↦
        intervalIntegral.integral_congr fun t _ ↦ alphaThreeCosCoshKernel_def x s t))
  have h2_l :
      (∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi),
            Real.exp (x * Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
              Real.sin (x * Real.sin s - Real.sin s * Real.cos t) *
              Real.sin (Real.cos s * Real.sin t - Real.sin t) *
              Real.sinh (Real.sin s * Real.sin t)) =
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            Real.exp (x * Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
              Real.sin (x * Real.sin s - Real.sin s * Real.cos t) *
              Real.sin (Real.cos s * Real.sin t - Real.sin t) *
              Real.sinh (Real.sin s * Real.sin t) := by
    refine (intervalIntegral.integral_congr fun t _ ↦
      intervalIntegral.integral_congr fun s _ ↦ (alphaThreeSinSinhKernel_def x s t).symm).trans
      (h2.trans (intervalIntegral.integral_congr fun s _ ↦
        intervalIntegral.integral_congr fun t _ ↦ alphaThreeSinSinhKernel_def x s t))
  rw [h1_l, h2_l]

/-- **Double-integral identity for $\sum_{n=0}^\infty \frac{1}{(n!)^3}$ ($x = 1$).**
\begin{align*}
\sum_{n=0}^\infty \frac{1}{(n!)^3} &= \frac{1}{4\pi^2} \int_0^{2\pi} \int_0^{2\pi}
  e^{\cos s + \cos s \cos t + \cos t} \cos(\sin s - \sin s \cos t)
  \cos(\cos s \sin t - \sin t) \cosh(\sin s \sin t)\,ds\,dt \\
&\quad - \frac{1}{4\pi^2} \int_0^{2\pi} \int_0^{2\pi}
  e^{\cos s + \cos s \cos t + \cos t} \sin(\sin s - \sin s \cos t)
  \sin(\cos s \sin t - \sin t) \sinh(\sin s \sin t)\,ds\,dt.
\end{align*} -/
theorem tsum_inv_factorial_cube_eq_double_integral_sub :
    (∑' n : ℕ, (1 : ℝ) / ((n ! : ℝ) ^ 3)) =
      (1 / (4 * Real.pi ^ 2)) *
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi),
            Real.exp (Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
              Real.cos (Real.sin s - Real.sin s * Real.cos t) *
              Real.cos (Real.cos s * Real.sin t - Real.sin t) *
              Real.cosh (Real.sin s * Real.sin t)) -
      (1 / (4 * Real.pi ^ 2)) *
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi),
            Real.exp (Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
              Real.sin (Real.sin s - Real.sin s * Real.cos t) *
              Real.sin (Real.cos s * Real.sin t - Real.sin t) *
              Real.sinh (Real.sin s * Real.sin t)) := by
  simpa using tsum_pow_div_factorial_cube_eq_double_integral_sub 1

/-- Concrete sanity check at $x = 0$: the double-integral representation evaluates to
$\alpha(0, 3) = 1$. -/
theorem double_integral_sub_at_zero_eq_one :
    (1 / (4 * Real.pi ^ 2)) *
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi), alphaThreeCosCoshKernel 0 s t) -
      (1 / (4 * Real.pi ^ 2)) *
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi), alphaThreeSinSinhKernel 0 s t) = 1 := by
  have h := (alpha_three_eq_double_integral_sub 0).symm
  rw [alpha_zero_left] at h
  have h1 :
      (∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi), alphaThreeCosCoshKernel 0 s t) =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi),
            Real.exp (0 * Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
              Real.cos (0 * Real.sin s - Real.sin s * Real.cos t) *
              Real.cos (Real.cos s * Real.sin t - Real.sin t) *
              Real.cosh (Real.sin s * Real.sin t) :=
    intervalIntegral.integral_congr fun t _ ↦
      intervalIntegral.integral_congr fun s _ ↦ alphaThreeCosCoshKernel_def 0 s t
  have h2 :
      (∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi), alphaThreeSinSinhKernel 0 s t) =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..(2 * Real.pi),
            Real.exp (0 * Real.cos s + Real.cos s * Real.cos t + Real.cos t) *
              Real.sin (0 * Real.sin s - Real.sin s * Real.cos t) *
              Real.sin (Real.cos s * Real.sin t - Real.sin t) *
              Real.sinh (Real.sin s * Real.sin t) :=
    intervalIntegral.integral_congr fun t _ ↦
      intervalIntegral.integral_congr fun s _ ↦ alphaThreeSinSinhKernel_def 0 s t
  rw [h1, h2]
  exact h

end Papers.arxiv_1809_10607
