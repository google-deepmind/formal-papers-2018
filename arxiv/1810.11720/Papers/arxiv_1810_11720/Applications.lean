module

/- Source paper attribution (adapted work):
   Adapted from: Dimiter Prodanov, "Regularized integral representations of the
   reciprocal Gamma function", arXiv:1810.11720 (v1), https://arxiv.org/abs/1810.11720.
   Copyright (c) 2018 Dimiter Prodanov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_1810_11720.HankelRepresentation
public import Papers.arxiv_1810_11720.RealRepresentation

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Applications of Regularized Reciprocal Gamma Representations

This module formalizes the applications in Subsection 3.1 of Dimiter Prodanov, *Regularized
integral representations of the reciprocal $\Gamma$ function* (`arXiv:1810.11720v1`), together
with concrete multi-band evaluations at $z = 5 / 2$ ($n = \lfloor 5 / 2 \rfloor = 2$, exercising
degree-$1$ Taylor subtraction $e_1(-x) = 1 - x$):

- Forward Laplace transform of $t^k$ and regularized Hankel inverse Laplace transform of
  $\Gamma(k + 1) / s^{k + 1}$ for non-integer $k > 0$ and $t > 0$, paired with a non-integrability
  witness at $k = 1$, $t = 1$;
- Euler's logarithmic integral $\int_0^1 (-\log v)^{A - 1} \, dv = \Gamma(A)$ for $A > 0$;
- Double-integral representations of the Gamma ratio $\Gamma(A) / \Gamma(B)$ on $(0, 1)^2$ for
  $A > 0$ and non-integer $B > 0$ (both the real representation with $(-\log u)^B$ and
  $\sin(\pi B) / \pi$, and the principal-branch $-\mathrm{Im}$ complex representation with
  $(\log u)^B$), paired with concrete counterexamples witnessing both statement discrepancies on
  lines 455–460;
- Regularized integral representations of $\Gamma(-z)$ for non-integer $z > 0$, sharpness at the
  integer pole $z = 1$, and equivalence via integration by parts with the classical
  Cauchy–Saalschütz integral $\int_0^\infty (e^{-x} - e_n(-x)) / x^{z + 1} \, dx$;
- Closed-form evaluations at $z = 5 / 2$ ($n = 2$) for the real reciprocal Gamma integral, the
  Cauchy–Saalschütz integral, and the angled Hankel contour integral.

## Main declarations

- **Laplace transform pair and regularized Hankel inverse Laplace transform**:
  - `Papers.arxiv_1810_11720.Real.integrableOn_rpow_mul_exp_neg_mul`,
    `Papers.arxiv_1810_11720.Real.integral_rpow_mul_exp_neg_mul`: forward Laplace transform of
    $t^k$ for $k > -1$ and $s > 0$.
  - `Papers.arxiv_1810_11720.Complex.isHankelContourIntegrable_invLaplace_pow`,
    `Papers.arxiv_1810_11720.Complex.hankelContourIntegral_invLaplace_pow`,
    `Papers.arxiv_1810_11720.Complex.not_isHankelContourIntegrable_invLaplace_pow_one`: regularized
    Hankel inverse Laplace transform for non-integer $k > 0$ and $t > 0$, and integer-boundary
    non-integrability witness at $k = 1$, $t = 1$.
- **Euler's logarithmic Gamma integral on $(0, 1)$**:
  - `Papers.arxiv_1810_11720.Real.integrableOn_neg_log_rpow_Ioo`,
    `Papers.arxiv_1810_11720.Real.integral_neg_log_rpow_Ioo`: Bochner integrability and evaluation
    $\int_0^1 (-\log v)^{A - 1} \, dv = \Gamma(A)$ for $A > 0$.
- **Gamma ratio double-integral representations on $(0, 1)^2$**:
  - `Papers.arxiv_1810_11720.Real.integrableOn_gammaRatio_prod`,
    `Papers.arxiv_1810_11720.Real.Gamma_div_Gamma_eq_sin_mul_doubleIntegral`,
    `Papers.arxiv_1810_11720.Real.Gamma_div_Gamma_eq_sin_mul_prodIntegral`: product integrability
    and repaired real iterated and product-set integral representations of $\Gamma(A) / \Gamma(B)$.
  - `Papers.arxiv_1810_11720.Complex.integrableOn_gammaRatio_cpow_prod`,
    `Papers.arxiv_1810_11720.Real.Gamma_div_Gamma_eq_neg_im_doubleIntegral_cpow`,
    `Papers.arxiv_1810_11720.Real.Gamma_div_Gamma_eq_neg_im_prodIntegral_cpow`: product
    integrability and repaired principal-branch $-\mathrm{Im}$ complex double-integral
    representations of $\Gamma(A) / \Gamma(B)$.
  - `Papers.arxiv_1810_11720.Complex.doubleIntegral_gammaRatio_cpow_one_one_half_ne`,
    `Papers.arxiv_1810_11720.Real.not_integrableOn_gammaRatio_prod_one_one`: concrete benchmarks at
    $(A, B) = (1, 1 / 2)$ and $(A, B) = (1, 1)$.
- **Negative-argument Gamma representations and Cauchy–Saalschütz equivalence**:
  - `Papers.arxiv_1810_11720.Real.Gamma_neg_eq_neg_one_div_mul_integral_regExp`,
    `Papers.arxiv_1810_11720.Real.Gamma_neg_eq_neg_one_div_mul_integral_floor`,
    `Papers.arxiv_1810_11720.Real.not_integrableOn_regRecipGamma_one`: regularized integral formula
    $\Gamma(-z) = -(1 / z) \int_0^\infty (e^{-x} - e_{n - 1}(-x)) / x^z \, dx$ for non-integer
    $z > 0$ and non-integrability at $z = 1$.
  - `Papers.arxiv_1810_11720.Real.integrableOn_cauchySaalschutz`,
    `Papers.arxiv_1810_11720.Real.Gamma_neg_eq_integral_cauchySaalschutz`: integrability and
    identity $\Gamma(-z) = \int_0^\infty (e^{-x} - e_n(-x)) / x^{z + 1} \, dx$.
- **Concrete evaluations in the second strip $z = 5 / 2 \in (2, 3)$ ($n = 2$)**:
  - `Papers.arxiv_1810_11720.Real.integral_regRecipGamma_five_halves`,
    `Papers.arxiv_1810_11720.Real.integral_cauchySaalschutz_five_halves`,
    `Papers.arxiv_1810_11720.Complex.hankelContourIntegral_regHankelKernel_five_halves`.

## Source correspondence

- `gammarep.tex` (`arXiv:1810.11720v1`):
  - Subsection 3.1 (Laplace & inverse Laplace transform of $t^k$, lines 442–452):
    `Papers.arxiv_1810_11720.Real.integrableOn_rpow_mul_exp_neg_mul`,
    `Papers.arxiv_1810_11720.Real.integral_rpow_mul_exp_neg_mul`,
    `Papers.arxiv_1810_11720.Complex.isHankelContourIntegrable_invLaplace_pow`,
    `Papers.arxiv_1810_11720.Complex.hankelContourIntegral_invLaplace_pow`,
    `Papers.arxiv_1810_11720.Complex.not_isHankelContourIntegrable_invLaplace_pow_one`.
  - Subsection 3.1 (Euler logarithmic integral, line 466):
    `Papers.arxiv_1810_11720.Real.integrableOn_neg_log_rpow_Ioo`,
    `Papers.arxiv_1810_11720.Real.integral_neg_log_rpow_Ioo`.
  - Subsection 3.1, Proposition 1 (Gamma ratio double integral, lines 455–469):
    `Papers.arxiv_1810_11720.Real.integrableOn_gammaRatio_prod`,
    `Papers.arxiv_1810_11720.Real.Gamma_div_Gamma_eq_sin_mul_doubleIntegral`,
    `Papers.arxiv_1810_11720.Real.Gamma_div_Gamma_eq_sin_mul_prodIntegral`,
    `Papers.arxiv_1810_11720.Complex.integrableOn_gammaRatio_cpow_prod`,
    `Papers.arxiv_1810_11720.Real.Gamma_div_Gamma_eq_neg_im_doubleIntegral_cpow`,
    `Papers.arxiv_1810_11720.Real.Gamma_div_Gamma_eq_neg_im_prodIntegral_cpow`,
    `Papers.arxiv_1810_11720.Complex.doubleIntegral_gammaRatio_cpow_one_one_half_ne`,
    `Papers.arxiv_1810_11720.Real.not_integrableOn_gammaRatio_prod_one_one`.
  - Subsection 3.1, Proposition 2 (negative-argument Gamma integral, lines 476–492):
    `Papers.arxiv_1810_11720.Real.Gamma_neg_eq_neg_one_div_mul_integral_regExp`,
    `Papers.arxiv_1810_11720.Real.Gamma_neg_eq_neg_one_div_mul_integral_floor`,
    `Papers.arxiv_1810_11720.Real.not_integrableOn_regRecipGamma_one`.
  - Subsection 3.1, Remark 1 (Cauchy–Saalschütz equivalence, lines 494–502):
    `Papers.arxiv_1810_11720.Real.integrableOn_cauchySaalschutz`,
    `Papers.arxiv_1810_11720.Real.Gamma_neg_eq_integral_cauchySaalschutz`.

See `README.md` (`## Formalization Notes`) for details on the inverse Laplace non-integer
condition, the Proposition 1 denominator/non-integer repairs, and standing Section 3 hypotheses.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_1810_11720

/-! ### Euler's logarithmic Gamma integral on $(0, 1)$ -/

private lemma image_exp_neg_Ioi :
    (fun t : ℝ ↦ Real.exp (-t)) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext v
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Real.exp_pos (-t), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  · rintro ⟨hv0, hv1⟩
    exact ⟨-Real.log v, neg_pos.mpr (Real.log_neg hv0 hv1), by rw [neg_neg, Real.exp_log hv0]⟩

private lemma hasDerivWithinAt_exp_neg_Ioi (t : ℝ) :
    HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) (Set.Ioi 0) t := by
  have hd := HasDerivAt.scomp t (Real.hasDerivAt_exp (-t)) (hasDerivAt_neg' t)
  exact (hd.congr_deriv (by ring)).hasDerivWithinAt

private lemma injOn_exp_neg_Ioi : Set.InjOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) :=
  fun _ _ _ _ hxy ↦ neg_injective (Real.exp_injective hxy)

namespace Real

/-- Euler's logarithmic Gamma integrand $v \mapsto (-\log v)^{A - 1}$ is Bochner integrable on
$(0, 1)$ for every $A > 0$. -/
theorem integrableOn_neg_log_rpow_Ioo {A : ℝ} (hA : 0 < A) :
    MeasureTheory.IntegrableOn (fun v : ℝ ↦ (-Real.log v) ^ (A - 1)) (Set.Ioo 0 1) := by
  rw [← image_exp_neg_Ioi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ hasDerivWithinAt_exp_neg_Ioi t) injOn_exp_neg_Ioi]
  refine (Real.GammaIntegral_convergent hA).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  rw [abs_neg, abs_of_pos (Real.exp_pos (-t)), Real.log_exp, neg_neg, smul_eq_mul]

/-- Euler's logarithmic integral representation of the Gamma function on $(0, 1)$: for every
$A > 0$, $\int_0^1 (-\log v)^{A - 1} \, dv = \Gamma(A)$. -/
theorem integral_neg_log_rpow_Ioo {A : ℝ} (hA : 0 < A) :
    (∫ v in Set.Ioo (0 : ℝ) 1, (-Real.log v) ^ (A - 1)) = Real.Gamma A := by
  rw [← image_exp_neg_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ hasDerivWithinAt_exp_neg_Ioi t) injOn_exp_neg_Ioi,
    Real.Gamma_eq_integral hA]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [abs_neg, abs_of_pos (Real.exp_pos (-t)), Real.log_exp, neg_neg, smul_eq_mul]

end Real

/-! ### Gamma ratio double-integral representations on $(0, 1)^2$ -/

private lemma integrableOn_mul_prod_Ioo {𝕜 : Type*} [NormedRing 𝕜] {f g : ℝ → 𝕜}
    (hf : IntegrableOn f (Set.Ioo 0 1)) (hg : IntegrableOn g (Set.Ioo 0 1)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 * g p.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hf.mul_prod hg

private lemma doubleIntegral_mul_Ioo {𝕜 : Type*} [RCLike 𝕜] (f g : ℝ → 𝕜) :
    (∫ v in Set.Ioo (0 : ℝ) 1, ∫ u in Set.Ioo (0 : ℝ) 1, f u * g v) =
      (∫ u in Set.Ioo (0 : ℝ) 1, f u) * ∫ v in Set.Ioo (0 : ℝ) 1, g v := by
  simp_rw [integral_mul_const]
  exact integral_const_mul (∫ u in Set.Ioo (0 : ℝ) 1, f u) g

private lemma prodIntegral_mul_eq_doubleIntegral_mul {𝕜 : Type*} [RCLike 𝕜]
    (f g : ℝ → 𝕜) :
    (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, f p.1 * g p.2) =
      ∫ v in Set.Ioo (0 : ℝ) 1, ∫ u in Set.Ioo (0 : ℝ) 1, f u * g v := by
  rw [Measure.volume_eq_prod, setIntegral_prod_mul, doubleIntegral_mul_Ioo]

private lemma modifiedEuler_neg_log_eq (m : ℤ) (B u : ℝ) :
    (1 - Ring.truncExpPoly m (Real.log u) / u) / (-Real.log u) ^ B =
      (1 - Ring.truncExpPoly m (Real.log u) / u) / (Real.log (1 / u)) ^ B := by
  rw [one_div, Real.log_inv]

private lemma modifiedEuler_cpow_div_eq {n : ℤ} (hn : 0 ≤ n) (B : ℝ) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ((1 : ℂ) - Ring.truncExpPoly (n - 1) (Real.log u : ℂ) / (u : ℂ)) /
        (Real.log u : ℂ) ^ (B : ℂ) =
      ((u : ℂ) - ∑ k ∈ Finset.range n.toNat, ((Real.log u : ℂ) ^ k) / (k.factorial : ℂ)) /
        ((u : ℂ) * (Real.log u : ℂ) ^ (B : ℂ)) := by
  have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
  rw [Ring.truncExpPoly_sub_one_of_nonneg hn, one_sub_div hu_ne, div_div]

namespace Real

/-- Bochner integrability on $(0, 1) \times (0, 1)$ of the real Gamma-ratio product kernel
$(u, v) \mapsto ((1 - e_{n - 1}(\log u) / u) / (-\log u)^B) (-\log v)^{A - 1}$ for $A > 0$,
non-integer $B > 0$, and $n = \lfloor B \rfloor$. -/
theorem integrableOn_gammaRatio_prod {A B : ℝ} {n : ℤ} (hA : 0 < A) (hB_pos : 0 < B)
    (hB_int : ∀ m : ℤ, B ≠ m) (hn : n = ⌊B⌋) :
    MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ ↦
        (1 - Ring.truncExpPoly (n - 1) (Real.log p.1) / p.1) / (-Real.log p.1) ^ B *
          (-Real.log p.2) ^ (A - 1))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  refine integrableOn_mul_prod_Ioo
    (f := fun u : ℝ ↦ (1 - Ring.truncExpPoly (n - 1) (Real.log u) / u) / (-Real.log u) ^ B)
    ?_ (integrableOn_neg_log_rpow_Ioo hA)
  exact (integrableOn_modifiedEuler_Ioo hB_pos hB_int hn).congr_fun
    (fun u _ ↦ (modifiedEuler_neg_log_eq (n - 1) B u).symm) measurableSet_Ioo

/-- Real iterated double-integral representation of the Gamma ratio on $(0, 1)^2$: for every
$A > 0$, non-integer $B > 0$, and $n = \lfloor B \rfloor$,
$\Gamma(A) / \Gamma(B) = (\sin(\pi B) / \pi) \int_0^1 \int_0^1
  ((1 - e_{n - 1}(\log u) / u) / (-\log u)^B) (-\log v)^{A - 1} \, du \, dv$. -/
theorem Gamma_div_Gamma_eq_sin_mul_doubleIntegral {A B : ℝ} {n : ℤ} (hA : 0 < A)
    (hB_pos : 0 < B) (hB_int : ∀ m : ℤ, B ≠ m) (hn : n = ⌊B⌋) :
    Real.Gamma A / Real.Gamma B =
      Real.sin (Real.pi * B) / Real.pi *
        ∫ v in Set.Ioo (0 : ℝ) 1, ∫ u in Set.Ioo (0 : ℝ) 1,
          (1 - Ring.truncExpPoly (n - 1) (Real.log u) / u) / (-Real.log u) ^ B *
            (-Real.log v) ^ (A - 1) := by
  rw [doubleIntegral_mul_Ioo, integral_neg_log_rpow_Ioo hA]
  have hu_eq :
      (∫ u in Set.Ioo (0 : ℝ) 1,
        (1 - Ring.truncExpPoly (n - 1) (Real.log u) / u) / (-Real.log u) ^ B) =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        (1 - Ring.truncExpPoly (n - 1) (Real.log u) / u) / (Real.log (1 / u)) ^ B :=
    setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ modifiedEuler_neg_log_eq (n - 1) B u
  rw [hu_eq, ← mul_assoc, ← inv_Gamma_eq_sin_mul_integral_modifiedEuler hB_pos hB_int hn,
    inv_mul_eq_div]

/-- Real product-measure integral representation of the Gamma ratio on $(0, 1) \times (0, 1)$: for
every $A > 0$, non-integer $B > 0$, and $n = \lfloor B \rfloor$,
$\Gamma(A) / \Gamma(B) = (\sin(\pi B) / \pi) \int_{(0, 1)^2}
  ((1 - e_{n - 1}(\log u) / u) / (-\log u)^B) (-\log v)^{A - 1} \, d(u, v)$. -/
theorem Gamma_div_Gamma_eq_sin_mul_prodIntegral {A B : ℝ} {n : ℤ} (hA : 0 < A) (hB_pos : 0 < B)
    (hB_int : ∀ m : ℤ, B ≠ m) (hn : n = ⌊B⌋) :
    Real.Gamma A / Real.Gamma B =
      Real.sin (Real.pi * B) / Real.pi *
        ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
          (1 - Ring.truncExpPoly (n - 1) (Real.log p.1) / p.1) / (-Real.log p.1) ^ B *
            (-Real.log p.2) ^ (A - 1) := by
  rw [prodIntegral_mul_eq_doubleIntegral_mul
    (fun u : ℝ ↦ (1 - Ring.truncExpPoly (n - 1) (Real.log u) / u) / (-Real.log u) ^ B)
    (fun v : ℝ ↦ (-Real.log v) ^ (A - 1))]
  exact Gamma_div_Gamma_eq_sin_mul_doubleIntegral hA hB_pos hB_int hn

end Real

namespace Complex

/-- Bochner integrability on $(0, 1) \times (0, 1)$ of the principal-branch complex Gamma-ratio
product kernel $(u, v) \mapsto ((1 - e_{n - 1}(\log u) / u) / (\log u)^B) (-\log v)^{A - 1}$ for
$A > 0$, non-integer $B > 0$, and $n = \lfloor B \rfloor$. -/
theorem integrableOn_gammaRatio_cpow_prod {A B : ℝ} {n : ℤ} (hA : 0 < A) (hB_pos : 0 < B)
    (hB_int : ∀ m : ℤ, B ≠ m) (hn : n = ⌊B⌋) :
    MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ ↦
        ((1 : ℂ) - Ring.truncExpPoly (n - 1) (Real.log p.1 : ℂ) / (p.1 : ℂ)) /
          (Real.log p.1 : ℂ) ^ (B : ℂ) * (((-Real.log p.2) ^ (A - 1) : ℝ) : ℂ))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  have hn_nn : 0 ≤ n := hn ▸ Int.floor_nonneg.mpr hB_pos.le
  have hv_int :
      IntegrableOn (fun v : ℝ ↦ (((-Real.log v) ^ (A - 1) : ℝ) : ℂ)) (Set.Ioo 0 1) :=
    Complex.ofRealCLM.integrable_comp (Real.integrableOn_neg_log_rpow_Ioo hA)
  refine integrableOn_mul_prod_Ioo
    (f := fun u : ℝ ↦
      ((1 : ℂ) - Ring.truncExpPoly (n - 1) (Real.log u : ℂ) / (u : ℂ)) /
        (Real.log u : ℂ) ^ (B : ℂ))
    ?_ hv_int
  exact (integrableOn_modifiedEuler_cpow_Ioo hB_pos hB_int hn).congr_fun
    (fun u hu ↦ (modifiedEuler_cpow_div_eq hn_nn B hu).symm) measurableSet_Ioo

end Complex

namespace Real

/-- Repaired principal-branch complex iterated double-integral representation of the Gamma ratio on
$(0, 1)^2$: for every $A > 0$, non-integer $B > 0$, and $n = \lfloor B \rfloor$,
$\Gamma(A) / \Gamma(B) = -\mathrm{Im}((1 / \pi) \int_0^1 \int_0^1
  ((1 - e_{n - 1}(\log u) / u) / (\log u)^B) (-\log v)^{A - 1} \, du \, dv)$. -/
theorem Gamma_div_Gamma_eq_neg_im_doubleIntegral_cpow {A B : ℝ} {n : ℤ} (hA : 0 < A)
    (hB_pos : 0 < B) (hB_int : ∀ m : ℤ, B ≠ m) (hn : n = ⌊B⌋) :
    Real.Gamma A / Real.Gamma B =
      -(((1 / (Real.pi : ℂ)) *
        ∫ v in Set.Ioo (0 : ℝ) 1, ∫ u in Set.Ioo (0 : ℝ) 1,
          ((1 : ℂ) - Ring.truncExpPoly (n - 1) (Real.log u : ℂ) / (u : ℂ)) /
            (Real.log u : ℂ) ^ (B : ℂ) * (((-Real.log v) ^ (A - 1) : ℝ) : ℂ)).im) := by
  have hn_nn : 0 ≤ n := hn ▸ Int.floor_nonneg.mpr hB_pos.le
  rw [doubleIntegral_mul_Ioo, integral_complex_ofReal, integral_neg_log_rpow_Ioo hA]
  have hu_eq :
      (∫ u in Set.Ioo (0 : ℝ) 1,
        ((1 : ℂ) - Ring.truncExpPoly (n - 1) (Real.log u : ℂ) / (u : ℂ)) /
          (Real.log u : ℂ) ^ (B : ℂ)) =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        ((u : ℂ) -
            ∑ k ∈ Finset.range n.toNat, ((Real.log u : ℂ) ^ k) / (k.factorial : ℂ)) /
          ((u : ℂ) * (Real.log u : ℂ) ^ (B : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ modifiedEuler_cpow_div_eq hn_nn B hu
  rw [hu_eq, ← mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_add, ← neg_mul, ← inv_Gamma_eq_neg_im_integral_modifiedEuler_cpow hB_pos hB_int hn,
    inv_mul_eq_div]

/-- Repaired principal-branch complex product-measure integral representation of the Gamma ratio on
$(0, 1) \times (0, 1)$: for every $A > 0$, non-integer $B > 0$, and $n = \lfloor B \rfloor$,
$\Gamma(A) / \Gamma(B) = -\mathrm{Im}((1 / \pi) \int_{(0, 1)^2}
  ((1 - e_{n - 1}(\log u) / u) / (\log u)^B) (-\log v)^{A - 1} \, d(u, v))$. -/
theorem Gamma_div_Gamma_eq_neg_im_prodIntegral_cpow {A B : ℝ} {n : ℤ} (hA : 0 < A)
    (hB_pos : 0 < B) (hB_int : ∀ m : ℤ, B ≠ m) (hn : n = ⌊B⌋) :
    Real.Gamma A / Real.Gamma B =
      -(((1 / (Real.pi : ℂ)) *
        ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
          ((1 : ℂ) - Ring.truncExpPoly (n - 1) (Real.log p.1 : ℂ) / (p.1 : ℂ)) /
            (Real.log p.1 : ℂ) ^ (B : ℂ) * (((-Real.log p.2) ^ (A - 1) : ℝ) : ℂ)).im) := by
  rw [prodIntegral_mul_eq_doubleIntegral_mul
    (fun u : ℝ ↦
      ((1 : ℂ) - Ring.truncExpPoly (n - 1) (Real.log u : ℂ) / (u : ℂ)) /
        (Real.log u : ℂ) ^ (B : ℂ))
    (fun v : ℝ ↦ (((-Real.log v) ^ (A - 1) : ℝ) : ℂ))]
  exact Gamma_div_Gamma_eq_neg_im_doubleIntegral_cpow hA hB_pos hB_int hn

end Real

namespace Complex

/-- Concrete non-totalized benchmark at $A = 1$, $B = 1 / 2$, $n = 0$: the complex Gamma-ratio
product integrand is Bochner integrable on $(0, 1) \times (0, 1)$, and the unprojected complex
double integral $(1 / \pi) \int_0^1 \int_0^1 ((1 - e_{-1}(\log u) / u) / (\log u)^{1 / 2})
(-\log v)^0 \, du \, dv$ is distinct from $\Gamma(1) / \Gamma(1 / 2)$ (its value is purely
imaginary, $-i \, \Gamma(1) / \Gamma(1 / 2)$). -/
theorem doubleIntegral_gammaRatio_cpow_one_one_half_ne :
    MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ ↦
        ((1 : ℂ) - Ring.truncExpPoly ((0 : ℤ) - 1) (Real.log p.1 : ℂ) / (p.1 : ℂ)) /
          (Real.log p.1 : ℂ) ^ ((1 / 2 : ℝ) : ℂ) *
            (((-Real.log p.2) ^ ((1 : ℝ) - 1) : ℝ) : ℂ))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ∧
    (1 / (Real.pi : ℂ)) *
      (∫ v in Set.Ioo (0 : ℝ) 1, ∫ u in Set.Ioo (0 : ℝ) 1,
        ((1 : ℂ) - Ring.truncExpPoly ((0 : ℤ) - 1) (Real.log u : ℂ) / (u : ℂ)) /
          (Real.log u : ℂ) ^ ((1 / 2 : ℝ) : ℂ) *
            (((-Real.log v) ^ ((1 : ℝ) - 1) : ℝ) : ℂ)) ≠
      ((Real.Gamma 1 / Real.Gamma (1 / 2) : ℝ) : ℂ) := by
  have hA : (0 : ℝ) < 1 := zero_lt_one
  have hB_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hB_int : ∀ m : ℤ, (1 / 2 : ℝ) ≠ m := by
    intro m hm
    have h2 : (1 : ℝ) = 2 * (m : ℝ) := by linarith
    have h2z : (1 : ℤ) = 2 * m := by exact_mod_cast h2
    omega
  have hn : (0 : ℤ) = ⌊(1 / 2 : ℝ)⌋ :=
    (Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩).symm
  refine ⟨integrableOn_gammaRatio_cpow_prod hA hB_pos hB_int hn, ?_⟩
  have him := Real.Gamma_div_Gamma_eq_neg_im_doubleIntegral_cpow hA hB_pos hB_int hn
  have hpos : 0 < Real.Gamma 1 / Real.Gamma (1 / 2) :=
    div_pos (Real.Gamma_pos_of_pos hA) (Real.Gamma_pos_of_pos hB_pos)
  intro heq
  rw [heq, Complex.ofReal_im, neg_zero] at him
  linarith [hpos, him]

end Complex

namespace Real

/-- At $A = 1$, $B = 1$, $n = \lfloor 1 \rfloor = 1$, the real Gamma-ratio product kernel
$(u, v) \mapsto ((1 - e_0(\log u) / u) / (-\log u)^1) (-\log v)^0$ is not integrable on
$(0, 1) \times (0, 1)$, showing that the standing assumption $B \notin \mathbb{Z}$ is needed. -/
theorem not_integrableOn_gammaRatio_prod_one_one :
    ¬ MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ ↦
        (1 - Ring.truncExpPoly ((1 : ℤ) - 1) (Real.log p.1) / p.1) / (-Real.log p.1) ^ (1 : ℝ) *
          (-Real.log p.2) ^ ((1 : ℝ) - 1))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  intro hint
  let f : ℝ → ℝ := fun u ↦
    (1 - Ring.truncExpPoly ((1 : ℤ) - 1) (Real.log u) / u) / (-Real.log u) ^ (1 : ℝ)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
  have hint_fst :
      Integrable (fun p : ℝ × ℝ ↦ f p.1)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    refine hint.congr (Eventually.of_forall fun p ↦ ?_)
    simp only [f, sub_self, Real.rpow_zero, mul_one]
  have hmeas_ne : (volume.restrict (Set.Ioo (0 : ℝ) 1) : Measure ℝ) ≠ 0 := by
    intro hzero
    have huniv := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) hzero
    simp only [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      FunLike.coe_zero, Pi.zero_apply, one_ne_zero] at huniv
  have hf : IntegrableOn f (Set.Ioo 0 1) := hint_fst.of_comp_fst hmeas_ne
  exact not_integrableOn_modifiedEuler_one (hf.congr_fun
    (fun u _ ↦ modifiedEuler_neg_log_eq ((1 : ℤ) - 1) 1 u) measurableSet_Ioo)

/-! ### Negative-argument Gamma representations and Cauchy–Saalschütz equivalence -/

/-- Regularized integral representation of $\Gamma(-z)$ for negative non-integer arguments: for
every non-integer $z > 0$ and $n = \lfloor z \rfloor$,
$\Gamma(-z) = -(1 / z) \int_0^\infty (e^{-x} - e_{n - 1}(-x)) / x^z \, dx$. -/
theorem Gamma_neg_eq_neg_one_div_mul_integral_regExp {z : ℝ} {n : ℤ} (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) (hn : n = ⌊z⌋) :
    Real.Gamma (-z) =
      -(1 / z) *
        ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) - Ring.truncExpPoly (n - 1) (-x)) / x ^ z := by
  have hz_ne : z ≠ 0 := hz_pos.ne'
  have hGamma_ne : Real.Gamma z ≠ 0 := (Real.Gamma_pos_of_pos hz_pos).ne'
  have hsin_ne : Real.sin (Real.pi * z) ≠ 0 := by
    intro hsin
    rw [mul_comm, Real.sin_eq_zero_iff] at hsin
    rcases hsin with ⟨m, hm⟩
    exact hz_int m (mul_right_cancel₀ Real.pi_ne_zero hm.symm)
  have hrefl := Real.Gamma_mul_Gamma_one_sub z
  have h1z : (1 : ℝ) - z = -z + 1 := by ring
  rw [h1z, Real.Gamma_add_one (neg_ne_zero.mpr hz_ne)] at hrefl
  have hGamma_neg :
      Real.Gamma (-z) = -(Real.pi / (z * Real.sin (Real.pi * z))) * (Real.Gamma z)⁻¹ := by
    have hmul :
        Real.Gamma (-z) * (z * Real.Gamma z) = -(Real.pi / Real.sin (Real.pi * z)) := by
      linarith [hrefl]
    calc
      Real.Gamma (-z) =
          (Real.Gamma (-z) * (z * Real.Gamma z)) / (z * Real.Gamma z) := by field_simp
      _ = -(Real.pi / Real.sin (Real.pi * z)) / (z * Real.Gamma z) := by rw [hmul]
      _ = -(Real.pi / (z * Real.sin (Real.pi * z))) * (Real.Gamma z)⁻¹ := by field_simp
  rw [hGamma_neg, inv_Gamma_eq_sin_mul_integral_regExp hz_pos hz_int hn]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Regularized integral representation of $\Gamma(-z)$ written directly in terms of
$\lfloor z \rfloor$: for every non-integer $z > 0$,
$\Gamma(-z) = -(1 / z) \int_0^\infty (e^{-x} - e_{\lfloor z \rfloor - 1}(-x)) / x^z \, dx$. -/
theorem Gamma_neg_eq_neg_one_div_mul_integral_floor {z : ℝ} (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) :
    Real.Gamma (-z) =
      -(1 / z) *
        ∫ x in Set.Ioi (0 : ℝ),
          (Real.exp (-x) - Ring.truncExpPoly (⌊z⌋ - 1) (-x)) / x ^ z :=
  Gamma_neg_eq_neg_one_div_mul_integral_regExp hz_pos hz_int rfl

/-- At the positive integer $z = 1$, $n = \lfloor 1 \rfloor = 1$, the regularized reciprocal Gamma
kernel $x \mapsto (e^{-x} - e_0(-x)) / x^1$ fails to be integrable on $(0, \infty)$. -/
theorem not_integrableOn_regRecipGamma_one :
    ¬ MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (Real.exp (-x) - Ring.truncExpPoly ((1 : ℤ) - 1) (-x)) / x ^ (1 : ℝ))
      (Set.Ioi 0) := by
  intro hint
  apply not_integrableOn_modifiedEuler_one
  rw [← image_exp_neg_Ioi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ hasDerivWithinAt_exp_neg_Ioi t) injOn_exp_neg_Ioi]
  refine hint.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  have hexp_ne : Real.exp (-x) ≠ 0 := (Real.exp_pos (-x)).ne'
  have h1 : 1 / Real.exp (-x) = Real.exp x := by rw [one_div, ← Real.exp_neg, neg_neg]
  rw [abs_neg, abs_of_pos (Real.exp_pos (-x)), smul_eq_mul, Real.log_exp, h1, Real.log_exp,
    mul_div_assoc', mul_sub, mul_one, mul_div_cancel₀ _ hexp_ne]

/-- Bochner integrability on $(0, \infty)$ of the Cauchy–Saalschütz kernel
$x \mapsto (e^{-x} - e_n(-x)) / x^{z + 1}$ for every non-integer $z > 0$ and
$n = \lfloor z \rfloor$. -/
theorem integrableOn_cauchySaalschutz {z : ℝ} {n : ℤ} (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) (hn : n = ⌊z⌋) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (Real.exp (-x) - Ring.truncExpPoly n (-x)) / x ^ (z + 1)) (Set.Ioi 0) := by
  subst hn
  have hn_nn : 0 ≤ ⌊z⌋ + 1 := by linarith [Int.floor_nonneg.mpr hz_pos.le]
  have hz_lo : ((⌊z⌋ + 1 : ℤ) : ℝ) < z + 1 := by
    push_cast
    linarith [lt_of_le_of_ne (Int.floor_le z) (hz_int ⌊z⌋).symm]
  have hz_hi : z + 1 < ((⌊z⌋ + 1 : ℤ) : ℝ) + 1 := by
    push_cast
    linarith [Int.lt_floor_add_one z]
  simpa only [add_sub_cancel_right] using
    integrableOn_exp_neg_sub_truncExpPoly_div_rpow hn_nn hz_lo hz_hi

/-- Equivalence with the Cauchy–Saalschütz integral representation: for every non-integer $z > 0$
and $n = \lfloor z \rfloor$,
$\Gamma(-z) = \int_0^\infty (e^{-x} - e_n(-x)) / x^{z + 1} \, dx$. -/
theorem Gamma_neg_eq_integral_cauchySaalschutz {z : ℝ} {n : ℤ} (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) (hn : n = ⌊z⌋) :
    Real.Gamma (-z) =
      ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) - Ring.truncExpPoly n (-x)) / x ^ (z + 1) := by
  subst hn
  rw [Gamma_neg_eq_neg_one_div_mul_integral_regExp hz_pos hz_int rfl]
  exact (integral_exp_neg_sub_truncExpPoly_int_div_rpow_add_one (Int.floor_nonneg.mpr hz_pos.le)
    (lt_of_le_of_ne (Int.floor_le z) (hz_int ⌊z⌋).symm) (Int.lt_floor_add_one z)).symm

end Real

/-! ### Multi-band concrete evaluations at $z = 5 / 2$ ($n = 2$) -/

private lemma five_halves_not_int : ∀ m : ℤ, (5 / 2 : ℝ) ≠ m := by
  intro m hm
  have h2 : (5 : ℝ) = 2 * (m : ℝ) := by linarith
  have h2z : (5 : ℤ) = 2 * m := by exact_mod_cast h2
  omega

private lemma two_eq_floor_five_halves : (2 : ℤ) = ⌊(5 / 2 : ℝ)⌋ :=
  (Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩).symm

private lemma inv_Gamma_five_halves_eq :
    (Real.Gamma (5 / 2))⁻¹ = 4 / (3 * Real.sqrt Real.pi) := by
  have h52 : (5 / 2 : ℝ) = 3 / 2 + 1 := by norm_num
  have h32 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [h52, Real.Gamma_add_one (by norm_num), h32, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  field_simp
  ring

namespace Real

/-- Concrete evaluation in the strip $z = 5 / 2 \in (2, 3)$ ($n = \lfloor 5 / 2 \rfloor = 2$,
with non-constant degree-$1$ Taylor subtraction $e_1(-x) = 1 - x$):
$(\sin(\pi \cdot 5 / 2) / \pi) \int_0^\infty (e^{-x} - (1 - x)) / x^{5 / 2} \, dx =
  4 / (3 \sqrt{\pi})$. -/
theorem integral_regRecipGamma_five_halves :
    Real.sin (Real.pi * (5 / 2)) / Real.pi *
      (∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) - (1 - x)) / x ^ (5 / 2 : ℝ)) =
      4 / (3 * Real.sqrt Real.pi) := by
  have hcongr :
      (∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) - (1 - x)) / x ^ (5 / 2 : ℝ)) =
        ∫ x in Set.Ioi (0 : ℝ),
          (Real.exp (-x) - Ring.truncExpPoly ((2 : ℤ) - 1) (-x)) / x ^ (5 / 2 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [show (2 : ℤ) - 1 = 1 by rfl, Ring.truncExpPoly_one, ← sub_eq_add_neg]
  rw [hcongr,
    ← inv_Gamma_eq_sin_mul_integral_regExp (by norm_num) five_halves_not_int
      two_eq_floor_five_halves,
    inv_Gamma_five_halves_eq]

/-- Concrete Cauchy–Saalschütz evaluation at $z = 5 / 2$ ($n = \lfloor 5 / 2 \rfloor = 2$,
subtracting the quadratic Taylor polynomial $e_2(-x) = 1 - x + x^2 / 2$):
$\int_0^\infty (e^{-x} - e_2(-x)) / x^{7 / 2} \, dx = -8 \sqrt{\pi} / 15$. -/
theorem integral_cauchySaalschutz_five_halves :
    (∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) - Ring.truncExpPoly 2 (-x)) / x ^ (7 / 2 : ℝ)) =
      -8 * Real.sqrt Real.pi / 15 := by
  have h72 : (7 / 2 : ℝ) = 5 / 2 + 1 := by norm_num
  rw [h72, ← Gamma_neg_eq_integral_cauchySaalschutz (by norm_num) five_halves_not_int
    two_eq_floor_five_halves]
  have h1 : Real.Gamma (-(5 / 2 : ℝ) + 1) = -(5 / 2 : ℝ) * Real.Gamma (-(5 / 2 : ℝ)) :=
    Real.Gamma_add_one (by norm_num)
  have h2 : Real.Gamma (-(3 / 2 : ℝ) + 1) = -(3 / 2 : ℝ) * Real.Gamma (-(3 / 2 : ℝ)) :=
    Real.Gamma_add_one (by norm_num)
  have h3 : Real.Gamma (-(1 / 2 : ℝ) + 1) = -(1 / 2 : ℝ) * Real.Gamma (-(1 / 2 : ℝ)) :=
    Real.Gamma_add_one (by norm_num)
  norm_num at h1 h2 h3
  rw [Real.Gamma_one_half_eq] at h3
  linarith

end Real

namespace Complex

/-- Concrete regularized Hankel contour evaluation at $z = 5 / 2$, $n = 2$, angle
$\delta = 3 \pi / 4 \in (\pi / 2, \pi)$, and loop radius $\kappa = 1$:
$(2 \pi i)^{-1} \int_{\Gamma_{3 \pi / 4, 1}} (e^\tau - e_1(\tau)) / \tau^{5 / 2} \, d\tau =
  4 / (3 \sqrt{\pi})$. -/
theorem hankelContourIntegral_regHankelKernel_five_halves :
    (2 * Real.pi * Complex.I)⁻¹ *
      Complex.hankelContourIntegral (3 * Real.pi / 4) 1
        (Complex.regHankelKernel 2 ((5 / 2 : ℝ) : ℂ)) =
      ((4 / (3 * Real.sqrt Real.pi) : ℝ) : ℂ) := by
  have hδ : 3 * Real.pi / 4 ∈ Set.Ioo (Real.pi / 2) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [hankelContourIntegral_regHankelKernel_eq_inv_Gamma hδ zero_lt_one (by norm_num)
    five_halves_not_int two_eq_floor_five_halves, ← Complex.ofReal_inv, inv_Gamma_five_halves_eq]

end Complex

/-! ### Laplace transform pair and regularized Hankel inverse Laplace transform -/

namespace Real

/-- Forward Laplace transform integrability for real powers: for $k > -1$ and $s > 0$,
$t \mapsto t^k e^{-s t}$ is Bochner integrable on $(0, \infty)$. -/
theorem integrableOn_rpow_mul_exp_neg_mul {k s : ℝ} (hk : -1 < k) (hs : 0 < s) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-s * t)) (Set.Ioi 0) := by
  have hk1 : 0 < k + 1 := by linarith
  have h1 := (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u) * u ^ k) 0 hs).mpr
    (by simpa [mul_zero, add_sub_cancel_right] using Real.GammaIntegral_convergent hk1)
  refine IntegrableOn.congr_fun (h1.const_mul ((s ^ k)⁻¹)) (fun t (ht : 0 < t) ↦ ?_)
    measurableSet_Ioi
  rw [Real.mul_rpow hs.le ht.le, neg_mul]
  have hs_ne : s ^ k ≠ 0 := (Real.rpow_pos_of_pos hs k).ne'
  field_simp

/-- Forward Laplace transform of $t^k$: for $k > -1$ and $s > 0$,
$\int_0^\infty t^k e^{-s t} \, dt = \Gamma(k + 1) / s^{k + 1}$. -/
theorem integral_rpow_mul_exp_neg_mul {k s : ℝ} (hk : -1 < k) (hs : 0 < s) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-s * t)) = Real.Gamma (k + 1) / s ^ (k + 1) := by
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := k) (b := s)
    zero_lt_one hk hs
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-s * t)) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-s * t ^ (1 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Real.rpow_one]
  rw [hcongr, h, div_one, div_one, div_one, mul_one, Real.rpow_neg hs.le, inv_mul_eq_div]

end Real

namespace Complex

open _root_.Complex

private lemma ofReal_mul_cpow_of_pos {t : ℝ} (ht : 0 < t) {s : ℂ} (hs : s ≠ 0) (w : ℂ) :
    ((t : ℂ) * s) ^ w = (t : ℂ) ^ w * s ^ w := by
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hlog : Complex.log ((t : ℂ) * s) = (Real.log t : ℂ) + Complex.log s := by
    apply Complex.ext
    · simp only [Complex.log_re, norm_mul, Complex.norm_of_nonneg ht.le, add_re, ofReal_re]
      exact Real.log_mul ht.ne' (norm_ne_zero_iff.mpr hs)
    · simp only [Complex.log_im, add_im, ofReal_im, zero_add]
      exact Complex.arg_real_mul s ht
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ht_ne hs), Complex.cpow_def_of_ne_zero ht_ne,
    Complex.cpow_def_of_ne_zero hs, ← ofReal_log ht.le, hlog, add_mul, Complex.exp_add]

private lemma isHankelContourIntegrable_comp_ofReal_mul {δ κ t : ℝ} (ht : 0 < t)
    {F : ℂ → ℂ} (hF : IsHankelContourIntegrable δ (t * κ) F) :
    IsHankelContourIntegrable δ κ (fun s ↦ F ((t : ℂ) * s)) := by
  rw [isHankelContourIntegrable_iff] at hF ⊢
  have hray_scale : ∀ (φ : ℝ) (c : ℂ),
      IntegrableOn (fun u ↦ c • F (hankelRayPoint φ u)) (Set.Ici (t * κ)) →
      IntegrableOn (fun r ↦ c • F ((t : ℂ) * hankelRayPoint φ r)) (Set.Ici κ) := by
    intro φ c hint
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (IntegrableOn.congr_fun
      ((integrableOn_Ioi_comp_mul_left_iff (fun u ↦ c • F (hankelRayPoint φ u)) κ ht).mpr
        (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hint))
      (fun _ _ ↦ by rw [hankelRayPoint_def, hankelRayPoint_def, ofReal_mul, mul_assoc])
      measurableSet_Ioi)
  refine ⟨hray_scale (-δ) (-hankelRayTangent (-δ)) hF.1, ?_,
    hray_scale δ (hankelRayTangent δ) hF.2.2⟩
  refine IntegrableOn.congr_fun (hF.2.1.const_mul (t : ℂ)⁻¹) (fun _ _ ↦ ?_) measurableSet_Icc
  dsimp only [smul_eq_mul]
  rw [hankelArcPoint_def, hankelArcPoint_def, hankelArcTangent_def, hankelArcTangent_def,
    ofReal_mul]
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  field_simp

private lemma hankelContourIntegral_comp_ofReal_mul {δ κ t : ℝ} (ht : 0 < t) (F : ℂ → ℂ) :
    hankelContourIntegral δ κ (fun s ↦ F ((t : ℂ) * s)) =
      (t : ℂ)⁻¹ * hankelContourIntegral δ (t * κ) F := by
  have hray_eq : ∀ (φ : ℝ) (c : ℂ),
      (∫ r in Set.Ici κ, c • F ((t : ℂ) * hankelRayPoint φ r)) =
        (t : ℂ)⁻¹ * (∫ u in Set.Ici (t * κ), c • F (hankelRayPoint φ u)) := by
    intro φ c
    rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi,
      setIntegral_congr_fun measurableSet_Ioi
        (g := fun r ↦ c • F (hankelRayPoint φ (t * r)))
        fun r _ ↦ by
          dsimp only; rw [hankelRayPoint_def, hankelRayPoint_def, ofReal_mul, mul_assoc],
      integral_comp_mul_left_Ioi (fun u ↦ c • F (hankelRayPoint φ u)) κ ht,
      Complex.real_smul, ofReal_inv]
  have harc_eq :
      (∫ φ in Set.Icc (-δ) δ,
          hankelArcTangent κ φ • F ((t : ℂ) * hankelArcPoint κ φ)) =
        (t : ℂ)⁻¹ * (∫ φ in Set.Icc (-δ) δ,
          hankelArcTangent (t * κ) φ • F (hankelArcPoint (t * κ) φ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ ?_
    dsimp only [smul_eq_mul]
    rw [hankelArcPoint_def, hankelArcPoint_def, hankelArcTangent_def, hankelArcTangent_def,
      ofReal_mul]
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    field_simp
  rw [hankelContourIntegral_def, hankelContourIntegral_def,
    hray_eq (-δ) (-hankelRayTangent (-δ)), harc_eq, hray_eq δ (hankelRayTangent δ)]
  ring

private lemma invLaplace_pow_eq_smul_regHankelKernel {k t : ℝ} (ht : 0 < t) {s : ℂ}
    (hs : s ≠ 0) :
    ((Real.Gamma (k + 1) : ℂ) * (t : ℂ) ^ ((k + 1 : ℝ) : ℂ)) *
        regHankelKernel (⌊k⌋ + 1) ((k + 1 : ℝ) : ℂ) ((t : ℂ) * s) =
      (Real.Gamma (k + 1) : ℂ) *
        (Complex.exp ((t : ℂ) * s) - Ring.truncExpPoly ⌊k⌋ ((t : ℂ) * s)) /
        s ^ ((k + 1 : ℝ) : ℂ) := by
  rw [regHankelKernel_def, add_sub_cancel_right, ofReal_mul_cpow_of_pos ht hs]
  have htw_ne : (t : ℂ) ^ ((k + 1 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne')]; exact Complex.exp_ne_zero _
  field_simp

/-- Integrability of the regularized Hankel inverse Laplace kernel for $t^k$: for
$\delta \in (\pi / 2, \pi)$, $\kappa > 0$, non-integer $k > 0$, and $t > 0$,
$s \mapsto \Gamma(k + 1) (e^{t s} - e_{\lfloor k \rfloor}(t s)) / s^{k + 1}$ is Bochner
integrable along $\Gamma_{\delta, \kappa}$. -/
theorem isHankelContourIntegrable_invLaplace_pow {δ κ k t : ℝ}
    (hδ : δ ∈ Set.Ioo (Real.pi / 2) Real.pi) (hκ : 0 < κ) (hk_pos : 0 < k)
    (hk_int : ∀ m : ℤ, k ≠ m) (ht : 0 < t) :
    IsHankelContourIntegrable δ κ
      (fun s ↦ (Real.Gamma (k + 1) : ℂ) *
        (Complex.exp ((t : ℂ) * s) - Ring.truncExpPoly ⌊k⌋ ((t : ℂ) * s)) /
        s ^ ((k + 1 : ℝ) : ℂ)) := by
  have hk1_int : ∀ m : ℤ, k + 1 ≠ m := fun m hm ↦ hk_int (m - 1) (by push_cast; linarith)
  have hreg := isHankelContourIntegrable_regHankelKernel hδ (mul_pos ht hκ) (by linarith) hk1_int
    (Int.floor_add_one k).symm
  exact isHankelContourIntegrable_congr_ne_zero hκ
    (fun _ hs ↦ invLaplace_pow_eq_smul_regHankelKernel ht hs)
    (isHankelContourIntegrable_smul
      ((Real.Gamma (k + 1) : ℂ) * (t : ℂ) ^ ((k + 1 : ℝ) : ℂ))
      (isHankelContourIntegrable_comp_ofReal_mul ht hreg))

/-- Regularized Hankel inverse Laplace transform of $\Gamma(k + 1) / s^{k + 1}$: for
$\delta \in (\pi / 2, \pi)$, $\kappa > 0$, non-integer $k > 0$, and $t > 0$,
$(2 \pi i)^{-1} \int_{\Gamma_{\delta, \kappa}} \Gamma(k + 1)
(e^{t s} - e_{\lfloor k \rfloor}(t s)) / s^{k + 1} \, ds = t^k$. -/
theorem hankelContourIntegral_invLaplace_pow {δ κ k t : ℝ}
    (hδ : δ ∈ Set.Ioo (Real.pi / 2) Real.pi) (hκ : 0 < κ) (hk_pos : 0 < k)
    (hk_int : ∀ m : ℤ, k ≠ m) (ht : 0 < t) :
    (2 * Real.pi * Complex.I)⁻¹ *
      hankelContourIntegral δ κ
        (fun s ↦ (Real.Gamma (k + 1) : ℂ) *
          (Complex.exp ((t : ℂ) * s) - Ring.truncExpPoly ⌊k⌋ ((t : ℂ) * s)) /
          s ^ ((k + 1 : ℝ) : ℂ)) = ((t ^ k : ℝ) : ℂ) := by
  have hk1_pos : 0 < k + 1 := by linarith
  have hk1_int : ∀ m : ℤ, k + 1 ≠ m := fun m hm ↦ hk_int (m - 1) (by push_cast; linarith)
  let c : ℂ := (Real.Gamma (k + 1) : ℂ) * (t : ℂ) ^ ((k + 1 : ℝ) : ℂ)
  rw [hankelContourIntegral_congr_ne_zero hκ
      (F₂ := fun s ↦ c • regHankelKernel (⌊k⌋ + 1) ((k + 1 : ℝ) : ℂ) ((t : ℂ) * s))
      fun _ hs ↦ (invLaplace_pow_eq_smul_regHankelKernel ht hs).symm,
    hankelContourIntegral_smul, smul_eq_mul, hankelContourIntegral_comp_ofReal_mul ht,
    show (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (c * ((t : ℂ)⁻¹ * hankelContourIntegral δ (t * κ)
        (regHankelKernel (⌊k⌋ + 1) ((k + 1 : ℝ) : ℂ)))) =
      c * (t : ℂ)⁻¹ * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        hankelContourIntegral δ (t * κ)
          (regHankelKernel (⌊k⌋ + 1) ((k + 1 : ℝ) : ℂ))) by ring,
    hankelContourIntegral_regHankelKernel_eq_inv_Gamma hδ (mul_pos ht hκ) hk1_pos hk1_int
      (Int.floor_add_one k).symm]
  dsimp only [c]
  have hG_ne : (Real.Gamma (k + 1) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hk1_pos).ne'
  have ht_pow : (t : ℂ) ^ ((k + 1 : ℝ) : ℂ) * (t : ℂ)⁻¹ = ((t ^ k : ℝ) : ℂ) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'),
      ofReal_cpow ht.le k]
    congr 1; push_cast; ring
  rw [show (Real.Gamma (k + 1) : ℂ) * (t : ℂ) ^ ((k + 1 : ℝ) : ℂ) * (t : ℂ)⁻¹ *
      (Real.Gamma (k + 1) : ℂ)⁻¹ =
      ((Real.Gamma (k + 1) : ℂ) * (Real.Gamma (k + 1) : ℂ)⁻¹) *
      ((t : ℂ) ^ ((k + 1 : ℝ) : ℂ) * (t : ℂ)⁻¹) by ring,
    mul_inv_cancel₀ hG_ne, one_mul, ht_pow]

/-- Integer-boundary sharpness witness for the regularized Hankel inverse Laplace formula: at
$k = 1$, $t = 1$ ($\lfloor 1 \rfloor = 1$), the kernel
$s \mapsto \Gamma(2) (e^s - e_1(s)) / s^2$ fails to be Hankel-contour integrable along
$\Gamma_{2 \pi / 3, 2}$ because the top polynomial term leaves a non-integrable $-1 / s$ tail
along the infinite rays. -/
theorem not_isHankelContourIntegrable_invLaplace_pow_one :
    ¬ IsHankelContourIntegrable (2 * Real.pi / 3) 2
      (fun s : ℂ ↦ (Real.Gamma ((1 : ℝ) + 1) : ℂ) *
        (Complex.exp ((1 : ℂ) * s) - Ring.truncExpPoly ⌊(1 : ℝ)⌋ ((1 : ℂ) * s)) /
        s ^ (((1 : ℝ) + 1 : ℝ) : ℂ)) := by
  intro hint
  have hδ : (2 * Real.pi / 3 : ℝ) ∈ Set.Ioo (Real.pi / 2) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hexp := (isHankelContourIntegrable_iff _ _ _).mp
    (isHankelContourIntegrable_exp_div_cpow (κ := 2) hδ (by norm_num) (2 : ℂ))
  have hpow := (isHankelContourIntegrable_iff _ _ _).mp
    (isHankelContourIntegrable_cpow_of_re_lt_neg_one (κ := 2)
      (by linarith [Real.pi_pos]) hδ.2 (by norm_num) (w := (-2 : ℂ)) (by simp))
  have hhi := ((isHankelContourIntegrable_iff _ _ _).mp hint).2.2
  have hsub := ((hexp.2.2.sub hpow.2.2).sub hhi).norm
  have hinv : MeasureTheory.IntegrableOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (Set.Ioi 2) := by
    refine (MeasureTheory.IntegrableOn.mono_set hsub Set.Ioi_subset_Ici_self).congr_fun
      (fun r (hr : 2 < r) ↦ ?_) measurableSet_Ioi
    have hr0 : 0 < r := by linarith
    have hG2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    let z := hankelRayPoint (2 * Real.pi / 3) r
    have hpt :
        hankelRayTangent (2 * Real.pi / 3) • (Complex.exp z / z ^ (2 : ℂ)) -
          hankelRayTangent (2 * Real.pi / 3) • z ^ (-2 : ℂ) -
          hankelRayTangent (2 * Real.pi / 3) •
            ((Real.Gamma ((1 : ℝ) + 1) : ℂ) *
              (Complex.exp ((1 : ℂ) * z) - Ring.truncExpPoly ⌊(1 : ℝ)⌋ ((1 : ℂ) * z)) /
              z ^ (((1 : ℝ) + 1 : ℝ) : ℂ)) = ((r⁻¹ : ℝ) : ℂ) := by
      rw [Int.floor_one, hG2, Ring.truncExpPoly_one, Complex.cpow_neg,
        show (((1 : ℝ) + 1 : ℝ) : ℂ) = (2 : ℂ) by norm_num]
      simp only [Complex.ofReal_one, one_mul, smul_eq_mul, Complex.cpow_ofNat]
      dsimp only [z]
      rw [hankelRayPoint_def, hankelRayTangent_def, Complex.ofReal_inv]
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      have hexp_ne : Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) ≠ 0 :=
        Complex.exp_ne_zero _
      field_simp [hrc, hexp_ne]; ring
    dsimp only [Pi.sub_apply]
    rw [hpt, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), Real.rpow_neg_one]
  have hlt : (-1 : ℝ) < -1 := (integrableOn_Ioi_rpow_iff (by norm_num)).mp hinv
  linarith

end Complex

end Papers.arxiv_1810_11720
