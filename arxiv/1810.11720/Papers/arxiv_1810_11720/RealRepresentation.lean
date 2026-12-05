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

public import Papers.arxiv_1810_11720.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Real and Negative-Axis Regularized Representations of the Reciprocal Gamma Function

This module formalizes the real and negative-axis regularized integral representations of the
reciprocal Gamma function $1 / \Gamma(z)$ and their power and logarithmic changes of variables
from Section 3 of Dimiter Prodanov, *Regularized integral representations of the reciprocal
$\Gamma$ function* (`arXiv:1810.11720v1`).

## Main declarations

- **Integration-by-parts recurrence on $(0, \infty)$**:
  - `Papers.arxiv_1810_11720.Real.integral_exp_neg_sub_truncExpPoly_div_rpow_add_one`,
    `Papers.arxiv_1810_11720.Real.integral_exp_neg_sub_truncExpPoly_int_div_rpow_add_one`: for
    $n \ge 0$ and $w \in (n, n + 1)$,
    $\int_0^\infty (e^{-x} - e_n(-x)) / x^{w + 1} \, dx =
      -(1 / w) \int_0^\infty (e^{-x} - e_{n - 1}(-x)) / x^w \, dx$.
- **Real and negative-axis reciprocal Gamma representations**:
  - `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_sin_mul_integral_regExp`,
    `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_sin_mul_integral_floor`: for non-integer $z > 0$
    and $n = \lfloor z \rfloor$,
    $\Gamma(z)^{-1} = (\sin(\pi z) / \pi) \int_0^\infty (e^{-x} - e_{n - 1}(-x)) / x^z \, dx$.
  - `Papers.arxiv_1810_11720.Complex.integral_Iio_exp_sub_truncExpPoly_div_cpow`: exact evaluation
    of the principal-branch negative-axis integral
    $(1 / \pi) \int_{-\infty}^0 (e^x - e_{n - 1}(x)) / x^z \, dx =
      \Gamma(z)^{-1} (\cot(\pi z) - i)$.
  - `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_neg_im_integral_Iio_regExp`,
    `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_im_integral_Iio_lowerBranch_regExp`,
    `Papers.arxiv_1810_11720.Real.im_integral_Iio_regExp_one_half_ne_inv_Gamma`: principal-branch
    $-\mathrm{Im}$ representation, lower-lip ($\arg x = -\pi$) $+\mathrm{Im}$ representation, and
    $z = 1 / 2$ principal-branch sign benchmark.
- **Power change of variables $x = u^{1 / z}$ on $(0, \infty)$**:
  - `Papers.arxiv_1810_11720.Real.integrableOn_rpow_subst_regRecipGamma`,
    `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_sin_div_mul_integral_rpow_subst`: Bochner
    integrability and reciprocal Gamma identity under $x = u^{1 / z}$.
- **Modified Euler integral of the second kind on $(0, 1)$**:
  - `Papers.arxiv_1810_11720.Real.integrableOn_modifiedEuler_Ioo`,
    `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_sin_mul_integral_modifiedEuler`: real logarithmic
    representation on $(0, 1)$ in terms of $\log(1 / u)^z$.
  - `Papers.arxiv_1810_11720.Complex.integrableOn_modifiedEuler_cpow_Ioo`,
    `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_neg_im_integral_modifiedEuler_cpow`,
    `Papers.arxiv_1810_11720.Complex.integral_modifiedEuler_cpow_one_half_ne_inv_Gamma`,
    `Papers.arxiv_1810_11720.Real.not_integrableOn_modifiedEuler_one`: principal-branch complex
    logarithmic representation on $(0, 1)$ together with the $z = 1 / 2$ complex-value and $z = 1$
    non-integrability benchmarks.

## Source correspondence

- `gammarep.tex` (`arXiv:1810.11720v1`):
  - Section 3 (integration-by-parts step, lines 317–322, and Remark 1 Cauchy–Saalschütz
    equivalence, lines 494–502):
    `Papers.arxiv_1810_11720.Real.integral_exp_neg_sub_truncExpPoly_div_rpow_add_one`,
    `Papers.arxiv_1810_11720.Real.integral_exp_neg_sub_truncExpPoly_int_div_rpow_add_one`.
  - Section 3, Theorem 1 (lines 266–274):
    `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_sin_mul_integral_regExp`,
    `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_sin_mul_integral_floor`,
    `Papers.arxiv_1810_11720.Complex.integral_Iio_exp_sub_truncExpPoly_div_cpow`,
    `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_neg_im_integral_Iio_regExp`,
    `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_im_integral_Iio_lowerBranch_regExp`,
    `Papers.arxiv_1810_11720.Real.im_integral_Iio_regExp_one_half_ne_inv_Gamma`.
  - Section 3, Corollary 1 (power substitution $x = u^{1/z}$, lines 350–355):
    `Papers.arxiv_1810_11720.Real.integrableOn_rpow_subst_regRecipGamma`,
    `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_sin_div_mul_integral_rpow_subst`.
  - Section 3, Corollary 2 (modified Euler integral of the second kind, lines 364–369):
    `Papers.arxiv_1810_11720.Real.integrableOn_modifiedEuler_Ioo`,
    `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_sin_mul_integral_modifiedEuler`,
    `Papers.arxiv_1810_11720.Complex.integrableOn_modifiedEuler_cpow_Ioo`,
    `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_neg_im_integral_modifiedEuler_cpow`,
    `Papers.arxiv_1810_11720.Complex.integral_modifiedEuler_cpow_one_half_ne_inv_Gamma`,
    `Papers.arxiv_1810_11720.Real.not_integrableOn_modifiedEuler_one`.

See `README.md` (`## Formalization Notes`) for details on the principal-branch sign in Theorem 1,
the omitted imaginary-part projection in the first expression of Corollary 2, and the standing
Section 3 hypotheses.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_1810_11720

/-! ### Integration-by-parts recurrence on $(0, \infty)$ -/

namespace Real

/-- Integration-by-parts step on $(0, \infty)$ for the regularized exponential remainder with
natural truncation degree $m \in \mathbb{N}$: for every $w \in (m, m + 1)$,
$\int_0^\infty (e^{-x} - e_m(-x)) / x^{w + 1} \, dx =
  -(1 / w) \int_0^\infty (e^{-x} - e_{m - 1}(-x)) / x^w \, dx$. -/
theorem integral_exp_neg_sub_truncExpPoly_div_rpow_add_one {m : ℕ} {w : ℝ}
    (hw_lo : (m : ℝ) < w) (hw_hi : w < (m : ℝ) + 1) :
    (∫ x in Set.Ioi (0 : ℝ),
      (Real.exp (-x) - Ring.truncExpPoly (m : ℤ) (-x)) / x ^ (w + 1)) =
      -(1 / w) * ∫ x in Set.Ioi (0 : ℝ),
        (Real.exp (-x) - Ring.truncExpPoly ((m : ℤ) - 1) (-x)) / x ^ w := by
  have hw_pos : 0 < w := lt_of_le_of_lt (Nat.cast_nonneg m) hw_lo
  have hw_ne : w ≠ 0 := hw_pos.ne'
  let u : ℝ → ℝ := fun x ↦ Real.exp (-x) - Ring.truncExpPoly (m : ℤ) (-x)
  let u' : ℝ → ℝ := fun x ↦ -(Real.exp (-x) - Ring.truncExpPoly ((m : ℤ) - 1) (-x))
  let v : ℝ → ℝ := fun x ↦ -(1 / w) / x ^ w
  let v' : ℝ → ℝ := fun x ↦ (x ^ (w + 1))⁻¹
  have hu : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' x) x := fun x _ ↦
    Real.hasDerivAt_exp_neg_sub_truncExpPoly_neg (m : ℤ) x
  have hv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' x) x := by
    intro x (hx : 0 < x)
    have hfun : v =ᶠ[nhds x] fun t : ℝ ↦ -(1 / w) * t ^ (-w) := by
      filter_upwards [lt_mem_nhds hx] with t ht
      simp only [v, Real.rpow_neg ht.le, div_eq_mul_inv]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hfun
    have hd := (Real.hasDerivAt_rpow_const (p := -w) (Or.inl hx.ne')).const_mul (-(1 / w))
    refine hd.congr_deriv ?_
    have hexp : -w - 1 = -(w + 1) := by ring
    dsimp only [v']
    rw [hexp, Real.rpow_neg hx.le]
    field_simp
  have huv'_eq :
      ∀ x ∈ Set.Ioi (0 : ℝ),
        u x * v' x = (Real.exp (-x) - Ring.truncExpPoly (m : ℤ) (-x)) / x ^ (w + 1) := by
    intro x _
    simp [u, v', div_eq_mul_inv]
  have hu'v_eq :
      ∀ x ∈ Set.Ioi (0 : ℝ),
        u' x * v x =
          (1 / w) * ((Real.exp (-x) - Ring.truncExpPoly ((m : ℤ) - 1) (-x)) / x ^ w) := by
    intro x _
    simp only [u', v]
    ring
  have huv_eq :
      ∀ x ∈ Set.Ioi (0 : ℝ),
        (u * v) x = -(1 / w) * ((Real.exp (-x) - Ring.truncExpPoly (m : ℤ) (-x)) / x ^ w) := by
    intro x _
    simp only [Pi.mul_apply, u, v]
    ring
  have huv' : IntegrableOn (u * v') (Set.Ioi 0) := by
    have hm1 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    have hint := Real.integrableOn_exp_neg_sub_truncExpPoly_div_rpow
      (n := ((m + 1 : ℕ) : ℤ)) (z := w + 1) (by omega)
      (by push_cast; linarith) (by push_cast; linarith)
    rw [hm1] at hint
    exact hint.congr_fun (fun x hx ↦ (huv'_eq x hx).symm) measurableSet_Ioi
  have hu'v : IntegrableOn (u' * v) (Set.Ioi 0) := by
    have hint :
        IntegrableOn
          (fun x : ℝ ↦
            (1 / w) * ((Real.exp (-x) - Ring.truncExpPoly ((m : ℤ) - 1) (-x)) / x ^ w))
          (Set.Ioi 0) :=
      (Real.integrableOn_exp_neg_sub_truncExpPoly_div_rpow
        (n := (m : ℤ)) (z := w) (Nat.cast_nonneg m) hw_lo hw_hi).const_mul (1 / w)
    exact hint.congr_fun (fun x hx ↦ (hu'v_eq x hx).symm) measurableSet_Ioi
  have h_zero : Filter.Tendsto (u * v) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have ht :
        Filter.Tendsto
          (fun x : ℝ ↦ -(1 / w) * ((Real.exp (-x) - Ring.truncExpPoly (m : ℤ) (-x)) / x ^ w))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (Real.tendsto_exp_neg_sub_truncExpPoly_div_rpow_zero hw_hi).const_mul (-(1 / w))
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (huv_eq x hx).symm
  have h_infty : Filter.Tendsto (u * v) Filter.atTop (nhds 0) := by
    have ht :
        Filter.Tendsto
          (fun x : ℝ ↦ -(1 / w) * ((Real.exp (-x) - Ring.truncExpPoly (m : ℤ) (-x)) / x ^ w))
          Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_neg_sub_truncExpPoly_div_rpow_atTop hw_lo).const_mul (-(1 / w))
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (huv_eq x hx).symm
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
  have h1 :
      (∫ x in Set.Ioi (0 : ℝ), u x * v' x) =
        ∫ x in Set.Ioi (0 : ℝ),
          (Real.exp (-x) - Ring.truncExpPoly (m : ℤ) (-x)) / x ^ (w + 1) :=
    setIntegral_congr_fun measurableSet_Ioi huv'_eq
  have h2 :
      (∫ x in Set.Ioi (0 : ℝ), u' x * v x) =
        (1 / w) * ∫ x in Set.Ioi (0 : ℝ),
          (Real.exp (-x) - Ring.truncExpPoly ((m : ℤ) - 1) (-x)) / x ^ w := by
    rw [setIntegral_congr_fun measurableSet_Ioi hu'v_eq, integral_const_mul]
  rw [h1, h2, sub_self, zero_sub, ← neg_mul] at hibp
  exact hibp

/-- Integration-by-parts step on $(0, \infty)$ for integer truncation degree $n \ge 0$: for every
$w \in (n, n + 1)$,
$\int_0^\infty (e^{-x} - e_n(-x)) / x^{w + 1} \, dx =
  -(1 / w) \int_0^\infty (e^{-x} - e_{n - 1}(-x)) / x^w \, dx$. -/
theorem integral_exp_neg_sub_truncExpPoly_int_div_rpow_add_one {n : ℤ} {w : ℝ}
    (hn : 0 ≤ n) (hw_lo : (n : ℝ) < w) (hw_hi : w < (n : ℝ) + 1) :
    (∫ x in Set.Ioi (0 : ℝ),
      (Real.exp (-x) - Ring.truncExpPoly n (-x)) / x ^ (w + 1)) =
      -(1 / w) * ∫ x in Set.Ioi (0 : ℝ),
        (Real.exp (-x) - Ring.truncExpPoly (n - 1) (-x)) / x ^ w := by
  lift n to ℕ using hn
  push_cast at hw_lo hw_hi
  exact integral_exp_neg_sub_truncExpPoly_div_rpow_add_one hw_lo hw_hi

/-! ### Real reciprocal Gamma representation on $(0, \infty)$ -/

private lemma inv_Gamma_add_natCast_eq_sin_mul_integral {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (k : ℕ) :
    (Real.Gamma (u + (k : ℝ)))⁻¹ =
      Real.sin (Real.pi * (u + (k : ℝ))) / Real.pi *
        ∫ x in Set.Ioi (0 : ℝ),
          (Real.exp (-x) - Ring.truncExpPoly ((k : ℤ) - 1) (-x)) / x ^ (u + (k : ℝ)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, zero_sub, Ring.truncExpPoly_neg_one, sub_zero]
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    have hint :
        (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) / x ^ u) = Real.Gamma (1 - u) := by
      rw [Real.Gamma_eq_integral h1u]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      have hexp : 1 - u - 1 = -u := by ring
      rw [hexp, Real.rpow_neg hx.le, div_eq_mul_inv]
    rw [hint]
    have hrefl := Real.Gamma_mul_Gamma_one_sub u
    have hsin_pos : 0 < Real.sin (Real.pi * u) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu0)
        (by nlinarith [Real.pi_pos])
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsin_ne : Real.sin (Real.pi * u) ≠ 0 := hsin_pos.ne'
    refine inv_eq_of_mul_eq_one_right ?_
    calc
      Real.Gamma u * (Real.sin (Real.pi * u) / Real.pi * Real.Gamma (1 - u)) =
          (Real.sin (Real.pi * u) / Real.pi) * (Real.Gamma u * Real.Gamma (1 - u)) := by ring
      _ = (Real.sin (Real.pi * u) / Real.pi) * (Real.pi / Real.sin (Real.pi * u)) := by
        rw [hrefl]
      _ = 1 := by field_simp
  | succ k ih =>
    let w : ℝ := u + (k : ℝ)
    have hw_lo : (k : ℝ) < w := by dsimp [w]; linarith
    have hw_hi : w < (k : ℝ) + 1 := by dsimp [w]; linarith
    have hw_pos : 0 < w := lt_of_le_of_lt (Nat.cast_nonneg k) hw_lo
    have hcast_z : u + ((k + 1 : ℕ) : ℝ) = w + 1 := by
      dsimp [w]
      push_cast
      ring
    have hcast_k : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
    rw [hcast_z, hcast_k, Real.Gamma_add_one hw_pos.ne', mul_inv,
      integral_exp_neg_sub_truncExpPoly_div_rpow_add_one hw_lo hw_hi]
    have hsin : Real.sin (Real.pi * (w + 1)) = -Real.sin (Real.pi * w) := by
      have hmul : Real.pi * (w + 1) = Real.pi * w + Real.pi := by ring
      rw [hmul, Real.sin_add_pi]
    have ih' :
        (Real.Gamma w)⁻¹ =
          Real.sin (Real.pi * w) / Real.pi *
            ∫ x in Set.Ioi (0 : ℝ),
              (Real.exp (-x) - Ring.truncExpPoly ((k : ℤ) - 1) (-x)) / x ^ w := ih
    rw [hsin, ih']
    ring

/-- Real regularized integral representation of the reciprocal Gamma function in terms of
$\lfloor z \rfloor$: for every non-integer $z > 0$,
$\Gamma(z)^{-1} =
  (\sin(\pi z) / \pi) \int_0^\infty (e^{-x} - e_{\lfloor z \rfloor - 1}(-x)) / x^z \, dx$. -/
theorem inv_Gamma_eq_sin_mul_integral_floor {z : ℝ} (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) :
    (Real.Gamma z)⁻¹ =
      Real.sin (Real.pi * z) / Real.pi *
        ∫ x in Set.Ioi (0 : ℝ),
          (Real.exp (-x) - Ring.truncExpPoly (⌊z⌋ - 1) (-x)) / x ^ z := by
  have hfloor_nonneg : 0 ≤ ⌊z⌋ := Int.floor_nonneg.mpr hz_pos.le
  have hfract_pos : 0 < Int.fract z := by
    refine lt_of_le_of_ne (Int.fract_nonneg z) fun h ↦ hz_int ⌊z⌋ ?_
    have hsub : z - (⌊z⌋ : ℝ) = 0 := h.symm
    linarith
  have hfract_lt : Int.fract z < 1 := Int.fract_lt_one z
  have hk_int : ((⌊z⌋.toNat : ℕ) : ℤ) = ⌊z⌋ := Int.toNat_of_nonneg hfloor_nonneg
  have hk_real : ((⌊z⌋.toNat : ℕ) : ℝ) = (⌊z⌋ : ℝ) := by exact_mod_cast hk_int
  have hz_eq : Int.fract z + ((⌊z⌋.toNat : ℕ) : ℝ) = z := by
    rw [hk_real, Int.fract_add_floor]
  have hmain := inv_Gamma_add_natCast_eq_sin_mul_integral hfract_pos hfract_lt ⌊z⌋.toNat
  rwa [hz_eq, hk_int] at hmain

/-- Real regularized integral representation of the reciprocal Gamma function: for every
non-integer $z > 0$ and $n = \lfloor z \rfloor$,
$\Gamma(z)^{-1} = (\sin(\pi z) / \pi) \int_0^\infty (e^{-x} - e_{n - 1}(-x)) / x^z \, dx$. -/
theorem inv_Gamma_eq_sin_mul_integral_regExp {z : ℝ} {n : ℤ} (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) (hn : n = ⌊z⌋) :
    (Real.Gamma z)⁻¹ =
      Real.sin (Real.pi * z) / Real.pi *
        ∫ x in Set.Ioi (0 : ℝ),
          (Real.exp (-x) - Ring.truncExpPoly (n - 1) (-x)) / x ^ z := by
  subst hn
  exact inv_Gamma_eq_sin_mul_integral_floor hz_pos hz_int

end Real

/-! ### Negative-axis complex representations and principal-branch sign benchmark -/

private lemma integral_Iio_zero_eq_integral_Ioi_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ x in Set.Iio (0 : ℝ), f x) = ∫ u in Set.Ioi (0 : ℝ), f (-u) := by
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding f (Set.Iio (0 : ℝ))
  have hpre : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext x
    simp
  rw [hpre] at hmp
  exact hmp.symm

namespace Complex

/-- Exact evaluation of the principal-branch complex regularized integral along $(-\infty, 0)$:
for every non-integer $z > 0$ and $n = \lfloor z \rfloor$,
$(1 / \pi) \int_{-\infty}^0 (e^x - e_{n - 1}(x)) / x^z \, dx =
  \Gamma(z)^{-1} (\cos(\pi z) / \sin(\pi z) - i)$. -/
theorem integral_Iio_exp_sub_truncExpPoly_div_cpow {z : ℝ} {n : ℤ} (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) (hn : n = ⌊z⌋) :
    (1 / (Real.pi : ℂ)) *
      (∫ x in Set.Iio (0 : ℝ),
        (Complex.exp x - Ring.truncExpPoly (n - 1) (x : ℂ)) / (x : ℂ) ^ (z : ℂ)) =
      ((Real.Gamma z)⁻¹ : ℂ) *
        ((Real.cos (Real.pi * z) / Real.sin (Real.pi * z) : ℝ) - Complex.I) := by
  rw [integral_Iio_zero_eq_integral_Ioi_neg]
  have hcongr :
      (∫ u in Set.Ioi (0 : ℝ),
        (Complex.exp ((-u : ℝ) : ℂ) - Ring.truncExpPoly (n - 1) ((-u : ℝ) : ℂ)) /
          ((-u : ℝ) : ℂ) ^ (z : ℂ)) =
        (∫ u in Set.Ioi (0 : ℝ),
          (((Real.exp (-u) - Ring.truncExpPoly (n - 1) (-u)) / u ^ z : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * Real.pi * (z : ℂ)))) :=
    setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦
      Complex.exp_neg_sub_truncExpPoly_div_cpow hu (n - 1) z
  rw [hcongr, integral_mul_const, integral_complex_ofReal]
  have hexp :
      Complex.exp (-(Complex.I * Real.pi * (z : ℂ))) =
        (Real.cos (Real.pi * z) : ℂ) - (Real.sin (Real.pi * z) : ℂ) * Complex.I := by
    have harg :
        -(Complex.I * Real.pi * (z : ℂ)) = ((-(Real.pi * z) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Complex.ofReal_neg]
    ring
  have hsin_ne_real : Real.sin (Real.pi * z) ≠ 0 := by
    intro hsin
    rw [mul_comm, Real.sin_eq_zero_iff] at hsin
    rcases hsin with ⟨m, hm⟩
    exact hz_int m (mul_right_cancel₀ Real.pi_ne_zero hm.symm)
  have hsin_ne : (Real.sin (Real.pi * z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne_real
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hreal := Real.inv_Gamma_eq_sin_mul_integral_regExp hz_pos hz_int hn
  rw [← Complex.ofReal_inv, hreal, hexp, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_div]
  field_simp

end Complex

namespace Real

/-- Repaired principal-branch negative-axis representation of the reciprocal Gamma function: for
every non-integer $z > 0$ and $n = \lfloor z \rfloor$,
$\Gamma(z)^{-1} = -\mathrm{Im}((1 / \pi) \int_{-\infty}^0 (e^x - e_{n - 1}(x)) / x^z \, dx)$. -/
theorem inv_Gamma_eq_neg_im_integral_Iio_regExp {z : ℝ} {n : ℤ} (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) (hn : n = ⌊z⌋) :
    (Real.Gamma z)⁻¹ =
      -(((1 / (Real.pi : ℂ)) *
        ∫ x in Set.Iio (0 : ℝ),
          (Complex.exp x - Ring.truncExpPoly (n - 1) (x : ℂ)) / (x : ℂ) ^ (z : ℂ)).im) := by
  rw [Complex.integral_Iio_exp_sub_truncExpPoly_div_cpow hz_pos hz_int hn]
  simp only [Complex.mul_im, Complex.inv_re, Complex.ofReal_re, Complex.normSq_ofReal,
    Complex.sub_im, Complex.ofReal_im, Complex.I_im, Complex.inv_im, neg_zero, zero_div, zero_mul,
    add_zero, zero_sub, mul_neg, mul_one, neg_neg]
  have hGamma_ne : Real.Gamma z ≠ 0 := (Real.Gamma_pos_of_pos hz_pos).ne'
  field_simp

/-- Lower-lip ($\arg x = -\pi$) negative-axis representation of the reciprocal Gamma function:
writing $x^z_{\mathrm{lower}} = (-x)^z e^{-i \pi z}$ for $x < 0$, for every non-integer $z > 0$
and $n = \lfloor z \rfloor$,
$\Gamma(z)^{-1} =
  \mathrm{Im}((1 / \pi) \int_{-\infty}^0 (e^x - e_{n - 1}(x)) / ((-x)^z e^{-i \pi z}) \, dx)$. -/
theorem inv_Gamma_eq_im_integral_Iio_lowerBranch_regExp {z : ℝ} {n : ℤ} (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) (hn : n = ⌊z⌋) :
    (Real.Gamma z)⁻¹ =
      (((1 / (Real.pi : ℂ)) *
        ∫ x in Set.Iio (0 : ℝ),
          (Complex.exp x - Ring.truncExpPoly (n - 1) (x : ℂ)) /
            (((-x : ℝ) : ℂ) ^ (z : ℂ) *
              Complex.exp (-(Complex.I * Real.pi * (z : ℂ))))).im) := by
  rw [integral_Iio_zero_eq_integral_Ioi_neg]
  have hcongr :
      (∫ u in Set.Ioi (0 : ℝ),
        (Complex.exp ((-u : ℝ) : ℂ) - Ring.truncExpPoly (n - 1) ((-u : ℝ) : ℂ)) /
          (((- -u : ℝ) : ℂ) ^ (z : ℂ) *
            Complex.exp (-(Complex.I * Real.pi * (z : ℂ))))) =
        (∫ u in Set.Ioi (0 : ℝ),
          (((Real.exp (-u) - Ring.truncExpPoly (n - 1) (-u)) / u ^ z : ℝ) : ℂ) *
            Complex.exp (Complex.I * Real.pi * (z : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hnum :
        Complex.exp ((-u : ℝ) : ℂ) - Ring.truncExpPoly (n - 1) ((-u : ℝ) : ℂ) =
          ((Real.exp (-u) - Ring.truncExpPoly (n - 1) (-u) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_truncExpPoly]
    rw [neg_neg, hnum, ← Complex.ofReal_cpow hu.le z, Complex.exp_neg, div_mul_eq_div_div,
      div_inv_eq_mul, Complex.ofReal_div]
  rw [hcongr, integral_mul_const, integral_complex_ofReal]
  have hexp :
      Complex.exp (Complex.I * Real.pi * (z : ℂ)) =
        (Real.cos (Real.pi * z) : ℂ) + (Real.sin (Real.pi * z) : ℂ) * Complex.I := by
    have harg : Complex.I * Real.pi * (z : ℂ) = ((Real.pi * z : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp, inv_Gamma_eq_sin_mul_integral_regExp hz_pos hz_int hn]
  have hpi : (1 / (Real.pi : ℂ)) = ((1 / Real.pi : ℝ) : ℂ) := by simp
  rw [hpi]
  simp only [mul_add, ← mul_assoc, ← Complex.ofReal_mul, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
    zero_add]
  ring

/-- Concrete non-totalized benchmark at $z = 1 / 2$, $n = 0$: the principal-branch complex
integrand $(e^x - e_{-1}(x)) / x^{1 / 2}$ is Bochner integrable on $(-\infty, 0)$, and
$\mathrm{Im}((1 / \pi) \int_{-\infty}^0 (e^x - e_{-1}(x)) / x^{1 / 2} \, dx) \ne
  \Gamma(1 / 2)^{-1}$ (its value is $-\Gamma(1 / 2)^{-1} = -\pi^{-1 / 2} < 0$). -/
theorem im_integral_Iio_regExp_one_half_ne_inv_Gamma :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦
        (Complex.exp x - Ring.truncExpPoly ((0 : ℤ) - 1) (x : ℂ)) /
          (x : ℂ) ^ ((1 / 2 : ℝ) : ℂ))
      (Set.Iio 0) ∧
    (((1 / (Real.pi : ℂ)) *
      ∫ x in Set.Iio (0 : ℝ),
        (Complex.exp x - Ring.truncExpPoly ((0 : ℤ) - 1) (x : ℂ)) /
          (x : ℂ) ^ ((1 / 2 : ℝ) : ℂ)).im) ≠
      (Real.Gamma (1 / 2))⁻¹ := by
  have hz_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hz_int : ∀ m : ℤ, (1 / 2 : ℝ) ≠ m := by
    intro m hm
    have h2 : (1 : ℝ) = 2 * (m : ℝ) := by linarith
    have h2z : (1 : ℤ) = 2 * m := by exact_mod_cast h2
    omega
  have hn : (0 : ℤ) = ⌊(1 / 2 : ℝ)⌋ :=
    (Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩).symm
  refine ⟨Complex.integrableOn_exp_sub_truncExpPoly_div_cpow_Iio le_rfl (by norm_num)
    (by norm_num), ?_⟩
  have him := inv_Gamma_eq_neg_im_integral_Iio_regExp hz_pos hz_int hn
  have hpos : 0 < (Real.Gamma (1 / 2))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos hz_pos)
  intro heq
  rw [heq] at him
  linarith [hpos, him]

/-! ### Power change of variables $x = u^{1 / z}$ on $(0, \infty)$ -/

private lemma rpow_subst_integrand_eq {z : ℝ} {n : ℤ} (hz_pos : 0 < z) (hn_nonneg : 0 ≤ n)
    {u : ℝ} (hu : 0 < u) :
    u ^ (1 / z - 1) •
      ((Real.exp (-(u ^ (1 / z))) - Ring.truncExpPoly (n - 1) (-(u ^ (1 / z)))) /
        (u ^ (1 / z)) ^ z) =
      u ^ (1 / z - 2) *
        (Real.exp (-(u ^ (1 / z))) -
          ∑ k ∈ Finset.range n.toNat,
            (-1 : ℝ) ^ k * u ^ ((k : ℝ) / z) / (k.factorial : ℝ)) := by
  have huz : (u ^ (1 / z)) ^ z = u := by
    rw [← Real.rpow_mul hu.le, one_div_mul_cancel hz_pos.ne', Real.rpow_one]
  have hpow : u ^ (1 / z - 1) / u = u ^ (1 / z - 2) := by
    have hexp : 1 / z - 1 - 1 = 1 / z - 2 := by ring
    rw [← Real.rpow_sub_one hu.ne', hexp]
  have hsum :
      Ring.truncExpPoly (n - 1) (-(u ^ (1 / z))) =
        ∑ k ∈ Finset.range n.toNat,
          (-1 : ℝ) ^ k * u ^ ((k : ℝ) / z) / (k.factorial : ℝ) := by
    rw [Ring.truncExpPoly_sub_one_of_nonneg hn_nonneg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg : (-(u ^ (1 / z))) ^ k = (-1 : ℝ) ^ k * (u ^ (1 / z)) ^ k := by
      rw [← mul_pow, neg_one_mul]
    rw [hneg, ← Real.rpow_natCast (u ^ (1 / z)) k, ← Real.rpow_mul hu.le, one_div_mul_eq_div]
  rw [smul_eq_mul, huz, hsum, mul_div_assoc', ← hpow]
  ring

/-- Bochner integrability on $(0, \infty)$ of the kernel obtained from the regularized reciprocal
Gamma integral by the power substitution $x = u^{1 / z}$: for every non-integer $z > 0$ and
$n = \lfloor z \rfloor$,
$u \mapsto u^{1 / z - 2} (e^{-u^{1 / z}} - \sum_{k=0}^{n - 1} (-1)^k u^{k / z} / k!)$ is
integrable on $(0, \infty)$. -/
theorem integrableOn_rpow_subst_regRecipGamma {z : ℝ} {n : ℤ} (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) (hn : n = ⌊z⌋) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ ↦
        u ^ (1 / z - 2) *
          (Real.exp (-(u ^ (1 / z))) -
            ∑ k ∈ Finset.range n.toNat,
              (-1 : ℝ) ^ k * u ^ ((k : ℝ) / z) / (k.factorial : ℝ)))
      (Set.Ioi 0) := by
  have hn_nonneg : 0 ≤ n := hn ▸ Int.floor_nonneg.mpr hz_pos.le
  have hp_ne : (1 / z : ℝ) ≠ 0 := one_div_ne_zero hz_pos.ne'
  have hint_base :
      IntegrableOn
        (fun x : ℝ ↦ (Real.exp (-x) - Ring.truncExpPoly (n - 1) (-x)) / x ^ z)
        (Set.Ioi 0) :=
    hn ▸ Real.integrableOn_regRecipGammaIntegrand hz_pos hz_int
  have hint_comp := (integrableOn_Ioi_comp_rpow_iff'
    (fun x : ℝ ↦ (Real.exp (-x) - Ring.truncExpPoly (n - 1) (-x)) / x ^ z) hp_ne).mpr hint_base
  exact hint_comp.congr_fun (fun u (hu : 0 < u) ↦ rpow_subst_integrand_eq hz_pos hn_nonneg hu)
    measurableSet_Ioi

/-- Reciprocal Gamma integral representation under the change of variables $x = u^{1 / z}$: for
every non-integer $z > 0$ and $n = \lfloor z \rfloor$,
$\Gamma(z)^{-1} = (\sin(\pi z) / (\pi z)) \int_0^\infty u^{1 / z - 2}
  (e^{-u^{1 / z}} - \sum_{k=0}^{n - 1} (-1)^k u^{k / z} / k!) \, du$. -/
theorem inv_Gamma_eq_sin_div_mul_integral_rpow_subst {z : ℝ} {n : ℤ} (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) (hn : n = ⌊z⌋) :
    (Real.Gamma z)⁻¹ =
      Real.sin (Real.pi * z) / (Real.pi * z) *
        ∫ u in Set.Ioi (0 : ℝ),
          u ^ (1 / z - 2) *
            (Real.exp (-(u ^ (1 / z))) -
              ∑ k ∈ Finset.range n.toNat,
                (-1 : ℝ) ^ k * u ^ ((k : ℝ) / z) / (k.factorial : ℝ)) := by
  have hn_nonneg : 0 ≤ n := hn ▸ Int.floor_nonneg.mpr hz_pos.le
  have hp_pos : (0 : ℝ) < 1 / z := one_div_pos.mpr hz_pos
  rw [inv_Gamma_eq_sin_mul_integral_regExp hz_pos hz_int hn,
    ← integral_comp_rpow_Ioi_of_pos hp_pos]
  have hcongr :
      (∫ u in Set.Ioi (0 : ℝ),
        (1 / z * u ^ (1 / z - 1)) •
          ((Real.exp (-(u ^ (1 / z))) - Ring.truncExpPoly (n - 1) (-(u ^ (1 / z)))) /
            (u ^ (1 / z)) ^ z)) =
        (1 / z) * ∫ u in Set.Ioi (0 : ℝ),
          u ^ (1 / z - 2) *
            (Real.exp (-(u ^ (1 / z))) -
              ∑ k ∈ Finset.range n.toNat,
                (-1 : ℝ) ^ k * u ^ ((k : ℝ) / z) / (k.factorial : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [mul_smul, ← rpow_subst_integrand_eq hz_pos hn_nonneg hu, smul_eq_mul]
  rw [hcongr]
  ring

end Real

/-! ### Modified Euler integral of the second kind on $(0, 1)$ -/

private lemma image_exp_neg_Ioi :
    (fun x : ℝ ↦ Real.exp (-x)) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext u
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Real.exp_pos (-x), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
  · rintro ⟨hu0, hu1⟩
    exact ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), by rw [neg_neg, Real.exp_log hu0]⟩

private lemma hasDerivWithinAt_exp_neg_Ioi (x : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) (Set.Ioi 0) x := by
  have hd := HasDerivAt.scomp x (Real.hasDerivAt_exp (-x)) (hasDerivAt_neg' x)
  exact (hd.congr_deriv (by ring)).hasDerivWithinAt

private lemma injOn_exp_neg_Ioi : Set.InjOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) :=
  fun _ _ _ _ hxy ↦ neg_injective (Real.exp_injective hxy)

private lemma integrableOn_Ioo_zero_one_iff_comp_exp_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) :
    IntegrableOn g (Set.Ioo 0 1) ↔
      IntegrableOn (fun x : ℝ ↦ Real.exp (-x) • g (Real.exp (-x))) (Set.Ioi 0) := by
  rw [← image_exp_neg_Ioi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun x _ ↦ hasDerivWithinAt_exp_neg_Ioi x) injOn_exp_neg_Ioi g]
  refine integrableOn_congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  rw [abs_neg, abs_of_pos (Real.exp_pos (-x))]

private lemma integral_Ioo_zero_one_eq_comp_exp_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) :
    (∫ u in Set.Ioo (0 : ℝ) 1, g u) =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) • g (Real.exp (-x)) := by
  rw [← image_exp_neg_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ ↦ hasDerivWithinAt_exp_neg_Ioi x) injOn_exp_neg_Ioi g]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [abs_neg, abs_of_pos (Real.exp_pos (-x))]

private lemma modifiedEuler_comp_exp_neg (m : ℤ) (z : ℝ) (x : ℝ) :
    Real.exp (-x) •
      ((1 - Ring.truncExpPoly m (Real.log (Real.exp (-x))) / Real.exp (-x)) /
        (Real.log (1 / Real.exp (-x))) ^ z) =
      (Real.exp (-x) - Ring.truncExpPoly m (-x)) / x ^ z := by
  have h1 : 1 / Real.exp (-x) = Real.exp x := by
    rw [one_div, ← Real.exp_neg, neg_neg]
  have hexp_ne : Real.exp (-x) ≠ 0 := (Real.exp_pos (-x)).ne'
  rw [smul_eq_mul, Real.log_exp, h1, Real.log_exp, mul_div_assoc', mul_sub, mul_one,
    mul_div_cancel₀ _ hexp_ne]

namespace Real

/-- Bochner integrability of the real modified Euler integrand on $(0, 1)$: for every non-integer
$z > 0$ and $n = \lfloor z \rfloor$,
$u \mapsto (1 - e_{n - 1}(\log u) / u) / (\log(1 / u))^z$ is integrable on $(0, 1)$. -/
theorem integrableOn_modifiedEuler_Ioo {z : ℝ} {n : ℤ} (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) (hn : n = ⌊z⌋) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ (1 - Ring.truncExpPoly (n - 1) (Real.log u) / u) / (Real.log (1 / u)) ^ z)
      (Set.Ioo 0 1) := by
  rw [integrableOn_Ioo_zero_one_iff_comp_exp_neg]
  have hint :
      IntegrableOn
        (fun x : ℝ ↦ (Real.exp (-x) - Ring.truncExpPoly (n - 1) (-x)) / x ^ z)
        (Set.Ioi 0) :=
    hn ▸ Real.integrableOn_regRecipGammaIntegrand hz_pos hz_int
  exact hint.congr_fun (fun x _ ↦ (modifiedEuler_comp_exp_neg (n - 1) z x).symm)
    measurableSet_Ioi

/-- Modified Euler integral representation of the second kind on $(0, 1)$: for every non-integer
$z > 0$ and $n = \lfloor z \rfloor$,
$\Gamma(z)^{-1} =
  (\sin(\pi z) / \pi) \int_0^1 (1 - e_{n - 1}(\log u) / u) / (\log(1 / u))^z \, du$. -/
theorem inv_Gamma_eq_sin_mul_integral_modifiedEuler {z : ℝ} {n : ℤ} (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) (hn : n = ⌊z⌋) :
    (Real.Gamma z)⁻¹ =
      Real.sin (Real.pi * z) / Real.pi *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          (1 - Ring.truncExpPoly (n - 1) (Real.log u) / u) / (Real.log (1 / u)) ^ z := by
  rw [inv_Gamma_eq_sin_mul_integral_regExp hz_pos hz_int hn,
    integral_Ioo_zero_one_eq_comp_exp_neg]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦
    (modifiedEuler_comp_exp_neg (n - 1) z x).symm

/-- At the positive integer $z = 1$, $n = \lfloor 1 \rfloor = 1$, the modified Euler integrand
$u \mapsto (1 - e_0(\log u) / u) / (\log(1 / u))^1$ fails to be integrable on $(0, 1)$, showing
that the standing hypothesis $z \notin \mathbb{Z}$ is essential. -/
theorem not_integrableOn_modifiedEuler_one :
    ¬ MeasureTheory.IntegrableOn
      (fun u : ℝ ↦
        (1 - Ring.truncExpPoly ((1 : ℤ) - 1) (Real.log u) / u) /
          (Real.log (1 / u)) ^ (1 : ℝ))
      (Set.Ioo 0 1) := by
  rw [integrableOn_Ioo_zero_one_iff_comp_exp_neg]
  intro hint
  have hint_Ioi1 :
      IntegrableOn (fun x : ℝ ↦ (Real.exp (-x) - 1) / x) (Set.Ioi 1) := by
    have h0 : IntegrableOn (fun x : ℝ ↦ (Real.exp (-x) - 1) / x) (Set.Ioi 0) := by
      refine hint.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [modifiedEuler_comp_exp_neg ((1 : ℤ) - 1) 1 x, sub_self, Ring.truncExpPoly_zero,
        Real.rpow_one]
    exact h0.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hexp_Ioi1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) / x) (Set.Ioi 1) := by
    refine (integrableOn_exp_neg_Ioi 1).mono' ?_ ?_
    · refine (ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn
        continuousOn_id fun x (hx : 1 < x) ↦ (zero_lt_one.trans hx).ne')
          |>.aestronglyMeasurable measurableSet_Ioi
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x (hx : 1 < x)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos (-x)),
        abs_of_pos (zero_lt_one.trans hx)]
      exact div_le_self (Real.exp_pos (-x)).le hx.le
  have hinv_Ioi1 : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioi 1) := by
    refine IntegrableOn.congr_fun (hexp_Ioi1.sub hint_Ioi1 : IntegrableOn _ (Set.Ioi (1 : ℝ)))
      (fun x (hx : 1 < x) ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, Real.rpow_neg_one]
    have hx_ne : x ≠ 0 := (zero_lt_one.trans hx).ne'
    field_simp
    ring
  have hlt : (-1 : ℝ) < -1 := (integrableOn_Ioi_rpow_iff zero_lt_one).mp hinv_Ioi1
  linarith

end Real

private lemma modifiedEuler_cpow_comp_exp_neg {n : ℤ} (hn_nonneg : 0 ≤ n) (z : ℝ) (x : ℝ) :
    Real.exp (-x) •
      ((((Real.exp (-x) : ℝ) : ℂ) -
          ∑ k ∈ Finset.range n.toNat,
            ((Real.log (Real.exp (-x)) : ℂ) ^ k) / (k.factorial : ℂ)) /
        (((Real.exp (-x) : ℝ) : ℂ) * (Real.log (Real.exp (-x)) : ℂ) ^ (z : ℂ))) =
      (Complex.exp ((-x : ℝ) : ℂ) - Ring.truncExpPoly (n - 1) ((-x : ℝ) : ℂ)) /
        ((-x : ℝ) : ℂ) ^ (z : ℂ) := by
  have hexp_ne : ((Real.exp (-x) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos (-x)).ne'
  rw [Complex.real_smul, Real.log_exp,
    ← Ring.truncExpPoly_sub_one_of_nonneg hn_nonneg ((-x : ℝ) : ℂ), ← Complex.ofReal_exp,
    ← mul_div_assoc, mul_div_mul_left _ _ hexp_ne]

namespace Complex

/-- Bochner integrability on $(0, 1)$ of the principal-branch complex modified Euler kernel: for
every non-integer $z > 0$ and $n = \lfloor z \rfloor$,
$u \mapsto (u - \sum_{k=0}^{n - 1} (\log u)^k / k!) / (u (\log u)^z)$ is integrable on $(0, 1)$. -/
theorem integrableOn_modifiedEuler_cpow_Ioo {z : ℝ} {n : ℤ} (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) (hn : n = ⌊z⌋) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ ↦
        ((u : ℂ) -
            ∑ k ∈ Finset.range n.toNat, ((Real.log u : ℂ) ^ k) / (k.factorial : ℂ)) /
          ((u : ℂ) * (Real.log u : ℂ) ^ (z : ℂ)))
      (Set.Ioo 0 1) := by
  have hn_nonneg : 0 ≤ n := hn ▸ Int.floor_nonneg.mpr hz_pos.le
  rw [integrableOn_Ioo_zero_one_iff_comp_exp_neg]
  have hint_real :
      IntegrableOn
        (fun x : ℝ ↦ (Real.exp (-x) - Ring.truncExpPoly (n - 1) (-x)) / x ^ z)
        (Set.Ioi 0) :=
    hn ▸ Real.integrableOn_regRecipGammaIntegrand hz_pos hz_int
  have hint_cplx :
      IntegrableOn
        (fun x : ℝ ↦
          (((Real.exp (-x) - Ring.truncExpPoly (n - 1) (-x)) / x ^ z : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * Real.pi * (z : ℂ))))
        (Set.Ioi 0) :=
    (Complex.ofRealCLM.integrable_comp hint_real).mul_const _
  refine hint_cplx.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  rw [modifiedEuler_cpow_comp_exp_neg hn_nonneg z x,
    Complex.exp_neg_sub_truncExpPoly_div_cpow hx (n - 1) z]

end Complex

namespace Real

/-- Repaired principal-branch complex modified Euler representation on $(0, 1)$: for every
non-integer $z > 0$ and $n = \lfloor z \rfloor$,
$\Gamma(z)^{-1} = -\mathrm{Im}((1 / \pi) \int_0^1
  (u - \sum_{k=0}^{n - 1} (\log u)^k / k!) / (u (\log u)^z) \, du)$. -/
theorem inv_Gamma_eq_neg_im_integral_modifiedEuler_cpow {z : ℝ} {n : ℤ} (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) (hn : n = ⌊z⌋) :
    (Real.Gamma z)⁻¹ =
      -(((1 / (Real.pi : ℂ)) *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          ((u : ℂ) -
              ∑ k ∈ Finset.range n.toNat, ((Real.log u : ℂ) ^ k) / (k.factorial : ℂ)) /
            ((u : ℂ) * (Real.log u : ℂ) ^ (z : ℂ))).im) := by
  have hn_nonneg : 0 ≤ n := hn ▸ Int.floor_nonneg.mpr hz_pos.le
  rw [inv_Gamma_eq_neg_im_integral_Iio_regExp hz_pos hz_int hn,
    integral_Iio_zero_eq_integral_Ioi_neg, integral_Ioo_zero_one_eq_comp_exp_neg]
  have hcongr :
      (∫ x in Set.Ioi (0 : ℝ),
        (Complex.exp ((-x : ℝ) : ℂ) - Ring.truncExpPoly (n - 1) ((-x : ℝ) : ℂ)) /
          ((-x : ℝ) : ℂ) ^ (z : ℂ)) =
        ∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-x) •
            ((((Real.exp (-x) : ℝ) : ℂ) -
                ∑ k ∈ Finset.range n.toNat,
                  ((Real.log (Real.exp (-x)) : ℂ) ^ k) / (k.factorial : ℂ)) /
              (((Real.exp (-x) : ℝ) : ℂ) * (Real.log (Real.exp (-x)) : ℂ) ^ (z : ℂ))) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦
      (modifiedEuler_cpow_comp_exp_neg hn_nonneg z x).symm
  rw [hcongr]

end Real

namespace Complex

/-- Concrete non-totalized benchmark at $z = 1 / 2$, $n = 0$: the complex modified Euler kernel
$u \mapsto u / (u (\log u)^{1 / 2})$ is Bochner integrable on $(0, 1)$, and
$(1 / \pi) \int_0^1 u / (u (\log u)^{1 / 2}) \, du \ne \Gamma(1 / 2)^{-1}$ (its value is purely
imaginary, $-i \, \Gamma(1 / 2)^{-1}$). -/
theorem integral_modifiedEuler_cpow_one_half_ne_inv_Gamma :
    MeasureTheory.IntegrableOn
      (fun u : ℝ ↦
        ((u : ℂ) -
            ∑ k ∈ Finset.range (0 : ℕ), ((Real.log u : ℂ) ^ k) / (k.factorial : ℂ)) /
          ((u : ℂ) * (Real.log u : ℂ) ^ ((1 / 2 : ℝ) : ℂ)))
      (Set.Ioo 0 1) ∧
    (1 / (Real.pi : ℂ)) *
      (∫ u in Set.Ioo (0 : ℝ) 1,
        ((u : ℂ) -
            ∑ k ∈ Finset.range (0 : ℕ), ((Real.log u : ℂ) ^ k) / (k.factorial : ℂ)) /
          ((u : ℂ) * (Real.log u : ℂ) ^ ((1 / 2 : ℝ) : ℂ))) ≠
      ((Real.Gamma (1 / 2))⁻¹ : ℂ) := by
  have hz_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hz_int : ∀ m : ℤ, (1 / 2 : ℝ) ≠ m := by
    intro m hm
    have h2 : (1 : ℝ) = 2 * (m : ℝ) := by linarith
    have h2z : (1 : ℤ) = 2 * m := by exact_mod_cast h2
    omega
  have hn : (0 : ℤ) = ⌊(1 / 2 : ℝ)⌋ :=
    (Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩).symm
  refine ⟨by simpa only [Int.toNat_zero] using
    integrableOn_modifiedEuler_cpow_Ioo hz_pos hz_int hn, ?_⟩
  have him := Real.inv_Gamma_eq_neg_im_integral_modifiedEuler_cpow hz_pos hz_int hn
  simp only [Int.toNat_zero] at him
  have hpos : 0 < (Real.Gamma (1 / 2))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos hz_pos)
  intro heq
  rw [heq, ← Complex.ofReal_inv, Complex.ofReal_im, neg_zero] at him
  linarith [hpos, him]

end Complex

end Papers.arxiv_1810_11720
