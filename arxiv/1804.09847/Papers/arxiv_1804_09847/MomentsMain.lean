module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allysa Lumley, "Complex Moments and the
   distribution of Values of $L(1,\chi_D)$ over Function Fields with Applications to Class
   Numbers", arXiv:1804.09847, https://arxiv.org/abs/1804.09847, DOI:
   https://doi.org/10.1112/S0025579318000396. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_09847.ComplexMoments
public import Papers.arxiv_1804_09847.ModelLogMGF

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Complex Moments of $L(1, \chi_D)$, Class Numbers, and Regulators

Completes Section 3.2 and the moment applications in Section 1.1 of Lumley (arXiv:1804.09847):

1. **Uniform positive lower bound on real model moments**: `one_sub_inv_le_EPReal`,
   `zetaPolyAtTwo_inv_le_integral_L1Model_rpow`, and `norm_integral_L1Model_cpow_le`.
2. **Euler-product tail for `deg P > M` (`Section 3.2`)**: `smooth_prod_EP_tail_bound`.
3. **Square-sum bridge (`Lemma 3.4`)**: `relatechitoX_real_nine`,
   `relatechitoX_nine`, `relatechitoX`, and `relatechitoX_real`.
4. **Main moment series (`Theorem 1.1`)**: `momentMainTerm`, `momentMainTermReal`,
   `momentMainTerm_eq_integral_L1Model_cpow`, `momentMainTermReal_eq_integral_L1Model_rpow`,
   `momLthm`, and `momLthm_real`.
5. **Class-number and regulator moment corollaries (`Corollary 1.7` and
   `Corollary 1.9`)**: `momhDthm`, `momhDthm_real`, `momhDRD`, and `momhDRD_real`.

## Source correspondence

* Section 3.2 (`Lemma 3.4`): `smooth_prod_EP_tail_bound`, `relatechitoX_nine`,
  `relatechitoX`, `relatechitoX_real`.
* Section 1 (`Theorem 1.1`): `momentMainTerm`, `momentMainTermReal`, `momLthm`,
  `momLthm_real`.
* Section 1.1 (`Corollary 1.7`, `Corollary 1.9`): `momhDthm`,
  `momhDthm_real`, `momhDRD`, `momhDRD_real`.

## Implementation notes

* For complex `z` with large imaginary part, `𝔼[L(1, 𝕏)^z]` decays relative to `𝔼[L(1, 𝕏)^{Re z}]`,
  so the complex error bound in `relatechitoX`, `momLthm`, `momhDthm`, and `momhDRD` is scaled by
  `𝔼[L(1, 𝕏)^{Re z}]`; for real `r`, `𝔼[L(1, 𝕏)^r] > 0` and the multiplicative form holds
  verbatim (`relatechitoX_real`, `momLthm_real`, `momhDthm_real`, `momhDRD_real`).
* All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
-/

public section

namespace Papers.arxiv_1804_09847

open Filter MeasureTheory Polynomial Complex
open scoped BigOperators Topology

/-! ### 1. Uniform Positive Lower Bound on Real Model Moments -/

section ModelMomentLowerBounds

private lemma EPReal_neg_one {Fq : Type*} [Field Fq] [Finite Fq] (P : MonicIrred Fq) :
    EPReal Fq (-1) P = 1 := by
  have hp2 := two_le_polyNorm_monicIrred_real P
  rw [EPReal_def]; simp only [neg_neg, Real.rpow_one]
  field_simp [show (polyNorm P.1 : ℝ) + 1 ≠ 0 by linarith]; ring

private lemma EPReal_zero {Fq : Type*} [Field Fq] [Finite Fq] (P : MonicIrred Fq) :
    EPReal Fq 0 P = 1 := by
  have hp2 := two_le_polyNorm_monicIrred_real P
  rw [EPReal_def]; simp only [neg_zero, Real.rpow_zero]
  field_simp [show (polyNorm P.1 : ℝ) + 1 ≠ 0 by linarith]; ring

private lemma one_le_EPReal_of_le_neg_one {Fq : Type*} [Field Fq] [Finite Fq]
    {r : ℝ} (hr : r ≤ -1) (P : MonicIrred Fq) : 1 ≤ EPReal Fq r P := by
  have hmono1 : Monotone (fun x : ℝ => epRealDeriv1 Fq x P) :=
    monotone_of_deriv_nonneg (fun x => (hasDerivAt_epRealDeriv1 x P).differentiableAt) fun x => by
      rw [(hasDerivAt_epRealDeriv1 x P).deriv, epRealDeriv2_def]
      have := one_sub_inv_polyNorm_pos P; have := one_add_inv_polyNorm_pos P; positivity
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => EPReal Fq x P)
    (fun x : ℝ => epRealDeriv1 Fq x P) (by norm_num : (-1 : ℝ) < 0)
    (fun x _ => (hasDerivAt_EPReal x P).continuousAt.continuousWithinAt)
    (fun x _ => hasDerivAt_EPReal x P)
  have hc0 : epRealDeriv1 Fq c P = 0 := by
    rw [EPReal_zero, EPReal_neg_one] at hc_eq; simpa using hc_eq
  have hanti : AntitoneOn (fun x : ℝ => EPReal Fq x P) (Set.Iic (-1 : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Iic _)
      (fun x _ => (hasDerivAt_EPReal x P).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_EPReal x P).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [interior_Iic] at hx; rw [(hasDerivAt_EPReal x P).deriv, ← hc0]
        exact hmono1 (le_trans (le_of_lt hx) (le_of_lt hc_mem.1))
  rw [← EPReal_neg_one P]; exact hanti hr (Set.mem_Iic.mpr le_rfl) hr

/-- Uniform factorwise lower bound `1 - |P|⁻² ≤ E_P(r)` for every `r : ℝ` and every monic
irreducible `P : MonicIrred Fq`. -/
theorem one_sub_inv_le_EPReal {Fq : Type*} [Field Fq] [Finite Fq]
    (r : ℝ) (P : MonicIrred Fq) :
    1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2 ≤ EPReal Fq r P := by
  have hp2 := two_le_polyNorm_monicIrred_real P
  by_cases hr0 : 0 ≤ r
  · linarith [one_le_EPReal_of_nonneg hr0 P, sq_nonneg ((polyNorm P.1 : ℝ)⁻¹)]
  · by_cases hr1 : r ≤ -1
    · linarith [one_le_EPReal_of_le_neg_one hr1 P, sq_nonneg ((polyNorm P.1 : ℝ)⁻¹)]
    · push Not at hr0 hr1
      set s : ℝ := 1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2
      have hs_pos : 0 < s := one_sub_inv_sq_polyNorm_pos P
      have hs_le1 : s ≤ 1 := by linarith [sq_nonneg ((polyNorm P.1 : ℝ)⁻¹)]
      have hexp : Real.exp (epMu P * r) = s ^ (-r / 2) := by
        rw [epMu_def, Real.rpow_def_of_pos hs_pos]; congr 1; ring
      have hrpow_ge : s ≤ s ^ (-r / 2) := by
        conv_lhs => rw [← Real.rpow_one s]
        exact Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le1 (by linarith)
      have hcosh : 1 ≤ Real.cosh (epDelta P * r) := by
        rw [Real.cosh_eq]
        linarith [Real.add_one_le_exp (epDelta P * r), Real.add_one_le_exp (-(epDelta P * r))]
      rw [EPReal_eq_mu_delta_cosh, hexp]
      have h1 : (1 / ((polyNorm P.1 : ℝ) + 1)) * s ≤ 1 / ((polyNorm P.1 : ℝ) + 1) :=
        mul_le_of_le_one_right (by positivity) hs_le1
      have h2 : ((polyNorm P.1 : ℝ) / ((polyNorm P.1 : ℝ) + 1)) * s ≤
          ((polyNorm P.1 : ℝ) / ((polyNorm P.1 : ℝ) + 1)) * s ^ (-r / 2) *
            Real.cosh (epDelta P * r) := by
        calc _ = ((polyNorm P.1 : ℝ) / ((polyNorm P.1 : ℝ) + 1)) * s * 1 := by ring
          _ ≤ _ := by gcongr
      have hsum : (1 / ((polyNorm P.1 : ℝ) + 1)) * s +
          ((polyNorm P.1 : ℝ) / ((polyNorm P.1 : ℝ) + 1)) * s = s := by
        field_simp [show (polyNorm P.1 : ℝ) + 1 ≠ 0 by linarith]; ring
      linarith

private lemma integral_L1Model_cpow_ofReal {Fq : Type*} [Field Fq] [Finite Fq] (r : ℝ) :
    ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ (r : ℂ) ∂(randSpaceMeasure Fq) =
      ((∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq) : ℝ) : ℂ) := by
  rw [show (fun ω => (L1Model (Fq := Fq) ω : ℂ) ^ (r : ℂ)) =
      fun ω => Complex.ofRealCLM (L1Model (Fq := Fq) ω ^ r) from
    funext fun ω => (Complex.ofReal_cpow (L1Model_pos ω).le r).symm]
  exact Complex.ofRealCLM.integral_comp_comm (integrable_L1Model_rpow r)

private lemma tendsto_prod_monicIrredUpTo_EPReal {Fq : Type*} [Field Fq] [Finite Fq] (r : ℝ) :
    Tendsto (fun M => ∏ P ∈ monicIrredUpTo Fq M, EPReal Fq r P) atTop
      (𝓝 (∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq))) := by
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_prod_monicIrredUpTo_EP (Fq := Fq) (r : ℂ))
  rw [← integral_L1Model_cpow_eq_tprod, integral_L1Model_cpow_ofReal, Complex.ofReal_re] at ht
  refine ht.congr fun M => ?_
  have hprod : ∏ P ∈ monicIrredUpTo Fq M, EP Fq (r : ℂ) P =
      ((∏ P ∈ monicIrredUpTo Fq M, EPReal Fq r P : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun P _ => EP_ofReal r P
  simp only [Function.comp_apply, hprod, Complex.ofReal_re]

private lemma tendsto_prod_monicIrredUpTo_one_sub_inv_sq (Fq : Type*) [Field Fq] [Finite Fq] :
    Tendsto (fun M => ∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)) atTop
      (𝓝 (zetaPolyAtTwo Fq)⁻¹) := by
  have h1 : Tendsto (fun M => ∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹)
      atTop (𝓝 (zetaPolyAtTwo Fq)) := by
    rw [← tprod_one_sub_inv_sq_eq_zetaPolyAtTwo (Fq := Fq)]
    exact (multipliable_inv_one_sub_inv_sq (Fq := Fq)).hasProd.comp tendsto_monicIrredUpTo
  exact (h1.inv₀ (zetaPolyAtTwo_pos (Fq := Fq)).ne').congr fun M => by
    rw [Finset.prod_inv_distrib, inv_inv]

/-- Uniform positive lower bound `ζ_A(2)⁻¹ ≤ E[L(1, 𝕏)^r]` valid for all real `r : ℝ`. -/
theorem zetaPolyAtTwo_inv_le_integral_L1Model_rpow {Fq : Type*} [Field Fq] [Finite Fq] (r : ℝ) :
    (zetaPolyAtTwo Fq)⁻¹ ≤ ∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq) :=
  le_of_tendsto_of_tendsto (tendsto_prod_monicIrredUpTo_one_sub_inv_sq Fq)
    (tendsto_prod_monicIrredUpTo_EPReal r) (Eventually.of_forall fun _ =>
      Finset.prod_le_prod₀ (fun P _ => (one_sub_inv_sq_polyNorm_pos P).le)
        (fun P _ => one_sub_inv_le_EPReal r P))

private lemma prod_monicIrredUpTo_EPReal_le {Fq : Type*} [Field Fq] [Finite Fq]
    (M : ℕ) (r : ℝ) :
    ∏ P ∈ monicIrredUpTo Fq M, EPReal Fq r P ≤
      zetaPolyAtTwo Fq * ∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq) := by
  classical
  rw [← div_le_iff₀' (zetaPolyAtTwo_pos (Fq := Fq)), div_eq_mul_inv]
  refine le_of_tendsto_of_tendsto ((tendsto_prod_monicIrredUpTo_one_sub_inv_sq Fq).const_mul _)
    (tendsto_prod_monicIrredUpTo_EPReal r) ?_
  filter_upwards [eventually_ge_atTop M] with N hMN
  have hsub : monicIrredUpTo Fq M ⊆ monicIrredUpTo Fq N := fun P hP =>
    (mem_monicIrredUpTo N).mpr (((mem_monicIrredUpTo M).mp hP).trans hMN)
  have hsdiff_ge : ∏ P ∈ monicIrredUpTo Fq N, (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) ≤
      ∏ P ∈ monicIrredUpTo Fq N \ monicIrredUpTo Fq M, EPReal Fq r P := by
    rw [← Finset.prod_sdiff hsub]
    refine (mul_le_of_le_one_right
      (Finset.prod_nonneg fun P _ => (one_sub_inv_sq_polyNorm_pos P).le)
      (Finset.prod_le_one₀ (fun P _ => (one_sub_inv_sq_polyNorm_pos P).le)
        (fun P _ => by linarith [sq_nonneg ((polyNorm P.1 : ℝ)⁻¹)]))).trans
      (Finset.prod_le_prod₀ (fun P _ => (one_sub_inv_sq_polyNorm_pos P).le)
        (fun P _ => one_sub_inv_le_EPReal r P))
  exact (mul_le_mul_of_nonneg_left hsdiff_ge
    (Finset.prod_nonneg fun P _ => (EPReal_pos r P).le)).trans_eq
    (by rw [mul_comm, Finset.prod_sdiff hsub])

/-- Complex moment norm bound `‖E[L(1, 𝕏)^z]‖ ≤ E[L(1, 𝕏)^{Re z}]`. -/
theorem norm_integral_L1Model_cpow_le {Fq : Type*} [Field Fq] [Finite Fq] (z : ℂ) :
    ‖∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ z ∂(randSpaceMeasure Fq)‖ ≤
      ∫ ω, L1Model (Fq := Fq) ω ^ z.re ∂(randSpaceMeasure Fq) :=
  (norm_integral_le_integral_norm _).trans_eq <| integral_congr_ae <|
    Eventually.of_forall fun ω => Complex.norm_cpow_eq_rpow_re_of_pos (L1Model_pos ω) z

end ModelMomentLowerBounds

/-! ### 2. Euler-Product Tail for `deg P > M` (Section 3.2) -/

section EulerProductTail

private lemma norm_prod_sub_one_le_exp_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖(∏ i ∈ s, a i) - 1‖ ≤ Real.exp (∑ i ∈ s, ‖a i - 1‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.prod_insert his, Finset.sum_insert his, Real.exp_add]
    set P : ℂ := ∏ j ∈ s, a j; set S : ℝ := ∑ j ∈ s, ‖a j - 1‖; set u : ℝ := ‖a i - 1‖
    have h1 : ‖a i * P - 1‖ ≤ u * ‖P - 1‖ + u + ‖P - 1‖ := by
      rw [show a i * P - 1 = (a i - 1) * (P - 1) + (a i - 1) + (P - 1) by ring]
      linarith [norm_add_le ((a i - 1) * (P - 1) + (a i - 1)) (P - 1),
        norm_add_le ((a i - 1) * (P - 1)) (a i - 1), norm_mul (a i - 1) (P - 1)]
    have h2 : (1 + u) * Real.exp S ≤ Real.exp u * Real.exp S :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u]) (Real.exp_pos S).le
    nlinarith [norm_nonneg (a i - 1)]

private lemma norm_cosh_sub_one_le_sq {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖Complex.cosh v - 1‖ ≤ ‖v‖ ^ 2 := by
  have hexp2 : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖Complex.exp w - (1 + w)‖ ≤ ‖w‖ ^ 2 := fun w hw => by
    have hb := Complex.exp_bound hw (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hb
    exact hb.trans (mul_le_of_le_one_right (sq_nonneg _) (by norm_num))
  rw [show Complex.cosh v - 1 = ((Complex.exp v - (1 + v)) + (Complex.exp (-v) - (1 + (-v)))) / 2
      by rw [Complex.cosh]; ring, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have h2 := hexp2 (-v) (by rwa [norm_neg]); rw [norm_neg] at h2
  linarith [norm_add_le (Complex.exp v - (1 + v)) (Complex.exp (-v) - (1 + (-v))), hexp2 v hv]

private lemma norm_EP_sub_one_le_taylor {Fq : Type*} [Field Fq] [Finite Fq]
    {z : ℂ} {P : MonicIrred Fq} (hzP : ‖z‖ * (polyNorm P.1 : ℝ)⁻¹ ≤ 1 / 4) :
    ‖EP Fq z P - 1‖ ≤ 8 * (‖z‖ ^ 2 + 1) * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
  have hp2 := two_le_polyNorm_monicIrred_real P
  have hpinv := inv_polyNorm_pos_and_le_half P
  let u : ℂ := (epMu P : ℂ) * z; let v : ℂ := (epDelta P : ℂ) * z
  have hu_le : ‖u‖ ≤ ‖z‖ * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
    dsimp only [u]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (epMu_pos P).le, mul_comm]
    exact mul_le_mul_of_nonneg_left (epMu_le P) (norm_nonneg z)
  have hu1 : ‖u‖ ≤ 1 := by
    have hsq : (polyNorm P.1 : ℝ)⁻¹ ^ 2 ≤ (polyNorm P.1 : ℝ)⁻¹ := by nlinarith [hpinv.1, hpinv.2]
    linarith [mul_le_mul_of_nonneg_left hsq (norm_nonneg z)]
  have hv_le : ‖v‖ ≤ 2 * (‖z‖ * (polyNorm P.1 : ℝ)⁻¹) := by
    dsimp only [v]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (epDelta_pos P).le]
    exact (mul_le_mul_of_nonneg_right (epDelta_le_two_inv P) (norm_nonneg z)).trans_eq (by ring)
  have hcosh_v := norm_cosh_sub_one_le_sq (show ‖v‖ ≤ 1 by linarith)
  have hcosh_bd : ‖Complex.cosh v‖ ≤ 2 := by
    have h1 : ‖Complex.cosh v‖ ≤ ‖Complex.cosh v - 1‖ + 1 := by
      simpa [norm_one] using norm_add_le (Complex.cosh v - 1) 1
    nlinarith [norm_nonneg v]
  have hprod : ‖Complex.exp u * Complex.cosh v - 1‖ ≤
      4 * (‖z‖ + ‖z‖ ^ 2) * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
    rw [show Complex.exp u * Complex.cosh v - 1 =
      (Complex.exp u - 1) * Complex.cosh v + (Complex.cosh v - 1) by ring]
    have h1 : ‖Complex.exp u - 1‖ * ‖Complex.cosh v‖ ≤ 4 * ‖z‖ * (polyNorm P.1 : ℝ)⁻¹ ^ 2 :=
      (mul_le_mul (Complex.norm_exp_sub_one_le hu1) hcosh_bd (norm_nonneg _)
        (by positivity)).trans (by linarith)
    have h2 : ‖Complex.cosh v - 1‖ ≤ 4 * ‖z‖ ^ 2 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 :=
      (hcosh_v.trans (pow_le_pow_left₀ (norm_nonneg _) hv_le 2)).trans_eq (by ring)
    linarith [norm_add_le ((Complex.exp u - 1) * Complex.cosh v) (Complex.cosh v - 1),
      norm_mul (Complex.exp u - 1) (Complex.cosh v)]
  rw [show EP Fq z P - 1 = ((polyNorm P.1 : ℂ) / ((polyNorm P.1 : ℂ) + 1)) *
      (Complex.exp u * Complex.cosh v - 1) by
    rw [EP_eq_mu_delta_cosh]; dsimp only [u, v]
    have hne : (polyNorm P.1 : ℂ) + 1 ≠ 0 :=
      by exact_mod_cast (show (polyNorm P.1 : ℝ) + 1 ≠ 0 by linarith)
    field_simp [hne]; ring, norm_mul]
  have hfac_le : ‖(polyNorm P.1 : ℂ) / ((polyNorm P.1 : ℂ) + 1)‖ ≤ 1 := by
    rw [show ((polyNorm P.1 : ℂ) / ((polyNorm P.1 : ℂ) + 1)) =
        (((polyNorm P.1 : ℝ) / ((polyNorm P.1 : ℝ) + 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (div_le_one (by linarith)).mpr (by linarith)
  exact (mul_le_of_le_one_left (norm_nonneg _) hfac_le).trans
    (hprod.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖z‖ - 1)]) (sq_nonneg _)))

private lemma sum_sdiff_monicIrredUpTo_inv_sq_le (Fq : Type*) [Field Fq] [Finite Fq]
    [DecidableEq (MonicIrred Fq)] {M N : ℕ} (hMN : M ≤ N) :
    ∑ P ∈ monicIrredUpTo Fq N \ monicIrredUpTo Fq M, (polyNorm P.1 : ℝ)⁻¹ ^ 2 ≤
      zetaPolyAtTwo Fq * (Nat.card Fq : ℝ)⁻¹ ^ (M + 1) := by
  set q : ℝ := (Nat.card Fq : ℝ); have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  have hq_inv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hsub_eq : monicIrredUpTo Fq N \ monicIrredUpTo Fq M =
      (Finset.Icc (M + 1) N).biUnion (monicIrredOfNatDegree Fq) := by
    ext P; simp only [Finset.mem_sdiff, mem_monicIrredUpTo, Finset.mem_biUnion, Finset.mem_Icc,
      mem_monicIrredOfNatDegree]
    exact ⟨fun ⟨hN, hM⟩ => ⟨P.1.natDegree, ⟨by omega, hN⟩, rfl⟩, fun ⟨d, ⟨_, _⟩, _⟩ => by omega⟩
  rw [hsub_eq, Finset.sum_biUnion
    (pairwiseDisjoint_monicIrredOfNatDegree.subset (Set.subset_univ _))]
  have hd_le : ∀ d ∈ Finset.Icc (M + 1) N,
      ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ)⁻¹ ^ 2 ≤ q⁻¹ ^ d := fun d hd => by
    have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
    rw [Finset.sum_congr rfl fun P hP => by
        rw [P.2.1.polyNorm, (mem_monicIrredOfNatDegree d).mp hP, Nat.cast_pow],
      Finset.sum_const, card_monicIrredOfNatDegree, nsmul_eq_mul]
    have hpi : (piPoly Fq d : ℝ) ≤ q ^ d :=
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hd1 : (1 : ℝ) ≤ d)).trans
        (by simpa [q] using Nat.cast_le (α := ℝ).mpr (nat_mul_piPoly_le (F := Fq) hd1))
    exact (mul_le_mul_of_nonneg_right hpi (by positivity)).trans_eq
      (by rw [sq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, inv_pow])
  have hsum_eq : ∑ d ∈ Finset.Icc (M + 1) N, q⁻¹ ^ d =
      q⁻¹ ^ (M + 1) * ∑ k ∈ Finset.range (N + 1 - (M + 1)), q⁻¹ ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun d _ => d - (M + 1))
      (fun d hd => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega))
      (fun a ha b hb h => by
        have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)
      (fun k hk => ⟨M + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by
        have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
      (fun d hd => by
        have := (Finset.mem_Icc.mp hd).1; rw [← pow_add, show M + 1 + (d - (M + 1)) = d by omega])
  exact ((Finset.sum_le_sum hd_le).trans_eq hsum_eq).trans <|
    (mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one (by positivity) hq_inv).sum_le_tsum _
      (fun _ _ => by positivity)) (by positivity)).trans_eq
      (by rw [tsum_geometric_of_lt_one (by positivity) hq_inv, zetaPolyAtTwo_def, mul_comm])

private lemma threshold_logQ_ge (Fq : Type*) [Field Fq] [Finite Fq] (L₀ : ℝ) :
    ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → L₀ ≤ logQ Fq n := by
  have hlq : 0 < Real.log (Nat.card Fq : ℝ) :=
    Real.log_pos (by linarith [two_le_card_fq_real (Fq := Fq)])
  refine ⟨max (Nat.card Fq + 2) (Nat.ceil (Real.exp (L₀ * Real.log (Nat.card Fq : ℝ)))),
    le_max_left _ _, fun n hn => ?_⟩
  have hn_exp : Real.exp (L₀ * Real.log (Nat.card Fq : ℝ)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  rw [logQ_def, le_div_iff₀ hlq, ← Real.log_exp (L₀ * Real.log (Nat.card Fq : ℝ))]
  exact Real.log_le_log (Real.exp_pos _) hn_exp

private lemma le_rpow_of_ceil_add_one_le {x p : ℝ} {n : ℕ} (hx : 0 ≤ x) (hp : 0 < p)
    (hn : Nat.ceil (x ^ (1 / p)) + 1 ≤ n) : x ≤ (n : ℝ) ^ p := by
  have hle : x ^ (1 / p) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
  have hpow := Real.rpow_le_rpow (by positivity) hle hp.le
  rwa [← Real.rpow_mul hx, one_div_mul_cancel hp.ne', Real.rpow_one] at hpow

/-- **Section 3.2 Euler-product tail bound**: for `A > 4`, sufficiently large `n`,
`M = ⌊A * log_q n⌋`, and `‖z‖ ≤ n / (9 * A * log_q n * ln log_q n)`,
`‖∏_{deg P ≤ M} E_P(z) - E[L(1, 𝕏)^z]‖ ≤ (C / n^{A/2 - 2}) * E[L(1, 𝕏)^{Re z}]`. -/
theorem smooth_prod_EP_tail_bound (Fq : Type*) [Field Fq] [Finite Fq] {A : ℝ} (hA : 4 < A) :
    ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      let M : ℕ := Nat.floor (A * logQ Fq n)
      ∀ {z : ℂ}, ‖z‖ ≤ (n : ℝ) / (9 * A * logQ Fq n * Real.log (logQ Fq n)) →
        ‖(∏ P ∈ monicIrredUpTo Fq M, EP Fq z P) -
            ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ z ∂(randSpaceMeasure Fq)‖ ≤
          (C / (n : ℝ) ^ (A / 2 - 2)) *
            ∫ ω, L1Model (Fq := Fq) ω ^ z.re ∂(randSpaceMeasure Fq) := by
  classical
  set q : ℝ := (Nat.card Fq : ℝ); have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  have hq_pos : 0 < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  have hζ_pos : 0 < zetaPolyAtTwo Fq := zetaPolyAtTwo_pos
  obtain ⟨n₁, hn₁_card, hn₁⟩ := threshold_logQ_ge Fq (Real.exp 1)
  let n₂ : ℕ := Nat.ceil ((32 * zetaPolyAtTwo Fq + 4) ^ (1 / (A - 2))) + 1
  let C : ℝ := 32 * (zetaPolyAtTwo Fq) ^ 2
  refine ⟨max n₁ n₂, hn₁_card.trans (le_max_left _ _), C, by positivity, fun {n} hn {z} hz => ?_⟩
  set M : ℕ := Nat.floor (A * logQ Fq n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogQ_ge_e : Real.exp 1 ≤ logQ Fq n := hn₁ n ((le_max_left _ _).trans hn)
  have hlogQ_gt1 : 1 < logQ Fq n := lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) hlogQ_ge_e
  have hllog_ge1 : 1 ≤ Real.log (logQ Fq n) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlogQ_ge_e
  have hz_le_n : ‖z‖ ≤ (n : ℝ) := hz.trans <|
    div_le_self (Nat.cast_nonneg n) (by nlinarith [show 1 ≤ 9 * A * logQ Fq n by nlinarith])
  have hqM1_ge : (n : ℝ) ^ A ≤ q ^ (M + 1) := by
    have hqL : q ^ logQ Fq n = (n : ℝ) := by
      rw [Real.rpow_def_of_pos hq_pos, logQ_def, mul_div_cancel₀ _ hlq.ne', Real.exp_log hn_pos]
    calc (n : ℝ) ^ A = (q ^ logQ Fq n) ^ A := by rw [hqL]
      _ = q ^ (A * logQ Fq n) := by rw [← Real.rpow_mul hq_pos.le, mul_comm]
      _ ≤ q ^ ((M + 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by push_cast; exact (Nat.lt_floor_add_one _).le)
      _ = q ^ (M + 1) := Real.rpow_natCast q (M + 1)
  have hpow_A2 : 32 * zetaPolyAtTwo Fq + 4 ≤ (n : ℝ) ^ (A - 2) :=
    le_rpow_of_ceil_add_one_le (by positivity) (by linarith) ((le_max_right _ _).trans hn)
  have htail_small : 16 * zetaPolyAtTwo Fq * (n : ℝ) ^ (-(A - 2)) ≤ 1 / 2 := by
    rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  have hzP_le : ∀ P : MonicIrred Fq, M < P.1.natDegree → ‖z‖ * (polyNorm P.1 : ℝ)⁻¹ ≤ 1 / 4 :=
    fun P hPdeg => by
      have hP_inv : (polyNorm P.1 : ℝ)⁻¹ ≤ (n : ℝ) ^ (-A) := by
        rw [Real.rpow_neg hn_pos.le, P.2.1.polyNorm, Nat.cast_pow]
        exact inv_anti₀ (by positivity) (hqM1_ge.trans (pow_le_pow_right₀ (by linarith) hPdeg))
      have hpow_eq : (n : ℝ) * (n : ℝ) ^ (-A) = (n : ℝ) ^ (-(A - 1)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hnA2_le : (n : ℝ) ^ (-(A - 2)) ≤ 1 / 4 := by
        rw [Real.rpow_neg hn_pos.le, inv_le_iff_one_le_mul₀ (by positivity)]; linarith
      exact (mul_le_mul hz_le_n hP_inv (by positivity) (by positivity)).trans
        ((hpow_eq.le.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))).trans hnA2_le)
  have hM_norm : ‖∏ P ∈ monicIrredUpTo Fq M, EP Fq z P‖ ≤
      zetaPolyAtTwo Fq * ∫ ω, L1Model (Fq := Fq) ω ^ z.re ∂(randSpaceMeasure Fq) := by
    rw [Complex.norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun P _ => by
      simpa [Complex.re_add_im z] using norm_EP_le_EPReal z.re z.im P).trans
      (prod_monicIrredUpTo_EPReal_le M z.re)
  rw [integral_L1Model_cpow_eq_tprod]
  refine le_of_tendsto (tendsto_const_nhds.sub (tendsto_prod_monicIrredUpTo_EP z)).norm ?_
  filter_upwards [eventually_ge_atTop M] with N hMN
  have hsub : monicIrredUpTo Fq M ⊆ monicIrredUpTo Fq N := fun P hP =>
    (mem_monicIrredUpTo N).mpr (((mem_monicIrredUpTo M).mp hP).trans hMN)
  rw [show (∏ P ∈ monicIrredUpTo Fq M, EP Fq z P) - (∏ P ∈ monicIrredUpTo Fq N, EP Fq z P) =
      -(∏ P ∈ monicIrredUpTo Fq M, EP Fq z P) *
        ((∏ P ∈ monicIrredUpTo Fq N \ monicIrredUpTo Fq M, EP Fq z P) - 1) by
      rw [← Finset.prod_sdiff hsub]; ring, norm_mul, norm_neg]
  have hsum_bd : ∑ P ∈ monicIrredUpTo Fq N \ monicIrredUpTo Fq M, ‖EP Fq z P - 1‖ ≤
      16 * zetaPolyAtTwo Fq * (n : ℝ) ^ (-(A - 2)) := by
    have h1 : ∑ P ∈ monicIrredUpTo Fq N \ monicIrredUpTo Fq M, ‖EP Fq z P - 1‖ ≤
        8 * (‖z‖ ^ 2 + 1) * (zetaPolyAtTwo Fq * q⁻¹ ^ (M + 1)) := by
      refine (Finset.sum_le_sum fun P hP => norm_EP_sub_one_le_taylor (hzP_le P (by
        have hnot := (Finset.mem_sdiff.mp hP).2; rw [mem_monicIrredUpTo] at hnot; omega))).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_sdiff_monicIrredUpTo_inv_sq_le Fq hMN) (by positivity)
    have hz2_le : ‖z‖ ^ 2 + 1 ≤ 2 * (n : ℝ) ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg z) hz_le_n 2]
    have hqinv_le : q⁻¹ ^ (M + 1) ≤ (n : ℝ) ^ (-A) := by
      rw [inv_pow, Real.rpow_neg hn_pos.le]; exact inv_anti₀ (by positivity) hqM1_ge
    have hpow2A : (n : ℝ) ^ 2 * (n : ℝ) ^ (-A) = (n : ℝ) ^ (-(A - 2)) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; congr 1; ring
    exact (h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hz2_le (by norm_num))
      (mul_le_mul_of_nonneg_left hqinv_le hζ_pos.le) (by positivity) (by positivity))).trans_eq
      (by rw [← hpow2A]; ring)
  set S_tail : ℝ := ∑ P ∈ monicIrredUpTo Fq N \ monicIrredUpTo Fq M, ‖EP Fq z P - 1‖
  have hexp_sub : Real.exp S_tail - 1 ≤ 2 * S_tail := by
    have hnn : 0 ≤ S_tail := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hb := Real.exp_bound' hnn ((hsum_bd.trans htail_small).trans (by norm_num))
      (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hb
    nlinarith [hsum_bd.trans htail_small]
  have hprod_sub : ‖(∏ P ∈ monicIrredUpTo Fq N \ monicIrredUpTo Fq M, EP Fq z P) - 1‖ ≤
      32 * zetaPolyAtTwo Fq * (n : ℝ) ^ (-(A / 2 - 2)) :=
    (((norm_prod_sub_one_le_exp_sum _ _).trans hexp_sub).trans
      (mul_le_mul_of_nonneg_left hsum_bd zero_le_two)).trans <| by
        rw [show 2 * (16 * zetaPolyAtTwo Fq * (n : ℝ) ^ (-(A - 2))) =
          32 * zetaPolyAtTwo Fq * (n : ℝ) ^ (-(A - 2)) by ring]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) (by positivity)
  have hint_nn : 0 ≤ ∫ ω, L1Model (Fq := Fq) ω ^ z.re ∂(randSpaceMeasure Fq) :=
    (inv_pos.mpr hζ_pos).le.trans (zetaPolyAtTwo_inv_le_integral_L1Model_rpow z.re)
  exact (mul_le_mul hM_norm hprod_sub (norm_nonneg _) (by positivity)).trans_eq
    (by dsimp only [C]; rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]; ring)

end EulerProductTail

/-! ### 3. Square Sum `S1Sum` vs Random Model -/

section SquareSumBridge

private lemma card_fq_ge_five_real {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) : (5 : ℝ) ≤ (Nat.card Fq : ℝ) := by
  have : 1 < Nat.card Fq := Finite.one_lt_card
  exact_mod_cast (by omega : 5 ≤ Nat.card Fq)

private lemma integral_randPolyVar_mul_of_isCoprime {Fq : Type*} [Field Fq] [Finite Fq]
    {a b : Fq[X]} (ha : a.Monic) (hb : b.Monic) (hab : IsCoprime a b) :
    ∫ ω, randPolyVar (a * b) ω ∂(randSpaceMeasure Fq) =
      (∫ ω, randPolyVar a ω ∂(randSpaceMeasure Fq)) *
        (∫ ω, randPolyVar b ω ∂(randSpaceMeasure Fq)) := by
  classical
  have hdisj : Disjoint (UniqueFactorizationMonoid.normalizedFactors a).toFinset
      (UniqueFactorizationMonoid.normalizedFactors b).toFinset := by
    rw [toFinset_normalizedFactors_eq_monicIrredDivisors ha.ne_zero,
      toFinset_normalizedFactors_eq_monicIrredDivisors hb.ne_zero]
    exact disjoint_monicIrredDivisors_of_isCoprime ha.ne_zero hb.ne_zero hab
  have hM := UniqueFactorizationMonoid.normalizedFactors_mul ha.ne_zero hb.ne_zero
  have hca : ∀ P ∈ (UniqueFactorizationMonoid.normalizedFactors a).toFinset,
      (UniqueFactorizationMonoid.normalizedFactors b).count P = 0 := fun P hP =>
    Multiset.count_eq_zero.mpr <| by
      rw [← Multiset.mem_toFinset]; exact Finset.disjoint_left.mp hdisj hP
  have hcb : ∀ P ∈ (UniqueFactorizationMonoid.normalizedFactors b).toFinset,
      (UniqueFactorizationMonoid.normalizedFactors a).count P = 0 := fun P hP =>
    Multiset.count_eq_zero.mpr <| by
      rw [← Multiset.mem_toFinset]; exact Finset.disjoint_right.mp hdisj hP
  have hsq : IsSquare (a * b) ↔ IsSquare a ∧ IsSquare b := by
    rw [isSquare_iff_forall_even_count_normalizedFactors (ha.mul hb),
      isSquare_iff_forall_even_count_normalizedFactors ha,
      isSquare_iff_forall_even_count_normalizedFactors hb, hM, Multiset.toFinset_add]
    refine ⟨fun h => ⟨fun P hP => ?_, fun P hP => ?_⟩, fun ⟨ha_sq, hb_sq⟩ P hP => ?_⟩
    · simpa [Multiset.count_add, hca P hP] using h P (Finset.mem_union_left _ hP)
    · simpa [Multiset.count_add, hcb P hP] using h P (Finset.mem_union_right _ hP)
    · rcases Finset.mem_union.mp hP with hP | hP
      · simpa [Multiset.count_add, hca P hP] using ha_sq P hP
      · simpa [Multiset.count_add, hcb P hP] using hb_sq P hP
  rw [integral_randPolyVar (ha.mul hb), integral_randPolyVar ha, integral_randPolyVar hb]
  by_cases hfg : IsSquare (a * b)
  · obtain ⟨ha_sq, hb_sq⟩ := hsq.mp hfg
    rw [ite_eq_left_iff.mpr (fun h => absurd hfg h), ite_eq_left_iff.mpr (fun h => absurd ha_sq h),
      ite_eq_left_iff.mpr (fun h => absurd hb_sq h), hM, Multiset.toFinset_add,
      Finset.prod_union hdisj]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hfg)]
    by_cases ha_sq : IsSquare a
    · rw [ite_eq_right_iff.mpr (fun hb_sq => (hfg (hsq.mpr ⟨ha_sq, hb_sq⟩)).elim), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h ha_sq), zero_mul]

private lemma prod_monicIrredUpTo_EP_eq_tsum_smooth {Fq : Type*} [Field Fq] [Finite Fq]
    (M : ℕ) (z : ℂ) :
    ∏ P ∈ monicIrredUpTo Fq M, EP Fq z P =
      ∑' f : {f : Fq[X] // IsSmoothMonic M f},
        divPowPoly z f.1 * Complex.ofReal (∫ ω, randPolyVar f.1 ω ∂(randSpaceMeasure Fq)) /
          (polyNorm f.1 : ℂ) := by
  classical
  let g : Fq[X] → ℂ := fun f =>
    divPowPoly z f * Complex.ofReal (∫ ω, randPolyVar f ω ∂(randSpaceMeasure Fq)) /
      (polyNorm f : ℂ)
  have hg1 : g 1 = 1 := by
    dsimp only [g]
    rw [divPowPoly_one, polyNorm_one, Nat.cast_one, div_one, one_mul,
      show (fun ω => randPolyVar (1 : Fq[X]) ω) = fun _ => (1 : ℝ) from funext randPolyVar_one,
      integral_const, probReal_univ, one_smul, Complex.ofReal_one]
  have hgmul : ∀ {a b : Fq[X]}, a.Monic → b.Monic → IsCoprime a b → g (a * b) = g a * g b :=
    fun {a b} ha hb hab => by
      have hdisj : Disjoint (UniqueFactorizationMonoid.normalizedFactors a).toFinset
          (UniqueFactorizationMonoid.normalizedFactors b).toFinset := by
        rw [toFinset_normalizedFactors_eq_monicIrredDivisors ha.ne_zero,
          toFinset_normalizedFactors_eq_monicIrredDivisors hb.ne_zero]
        exact disjoint_monicIrredDivisors_of_isCoprime ha.ne_zero hb.ne_zero hab
      dsimp only [g]
      rw [divPowPoly_mul_of_disjoint z ha hb hdisj,
        integral_randPolyVar_mul_of_isCoprime ha hb hab, Complex.ofReal_mul, polyNorm_mul,
        Nat.cast_mul]; ring
  have hgpow : ∀ (P : MonicIrred Fq) (k : ℕ), g (P.1 ^ k) =
      divPowPoly z (P.1 ^ k) *
        Complex.ofReal (∫ ω, randPrimeVar P ω ^ k ∂(randSpaceMeasure Fq)) *
        (polyNorm P.1 : ℂ)⁻¹ ^ k := fun P k => by
    dsimp only [g]
    rw [show (fun ω => randPolyVar (P.1 ^ k) ω) = fun ω => randPrimeVar P ω ^ k from
      funext fun ω => by rw [randPolyVar_pow P.2.1, randPolyVar_monicIrred],
      polyNorm_pow, Nat.cast_pow, inv_pow, div_eq_mul_inv]
  rw [(summable_and_tsum_smoothMonic_mul (Fq := Fq) M g hg1 hgmul fun P _ => by
    simpa [hgpow P] using summable_norm_epTerm z P).2]
  exact Finset.prod_congr rfl fun P _ => by
    rw [EP_eq_tsum]; exact tsum_congr fun k => (hgpow P k).symm

private lemma card_monicIrredDivisors_le_natDegree {Fq : Type*} [Field Fq] [Finite Fq]
    {f : Fq[X]} (hf : f.Monic) : (monicIrredDivisors f).card ≤ f.natDegree := by
  have hdvd : ∏ P ∈ monicIrredDivisors f, P ∣ f :=
    Finset.prod_dvd_of_coprime (fun P hP Q hQ hPQ => by
      obtain ⟨hPm, hPi, _⟩ := (mem_monicIrredDivisors hf.ne_zero).mp hP
      obtain ⟨hQm, hQi, _⟩ := (mem_monicIrredDivisors hf.ne_zero).mp hQ
      exact hPi.coprime_iff_not_dvd.mpr fun hdiv => hPQ <|
        eq_of_monic_of_associated hPm hQm (hPi.associated_of_dvd hQi hdiv))
      (fun P hP => ((mem_monicIrredDivisors hf.ne_zero).mp hP).2.2)
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hf.ne_zero
  rw [Polynomial.natDegree_prod _ _ fun P hP =>
    ((mem_monicIrredDivisors hf.ne_zero).mp hP).1.ne_zero] at hdeg_le
  exact ((by simp : (monicIrredDivisors f).card = ∑ _P ∈ monicIrredDivisors f, 1).trans_le
    (Finset.sum_le_sum fun P hP => ((mem_monicIrredDivisors hf.ne_zero).mp hP).2.1.natDegree_pos)
    ).trans hdeg_le

private lemma inv_one_sub_rpow_neg_half_prod_le {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) {f : Fq[X]} (hf : f.Monic) :
    ∏ P ∈ monicIrredDivisors f, (1 - (polyNorm P : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤
      (2 : ℝ) ^ f.natDegree := by
  have hq5 := card_fq_ge_five_real hq
  have hinv_le : ∀ P ∈ monicIrredDivisors f, (polyNorm P : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 :=
    fun P hP => by
      obtain ⟨hPm, hPi, _⟩ := (mem_monicIrredDivisors hf.ne_zero).mp hP
      have h5 : (5 : ℝ) ≤ (polyNorm P : ℝ) := by
        rw [hPm.polyNorm, Nat.cast_pow]
        exact hq5.trans (le_self_pow₀ (by linarith) hPi.natDegree_pos.ne')
      have hhalf_ge : (2 : ℝ) ≤ (polyNorm P : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith)
      rw [Real.rpow_neg (by linarith), show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by simpa [one_div] using hhalf_ge)
  exact ((Finset.prod_le_prod₀ (fun P hP => inv_nonneg.mpr (by linarith [hinv_le P hP]))
    (fun P hP => (inv_le_iff_one_le_mul₀ (by linarith [hinv_le P hP])).mpr
      (by linarith [hinv_le P hP]))).trans_eq (Finset.prod_const (2 : ℝ))).trans
    (pow_le_pow_right₀ (by norm_num) (card_monicIrredDivisors_le_natDegree hf))

private lemma sum_smoothMonicsLe_two_pow_deg_bound (Fq : Type*) [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) (A : ℝ) :
    ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∀ {n : ℕ}, n₀ ≤ n →
      let M : ℕ := Nat.floor (A * logQ Fq n)
      ∀ {z : ℂ}, ‖z‖ ≤ (n : ℝ) / (logQ Fq n * Real.log (logQ Fq n)) →
        Real.sqrt ((Hn Fq n).card : ℝ) *
          ∑ f ∈ smoothMonicsLe Fq M (n / 3),
            ‖divPowPoly z f‖ / (polyNorm f : ℝ) * (2 : ℝ) ^ f.natDegree ≤
          ((Nat.card Fq : ℝ) ^ n) ^ (11 / 12 : ℝ) := by
  classical
  set q : ℝ := (Nat.card Fq : ℝ); have hq5 := card_fq_ge_five_real hq
  have hq0 : 0 < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  have hq_nhalf : q ^ (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.rpow_neg hq0.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by norm_num))
  have h1q_pos : 0 < 1 - q ^ (-(1 / 2 : ℝ)) := by linarith
  let Bσ : ℝ := 5 * (1 - q ^ (-(1 / 2 : ℝ)))⁻¹; let c_ζ : ℝ := Real.exp Bσ
  have hc_ζ_gt1 : 1 < c_ζ := Real.one_lt_exp_iff.mpr (by dsimp only [Bσ]; positivity)
  obtain ⟨n₀, hn₀, hn₀_L⟩ := threshold_logQ_ge Fq (Real.exp (12 * Real.log c_ζ))
  refine ⟨n₀, hn₀, fun {n} hn {z} hz => ?_⟩
  set M : ℕ := Nat.floor (A * logQ Fq n)
  obtain ⟨hlogQ_gt1, hllogQ_pos⟩ := one_lt_logQ_of_card_lt (Fq := Fq) (by omega : Nat.card Fq < n)
  have hsqrt_le : Real.sqrt ((Hn Fq n).card : ℝ) ≤ (q ^ n) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; refine Real.sqrt_le_sqrt ?_
    have h1 : (Hn Fq n).card ≤ Nat.card Fq ^ n := by
      rw [card_Hn_of_two_le (by omega : 2 ≤ n)]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq
        (by rw [← pow_succ, Nat.sub_add_cancel (by omega)])
    dsimp only [q]; exact_mod_cast h1
  have h2_le_sqrtq : (2 : ℝ) ≤ q ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hshift : (∑ f ∈ smoothMonicsLe Fq M (n / 3),
        ‖divPowPoly z f‖ / (polyNorm f : ℝ) * (2 : ℝ) ^ f.natDegree) ≤
      (q ^ n) ^ (1 / 3 : ℝ) *
        ∑ f ∈ smoothMonicsLe Fq M (n / 3), ‖divPowPoly z f‖ / (polyNorm f : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun f hf => ?_
    have hf_mem := mem_smoothMonicsLe.mp hf
    have hfm : f.Monic := ((isSmoothMonic_def M f).mp hf_mem.1).1
    have hPpos : 0 < (polyNorm f : ℝ) := by rw [hfm.polyNorm, Nat.cast_pow]; positivity
    have h2f : (2 : ℝ) ^ f.natDegree ≤ (polyNorm f : ℝ) ^ (1 / 2 : ℝ) := by
      rw [hfm.polyNorm, Nat.cast_pow, ← Real.rpow_natCast q, ← Real.rpow_mul hq0.le,
        mul_comm (f.natDegree : ℝ) (1 / 2 : ℝ), Real.rpow_mul hq0.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ zero_le_two h2_le_sqrtq _
    have hnorm_le : (polyNorm f : ℝ) ≤ (q ^ n) ^ (1 / 3 : ℝ) := by
      rw [hfm.polyNorm, Nat.cast_pow, ← Real.rpow_natCast q, ← Real.rpow_natCast q,
        ← Real.rpow_mul hq0.le]
      have h3 : (3 : ℝ) * (f.natDegree : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_left 3 hf_mem.2).trans (Nat.mul_div_le n 3)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hpow_eq : (polyNorm f : ℝ) ^ (1 / 2 : ℝ) / (polyNorm f : ℝ) =
        (polyNorm f : ℝ) / (polyNorm f : ℝ) ^ (3 / 2 : ℝ) := by
      rw [div_eq_div_iff hPpos.ne' (Real.rpow_pos_of_pos hPpos _).ne', ← Real.rpow_add hPpos,
        show (1 / 2 : ℝ) + 3 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    calc _ ≤ ‖divPowPoly z f‖ / (polyNorm f : ℝ) * (polyNorm f : ℝ) ^ (1 / 2 : ℝ) := by gcongr
      _ = (polyNorm f : ℝ) * (‖divPowPoly z f‖ / (polyNorm f : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [show ‖divPowPoly z f‖ / (polyNorm f : ℝ) * (polyNorm f : ℝ) ^ (1 / 2 : ℝ) =
            ‖divPowPoly z f‖ * ((polyNorm f : ℝ) ^ (1 / 2 : ℝ) / (polyNorm f : ℝ)) by ring,
            hpow_eq]; ring
      _ ≤ _ := by gcongr
  have hsum_32 : (∑ f ∈ smoothMonicsLe Fq M (n / 3),
        ‖divPowPoly z f‖ / (polyNorm f : ℝ) ^ (3 / 2 : ℝ)) ≤ c_ζ ^ ‖z‖ := by
    set κ : ℝ := ‖z‖; have hκ : 0 ≤ κ := norm_nonneg z
    obtain ⟨hmaj_sum, hmaj_eq⟩ := summable_and_tsum_smooth_real_majorant (Fq := Fq) M hκ
      (σ := 3 / 2) (by norm_num)
    let emb : {f : Fq[X] // f ∈ smoothMonicsLe Fq M (n / 3)} →
        {f : Fq[X] // IsSmoothMonic M f} := fun f => ⟨f.1, (mem_smoothMonicsLe.mp f.2).1⟩
    have hemb : Function.Injective emb := fun _ _ h =>
      Subtype.ext (congrArg (Subtype.val : {f : Fq[X] // IsSmoothMonic M f} → Fq[X]) h)
    have hfin_le : (∑ f ∈ smoothMonicsLe Fq M (n / 3),
          ‖divPowPoly z f‖ / (polyNorm f : ℝ) ^ (3 / 2 : ℝ)) ≤
        ∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (-κ) := by
      rw [← hmaj_eq]
      refine ((Finset.sum_le_sum fun f _ => div_le_div_of_nonneg_right
        (norm_divPowPoly_le_re le_rfl f) (by positivity)).trans_eq ?_).trans
        (hmaj_sum.sum_le_tsum ((smoothMonicsLe Fq M (n / 3)).attach.image emb) fun f _ =>
          div_nonneg (divPowPoly_ofReal_eq_re_and_nonneg hκ f.1).2 (by positivity))
      rw [Finset.sum_image (fun _ _ _ _ h => hemb h)]; exact (Finset.sum_attach _ _).symm
    have hsum_deg : ∑ P ∈ monicIrredUpTo Fq M, (polyNorm P.1 : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ := by
      rw [monicIrredUpTo_def, Finset.sum_biUnion
        (pairwiseDisjoint_monicIrredOfNatDegree.subset (Set.subset_univ _))]
      have hd_le : ∀ d ∈ Finset.Icc 1 M,
          ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ) ^ (-(3 / 2 : ℝ)) ≤
            (q ^ (-(1 / 2 : ℝ))) ^ d := fun d hd => by
        have hd1 := (Finset.mem_Icc.mp hd).1
        rw [Finset.sum_congr rfl fun P hP => by
            rw [P.2.1.polyNorm, (mem_monicIrredOfNatDegree d).mp hP, Nat.cast_pow],
          Finset.sum_const, card_monicIrredOfNatDegree, nsmul_eq_mul]
        have hpi : (piPoly Fq d : ℝ) ≤ q ^ d :=
          (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hd1 : (1 : ℝ) ≤ d)).trans
            (by simpa [q] using Nat.cast_le (α := ℝ).mpr (nat_mul_piPoly_le (F := Fq) hd1))
        refine (mul_le_mul_of_nonneg_right hpi (by positivity)).trans_eq ?_
        rw [← Real.rpow_natCast q d, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0,
          ← Real.rpow_natCast (q ^ (-(1 / 2 : ℝ))) d, ← Real.rpow_mul hq0.le]; congr 1; ring
      exact ((Finset.sum_le_sum hd_le).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun d hd => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2))
        (fun _ _ _ => by positivity))).trans
        (((summable_geometric_of_lt_one (by positivity) hq_nhalf).sum_le_tsum _
          (fun _ _ => by positivity)).trans_eq
            (tsum_geometric_of_lt_one (by positivity) hq_nhalf))
    have hP_lt : ∀ P : MonicIrred Fq, (polyNorm P.1 : ℝ) ^ (-(3 / 2 : ℝ)) < 3 / 4 := fun P =>
      rpow_neg_lt_three_quarters (two_le_polyNorm_monicIrred_real P) (by norm_num)
    have hprod_le : ∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (-κ) ≤
        ∏ P ∈ monicIrredUpTo Fq M, Real.exp (κ * (5 * (polyNorm P.1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
      Finset.prod_le_prod₀ (fun P _ => Real.rpow_nonneg (by linarith [hP_lt P]) _) fun P _ => by
        have hx := hP_lt P; have h1 := one_sub_rpow_neg_le_exp hx.le hκ
        have : 0 ≤ (polyNorm P.1 : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
        exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith) hκ))
    refine (hfin_le.trans hprod_le).trans ?_
    rw [← Real.exp_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm Bσ κ]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum_deg (by norm_num)) hκ)
  have hc_pow : c_ζ ^ ‖z‖ ≤ (q ^ n) ^ (1 / 12 : ℝ) := by
    refine (Real.rpow_le_rpow_of_exponent_le hc_ζ_gt1.le hz).trans ?_
    have h12 : 12 * Real.log c_ζ ≤ Real.log (logQ Fq n) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hn₀_L n hn)
    rw [Real.rpow_def_of_pos (by positivity : 0 < c_ζ),
      Real.rpow_def_of_pos (by positivity : 0 < q ^ n), Real.log_pow, Real.exp_le_exp]
    have h1 : Real.log c_ζ * ((n : ℝ) / (logQ Fq n * Real.log (logQ Fq n))) ≤
        (1 / 12 : ℝ) * ((n : ℝ) / logQ Fq n) := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h12 (show 0 ≤ (n : ℝ) * logQ Fq n by positivity)]
    have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
      have hlogq_gt1 : 1 < Real.log q := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by linarith))
      rw [logQ_def] at hlogQ_gt1; linarith [(one_lt_div hlq).mp hlogQ_gt1]
    have h2 : (1 / 12 : ℝ) * ((n : ℝ) / logQ Fq n) ≤ (n : ℝ) * Real.log q * (1 / 12) := by
      rw [show (1 / 12 : ℝ) * ((n : ℝ) / logQ Fq n) =
          ((n : ℝ) * Real.log q * (1 / 12)) / Real.log (n : ℝ) by
        rw [logQ_def]; dsimp only [q]; field_simp [hlq.ne', (by linarith : Real.log (n : ℝ) ≠ 0)]]
      exact div_le_self (by positivity) hlogn_gt1.le
    linarith
  have h1112 : (q ^ n) ^ (1 / 2 : ℝ) * ((q ^ n) ^ (1 / 3 : ℝ) * (q ^ n) ^ (1 / 12 : ℝ)) =
      (q ^ n) ^ (11 / 12 : ℝ) := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; congr 1; norm_num
  have hmul1 : Real.sqrt ((Hn Fq n).card : ℝ) *
        ∑ f ∈ smoothMonicsLe Fq M (n / 3),
          ‖divPowPoly z f‖ / (polyNorm f : ℝ) * (2 : ℝ) ^ f.natDegree ≤
      (q ^ n) ^ (1 / 2 : ℝ) * ((q ^ n) ^ (1 / 3 : ℝ) * c_ζ ^ ‖z‖) :=
    (mul_le_mul hsqrt_le hshift (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).trans
      (by gcongr)
  exact hmul1.trans ((by gcongr : _ ≤ (q ^ n) ^ (1 / 2 : ℝ) *
    ((q ^ n) ^ (1 / 3 : ℝ) * (q ^ n) ^ (1 / 12 : ℝ))).trans_eq h1112)

private lemma exp_neg_n_div_logQ_le_rpow (Fq : Type*) [Field Fq] [Finite Fq]
    {δ b : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      Real.exp (-δ * ((n : ℝ) / logQ Fq n)) ≤ (n : ℝ) ^ (-b) := by
  set q : ℝ := (Nat.card Fq : ℝ); have hq0 : 0 < q := by linarith [two_le_card_fq_real (Fq := Fq)]
  have hlq : 0 < Real.log q := Real.log_pos (by linarith [two_le_card_fq_real (Fq := Fq)])
  let c : ℝ := b * Real.log q
  obtain ⟨n₀, hn₀, hL⟩ := threshold_logQ_ge Fq (max 1 (6 * c / (δ * Real.log q ^ 3)))
  refine ⟨n₀, hn₀, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set L : ℝ := logQ Fq n; have hL_ge := hL n hn
  have hL_pos : 0 < L := by linarith [(le_max_left _ _).trans hL_ge]
  have hlogn : Real.log (n : ℝ) = L * Real.log q := by
    dsimp only [L]; rw [logQ_def, div_mul_cancel₀ _ hlq.ne']
  have hpow : (L * Real.log q) ^ 3 / 6 ≤ (n : ℝ) := by
    have h1 := Real.pow_div_factorial_le_exp (L * Real.log q) (by positivity) 3
    rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num] at h1
    exact h1.trans_eq (by rw [← hlogn, Real.exp_log hn_pos])
  have hmul : 6 * c ≤ δ * Real.log q ^ 3 * L :=
    (div_le_iff₀' (by positivity)).mp ((le_max_right _ _).trans hL_ge)
  have hquad : c * L ^ 2 ≤ δ * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hmul (sq_nonneg L)
    linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num)).mp hpow) hδ.le]
  rw [Real.rpow_def_of_pos hn_pos, Real.exp_le_exp]
  have hdiv : b * Real.log (n : ℝ) ≤ δ * ((n : ℝ) / L) := by
    rw [hlogn, mul_div_assoc', le_div_iff₀ hL_pos]
    exact (show b * (L * Real.log q) * L = c * L ^ 2 by dsimp only [c]; ring).le.trans hquad
  linarith

/-- Master bridge comparing `(S1Sum + S2Sum) / |H_n|` to `E[L(1, 𝕏)^z]` for any `A > 4`. -/
private lemma avg_S1_add_S2_sub_integral_bound (Fq : Type*) [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) {A : ℝ} (hA : 4 < A) :
    ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      let M : ℕ := Nat.floor (A * logQ Fq n)
      ∀ {z : ℂ}, ‖z‖ ≤ (n : ℝ) / (9 * A * logQ Fq n * Real.log (logQ Fq n)) →
        ‖((Hn Fq n).card : ℂ)⁻¹ * (S1Sum Fq n M z + S2Sum Fq n M z) -
            ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ z ∂(randSpaceMeasure Fq)‖ ≤
          (C / (n : ℝ) ^ (A / 2 - 2)) *
            ∫ ω, L1Model (Fq := Fq) ω ^ z.re ∂(randSpaceMeasure Fq) := by
  classical
  have hodd : ¬ 2 ∣ Nat.card Fq := by omega
  set q : ℝ := (Nat.card Fq : ℝ); have hq5 := card_fq_ge_five_real hq
  have hq0 : 0 < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  have hζ_pos : 0 < zetaPolyAtTwo Fq := zetaPolyAtTwo_pos
  obtain ⟨n_ep, hn_ep_c, C_ep, hC_ep, h_ep⟩ := smooth_prod_EP_tail_bound Fq hA
  obtain ⟨C_tail, hC_tail, h_tail⟩ := smooth_tail_norm_le Fq hA
  obtain ⟨n_s1, _, h_s1⟩ := sum_smoothMonicsLe_two_pow_deg_bound Fq hq A
  obtain ⟨C_s2, hC_s2, h_s2⟩ := s2Sum_bound Fq hq hA
  obtain ⟨n_d1, _, hn_d1⟩ := exp_neg_n_div_logQ_le_rpow Fq
    (δ := Real.log q / 12) (b := A / 2 - 2) (by positivity)
  obtain ⟨n_d2, _, hn_d2⟩ := exp_neg_n_div_logQ_le_rpow Fq
    (δ := Real.log q / (9 * A)) (b := A / 2 - 2) (by positivity)
  let C : ℝ := C_ep + zetaPolyAtTwo Fq * (2 + 2 * C_s2 + C_tail)
  refine ⟨max (max n_ep n_s1) (max n_d1 n_d2),
    hn_ep_c.trans ((le_max_left _ _).trans (le_max_left _ _)), C, by positivity,
    fun {n} hn {z} hz => ?_⟩
  set M : ℕ := Nat.floor (A * logQ Fq n)
  have hn_gt : Nat.card Fq < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hlogQ_gt1, hllogQ_pos⟩ := one_lt_logQ_of_card_lt hn_gt
  have hz_1 : ‖z‖ ≤ (n : ℝ) / (logQ Fq n * Real.log (logQ Fq n)) :=
    hz.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
      (by nlinarith [mul_pos (by linarith : 0 < logQ Fq n) hllogQ_pos]))
  have hinv_Hn : ((Hn Fq n).card : ℝ)⁻¹ ≤ 2 * (q ^ n)⁻¹ := by
    have hHn_ge : (1 / 2 : ℝ) * q ^ n ≤ ((Hn Fq n).card : ℝ) := by
      rw [card_Hn_of_two_le (by omega : 2 ≤ n), Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub (by omega : 1 ≤ Nat.card Fq), Nat.cast_one,
        show q ^ n = q ^ (n - 1) * q by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      nlinarith [show 0 ≤ q ^ (n - 1) by positivity]
    simpa [mul_inv, mul_comm] using inv_anti₀ (by positivity : 0 < (1 / 2 : ℝ) * q ^ n) hHn_ge
  have hdec_pow : ∀ {r : ℝ}, r ≤ 11 / 12 →
      (q ^ n)⁻¹ * (q ^ n) ^ r ≤ (n : ℝ) ^ (-(A / 2 - 2)) := fun {r} hr => by
    have hqnp : 0 < q ^ n := by positivity
    have hle1 : (q ^ n)⁻¹ * (q ^ n) ^ r ≤ Real.exp (-(Real.log q / 12) * (n : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hqnp, Real.rpow_def_of_pos hqnp, Real.log_pow,
        Real.exp_le_exp]; nlinarith [mul_pos hn_pos hlq]
    refine hle1.trans ((Real.exp_le_exp.mpr ?_).trans
      (hn_d1 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))))
    linarith [mul_le_mul_of_nonneg_left (div_le_self (Nat.cast_nonneg n) hlogQ_gt1.le)
      (show 0 ≤ Real.log q / 12 by positivity)]
  have hdec2 : (q ^ n) ^ (-1 / (9 * A * logQ Fq n)) ≤ (n : ℝ) ^ (-(A / 2 - 2)) := by
    rw [show (q ^ n) ^ (-1 / (9 * A * logQ Fq n)) =
        Real.exp (-(Real.log q / (9 * A)) * ((n : ℝ) / logQ Fq n)) by
      rw [← Real.rpow_natCast q n, ← Real.rpow_mul hq0.le, Real.rpow_def_of_pos hq0]; congr 1; ring]
    exact hn_d2 n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  let g : Fq[X] → ℂ := fun f =>
    divPowPoly z f * Complex.ofReal (∫ ω, randPolyVar f ω ∂(randSpaceMeasure Fq)) /
      (polyNorm f : ℂ)
  let S1Main : ℂ := ∑ f ∈ smoothMonicsLe Fq M (n / 3), g f
  have hS1Main_eq : S1Main = ∑ f ∈ (smoothMonicsLe Fq M (n / 3)).filter (fun f => IsSquare f),
      divPowPoly z f / (polyNorm f : ℂ) *
        ∏ P ∈ monicIrredDivisors f, (1 + (polyNorm P : ℂ)⁻¹)⁻¹ := by
    have hzero : ∑ f ∈ (smoothMonicsLe Fq M (n / 3)).filter (fun f => ¬ IsSquare f), g f = 0 :=
      Finset.sum_eq_zero fun f hf => by
        have hfm : f.Monic := ((isSmoothMonic_def M f).mp
          (mem_smoothMonicsLe.mp (Finset.mem_filter.mp hf).1).1).1
        dsimp only [g]
        rw [integral_randPolyVar_of_not_isSquare hfm (Finset.mem_filter.mp hf).2,
          Complex.ofReal_zero, mul_zero, zero_div]
    dsimp only [S1Main]
    rw [← Finset.sum_filter_add_sum_filter_not (smoothMonicsLe Fq M (n / 3)) (fun f => IsSquare f),
      hzero, add_zero]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hfm : f.Monic := ((isSmoothMonic_def M f).mp
      (mem_smoothMonicsLe.mp (Finset.mem_filter.mp hf).1).1).1
    have hsq : IsSquare f := (Finset.mem_filter.mp hf).2
    dsimp only [g]
    rw [integral_randPolyVar hfm, ite_eq_left_iff.mpr (fun h => absurd hsq h),
      toFinset_normalizedFactors_eq_monicIrredDivisors hfm.ne_zero, Complex.ofReal_prod,
      show (∏ P ∈ monicIrredDivisors f, (((1 + (polyNorm P : ℝ)⁻¹)⁻¹ : ℝ) : ℂ)) =
          ∏ P ∈ monicIrredDivisors f, (1 + (polyNorm P : ℂ)⁻¹)⁻¹ from
        Finset.prod_congr rfl fun _ _ => by push_cast; rfl]; ring
  have hS1_err : ‖((Hn Fq n).card : ℂ)⁻¹ * S1Sum Fq n M z - S1Main‖ ≤
      2 * (n : ℝ) ^ (-(A / 2 - 2)) := by
    rw [show ((Hn Fq n).card : ℂ)⁻¹ * S1Sum Fq n M z - S1Main =
        ((Hn Fq n).card : ℂ)⁻¹ * (S1Sum Fq n M z - ((Hn Fq n).card : ℂ) * S1Main) by
      field_simp [Nat.cast_ne_zero.mpr (card_Hn_pos n).ne'], norm_mul, norm_inv,
      Complex.norm_natCast]
    have hdiff_le : ‖S1Sum Fq n M z - ((Hn Fq n).card : ℂ) * S1Main‖ ≤ (q ^ n) ^ (11 / 12 : ℝ) := by
      have hS1 : S1Sum Fq n M z = ∑ f ∈ (smoothMonicsLe Fq M (n / 3)).filter (fun f => IsSquare f),
          divPowPoly z f / (polyNorm f : ℂ) * ∑ D ∈ Hn Fq n, dirichletEval (chiD Fq D) f := rfl
      rw [hS1Main_eq, hS1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ f ∈ (smoothMonicsLe Fq M (n / 3)).filter (fun f => IsSquare f),
          ‖divPowPoly z f / (polyNorm f : ℂ) * (∑ D ∈ Hn Fq n, dirichletEval (chiD Fq D) f) -
            ((Hn Fq n).card : ℂ) * (divPowPoly z f / (polyNorm f : ℂ) *
              ∏ P ∈ monicIrredDivisors f, (1 + (polyNorm P : ℂ)⁻¹)⁻¹)‖ ≤
          Real.sqrt ((Hn Fq n).card : ℝ) *
            (‖divPowPoly z f‖ / (polyNorm f : ℝ) * (2 : ℝ) ^ f.natDegree) := fun f hf => by
        have hfm : f.Monic := ((isSmoothMonic_def M f).mp
          (mem_smoothMonicsLe.mp (Finset.mem_filter.mp hf).1).1).1
        rw [show divPowPoly z f / (polyNorm f : ℂ) *
              (∑ D ∈ Hn Fq n, dirichletEval (chiD Fq D) f) -
            ((Hn Fq n).card : ℂ) * (divPowPoly z f / (polyNorm f : ℂ) *
              ∏ P ∈ monicIrredDivisors f, (1 + (polyNorm P : ℂ)⁻¹)⁻¹) =
            (divPowPoly z f / (polyNorm f : ℂ)) *
              ((∑ D ∈ Hn Fq n, dirichletEval (chiD Fq D) f) - ((Hn Fq n).card : ℂ) *
                ∏ P ∈ monicIrredDivisors f, (1 + (polyNorm P : ℂ)⁻¹)⁻¹) by ring,
          norm_mul, norm_div, Complex.norm_natCast]
        exact (mul_le_mul_of_nonneg_left ((orthogonality_isSquare hodd (by omega) hfm
          (Finset.mem_filter.mp hf).2).trans (mul_le_mul_of_nonneg_left
            (inv_one_sub_rpow_neg_half_prod_le hq hfm) (Real.sqrt_nonneg _)))
          (by positivity)).trans_eq (by ring)
      have hsub_sum : ∑ f ∈ (smoothMonicsLe Fq M (n / 3)).filter (fun f => IsSquare f),
            Real.sqrt ((Hn Fq n).card : ℝ) *
              (‖divPowPoly z f‖ / (polyNorm f : ℝ) * (2 : ℝ) ^ f.natDegree) ≤
          Real.sqrt ((Hn Fq n).card : ℝ) * ∑ f ∈ smoothMonicsLe Fq M (n / 3),
            ‖divPowPoly z f‖ / (polyNorm f : ℝ) * (2 : ℝ) ^ f.natDegree := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ => by positivity) (Real.sqrt_nonneg _)
      exact (((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans hsub_sum).trans
        (h_s1 ((le_max_right _ _).trans ((le_max_left _ _).trans hn)) hz_1)
    exact ((mul_le_mul hinv_Hn hdiff_le (norm_nonneg _) (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (hdec_pow le_rfl) zero_le_two)
  have hS2_err : ‖((Hn Fq n).card : ℂ)⁻¹ * S2Sum Fq n M z‖ ≤
      2 * C_s2 * (n : ℝ) ^ (-(A / 2 - 2)) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hS2_le : ‖S2Sum Fq n M z‖ ≤ C_s2 * (q ^ n) ^ (6 / 7 : ℝ) :=
      (le_mul_of_one_le_left (norm_nonneg _)
        (by linarith [Real.rpow_nonneg hn_pos.le (-(A / 2 - 2))])).trans (h_s2 hn_gt hz_1)
    exact ((mul_le_mul hinv_Hn hS2_le (norm_nonneg _) (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (hdec_pow (by norm_num)) (by positivity))
  have hTail_err : ‖S1Main - ∏ P ∈ monicIrredUpTo Fq M, EP Fq z P‖ ≤
      C_tail * (n : ℝ) ^ (-(A / 2 - 2)) := by
    rw [norm_sub_rev, prod_monicIrredUpTo_EP_eq_tsum_smooth]
    refine ((norm_tsum_smooth_sub_sum_le_of_norm_le M (n / 3) z g fun {f} _ => ?_).trans
      (h_tail hn_gt hz)).trans (mul_le_mul_of_nonneg_left hdec2 hC_tail.le)
    dsimp only [g]; rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast]
    have hE_le : ‖∫ ω, randPolyVar f ω ∂(randSpaceMeasure Fq)‖ ≤ 1 :=
      (norm_integral_le_integral_norm _).trans <|
        (integral_mono_ae (integrable_randPolyVar f).norm (integrable_const 1)
          (by filter_upwards [ae_abs_randPolyVar_le_one f] with ω hω
              simpa [Real.norm_eq_abs] using hω)).trans_eq (by simp)
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) hE_le) (Nat.cast_nonneg _)
  have hEP_err := h_ep ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) hz
  have h1_le_int : (1 : ℝ) ≤
      zetaPolyAtTwo Fq * ∫ ω, L1Model (Fq := Fq) ω ^ z.re ∂(randSpaceMeasure Fq) := by
    simpa [mul_inv_cancel₀ hζ_pos.ne'] using mul_le_mul_of_nonneg_left
      (zetaPolyAtTwo_inv_le_integral_L1Model_rpow (Fq := Fq) z.re) hζ_pos.le
  set a1 := ((Hn Fq n).card : ℂ)⁻¹ * S1Sum Fq n M z - S1Main
  set a2 := ((Hn Fq n).card : ℂ)⁻¹ * S2Sum Fq n M z
  set a3 := S1Main - ∏ P ∈ monicIrredUpTo Fq M, EP Fq z P
  set a4 := (∏ P ∈ monicIrredUpTo Fq M, EP Fq z P) -
    ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ z ∂(randSpaceMeasure Fq)
  rw [show ((Hn Fq n).card : ℂ)⁻¹ * (S1Sum Fq n M z + S2Sum Fq n M z) -
      ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ z ∂(randSpaceMeasure Fq) = a1 + a2 + a3 + a4 by
    dsimp only [a1, a2, a3, a4]; ring]
  have hfirst : (2 + 2 * C_s2 + C_tail) * (n : ℝ) ^ (-(A / 2 - 2)) ≤
      (zetaPolyAtTwo Fq * (2 + 2 * C_s2 + C_tail) / (n : ℝ) ^ (A / 2 - 2)) *
        ∫ ω, L1Model (Fq := Fq) ω ^ z.re ∂(randSpaceMeasure Fq) :=
    ((mul_le_mul_of_nonneg_left h1_le_int (by positivity)).trans_eq' (mul_one _)).trans_eq
      (by rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]; ring)
  have hsum_C : (zetaPolyAtTwo Fq * (2 + 2 * C_s2 + C_tail) / (n : ℝ) ^ (A / 2 - 2)) *
        ∫ ω, L1Model (Fq := Fq) ω ^ z.re ∂(randSpaceMeasure Fq) +
      (C_ep / (n : ℝ) ^ (A / 2 - 2)) *
        ∫ ω, L1Model (Fq := Fq) ω ^ z.re ∂(randSpaceMeasure Fq) =
      (C / (n : ℝ) ^ (A / 2 - 2)) *
        ∫ ω, L1Model (Fq := Fq) ω ^ z.re ∂(randSpaceMeasure Fq) := by dsimp only [C]; ring
  linarith [norm_add_le (a1 + a2 + a3) a4, norm_add_le (a1 + a2) a3, norm_add_le a1 a2]

end SquareSumBridge

/-! ### 4. `Lemma 3.4` -/

section RelateChiToX

private lemma norm_avg_L1ChiD_sub_avg_S1_add_S2_le (Fq : Type*) [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) {A : ℝ} (hA : 4 < A) :
    ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      let M : ℕ := Nat.floor (A * logQ Fq n)
      ∀ {z : ℂ}, ‖z‖ ≤ (n : ℝ) / (9 * A * logQ Fq n * Real.log (logQ Fq n)) →
        ‖((Hn Fq n).card : ℂ)⁻¹ * (∑ D ∈ Hn Fq n, (L1ChiD Fq D) ^ z) -
            ((Hn Fq n).card : ℂ)⁻¹ * (S1Sum Fq n M z + S2Sum Fq n M z)‖ ≤
          (C / (n : ℝ) ^ (A / 2 - 2)) *
            (((Hn Fq n).card : ℝ)⁻¹ * ∑ D ∈ Hn Fq n, L1ChiDReal Fq D ^ z.re) := by
  have hodd : ¬ 2 ∣ Nat.card Fq := by omega
  obtain ⟨n₁, hn₁, C_k, hC_k, hkey⟩ := keylemma_nine Fq hq hA
  let n₂ : ℕ := Nat.ceil ((2 * C_k) ^ (1 / (A / 2 - 2))) + 1
  refine ⟨max n₁ n₂, hn₁.trans (le_max_left _ _), 2 * C_k, by positivity,
    fun {n} hn {z} hz => ?_⟩
  set M : ℕ := Nat.floor (A * logQ Fq n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCk_half : C_k / (n : ℝ) ^ (A / 2 - 2) ≤ 1 / 2 := by
    have hpow := le_rpow_of_ceil_add_one_le (by positivity) (show 0 < A / 2 - 2 by linarith)
      ((le_max_right _ _).trans hn)
    rw [div_le_iff₀ (by positivity)]; linarith
  rw [← smoothMonicsLe_sum_split_isSquare, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast,
    ← Finset.sum_sub_distrib]
  have hsum_le : ‖∑ D ∈ Hn Fq n, ((L1ChiD Fq D) ^ z -
        ∑ f ∈ smoothMonicsLe Fq M (n / 3),
          dirichletEval (chiD Fq D) f * divPowPoly z f / (polyNorm f : ℂ))‖ ≤
      (2 * C_k / (n : ℝ) ^ (A / 2 - 2)) * ∑ D ∈ Hn Fq n, L1ChiDReal Fq D ^ z.re := by
    rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun D hD => ?_)
    obtain ⟨E, hE_bd, hE_eq⟩ := hkey ((le_max_left _ _).trans hn) hD hz
    have h1E_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + E‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (-E)
      rw [sub_neg_eq_add, norm_one, norm_neg] at hrev; linarith [hE_bd.trans hCk_half]
    have h1E_ne : (1 : ℂ) + E ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1E_ge; linarith
    have hLpos := L1ChiD_real_and_pos hodd (by omega : 1 ≤ n) hD
    rw [show (L1ChiD Fq D) ^ z - (∑ f ∈ smoothMonicsLe Fq M (n / 3),
          dirichletEval (chiD Fq D) f * divPowPoly z f / (polyNorm f : ℂ)) =
        (E / (1 + E)) * (L1ChiD Fq D) ^ z by rw [hE_eq]; field_simp [h1E_ne]; ring,
      norm_mul, norm_div, hLpos.1, Complex.norm_cpow_eq_rpow_re_of_pos hLpos.2]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div₀ (by positivity) hE_bd (by norm_num) h1E_ge).trans_eq (by ring))
      (Real.rpow_nonneg hLpos.2.le _)
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)

/-- Strengthened real **`Lemma 3.4`** with denominator constant `234 = 9 * 26`. -/
theorem relatechitoX_real_nine (Fq : Type*) [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) :
    ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {r : ℝ}, |r| ≤ (n : ℝ) / (234 * logQ Fq n * Real.log (logQ Fq n)) →
        |((Hn Fq n).card : ℝ)⁻¹ * (∑ D ∈ Hn Fq n, L1ChiDReal Fq D ^ r) -
            ∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq)| ≤
          (C / (n : ℝ) ^ 11) *
            ∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq) := by
  have hodd : ¬ 2 ∣ Nat.card Fq := by omega
  obtain ⟨n₁, hn₁, C_S, hC_S, hS⟩ := avg_S1_add_S2_sub_integral_bound Fq hq (A := 26) (by norm_num)
  obtain ⟨n₂, hn₂, C_k, hC_k, hk⟩ :=
    norm_avg_L1ChiD_sub_avg_S1_add_S2_le Fq hq (A := 26) (by norm_num)
  let n₃ : ℕ := Nat.ceil ((4 * (C_k + C_S)) ^ (1 / 11 : ℝ)) + 1
  refine ⟨max (max n₁ n₂) n₃, hn₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
    2 * C_k + C_S, by positivity, fun {n} hn {r} hr => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h11 : (n : ℝ) ^ ((26 : ℝ) / 2 - 2) = (n : ℝ) ^ (11 : ℕ) := by
    rw [show (26 : ℝ) / 2 - 2 = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hz : ‖(r : ℂ)‖ ≤ (n : ℝ) / (9 * (26 : ℝ) * logQ Fq n * Real.log (logQ Fq n)) := by
    rw [Complex.norm_real, Real.norm_eq_abs]; convert hr using 2; norm_num
  have hS_r := hS ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) hz
  have hk_r := hk ((le_max_right _ _).trans ((le_max_left _ _).trans hn)) hz
  rw [h11, Complex.ofReal_re] at hS_r hk_r
  set M_r : ℝ := ((Hn Fq n).card : ℝ)⁻¹ * ∑ D ∈ Hn Fq n, L1ChiDReal Fq D ^ r
  set X_r : ℝ := ∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq)
  have hM_eq : ((Hn Fq n).card : ℂ)⁻¹ * (∑ D ∈ Hn Fq n, (L1ChiD Fq D) ^ (r : ℂ)) = (M_r : ℂ) := by
    dsimp only [M_r]; push_cast; congr 1
    exact Finset.sum_congr rfl fun D hD => by
      have hL := L1ChiD_real_and_pos hodd (by omega : 1 ≤ n) hD
      rw [hL.1, Complex.ofReal_cpow hL.2.le]
  have habs_le : |M_r - X_r| ≤ (C_k / (n : ℝ) ^ 11) * M_r + (C_S / (n : ℝ) ^ 11) * X_r := by
    have htri :
        ‖(M_r : ℂ) - (X_r : ℂ)‖ ≤ (C_k / (n : ℝ) ^ 11) * M_r + (C_S / (n : ℝ) ^ 11) * X_r := by
      rw [← hM_eq, ← integral_L1Model_cpow_ofReal r]
      set S_avg := ((Hn Fq n).card : ℂ)⁻¹ *
        (S1Sum Fq n (Nat.floor (26 * logQ Fq n)) (r : ℂ) +
          S2Sum Fq n (Nat.floor (26 * logQ Fq n)) (r : ℂ))
      rw [show ((Hn Fq n).card : ℂ)⁻¹ * (∑ D ∈ Hn Fq n, (L1ChiD Fq D) ^ (r : ℂ)) -
          ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ (r : ℂ) ∂(randSpaceMeasure Fq) =
        (((Hn Fq n).card : ℂ)⁻¹ * (∑ D ∈ Hn Fq n, (L1ChiD Fq D) ^ (r : ℂ)) - S_avg) +
        (S_avg - ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ (r : ℂ) ∂(randSpaceMeasure Fq)) by ring]
      exact (norm_add_le _ _).trans (add_le_add hk_r hS_r)
    simpa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using htri
  have hsmall : (C_k + C_S) / (n : ℝ) ^ 11 ≤ 1 / 4 := by
    have hpow := le_rpow_of_ceil_add_one_le (by positivity) (by norm_num : (0 : ℝ) < 11)
      ((le_max_right _ _).trans hn)
    rw [show (n : ℝ) ^ (11 : ℝ) = (n : ℝ) ^ (11 : ℕ) by norm_cast] at hpow
    rw [div_le_iff₀ (by positivity)]; linarith
  have hM_nn : 0 ≤ M_r := mul_nonneg (by positivity) (Finset.sum_nonneg fun D hD =>
    Real.rpow_nonneg (L1ChiDReal_pos hodd (by omega) hD).le _)
  have hX_nn : 0 ≤ X_r := (inv_pos.mpr (zetaPolyAtTwo_pos (Fq := Fq))).le.trans
    (zetaPolyAtTwo_inv_le_integral_L1Model_rpow r)
  have hM_le_2X : M_r ≤ 2 * X_r := by
    have hsplit : (C_k + C_S) / (n : ℝ) ^ 11 = C_k / (n : ℝ) ^ 11 + C_S / (n : ℝ) ^ 11 := by ring
    have hCk_le : C_k / (n : ℝ) ^ 11 ≤ 1 / 4 := by
      linarith [show 0 ≤ C_S / (n : ℝ) ^ 11 by positivity]
    have hCS_le : C_S / (n : ℝ) ^ 11 ≤ 1 / 4 := by
      linarith [show 0 ≤ C_k / (n : ℝ) ^ 11 by positivity]
    linarith [(abs_le.mp habs_le).2, mul_le_mul_of_nonneg_right hCk_le hM_nn,
      mul_le_mul_of_nonneg_right hCS_le hX_nn]
  have := mul_le_mul_of_nonneg_left hM_le_2X (show 0 ≤ C_k / (n : ℝ) ^ 11 by positivity)
  linarith [show (C_k / (n : ℝ) ^ 11) * (2 * X_r) + (C_S / (n : ℝ) ^ 11) * X_r =
    ((2 * C_k + C_S) / (n : ℝ) ^ 11) * X_r by ring]

/-- Strengthened complex **`Lemma 3.4`** with denominator constant `234 = 9 * 26`. -/
theorem relatechitoX_nine (Fq : Type*) [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) :
    ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {z : ℂ}, ‖z‖ ≤ (n : ℝ) / (234 * logQ Fq n * Real.log (logQ Fq n)) →
        ‖((Hn Fq n).card : ℂ)⁻¹ * (∑ D ∈ Hn Fq n, (L1ChiD Fq D) ^ z) -
            ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ z ∂(randSpaceMeasure Fq)‖ ≤
          (C / (n : ℝ) ^ 11) *
            ∫ ω, L1Model (Fq := Fq) ω ^ z.re ∂(randSpaceMeasure Fq) := by
  obtain ⟨n₁, hn₁, C_S, hC_S, hS⟩ := avg_S1_add_S2_sub_integral_bound Fq hq (A := 26) (by norm_num)
  obtain ⟨n₂, hn₂, C_k, hC_k, hk⟩ :=
    norm_avg_L1ChiD_sub_avg_S1_add_S2_le Fq hq (A := 26) (by norm_num)
  obtain ⟨n₃, hn₃, C_r, hC_r, hr⟩ := relatechitoX_real_nine Fq hq
  let n₄ : ℕ := Nat.ceil (C_r ^ (1 / 11 : ℝ)) + 1
  refine ⟨max (max n₁ n₂) (max n₃ n₄), hn₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
    2 * C_k + C_S, by positivity, fun {n} hn {z} hz => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h11 : (n : ℝ) ^ ((26 : ℝ) / 2 - 2) = (n : ℝ) ^ (11 : ℕ) := by
    rw [show (26 : ℝ) / 2 - 2 = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hz26 : ‖z‖ ≤ (n : ℝ) / (9 * (26 : ℝ) * logQ Fq n * Real.log (logQ Fq n)) := by
    convert hz using 2; norm_num
  have hS_z := hS ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) hz26
  have hk_z := hk ((le_max_right _ _).trans ((le_max_left _ _).trans hn)) hz26
  rw [h11] at hS_z hk_z
  have hr_bd := hr ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    ((Complex.abs_re_le_norm z).trans hz)
  have hCr_le1 : C_r / (n : ℝ) ^ 11 ≤ 1 := by
    have hpow := le_rpow_of_ceil_add_one_le hC_r.le (by norm_num : (0 : ℝ) < 11)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    rw [show (n : ℝ) ^ (11 : ℝ) = (n : ℝ) ^ (11 : ℕ) by norm_cast] at hpow
    exact (div_le_one (by positivity)).mpr hpow
  set X_r : ℝ := ∫ ω, L1Model (Fq := Fq) ω ^ z.re ∂(randSpaceMeasure Fq)
  have hX_nn : 0 ≤ X_r := (inv_pos.mpr (zetaPolyAtTwo_pos (Fq := Fq))).le.trans
    (zetaPolyAtTwo_inv_le_integral_L1Model_rpow z.re)
  have hM_le_2X : ((Hn Fq n).card : ℝ)⁻¹ * (∑ D ∈ Hn Fq n, L1ChiDReal Fq D ^ z.re) ≤ 2 * X_r := by
    linarith [(abs_le.mp hr_bd).2, mul_le_mul_of_nonneg_right hCr_le1 hX_nn]
  set S_avg := ((Hn Fq n).card : ℂ)⁻¹ *
    (S1Sum Fq n (Nat.floor (26 * logQ Fq n)) z + S2Sum Fq n (Nat.floor (26 * logQ Fq n)) z)
  rw [show ((Hn Fq n).card : ℂ)⁻¹ * (∑ D ∈ Hn Fq n, (L1ChiD Fq D) ^ z) -
      ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ z ∂(randSpaceMeasure Fq) =
    (((Hn Fq n).card : ℂ)⁻¹ * (∑ D ∈ Hn Fq n, (L1ChiD Fq D) ^ z) - S_avg) +
    (S_avg - ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ z ∂(randSpaceMeasure Fq)) by ring]
  have := (norm_add_le _ _).trans (add_le_add hk_z hS_z)
  have := mul_le_mul_of_nonneg_left hM_le_2X (show 0 ≤ C_k / (n : ℝ) ^ 11 by positivity)
  linarith [show (C_k / (n : ℝ) ^ 11) * (2 * X_r) + (C_S / (n : ℝ) ^ 11) * X_r =
    ((2 * C_k + C_S) / (n : ℝ) ^ 11) * X_r by ring]

/-- **`Lemma 3.4`** (complex form, denominator constant `260`): for `|Fq| % 4 = 1`,
sufficiently large `n`, and `‖z‖ ≤ n / (260 * log_q n * ln log_q n)`,
`‖|H_n|⁻¹ ∑_{D ∈ H_n} L(1, χ_D)^z - E[L(1, 𝕏)^z]‖ ≤ (C / n^11) * E[L(1, 𝕏)^{Re z}]`. -/
theorem relatechitoX (Fq : Type*) [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) :
    ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {z : ℂ}, ‖z‖ ≤ (n : ℝ) / (260 * logQ Fq n * Real.log (logQ Fq n)) →
        ‖((Hn Fq n).card : ℂ)⁻¹ * (∑ D ∈ Hn Fq n, (L1ChiD Fq D) ^ z) -
            ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ z ∂(randSpaceMeasure Fq)‖ ≤
          (C / (n : ℝ) ^ 11) *
            ∫ ω, L1Model (Fq := Fq) ω ^ z.re ∂(randSpaceMeasure Fq) := by
  obtain ⟨n₀, hn₀, C, hC, h⟩ := relatechitoX_nine Fq hq
  refine ⟨n₀, hn₀, C, hC, fun {n} hn {z} hz => ?_⟩
  obtain ⟨hlogQ, hllogQ⟩ := one_lt_logQ_of_card_lt (Fq := Fq) (by omega : Nat.card Fq < n)
  exact h hn (hz.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
    (by nlinarith [mul_pos (by linarith : 0 < logQ Fq n) hllogQ])))

/-- **`Lemma 3.4`** (real multiplicative form, denominator constant `260`). -/
theorem relatechitoX_real (Fq : Type*) [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) :
    ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {r : ℝ}, |r| ≤ (n : ℝ) / (260 * logQ Fq n * Real.log (logQ Fq n)) →
        |((Hn Fq n).card : ℝ)⁻¹ * (∑ D ∈ Hn Fq n, L1ChiDReal Fq D ^ r) -
            ∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq)| ≤
          (C / (n : ℝ) ^ 11) *
            ∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq) := by
  obtain ⟨n₀, hn₀, C, hC, h⟩ := relatechitoX_real_nine Fq hq
  refine ⟨n₀, hn₀, C, hC, fun {n} hn {r} hr => ?_⟩
  obtain ⟨hlogQ, hllogQ⟩ := one_lt_logQ_of_card_lt (Fq := Fq) (by omega : Nat.card Fq < n)
  exact h hn (hr.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
    (by nlinarith [mul_pos (by linarith : 0 < logQ Fq n) hllogQ])))

end RelateChiToX

/-! ### 5. Main Moment Series and `Theorem 1.1` -/

section MomLThm

/-- Main Dirichlet series of the `z`-th moment of `L(1, χ_D)` (`Theorem 1.1`):
`∑_{f monic} (d_z(f^2) / |f|^2) ∏_{P ∣ f} (1 + |P|⁻¹)⁻¹`. -/
noncomputable def momentMainTerm (Fq : Type*) [Field Fq] [Finite Fq] (z : ℂ) : ℂ :=
  ∑' f : {f : Fq[X] // f.Monic},
    divPowPoly z (f.1 ^ 2) / (polyNorm f.1 : ℂ) ^ 2 *
      ∏ P ∈ monicIrredDivisors f.1, (1 + (polyNorm P : ℂ)⁻¹)⁻¹

theorem momentMainTerm_def (Fq : Type*) [Field Fq] [Finite Fq] (z : ℂ) :
    momentMainTerm Fq z =
      ∑' f : {f : Fq[X] // f.Monic},
        divPowPoly z (f.1 ^ 2) / (polyNorm f.1 : ℂ) ^ 2 *
          ∏ P ∈ monicIrredDivisors f.1, (1 + (polyNorm P : ℂ)⁻¹)⁻¹ := by rw [momentMainTerm]

/-- Real main Dirichlet series of the `r`-th moment of `L(1, χ_D)` (`Theorem 1.1`). -/
noncomputable def momentMainTermReal (Fq : Type*) [Field Fq] [Finite Fq] (r : ℝ) : ℝ :=
  ∑' f : {f : Fq[X] // f.Monic},
    (divPowPoly (r : ℂ) (f.1 ^ 2)).re / (polyNorm f.1 : ℝ) ^ 2 *
      ∏ P ∈ monicIrredDivisors f.1, (1 + (polyNorm P : ℝ)⁻¹)⁻¹

theorem momentMainTermReal_def (Fq : Type*) [Field Fq] [Finite Fq] (r : ℝ) :
    momentMainTermReal Fq r =
      ∑' f : {f : Fq[X] // f.Monic},
        (divPowPoly (r : ℂ) (f.1 ^ 2)).re / (polyNorm f.1 : ℝ) ^ 2 *
          ∏ P ∈ monicIrredDivisors f.1, (1 + (polyNorm P : ℝ)⁻¹)⁻¹ := by rw [momentMainTermReal]

private lemma sq_monic_injective {Fq : Type*} [Field Fq] :
    Function.Injective (fun f : {f : Fq[X] // f.Monic} =>
      (⟨f.1 ^ 2, f.2.pow 2⟩ : {g : Fq[X] // g.Monic})) := by
  rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ h
  rcases mul_eq_zero.mp (show (f₁ - f₂) * (f₁ + f₂) = 0 by
      linear_combination congrArg Subtype.val h) with hsub | hadd
  · exact Subtype.ext (sub_eq_zero.mp hsub)
  · have hneg : f₁ = -f₂ := eq_neg_of_add_eq_zero_left hadd
    have hlc : (1 : Fq) = -1 := by
      simpa [hf₁.leadingCoeff, Polynomial.leadingCoeff_neg, hf₂.leadingCoeff] using
        congrArg Polynomial.leadingCoeff hneg
    exact Subtype.ext (hneg.trans (by
      rw [show -f₂ = C (-1 : Fq) * f₂ by simp, ← hlc]; simp))

private lemma exists_monic_sq_of_isSquare {Fq : Type*} [Field Fq] {g : Fq[X]}
    (hg : g.Monic) (hsq : IsSquare g) : ∃ f : {f : Fq[X] // f.Monic}, f.1 ^ 2 = g := by
  obtain ⟨h, hh⟩ := hsq
  have hh0 : h ≠ 0 := fun h0 => hg.ne_zero (by rw [hh, h0, mul_zero])
  have hlc_sq : h.leadingCoeff ^ 2 = 1 := by
    have h1 := congrArg Polynomial.leadingCoeff hh
    rw [hg.leadingCoeff, Polynomial.leadingCoeff_mul, ← sq] at h1; exact h1.symm
  refine ⟨⟨C h.leadingCoeff⁻¹ * h, by rw [mul_comm]; exact monic_mul_leadingCoeff_inv hh0⟩, ?_⟩
  rw [mul_pow, ← map_pow, inv_pow, hlc_sq, inv_one, map_one, one_mul, sq, ← hh]

/-- **Dirichlet series identity**: `momentMainTerm Fq z = E[L(1, 𝕏)^z]`. -/
theorem momentMainTerm_eq_integral_L1Model_cpow (Fq : Type*) [Field Fq] [Finite Fq] (z : ℂ) :
    momentMainTerm Fq z = ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ z ∂(randSpaceMeasure Fq) := by
  classical
  rw [integral_L1Model_cpow_eq_tsum_dirichlet, momentMainTerm_def]
  let sqMap : {f : Fq[X] // f.Monic} → {g : Fq[X] // g.Monic} := fun f => ⟨f.1 ^ 2, f.2.pow 2⟩
  let T : {g : Fq[X] // g.Monic} → ℂ := fun g =>
    divPowPoly z g.1 * Complex.ofReal (∫ ω, randPolyVar g.1 ω ∂(randSpaceMeasure Fq)) *
      (polyNorm g.1 : ℂ)⁻¹
  have hsupp : Function.support T ⊆ Set.range sqMap := fun g hg => by
    by_contra hnot
    have hnsq : ¬ IsSquare g.1 := fun hsq => by
      obtain ⟨f, hf⟩ := exists_monic_sq_of_isSquare g.2 hsq
      exact hnot ⟨f, Subtype.ext hf⟩
    exact hg (by dsimp only [T]; rw [integral_randPolyVar_of_not_isSquare g.2 hnsq,
      Complex.ofReal_zero, mul_zero, zero_mul])
  rw [← (sq_monic_injective (Fq := Fq)).tsum_eq hsupp]
  refine tsum_congr fun f => ?_
  dsimp only [T, sqMap]
  rw [integral_randPolyVar_sq f.2, toFinset_normalizedFactors_eq_monicIrredDivisors f.2.ne_zero,
    polyNorm_pow, Nat.cast_pow, Complex.ofReal_prod,
    show (∏ P ∈ monicIrredDivisors f.1, (((1 + (polyNorm P : ℝ)⁻¹)⁻¹ : ℝ) : ℂ)) =
        ∏ P ∈ monicIrredDivisors f.1, (1 + (polyNorm P : ℂ)⁻¹)⁻¹ from
      Finset.prod_congr rfl fun _ _ => by push_cast; rfl, div_eq_mul_inv]; ring

private lemma multichoose_ofReal (r : ℝ) (k : ℕ) :
    Ring.multichoose (r : ℂ) k = ((Ring.multichoose r k : ℝ) : ℂ) := by
  have hpoch : ∀ m : ℕ,
      (ascPochhammer ℕ m).smeval (r : ℂ) = (((ascPochhammer ℕ m).smeval r : ℝ) : ℂ) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
        Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one, ih]
      push_cast; rfl
  have hC := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (r : ℂ) k
  have hR := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r k
  rw [nsmul_eq_mul] at hC hR
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) ?_
  rw [hC, hpoch k, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hR]

private lemma divPowPoly_ofReal_isReal {Fq : Type*} [Field Fq] (r : ℝ) (f : Fq[X]) :
    divPowPoly (r : ℂ) f = ((divPowPoly (r : ℂ) f).re : ℂ) := by
  classical
  rw [divPowPoly_def]
  split_ifs with h
  · let M := UniqueFactorizationMonoid.normalizedFactors f
    have hprod : (∏ P ∈ M.toFinset, Ring.multichoose (r : ℂ) (M.count P)) =
        ((∏ P ∈ M.toFinset, Ring.multichoose r (M.count P) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun P _ => multichoose_ofReal r _
    rw [hprod, Complex.ofReal_re]
  · simp

/-- Real specialization `momentMainTerm Fq (r : ℂ) = (momentMainTermReal Fq r : ℂ)`. -/
theorem momentMainTerm_ofReal (Fq : Type*) [Field Fq] [Finite Fq] (r : ℝ) :
    momentMainTerm Fq (r : ℂ) = (momentMainTermReal Fq r : ℂ) := by
  rw [momentMainTerm_def, momentMainTermReal_def]
  have hterm : ∀ f : {f : Fq[X] // f.Monic},
      divPowPoly (r : ℂ) (f.1 ^ 2) / (polyNorm f.1 : ℂ) ^ 2 *
          ∏ P ∈ monicIrredDivisors f.1, (1 + (polyNorm P : ℂ)⁻¹)⁻¹ =
        (((divPowPoly (r : ℂ) (f.1 ^ 2)).re / (polyNorm f.1 : ℝ) ^ 2 *
          ∏ P ∈ monicIrredDivisors f.1, (1 + (polyNorm P : ℝ)⁻¹)⁻¹ : ℝ) : ℂ) := fun f => by
    conv_lhs => rw [divPowPoly_ofReal_isReal r (f.1 ^ 2)]
    push_cast; rfl
  simp_rw [hterm]; exact (Complex.ofReal_tsum _).symm

/-- **Real Dirichlet series identity**: `momentMainTermReal Fq r = E[L(1, 𝕏)^r]`. -/
theorem momentMainTermReal_eq_integral_L1Model_rpow (Fq : Type*) [Field Fq] [Finite Fq] (r : ℝ) :
    momentMainTermReal Fq r = ∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq) :=
  Complex.ofReal_injective <| by
    rw [← momentMainTerm_ofReal, momentMainTerm_eq_integral_L1Model_cpow,
      integral_L1Model_cpow_ofReal]

/-- **`Theorem 1.1`** (complex moments of `L(1, χ_D)` over `\mathcal{H}_n`):
for `|Fq| % 4 = 1`, sufficiently large `n`, and `‖z‖ ≤ n / (260 * log_q n * ln log_q n)`,
`‖|H_n|⁻¹ ∑_{D ∈ H_n} L(1, χ_D)^z - momentMainTerm Fq z‖ ≤
  (C / n^11) * momentMainTermReal Fq z.re`. -/
theorem momLthm (Fq : Type*) [Field Fq] [Finite Fq] (hq : Nat.card Fq % 4 = 1) :
    ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {z : ℂ}, ‖z‖ ≤ (n : ℝ) / (260 * logQ Fq n * Real.log (logQ Fq n)) →
        ‖((Hn Fq n).card : ℂ)⁻¹ * (∑ D ∈ Hn Fq n, (L1ChiD Fq D) ^ z) -
            momentMainTerm Fq z‖ ≤
          (C / (n : ℝ) ^ 11) * momentMainTermReal Fq z.re := by
  obtain ⟨n₀, hn₀, C, hC, h⟩ := relatechitoX Fq hq
  refine ⟨n₀, hn₀, C, hC, fun {n} hn {z} hz => ?_⟩
  rw [momentMainTerm_eq_integral_L1Model_cpow, momentMainTermReal_eq_integral_L1Model_rpow]
  exact h hn hz

/-- **`Theorem 1.1`** (real multiplicative form): for `|Fq| % 4 = 1`, sufficiently large
`n`, and `|r| ≤ n / (260 * log_q n * ln log_q n)`,
`|(|H_n|⁻¹ ∑_{D ∈ H_n} L(1, χ_D)^r) - momentMainTermReal Fq r| ≤
  (C / n^11) * momentMainTermReal Fq r`. -/
theorem momLthm_real (Fq : Type*) [Field Fq] [Finite Fq] (hq : Nat.card Fq % 4 = 1) :
    ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {r : ℝ}, |r| ≤ (n : ℝ) / (260 * logQ Fq n * Real.log (logQ Fq n)) →
        |((Hn Fq n).card : ℝ)⁻¹ * (∑ D ∈ Hn Fq n, L1ChiDReal Fq D ^ r) -
            momentMainTermReal Fq r| ≤
          (C / (n : ℝ) ^ 11) * momentMainTermReal Fq r := by
  obtain ⟨n₀, hn₀, C, hC, h⟩ := relatechitoX_real Fq hq
  refine ⟨n₀, hn₀, C, hC, fun {n} hn {r} hr => ?_⟩
  rw [momentMainTermReal_eq_integral_L1Model_rpow]; exact h hn hr

end MomLThm

/-! ### 6. Class Number and Regulator Moment Corollaries (`momhDthm` and `momhDRD`) -/

section ClassNumberMoments

private lemma genus_range_le_two_mul_add_range (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ g₀ : ℕ, Nat.card Fq + 2 ≤ g₀ ∧ ∀ {g : ℕ}, g₀ ≤ g → ∀ {k : ℕ}, k = 1 ∨ k = 2 →
      (g : ℝ) / (130 * logQ Fq g * Real.log (logQ Fq g)) ≤
        ((2 * g + k : ℕ) : ℝ) /
          (234 * logQ Fq ((2 * g + k : ℕ) : ℝ) * Real.log (logQ Fq ((2 * g + k : ℕ) : ℝ))) := by
  have hlq : 0 < Real.log (Nat.card Fq : ℝ) :=
    Real.log_pos (by linarith [two_le_card_fq_real (Fq := Fq)])
  obtain ⟨g₀, hg₀, hL⟩ :=
    threshold_logQ_ge Fq (max (19 * logQ Fq 4) (Real.exp (19 * Real.log (20 / 19 : ℝ) + 1)))
  refine ⟨g₀, hg₀, fun {g} hg {k} hk => ?_⟩
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2gk_pos : (0 : ℝ) < ((2 * g + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog4_le : 19 * logQ Fq 4 ≤ logQ Fq g := (le_max_left _ _).trans (hL g hg)
  have hllog_ge : 19 * Real.log (20 / 19 : ℝ) + 1 ≤ Real.log (logQ Fq g) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans (hL g hg))
  have hllog_pos : 0 < Real.log (logQ Fq g) := by
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 20 / 19)]
  have hlogQ_pos : 0 < logQ Fq g := by
    linarith [show 0 < logQ Fq 4 by rw [logQ_def]; exact div_pos (Real.log_pos (by norm_num)) hlq]
  have hmono : logQ Fq g ≤ logQ Fq ((2 * g + k : ℕ) : ℝ) := by
    rw [logQ_def, logQ_def]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hg_pos (by exact_mod_cast (by omega : g ≤ 2 * g + k))) hlq.le
  have hlogQ_2gk_pos : 0 < logQ Fq ((2 * g + k : ℕ) : ℝ) := by linarith
  have hllog_2gk_pos : 0 < Real.log (logQ Fq ((2 * g + k : ℕ) : ℝ)) :=
    hllog_pos.trans_le (Real.log_le_log hlogQ_pos hmono)
  have hlogQ_le : logQ Fq ((2 * g + k : ℕ) : ℝ) ≤ (20 / 19 : ℝ) * logQ Fq g := by
    have h2gk_le : ((2 * g + k : ℕ) : ℝ) ≤ 4 * (g : ℝ) := by
      rcases hk with rfl | rfl <;> exact_mod_cast (by omega : 2 * g + _ ≤ 4 * g)
    have h1 : logQ Fq ((2 * g + k : ℕ) : ℝ) ≤ logQ Fq (4 * (g : ℝ)) := by
      rw [logQ_def, logQ_def]
      exact div_le_div_of_nonneg_right (Real.log_le_log h2gk_pos h2gk_le) hlq.le
    have h2 : logQ Fq (4 * (g : ℝ)) = logQ Fq 4 + logQ Fq g := by
      rw [logQ_def, logQ_def, logQ_def, Real.log_mul (by norm_num) hg_pos.ne', add_div]
    linarith
  have hllog_le :
      Real.log (logQ Fq ((2 * g + k : ℕ) : ℝ)) ≤ (20 / 19 : ℝ) * Real.log (logQ Fq g) := by
    have h1 := Real.log_le_log hlogQ_2gk_pos hlogQ_le
    rw [Real.log_mul (by norm_num) hlogQ_pos.ne'] at h1; linarith
  have hden_le : 234 * logQ Fq ((2 * g + k : ℕ) : ℝ) * Real.log (logQ Fq ((2 * g + k : ℕ) : ℝ)) ≤
      260 * logQ Fq g * Real.log (logQ Fq g) := by
    have := mul_le_mul hlogQ_le hllog_le hllog_2gk_pos.le (by positivity)
    nlinarith [mul_pos hlogQ_pos hllog_pos]
  rw [show (g : ℝ) / (130 * logQ Fq g * Real.log (logQ Fq g)) =
      (2 * (g : ℝ)) / (260 * logQ Fq g * Real.log (logQ Fq g)) by ring]
  exact div_le_div₀ (by positivity) (by exact_mod_cast (by omega : 2 * g ≤ 2 * g + k))
    (by positivity) hden_le

private lemma ofReal_natCast_pow_cpow {m : ℕ} (hm : 0 < m) (g : ℕ) (z : ℂ) :
    (((m : ℝ) ^ g : ℝ) : ℂ) ^ z = (m : ℂ) ^ ((g : ℂ) * z) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_pos hmR g).ne'),
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hm.ne'),
    ← Complex.ofReal_log (pow_pos hmR g).le, ← Complex.ofReal_natCast, ← Complex.ofReal_log hmR.le,
    Real.log_pow]
  congr 1; push_cast; ring

private lemma scaled_moment_step {Fq : Type*} [Field Fq] [Finite Fq] {g k : ℕ} (hg : 0 < g)
    {C scaleR : ℝ} (hC : 0 < C) (hscale : 0 < scaleR) {z : ℂ} {f : Fq[X] → ℂ}
    (hf : ∀ D ∈ Hn Fq (2 * g + k), f D ^ z = (scaleR : ℂ) ^ z * (L1ChiD Fq D) ^ z)
    (hrel : ‖((Hn Fq (2 * g + k)).card : ℂ)⁻¹ * (∑ D ∈ Hn Fq (2 * g + k), (L1ChiD Fq D) ^ z) -
          ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ z ∂(randSpaceMeasure Fq)‖ ≤
        (C / ((2 * g + k : ℕ) : ℝ) ^ 11) *
          ∫ ω, L1Model (Fq := Fq) ω ^ z.re ∂(randSpaceMeasure Fq)) :
    ‖((Hn Fq (2 * g + k)).card : ℂ)⁻¹ * (∑ D ∈ Hn Fq (2 * g + k), f D ^ z) -
        (scaleR : ℂ) ^ z * momentMainTerm Fq z‖ ≤
      (C / (g : ℝ) ^ 11) * scaleR ^ z.re * momentMainTermReal Fq z.re := by
  have hsum_eq : ∑ D ∈ Hn Fq (2 * g + k), f D ^ z =
      (scaleR : ℂ) ^ z * ∑ D ∈ Hn Fq (2 * g + k), (L1ChiD Fq D) ^ z := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl hf
  have h11_le : C / ((2 * g + k : ℕ) : ℝ) ^ 11 ≤ C / (g : ℝ) ^ 11 :=
    div_le_div_of_nonneg_left hC.le (by positivity)
      (pow_le_pow_left₀ (Nat.cast_nonneg g) (by exact_mod_cast (by omega : g ≤ 2 * g + k)) 11)
  have hint_nn : 0 ≤ ∫ ω, L1Model (Fq := Fq) ω ^ z.re ∂(randSpaceMeasure Fq) :=
    (inv_pos.mpr (zetaPolyAtTwo_pos (Fq := Fq))).le.trans
      (zetaPolyAtTwo_inv_le_integral_L1Model_rpow z.re)
  rw [hsum_eq, ← mul_assoc, mul_comm (((Hn Fq (2 * g + k)).card : ℂ)⁻¹), mul_assoc, ← mul_sub,
    norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hscale z,
    momentMainTerm_eq_integral_L1Model_cpow, momentMainTermReal_eq_integral_L1Model_rpow]
  exact (mul_le_mul_of_nonneg_left hrel (Real.rpow_nonneg hscale.le _)).trans <|
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h11_le hint_nn)
      (Real.rpow_nonneg hscale.le _)).trans_eq (by ring)

private lemma real_of_complex_moment_bound {Fq : Type*} [Field Fq] [Finite Fq] {n : ℕ}
    {scaleR B r : ℝ} (hscale : 0 < scaleR) {f : Fq[X] → ℝ} (hf : ∀ D ∈ Hn Fq n, 0 ≤ f D)
    (hC : ‖((Hn Fq n).card : ℂ)⁻¹ * (∑ D ∈ Hn Fq n, ((f D : ℂ) ^ (r : ℂ))) -
        (scaleR : ℂ) ^ (r : ℂ) * momentMainTerm Fq (r : ℂ)‖ ≤ B) :
    |((Hn Fq n).card : ℝ)⁻¹ * (∑ D ∈ Hn Fq n, f D ^ r) -
        scaleR ^ r * momentMainTermReal Fq r| ≤ B := by
  have hsum : ∑ D ∈ Hn Fq n, ((f D : ℂ) ^ (r : ℂ)) =
      ((∑ D ∈ Hn Fq n, f D ^ r : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun D hD => (Complex.ofReal_cpow (hf D hD) r).symm
  rw [hsum, momentMainTerm_ofReal, ← Complex.ofReal_cpow hscale.le r, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hC
  exact hC

/-- **`Corollary 1.7`** (complex moments of the class number `h_D` over
`\mathcal{H}_{2g+1}`): for `|Fq| % 4 = 1`, sufficiently large genus `g`, and
`‖z‖ ≤ g / (130 * log_q g * ln log_q g)`,
`‖|H_{2g+1}|⁻¹ ∑_{D ∈ H_{2g+1}} h_D^z - q^{gz} momentMainTerm Fq z‖ ≤
  (C / g^11) * q^{g Re z} * momentMainTermReal Fq z.re`. -/
theorem momhDthm (Fq : Type*) [Field Fq] [Finite Fq] (hq : Nat.card Fq % 4 = 1) :
    ∃ g₀ : ℕ, Nat.card Fq + 2 ≤ g₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {g : ℕ}, g₀ ≤ g →
      ∀ {z : ℂ}, ‖z‖ ≤ (g : ℝ) / (130 * logQ Fq g * Real.log (logQ Fq g)) →
        ‖((Hn Fq (2 * g + 1)).card : ℂ)⁻¹ *
              (∑ D ∈ Hn Fq (2 * g + 1), (quadClassNumber Fq D : ℂ) ^ z) -
            (Nat.card Fq : ℂ) ^ ((g : ℂ) * z) * momentMainTerm Fq z‖ ≤
          (C / (g : ℝ) ^ 11) * ((Nat.card Fq : ℝ) ^ g) ^ z.re *
            momentMainTermReal Fq z.re := by
  have hodd : ¬ 2 ∣ Nat.card Fq := by omega
  have hq_nat : 0 < Nat.card Fq := Nat.pos_of_ne_zero (by omega)
  have hq0 : (0 : ℝ) < (Nat.card Fq : ℝ) := Nat.cast_pos.mpr hq_nat
  obtain ⟨n₀, _, C, hC, hrel⟩ := relatechitoX_nine Fq hq
  obtain ⟨g₁, hg₁, hrange⟩ := genus_range_le_two_mul_add_range Fq
  refine ⟨max g₁ n₀, hg₁.trans (le_max_left _ _), C, hC, fun {g} hg {z} hz => ?_⟩
  rw [← ofReal_natCast_pow_cpow hq_nat g z]
  refine scaled_moment_step (by omega) hC (pow_pos hq0 g) (fun D hD => ?_)
    (hrel (by have := (le_max_right g₁ n₀).trans hg; omega)
      (hz.trans (hrange ((le_max_left _ _).trans hg) (Or.inl rfl))))
  have hLpos := L1ChiD_real_and_pos hodd (by omega : 1 ≤ 2 * g + 1) hD
  have hcast : (quadClassNumber Fq D : ℂ) =
      (((Nat.card Fq : ℝ) ^ g : ℝ) : ℂ) * (L1ChiDReal Fq D : ℂ) := by
    rw [← Complex.ofReal_natCast, quadClassNumber_eq_ramified hq hD, Complex.ofReal_mul]
  rw [hcast, Complex.mul_cpow_ofReal_nonneg (pow_pos hq0 g).le hLpos.2.le, ← hLpos.1]

/-- **`Corollary 1.7`** (real multiplicative form). -/
theorem momhDthm_real (Fq : Type*) [Field Fq] [Finite Fq] (hq : Nat.card Fq % 4 = 1) :
    ∃ g₀ : ℕ, Nat.card Fq + 2 ≤ g₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {g : ℕ}, g₀ ≤ g →
      ∀ {r : ℝ}, |r| ≤ (g : ℝ) / (130 * logQ Fq g * Real.log (logQ Fq g)) →
        |((Hn Fq (2 * g + 1)).card : ℝ)⁻¹ *
              (∑ D ∈ Hn Fq (2 * g + 1), (quadClassNumber Fq D : ℝ) ^ r) -
            ((Nat.card Fq : ℝ) ^ g) ^ r * momentMainTermReal Fq r| ≤
          (C / (g : ℝ) ^ 11) * ((Nat.card Fq : ℝ) ^ g) ^ r * momentMainTermReal Fq r := by
  have hq_nat : 0 < Nat.card Fq := Nat.pos_of_ne_zero (by omega)
  have hq0 : (0 : ℝ) < (Nat.card Fq : ℝ) := Nat.cast_pos.mpr hq_nat
  obtain ⟨g₀, hg₀, C, hC, h⟩ := momhDthm Fq hq
  refine ⟨g₀, hg₀, C, hC, fun {g} hg {r} hr => ?_⟩
  have hC_bd := h hg (z := (r : ℂ)) (by simpa [Complex.norm_real, Real.norm_eq_abs] using hr)
  rw [Complex.ofReal_re, ← ofReal_natCast_pow_cpow hq_nat g (r : ℂ)] at hC_bd
  exact real_of_complex_moment_bound (pow_pos hq0 g) (fun _ _ => Nat.cast_nonneg _)
    (by simpa [Complex.ofReal_natCast] using hC_bd)

/-- **`Corollary 1.9`** (complex moments of `h_D * R_D` over `\mathcal{H}_{2g+2}`):
for `|Fq| % 4 = 1`, sufficiently large genus `g`, and `‖z‖ ≤ g / (130 * log_q g * ln log_q g)`,
`‖|H_{2g+2}|⁻¹ ∑_{D ∈ H_{2g+2}} (h_D R_D)^z - (q^{g+1} / (q - 1))^z * momentMainTerm Fq z‖ ≤
  (C / g^11) * (q^{g+1} / (q - 1))^{Re z} * momentMainTermReal Fq z.re`. -/
theorem momhDRD (Fq : Type*) [Field Fq] [Finite Fq] (hq : Nat.card Fq % 4 = 1) :
    ∃ g₀ : ℕ, Nat.card Fq + 2 ≤ g₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {g : ℕ}, g₀ ≤ g →
      ∀ {z : ℂ}, ‖z‖ ≤ (g : ℝ) / (130 * logQ Fq g * Real.log (logQ Fq g)) →
        ‖((Hn Fq (2 * g + 2)).card : ℂ)⁻¹ *
              (∑ D ∈ Hn Fq (2 * g + 2),
                ((quadClassNumber Fq D : ℂ) * (quadRegulator Fq D : ℂ)) ^ z) -
            ((Nat.card Fq : ℂ) ^ (g + 1) / ((Nat.card Fq : ℂ) - 1)) ^ z *
              momentMainTerm Fq z‖ ≤
          (C / (g : ℝ) ^ 11) *
            ((Nat.card Fq : ℝ) ^ (g + 1) / ((Nat.card Fq : ℝ) - 1)) ^ z.re *
            momentMainTermReal Fq z.re := by
  have hodd : ¬ 2 ∣ Nat.card Fq := by omega
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real
  obtain ⟨n₀, _, C, hC, hrel⟩ := relatechitoX_nine Fq hq
  obtain ⟨g₁, hg₁, hrange⟩ := genus_range_le_two_mul_add_range Fq
  refine ⟨max g₁ n₀, hg₁.trans (le_max_left _ _), C, hC, fun {g} hg {z} hz => ?_⟩
  set scaleR : ℝ := (Nat.card Fq : ℝ) ^ (g + 1) / ((Nat.card Fq : ℝ) - 1)
  have hscale_pos : 0 < scaleR := div_pos (pow_pos (by linarith) _) (by linarith)
  have hscale_cast : (scaleR : ℂ) = (Nat.card Fq : ℂ) ^ (g + 1) / ((Nat.card Fq : ℂ) - 1) := by
    dsimp only [scaleR]; push_cast; rfl
  rw [← hscale_cast]
  refine scaled_moment_step (by omega) hC hscale_pos (fun D hD => ?_)
    (hrel (by have := (le_max_right g₁ n₀).trans hg; omega)
      (hz.trans (hrange ((le_max_left _ _).trans hg) (Or.inr rfl))))
  have hLpos := L1ChiD_real_and_pos hodd (by omega : 1 ≤ 2 * g + 2) hD
  have hcast : (quadClassNumber Fq D : ℂ) * (quadRegulator Fq D : ℂ) =
      (scaleR : ℂ) * (L1ChiDReal Fq D : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      quadClassNumber_mul_quadRegulator_eq_real hq hD, Complex.ofReal_mul]
  rw [hcast, Complex.mul_cpow_ofReal_nonneg hscale_pos.le hLpos.2.le, ← hLpos.1]

/-- **`Corollary 1.9`** (real multiplicative form). -/
theorem momhDRD_real (Fq : Type*) [Field Fq] [Finite Fq] (hq : Nat.card Fq % 4 = 1) :
    ∃ g₀ : ℕ, Nat.card Fq + 2 ≤ g₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {g : ℕ}, g₀ ≤ g →
      ∀ {r : ℝ}, |r| ≤ (g : ℝ) / (130 * logQ Fq g * Real.log (logQ Fq g)) →
        |((Hn Fq (2 * g + 2)).card : ℝ)⁻¹ *
              (∑ D ∈ Hn Fq (2 * g + 2),
                ((quadClassNumber Fq D : ℝ) * (quadRegulator Fq D : ℝ)) ^ r) -
            ((Nat.card Fq : ℝ) ^ (g + 1) / ((Nat.card Fq : ℝ) - 1)) ^ r *
              momentMainTermReal Fq r| ≤
          (C / (g : ℝ) ^ 11) *
            ((Nat.card Fq : ℝ) ^ (g + 1) / ((Nat.card Fq : ℝ) - 1)) ^ r *
            momentMainTermReal Fq r := by
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real
  obtain ⟨g₀, hg₀, C, hC, h⟩ := momhDRD Fq hq
  refine ⟨g₀, hg₀, C, hC, fun {g} hg {r} hr => ?_⟩
  have hC_bd := h hg (z := (r : ℂ)) (by simpa [Complex.norm_real, Real.norm_eq_abs] using hr)
  set scaleR : ℝ := (Nat.card Fq : ℝ) ^ (g + 1) / ((Nat.card Fq : ℝ) - 1)
  have hscale_pos : 0 < scaleR := div_pos (pow_pos (by linarith) _) (by linarith)
  have hscale_cast : (scaleR : ℂ) = (Nat.card Fq : ℂ) ^ (g + 1) / ((Nat.card Fq : ℂ) - 1) := by
    dsimp only [scaleR]; push_cast; rfl
  rw [Complex.ofReal_re, ← hscale_cast] at hC_bd
  exact real_of_complex_moment_bound hscale_pos
    (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (by simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using hC_bd)

end ClassNumberMoments

end Papers.arxiv_1804_09847
