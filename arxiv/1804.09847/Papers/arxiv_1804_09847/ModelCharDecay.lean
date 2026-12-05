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

public import Papers.arxiv_1804_09847.ModelLogMGFAsymp

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Log

/-!
# Characteristic-Function Decay (`Lemma 4.5` and `Lemma 4.6`)

This module formalizes the local Euler-factor ratio estimate (`Lemma 4.5`) and the rapid
vertical decay of normalized complex moments (`Lemma 4.6`) for both the upper-tail
random model $L(1, \mathbb{X})$ and the lower-tail model $\zeta_{\mathbb{A}}(2) / L(1, \mathbb{X})$:

1. **Three-term Granville–Soundararajan exponential inequality (`norm_add_three_exp_le`)**:
   proves $|x_1 + x_2 e^{i\theta_2} + x_3 e^{i\theta_3}| \le (x_1 + x_2 + x_3)
   \exp(-x_1 x_3 (1 - \cos\theta_3) / (x_1 + x_2 + x_3)^2)$ for $x_1, x_2, x_3 > 0$.
2. **Local Euler-factor ratio bound (`Lemma 4.5`)**:
   proves `norm_EP_div_EPReal_le_of_abs_le`, `norm_EP_div_EPReal_le`, and
   `norm_EPPsi_div_EPPsiReal_le` whenever $|r| \le c_q |P|$ (in particular for $r \ge 0$ and
   $|P| > r / c_q$).
3. **Global moment decay (`Lemma 4.6`)**:
   using a single degree shell of monic irreducibles and `piPoly_ge_pow_div_four_mul`, proves both
   the Gaussian-to-subexponential decay for large $r$ (`norm_moment_div_real_decay` and
   `norm_momentPsi_div_real_decay`) over every finite field $\mathbb{F}_q$, and the uniform
   large-$|t|$ subexponential decay (`norm_moment_div_real_decay_large_t` and
   `norm_momentPsi_div_real_decay_large_t`) valid for every $r \in \mathbb{R}$.

## Main declarations

* `Papers.arxiv_1804_09847.norm_add_three_exp_le`: three-term exponential norm bound.
* `Papers.arxiv_1804_09847.norm_EP_div_EPReal_le_of_abs_le`,
  `Papers.arxiv_1804_09847.norm_EP_div_EPReal_le`,
  `Papers.arxiv_1804_09847.norm_EPPsi_div_EPPsiReal_le`: `Lemma 4.5`.
* `Papers.arxiv_1804_09847.exp_curlyLPsiReal_eq_integral_real`: real-valued lower-tail MGF
  identity.
* `Papers.arxiv_1804_09847.norm_moment_div_real_decay`,
  `Papers.arxiv_1804_09847.norm_momentPsi_div_real_decay`,
  `Papers.arxiv_1804_09847.norm_moment_div_real_decay_large_t`,
  `Papers.arxiv_1804_09847.norm_momentPsi_div_real_decay_large_t`: `Lemma 4.6`.

## Source correspondence

* Section 4.1 (`Lemma 4.5`, `Lemma 4.6`).

-/

public section

namespace Papers.arxiv_1804_09847

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Topology

/-! ### 1. Three-Term Exponential Inequality and Cosine Lower Bound -/

section ThreeTermBound

/-- **Granville–Soundararajan three-term exponential inequality**:
for `x₁, x₂, x₃ > 0` and `θ₂, θ₃ : ℝ`,
`‖x₁ + x₂ e^{i θ₂} + x₃ e^{i θ₃}‖ ≤ (x₁ + x₂ + x₃) * exp(-x₁ x₃ (1 - cos θ₃) / (x₁ + x₂ + x₃)²)`. -/
theorem norm_add_three_exp_le {x₁ x₂ x₃ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hx₃ : 0 < x₃)
    (θ₂ θ₃ : ℝ) :
    ‖(x₁ : ℂ) + (x₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) +
        (x₃ : ℂ) * Complex.exp ((θ₃ : ℂ) * Complex.I)‖ ≤
      (x₁ + x₂ + x₃) *
        Real.exp (-(x₁ * x₃ * (1 - Real.cos θ₃)) / (x₁ + x₂ + x₃) ^ 2) := by
  set z₁₃ : ℂ := (x₁ : ℂ) + (x₃ : ℂ) * Complex.exp ((θ₃ : ℂ) * Complex.I)
  set z₂ : ℂ := (x₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)
  set A : ℝ := x₁ + x₃
  set S : ℝ := x₁ + x₂ + x₃
  set u : ℝ := x₁ * x₃ * (1 - Real.cos θ₃)
  have hA_pos : 0 < A := by positivity
  have hS_pos : 0 < S := by positivity
  have hcos1 : Real.cos θ₃ ≤ 1 := Real.cos_le_one θ₃
  have hcos_neg1 : -1 ≤ Real.cos θ₃ := Real.neg_one_le_cos θ₃
  have hu_nn : 0 ≤ u := mul_nonneg (mul_nonneg hx₁.le hx₃.le) (by linarith)
  have hu_le : u ≤ A ^ 2 := by
    have h1 : 1 - Real.cos θ₃ ≤ 2 := by linarith
    calc u ≤ x₁ * x₃ * 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ A ^ 2 := by dsimp only [A]; nlinarith [sq_nonneg (x₁ - x₃)]
  have hz₁₃_eq : z₁₃ = ((x₁ + x₃ * Real.cos θ₃ : ℝ) : ℂ) +
      ((x₃ * Real.sin θ₃ : ℝ) : ℂ) * Complex.I := by
    dsimp only [z₁₃]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hz₁₃_sq : ‖z₁₃‖ ^ 2 = A ^ 2 - 2 * u := by
    rw [Complex.sq_norm, hz₁₃_eq, Complex.normSq_add_mul_I]
    dsimp only [A, u]
    have hcs := Real.cos_sq_add_sin_sq θ₃
    calc (x₁ + x₃ * Real.cos θ₃) ^ 2 + (x₃ * Real.sin θ₃) ^ 2
        = x₁ ^ 2 + 2 * x₁ * x₃ * Real.cos θ₃ +
            x₃ ^ 2 * (Real.cos θ₃ ^ 2 + Real.sin θ₃ ^ 2) := by ring
      _ = x₁ ^ 2 + 2 * x₁ * x₃ * Real.cos θ₃ + x₃ ^ 2 * 1 := by rw [hcs]
      _ = (x₁ + x₃) ^ 2 - 2 * (x₁ * x₃ * (1 - Real.cos θ₃)) := by ring
  have hz₁₃_le : ‖z₁₃‖ ≤ A - u / A := by
    have hrhs_nn : 0 ≤ A - u / A := by
      rw [sub_nonneg, div_le_iff₀ hA_pos]
      simpa only [sq] using hu_le
    have hsq_le : ‖z₁₃‖ ^ 2 ≤ (A - u / A) ^ 2 := by
      rw [hz₁₃_sq]
      have hident : (A - u / A) ^ 2 = A ^ 2 - 2 * u + (u / A) ^ 2 := by
        field_simp [hA_pos.ne']; ring
      linarith [sq_nonneg (u / A)]
    exact le_of_sq_le_sq hsq_le hrhs_nn
  have hz₂_norm : ‖z₂‖ = x₂ := by
    dsimp only [z₂]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx₂.le, Complex.norm_exp]
    simp
  have hsum_eq : (x₁ : ℂ) + (x₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) +
      (x₃ : ℂ) * Complex.exp ((θ₃ : ℂ) * Complex.I) = z₁₃ + z₂ := by
    dsimp only [z₁₃, z₂]; ring
  have hu_div : u / S ≤ u / A :=
    div_le_div_of_nonneg_left hu_nn hA_pos (by dsimp only [A, S]; linarith)
  have hexp : 1 - u / S ^ 2 ≤ Real.exp (-(u / S ^ 2)) := by
    linarith [Real.add_one_le_exp (-(u / S ^ 2))]
  rw [hsum_eq]
  calc ‖z₁₃ + z₂‖ ≤ ‖z₁₃‖ + ‖z₂‖ := norm_add_le _ _
    _ ≤ (A - u / A) + x₂ := by rw [hz₂_norm]; linarith
    _ = S - u / A := by dsimp only [A, S]; ring
    _ ≤ S - u / S := by linarith
    _ = S * (1 - u / S ^ 2) := by field_simp [hS_pos.ne']
    _ ≤ S * Real.exp (-(u / S ^ 2)) := mul_le_mul_of_nonneg_left hexp hS_pos.le
    _ = S * Real.exp (-u / S ^ 2) := by rw [neg_div]

private lemma one_sub_cos_ge_quarter_sq {x : ℝ} (hx : |x| ≤ 1) :
    x ^ 2 / 4 ≤ 1 - Real.cos x := by
  suffices h : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ^ 2 / 4 ≤ 1 - Real.cos u by
    have h1 := h |x| (abs_nonneg x) hx
    rwa [sq_abs, Real.cos_abs] at h1
  intro u hu0 hu1
  have hsin_le : ∀ v : ℝ, 0 ≤ v → Real.sin v ≤ v := fun v hv => by
    have hd : ∀ w : ℝ, HasDerivAt (fun y => y - Real.sin y) (1 - Real.cos w) w := fun w =>
      (hasDerivAt_id w).sub (Real.hasDerivAt_sin w)
    have hm : MonotoneOn (fun y => y - Real.sin y) (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (continuous_id.sub Real.continuous_sin).continuousOn
        (fun w _ => (hd w).hasDerivWithinAt) fun w _ => sub_nonneg.mpr (Real.cos_le_one w)
    have h0 := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hv hv
    simp at h0; linarith
  have hcos_ge : ∀ v : ℝ, 0 ≤ v → 1 - v ^ 2 / 2 ≤ Real.cos v := fun v hv => by
    have hd : ∀ w : ℝ, HasDerivAt (fun y => Real.cos y - (1 - y ^ 2 / 2))
        (w - Real.sin w) w := fun w => by
      have hp := (hasDerivAt_const w (1 : ℝ)).sub ((hasDerivAt_pow 2 w).div_const 2)
      exact ((Real.hasDerivAt_cos w).sub hp).congr_deriv (by ring)
    have hm : MonotoneOn (fun y => Real.cos y - (1 - y ^ 2 / 2)) (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (Real.continuous_cos.sub (continuous_const.sub
          ((continuous_pow 2).div_const 2))).continuousOn
        (fun w _ => (hd w).hasDerivWithinAt) fun w hw =>
          sub_nonneg.mpr (hsin_le w (interior_subset hw))
    have h0 := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hv hv
    norm_num at h0; linarith
  have hsin_ge : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → v / 2 ≤ Real.sin v := fun v hv0 hv1 => by
    have hd : ∀ w : ℝ, HasDerivAt (fun y => Real.sin y - y / 2)
        (Real.cos w - 1 / 2) w := fun w =>
      (Real.hasDerivAt_sin w).sub ((hasDerivAt_id w).div_const 2 |>.congr_deriv (by ring))
    have hm : MonotoneOn (fun y => Real.sin y - y / 2) (Set.Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (Real.continuous_sin.sub (continuous_id.div_const 2)).continuousOn
        (fun w _ => (hd w).hasDerivWithinAt) fun w hw => by
          have hw' := interior_subset hw
          have hc := hcos_ge w hw'.1
          nlinarith [hw'.1, hw'.2]
    have h0 := hm ⟨le_rfl, zero_le_one⟩ ⟨hv0, hv1⟩ hv0
    norm_num at h0; linarith
  have hd : ∀ w : ℝ, HasDerivAt (fun y => (1 - Real.cos y) - y ^ 2 / 4)
      (Real.sin w - w / 2) w := fun w => by
    have hc := (hasDerivAt_const w (1 : ℝ)).sub (Real.hasDerivAt_cos w)
    have hp := (hasDerivAt_pow 2 w).div_const 4
    exact (hc.sub hp).congr_deriv (by ring)
  have hm : MonotoneOn (fun y => (1 - Real.cos y) - y ^ 2 / 4) (Set.Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      ((continuous_const.sub Real.continuous_cos).sub
        ((continuous_pow 2).div_const 4)).continuousOn
      (fun w _ => (hd w).hasDerivWithinAt) fun w hw => by
        have hw' := interior_subset hw
        linarith [hsin_ge w hw'.1 hw'.2]
  have h0 := hm ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
  norm_num at h0; linarith

end ThreeTermBound

/-! ### 2. Local Euler-Factor Ratio Bounds (`Lemma 4.5`) -/

section RatioEP

variable {Fq : Type*} [Field Fq] [Finite Fq]

private lemma epDelta_mul_two_eq_log_ratio (P : MonicIrred Fq) :
    2 * epDelta P = Real.log (((polyNorm P.1 : ℝ) + 1) / ((polyNorm P.1 : ℝ) - 1)) := by
  set p : ℝ := (polyNorm P.1 : ℝ)
  have hp2 : 2 ≤ p := two_le_polyNorm_monicIrred_real P
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hratio : (1 + p⁻¹) / (1 - p⁻¹) = (p + 1) / (p - 1) := by
    field_simp [hp0, hp1]
  rw [epDelta_def, hratio]
  ring

/-- Uniform explicit version of `Lemma 4.5` valid for all `r : ℝ` (of either sign)
satisfying `|r| ≤ c_q * |P|`. -/
theorem norm_EP_div_EPReal_le_of_abs_le {c_q : ℝ} (hcq : 0 < c_q) {r : ℝ} (t : ℝ)
    {P : MonicIrred Fq} (hrP : |r| ≤ c_q * (polyNorm P.1 : ℝ)) :
    ‖EP Fq ((r : ℂ) + (t : ℂ) * Complex.I) P‖ / EPReal Fq r P ≤
      Real.exp (-((1 / 9 : ℝ) * Real.exp (-8 * c_q)) *
        (1 - Real.cos (t * Real.log (((polyNorm P.1 : ℝ) + 1) / ((polyNorm P.1 : ℝ) - 1))))) := by
  set p : ℝ := (polyNorm P.1 : ℝ)
  have hp2 : 2 ≤ p := two_le_polyNorm_monicIrred_real P
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p⁻¹ := one_sub_inv_polyNorm_pos P
  have h2p : 0 < 1 + p⁻¹ := one_add_inv_polyNorm_pos P
  set x₁ : ℝ := (p / (2 * (p + 1))) * (1 + p⁻¹) ^ (-r)
  set x₂ : ℝ := 1 / (p + 1)
  set x₃ : ℝ := (p / (2 * (p + 1))) * (1 - p⁻¹) ^ (-r)
  set θ₂ : ℝ := t * Real.log (1 + p⁻¹)
  set θ₃ : ℝ := t * Real.log ((p + 1) / (p - 1))
  have hx₁_pos : 0 < x₁ := by
    dsimp only [x₁]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos h2p _)
  have hx₂_pos : 0 < x₂ := by dsimp only [x₂]; positivity
  have hx₃_pos : 0 < x₃ := by
    dsimp only [x₃]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos h1p _)
  have hsum_EP : x₁ + x₂ + x₃ = EPReal Fq r P := by
    rw [EPReal_def]; dsimp only [x₁, x₂, x₃, p]; ring
  have hlog_ratio : Real.log (1 + p⁻¹) - Real.log (1 - p⁻¹) = Real.log ((p + 1) / (p - 1)) := by
    rw [← Real.log_div h2p.ne' h1p.ne']
    congr 1; field_simp [hp0.ne', (by linarith : p - 1 ≠ 0)]
  have hcpow_split : ∀ {a : ℝ}, 0 < a →
      (a : ℂ) ^ (-((r : ℂ) + (t : ℂ) * Complex.I)) =
        ((a ^ (-r) : ℝ) : ℂ) * Complex.exp (((-t * Real.log a : ℝ) : ℂ) * Complex.I) := by
    intro a ha
    have hlog : Complex.log (a : ℂ) = (Real.log a : ℂ) := (Complex.ofReal_log ha.le).symm
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'), hlog,
      Real.rpow_def_of_pos ha, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  let phase : ℂ := Complex.exp ((θ₂ : ℂ) * Complex.I)
  have hphase_norm : ‖phase‖ = 1 := by
    dsimp only [phase]; rw [Complex.norm_exp]; simp
  have hEP_phase : EP Fq ((r : ℂ) + (t : ℂ) * Complex.I) P * phase =
      (x₁ : ℂ) + (x₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) +
        (x₃ : ℂ) * Complex.exp ((θ₃ : ℂ) * Complex.I) := by
    have h1c : (1 - (polyNorm P.1 : ℂ)⁻¹) = ((1 - p⁻¹ : ℝ) : ℂ) := by dsimp only [p]; push_cast; rfl
    have h2c : (1 + (polyNorm P.1 : ℂ)⁻¹) = ((1 + p⁻¹ : ℝ) : ℂ) := by dsimp only [p]; push_cast; rfl
    rw [EP_def, h1c, h2c, hcpow_split h1p, hcpow_split h2p]
    have he1 : Complex.exp (((-t * Real.log (1 + p⁻¹) : ℝ) : ℂ) * Complex.I) * phase = 1 := by
      dsimp only [phase, θ₂]
      rw [← Complex.exp_add]
      have hz : ((-t * Real.log (1 + p⁻¹) : ℝ) : ℂ) * Complex.I +
          ((t * Real.log (1 + p⁻¹) : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [hz, Complex.exp_zero]
    have he3 : Complex.exp (((-t * Real.log (1 - p⁻¹) : ℝ) : ℂ) * Complex.I) * phase =
        Complex.exp ((θ₃ : ℂ) * Complex.I) := by
      dsimp only [phase, θ₂, θ₃]
      rw [← Complex.exp_add]
      congr 1; rw [← hlog_ratio]; push_cast; ring
    have hw0 : (1 : ℂ) / ((polyNorm P.1 : ℂ) + 1) = (x₂ : ℂ) := by
      dsimp only [x₂, p]; push_cast; rfl
    have hw : (polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1)) =
        ((p / (2 * (p + 1)) : ℝ) : ℂ) := by dsimp only [p]; push_cast; rfl
    rw [hw0, hw]
    calc ((x₂ : ℂ) + ((p / (2 * (p + 1)) : ℝ) : ℂ) *
            ((((1 - p⁻¹) ^ (-r) : ℝ) : ℂ) *
                Complex.exp (((-t * Real.log (1 - p⁻¹) : ℝ) : ℂ) * Complex.I) +
              (((1 + p⁻¹) ^ (-r) : ℝ) : ℂ) *
                Complex.exp (((-t * Real.log (1 + p⁻¹) : ℝ) : ℂ) * Complex.I))) * phase
        = (((p / (2 * (p + 1)) : ℝ) : ℂ) * (((1 + p⁻¹) ^ (-r) : ℝ) : ℂ)) *
              (Complex.exp (((-t * Real.log (1 + p⁻¹) : ℝ) : ℂ) * Complex.I) * phase) +
            (x₂ : ℂ) * phase +
            (((p / (2 * (p + 1)) : ℝ) : ℂ) * (((1 - p⁻¹) ^ (-r) : ℝ) : ℂ)) *
              (Complex.exp (((-t * Real.log (1 - p⁻¹) : ℝ) : ℂ) * Complex.I) * phase) := by ring
      _ = _ := by
          rw [he1, mul_one, he3]
          dsimp only [x₁, x₃, phase]; push_cast; ring
  have hgs := norm_add_three_exp_le hx₁_pos hx₂_pos hx₃_pos θ₂ θ₃
  have hnorm_eq : ‖EP Fq ((r : ℂ) + (t : ℂ) * Complex.I) P‖ =
      ‖(x₁ : ℂ) + (x₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) +
        (x₃ : ℂ) * Complex.exp ((θ₃ : ℂ) * Complex.I)‖ := by
    rw [← hEP_phase, norm_mul, hphase_norm, mul_one]
  have ha_abs : |Real.log (1 - p⁻¹) * (-r)| ≤ 2 * c_q := by
    have hlog := (abs_log_one_sub_inv_le P)
    have habs : |Real.log (1 - p⁻¹)| ≤ 2 * p⁻¹ := by
      dsimp only [p]
      rw [abs_of_neg (by linarith [hlog.1, (inv_polyNorm_pos_and_le_half P).1])]
      exact hlog.2
    rw [abs_mul, abs_neg]
    calc |Real.log (1 - p⁻¹)| * |r| ≤ (2 * p⁻¹) * (c_q * p) :=
          mul_le_mul habs hrP (abs_nonneg _) (by positivity)
      _ = 2 * c_q := by field_simp [hp0.ne']
  have hb_abs : |Real.log (1 + p⁻¹) * (-r)| ≤ 2 * c_q := by
    have habs : |Real.log (1 + p⁻¹)| ≤ 2 * p⁻¹ := by
      rw [abs_of_nonneg (Real.log_nonneg (by linarith [inv_pos.mpr hp0]))]
      have h1 : Real.log (1 + p⁻¹) ≤ p⁻¹ := by simpa using Real.log_le_sub_one_of_pos h2p
      linarith [inv_pos.mpr hp0]
    rw [abs_mul, abs_neg]
    calc |Real.log (1 + p⁻¹)| * |r| ≤ (2 * p⁻¹) * (c_q * p) :=
          mul_le_mul habs hrP (abs_nonneg _) (by positivity)
      _ = 2 * c_q := by field_simp [hp0.ne']
  have hw_ge : (1 / 3 : ℝ) ≤ p / (2 * (p + 1)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hx₁_lo : (1 / 3 : ℝ) * Real.exp (-2 * c_q) ≤ x₁ := by
    dsimp only [x₁]; rw [Real.rpow_def_of_pos h2p]
    exact mul_le_mul hw_ge (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb_abs).1]))
      (Real.exp_pos _).le (by positivity)
  have hx₃_lo : (1 / 3 : ℝ) * Real.exp (-2 * c_q) ≤ x₃ := by
    dsimp only [x₃]; rw [Real.rpow_def_of_pos h1p]
    exact mul_le_mul hw_ge (Real.exp_le_exp.mpr (by linarith [(abs_le.mp ha_abs).1]))
      (Real.exp_pos _).le (by positivity)
  have hS_hi : x₁ + x₂ + x₃ ≤ Real.exp (2 * c_q) := by
    have he1 : (1 + p⁻¹) ^ (-r) ≤ Real.exp (2 * c_q) := by
      rw [Real.rpow_def_of_pos h2p]; exact Real.exp_le_exp.mpr (abs_le.mp hb_abs).2
    have he3 : (1 - p⁻¹) ^ (-r) ≤ Real.exp (2 * c_q) := by
      rw [Real.rpow_def_of_pos h1p]; exact Real.exp_le_exp.mpr (abs_le.mp ha_abs).2
    have he_ge1 : 1 ≤ Real.exp (2 * c_q) := Real.one_le_exp (by positivity)
    have hw_sum : 1 / (p + 1) + 2 * (p / (2 * (p + 1))) = 1 := by
      field_simp [(by linarith : p + 1 ≠ 0)]; ring
    dsimp only [x₁, x₂, x₃]
    calc (p / (2 * (p + 1))) * (1 + p⁻¹) ^ (-r) + 1 / (p + 1) +
            (p / (2 * (p + 1))) * (1 - p⁻¹) ^ (-r)
        ≤ (p / (2 * (p + 1))) * Real.exp (2 * c_q) + (1 / (p + 1)) * Real.exp (2 * c_q) +
            (p / (2 * (p + 1))) * Real.exp (2 * c_q) := by
          gcongr; exact le_mul_of_one_le_right (by positivity) he_ge1
      _ = (1 / (p + 1) + 2 * (p / (2 * (p + 1)))) * Real.exp (2 * c_q) := by ring
      _ = Real.exp (2 * c_q) := by rw [hw_sum, one_mul]
  have hcoeff_ge : (1 / 9 : ℝ) * Real.exp (-8 * c_q) ≤
      (x₁ * x₃) / (x₁ + x₂ + x₃) ^ 2 := by
    have hnum : (1 / 9 : ℝ) * Real.exp (-4 * c_q) ≤ x₁ * x₃ := by
      have he4 : Real.exp (-4 * c_q) = Real.exp (-2 * c_q) * Real.exp (-2 * c_q) := by
        rw [← Real.exp_add]; ring_nf
      calc (1 / 9 : ℝ) * Real.exp (-4 * c_q)
          = ((1 / 3 : ℝ) * Real.exp (-2 * c_q)) * ((1 / 3 : ℝ) * Real.exp (-2 * c_q)) := by
              rw [he4]; ring
        _ ≤ x₁ * x₃ := mul_le_mul hx₁_lo hx₃_lo (by positivity) hx₁_pos.le
    have hden : (x₁ + x₂ + x₃) ^ 2 ≤ Real.exp (4 * c_q) := by
      have he4 : Real.exp (4 * c_q) = Real.exp (2 * c_q) ^ 2 := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [he4]; exact pow_le_pow_left₀ (by positivity) hS_hi 2
    have he8 : Real.exp (-4 * c_q) / Real.exp (4 * c_q) = Real.exp (-8 * c_q) := by
      rw [← Real.exp_sub]; ring_nf
    calc (1 / 9 : ℝ) * Real.exp (-8 * c_q)
        = ((1 / 9 : ℝ) * Real.exp (-4 * c_q)) / Real.exp (4 * c_q) := by
            rw [mul_div_assoc, he8]
      _ ≤ (x₁ * x₃) / (x₁ + x₂ + x₃) ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos (by positivity)) hden
  have h1cos : 0 ≤ 1 - Real.cos θ₃ := sub_nonneg.mpr (Real.cos_le_one θ₃)
  rw [hnorm_eq, ← hsum_EP, div_le_iff₀ (by positivity)]
  refine (hgs.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))).trans_eq
    (mul_comm _ _)
  have hmul := mul_le_mul_of_nonneg_right hcoeff_ge h1cos
  have hdiv_eq : (x₁ * x₃) / (x₁ + x₂ + x₃) ^ 2 * (1 - Real.cos θ₃) =
      (x₁ * x₃ * (1 - Real.cos θ₃)) / (x₁ + x₂ + x₃) ^ 2 := by ring
  rw [hdiv_eq] at hmul
  rw [show -(x₁ * x₃ * (1 - Real.cos θ₃)) / (x₁ + x₂ + x₃) ^ 2 =
      -((x₁ * x₃ * (1 - Real.cos θ₃)) / (x₁ + x₂ + x₃) ^ 2) by ring,
    show -((1 / 9 : ℝ) * Real.exp (-8 * c_q)) * (1 - Real.cos θ₃) =
      -((1 / 9 : ℝ) * Real.exp (-8 * c_q) * (1 - Real.cos θ₃)) by ring]
  exact neg_le_neg hmul

end RatioEP

/-- **`Lemma 4.5` (upper-tail local Euler factor)**:
for any `c_q > 0`, there exists `b₁ > 0` such that whenever `0 ≤ r` and `r / c_q < |P|`,
`‖EP Fq (r + i t) P‖ / EPReal Fq r P ≤ exp(-b₁ * (1 - cos(t * ln((|P| + 1) / (|P| - 1)))))`. -/
theorem norm_EP_div_EPReal_le (Fq : Type*) [Field Fq] [Finite Fq] {c_q : ℝ} (hcq : 0 < c_q) :
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ {r : ℝ} (t : ℝ) {P : MonicIrred Fq},
      0 ≤ r → r / c_q < (polyNorm P.1 : ℝ) →
      ‖EP Fq ((r : ℂ) + (t : ℂ) * Complex.I) P‖ / EPReal Fq r P ≤
        Real.exp (-b₁ *
          (1 - Real.cos (t * Real.log (((polyNorm P.1 : ℝ) + 1) / ((polyNorm P.1 : ℝ) - 1))))) := by
  refine ⟨(1 / 9 : ℝ) * Real.exp (-8 * c_q), by positivity, fun {r} t {P} hr hP => ?_⟩
  have hrP : |r| ≤ c_q * (polyNorm P.1 : ℝ) := by
    rw [abs_of_nonneg hr]
    linarith [(div_lt_iff₀ hcq).mp hP]
  exact norm_EP_div_EPReal_le_of_abs_le hcq t hrP

/-- **`Lemma 4.5` (lower-tail local Euler factor)**:
for any `c_q > 0`, there exists `b₁ > 0` such that whenever `0 ≤ r` and `r / c_q < |P|`,
`‖EPPsi Fq (r + i t) P‖ / EPPsiReal Fq r P ≤
exp(-b₁ * (1 - cos(t * ln((|P| + 1) / (|P| - 1)))))`. -/
theorem norm_EPPsi_div_EPPsiReal_le (Fq : Type*) [Field Fq] [Finite Fq]
    {c_q : ℝ} (hcq : 0 < c_q) :
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ {r : ℝ} (t : ℝ) {P : MonicIrred Fq},
      0 ≤ r → r / c_q < (polyNorm P.1 : ℝ) →
      ‖EPPsi Fq ((r : ℂ) + (t : ℂ) * Complex.I) P‖ / EPPsiReal Fq r P ≤
        Real.exp (-b₁ *
          (1 - Real.cos (t * Real.log (((polyNorm P.1 : ℝ) + 1) / ((polyNorm P.1 : ℝ) - 1))))) := by
  refine ⟨(1 / 9 : ℝ) * Real.exp (-8 * c_q), by positivity, fun {r} t {P} hr hP => ?_⟩
  have hsq := one_sub_inv_sq_polyNorm_pos P
  have heq : (1 - (polyNorm P.1 : ℂ)⁻¹ ^ 2) = ((1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  have hn : ‖(1 - (polyNorm P.1 : ℂ)⁻¹ ^ 2) ^ (-((r : ℂ) + (t : ℂ) * Complex.I))‖ =
      (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) ^ (-r) := by
    rw [heq, Complex.norm_cpow_eq_rpow_re_of_pos hsq]; simp
  have hneg : -((r : ℂ) + (t : ℂ) * Complex.I) = ((-r : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hpos : (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) ^ (-r) ≠ 0 := (Real.rpow_pos_of_pos hsq (-r)).ne'
  have hratio : ‖EPPsi Fq ((r : ℂ) + (t : ℂ) * Complex.I) P‖ / EPPsiReal Fq r P =
      ‖EP Fq (((-r : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) P‖ / EPReal Fq (-r) P := by
    rw [EPPsi_def, EPPsiReal_def, norm_mul, hn, hneg, mul_div_mul_left _ _ hpos]
  have hrP : |-r| ≤ c_q * (polyNorm P.1 : ℝ) := by
    rw [abs_neg, abs_of_nonneg hr]
    linarith [(div_lt_iff₀ hcq).mp hP]
  rw [hratio]
  have hb := norm_EP_div_EPReal_le_of_abs_le (Fq := Fq) hcq (-t) hrP
  simpa only [neg_mul, Real.cos_neg] using hb

/-! ### 3. Global Characteristic-Function Decay (`Lemma 4.6`) -/

section DecayExpect

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Integrability of `(zetaPolyAtTwo Fq / L1Model ω : ℂ) ^ z` under `randSpaceMeasure Fq`. -/
theorem integrable_zetaPolyAtTwo_div_L1Model_cpow (z : ℂ) :
    Integrable (fun ω => ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^ z)
      (randSpaceMeasure Fq) := by
  have hfun : (fun ω : RandOmega Fq => ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^ z) =
      fun ω => (zetaPolyAtTwo Fq : ℂ) ^ z * (L1Model (Fq := Fq) ω : ℂ) ^ (-z) := funext fun ω => by
    rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg zetaPolyAtTwo_pos.le
      (inv_nonneg.mpr (L1Model_pos ω).le), Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg (L1Model_pos ω).le, Complex.cpow_neg]
  rw [hfun]
  exact (integrable_L1Model_cpow (-z)).const_mul _

/-- Integrability of `(zetaPolyAtTwo Fq / L1Model ω) ^ r` under `randSpaceMeasure Fq`. -/
theorem integrable_zetaPolyAtTwo_div_L1Model_rpow (r : ℝ) :
    Integrable (fun ω => (zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω) ^ r)
      (randSpaceMeasure Fq) := by
  have h := Complex.reCLM.integrable_comp
    (integrable_zetaPolyAtTwo_div_L1Model_cpow (Fq := Fq) (r : ℂ))
  refine h.congr (ae_of_all _ fun ω => ?_)
  have hpos : 0 ≤ zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω :=
    div_nonneg zetaPolyAtTwo_pos.le (L1Model_pos ω).le
  change (((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^ (r : ℂ)).re = _
  rw [← Complex.ofReal_cpow hpos, Complex.ofReal_re]

/-- Real-valued lower-tail MGF identity
`Real.exp (curlyLPsiReal Fq r) = ∫ ω, (zetaPolyAtTwo Fq / L1Model ω) ^ r`. -/
theorem exp_curlyLPsiReal_eq_integral_real (r : ℝ) :
    Real.exp (curlyLPsiReal Fq r) =
      ∫ ω, (zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω) ^ r ∂(randSpaceMeasure Fq) := by
  have h := congrArg Complex.re (exp_curlyLPsiReal_eq_integral (Fq := Fq) r)
  rw [Complex.ofReal_re] at h
  refine h.trans ?_
  have hint := integrable_zetaPolyAtTwo_div_L1Model_cpow (Fq := Fq) (r : ℂ)
  change Complex.reCLM
    (∫ ω, ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^ (r : ℂ) ∂(randSpaceMeasure Fq)) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hpos : 0 ≤ zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω :=
    div_nonneg zetaPolyAtTwo_pos.le (L1Model_pos ω).le
  change (((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^ (r : ℂ)).re = _
  rw [← Complex.ofReal_cpow hpos, Complex.ofReal_re]

private lemma norm_moment_le_real_mul_prod (r t : ℝ) (s : Finset (MonicIrred Fq)) :
    ‖∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I)
        ∂(randSpaceMeasure Fq)‖ ≤
      (∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq)) *
        ∏ P ∈ s, (‖EP Fq ((r : ℂ) + (t : ℂ) * Complex.I) P‖ / EPReal Fq r P) := by
  classical
  set z : ℂ := (r : ℂ) + (t : ℂ) * Complex.I
  have ht1 : Tendsto (fun M => ‖∏ P ∈ monicIrredUpTo Fq M, EP Fq z P‖)
      atTop (𝓝 ‖∏' P : MonicIrred Fq, EP Fq z P‖) :=
    continuous_norm.continuousAt.tendsto.comp
      ((multipliable_EP z).hasProd.comp tendsto_monicIrredUpTo)
  have ht2 : Tendsto (fun M =>
      (∏ P ∈ monicIrredUpTo Fq M, EPReal Fq r P) *
        ∏ P ∈ s, (‖EP Fq z P‖ / EPReal Fq r P))
      atTop (𝓝 (Real.exp (curlyLReal Fq r) *
        ∏ P ∈ s, (‖EP Fq z P‖ / EPReal Fq r P))) := by
    have hexp : Tendsto (fun M => Real.exp (∑ P ∈ monicIrredUpTo Fq M, Real.log (EPReal Fq r P)))
        atTop (𝓝 (Real.exp (curlyLReal Fq r))) :=
      Real.continuous_exp.continuousAt.tendsto.comp
        ((summable_log_EPReal r).hasSum.comp tendsto_monicIrredUpTo)
    have hprod : Tendsto (fun M => ∏ P ∈ monicIrredUpTo Fq M, EPReal Fq r P)
        atTop (𝓝 (Real.exp (curlyLReal Fq r))) :=
      hexp.congr fun M => by
        rw [Real.exp_sum]
        exact Finset.prod_congr rfl fun P _ => Real.exp_log (EPReal_pos r P)
    exact hprod.mul_const _
  let M₀ : ℕ := s.sup (fun P => P.1.natDegree)
  have hstep : ∀ M : ℕ, M₀ ≤ M →
      ‖∏ P ∈ monicIrredUpTo Fq M, EP Fq z P‖ ≤
        (∏ P ∈ monicIrredUpTo Fq M, EPReal Fq r P) *
          ∏ P ∈ s, (‖EP Fq z P‖ / EPReal Fq r P) := fun M hM => by
    have hs_sub : s ⊆ monicIrredUpTo Fq M := fun P hP =>
      (mem_monicIrredUpTo M).mpr ((Finset.le_sup (f := fun Q : MonicIrred Fq => Q.1.natDegree)
        hP).trans hM)
    rw [norm_prod, ← Finset.prod_sdiff hs_sub,
      ← Finset.prod_sdiff (s₁ := s) (s₂ := monicIrredUpTo Fq M)
        (f := fun P => EPReal Fq r P) hs_sub]
    have hcompl : ∏ P ∈ monicIrredUpTo Fq M \ s, ‖EP Fq z P‖ ≤
        ∏ P ∈ monicIrredUpTo Fq M \ s, EPReal Fq r P :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun P _ => norm_EP_le_EPReal r t P
    have hs_eq : ∏ P ∈ s, ‖EP Fq z P‖ =
        (∏ P ∈ s, EPReal Fq r P) * ∏ P ∈ s, (‖EP Fq z P‖ / EPReal Fq r P) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun P _ => (mul_div_cancel₀ _ (EPReal_pos r P).ne').symm
    rw [hs_eq]
    calc (∏ P ∈ monicIrredUpTo Fq M \ s, ‖EP Fq z P‖) *
            ((∏ P ∈ s, EPReal Fq r P) * ∏ P ∈ s, (‖EP Fq z P‖ / EPReal Fq r P))
        ≤ (∏ P ∈ monicIrredUpTo Fq M \ s, EPReal Fq r P) *
            ((∏ P ∈ s, EPReal Fq r P) * ∏ P ∈ s, (‖EP Fq z P‖ / EPReal Fq r P)) :=
          mul_le_mul_of_nonneg_right hcompl
            (mul_nonneg (Finset.prod_nonneg fun P _ => (EPReal_pos r P).le)
              (Finset.prod_nonneg fun P _ => div_nonneg (norm_nonneg _) (EPReal_pos r P).le))
      _ = ((∏ P ∈ monicIrredUpTo Fq M \ s, EPReal Fq r P) * ∏ P ∈ s, EPReal Fq r P) *
            ∏ P ∈ s, (‖EP Fq z P‖ / EPReal Fq r P) := by ring
  rw [integral_L1Model_cpow_eq_tprod, ← exp_curlyLReal_eq_integral_real]
  exact le_of_tendsto_of_tendsto ht1 ht2 (eventually_atTop.mpr ⟨M₀, hstep⟩)

private lemma momentPsi_norm_ratio_eq (r t : ℝ) :
    ‖∫ ω, ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I)
        ∂(randSpaceMeasure Fq)‖ =
      zetaPolyAtTwo Fq ^ r *
        ‖∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ (((-r : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)
          ∂(randSpaceMeasure Fq)‖ ∧
    (∫ ω, (zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω) ^ r ∂(randSpaceMeasure Fq)) =
      zetaPolyAtTwo Fq ^ r * ∫ ω, L1Model (Fq := Fq) ω ^ (-r) ∂(randSpaceMeasure Fq) := by
  set z : ℂ := (r : ℂ) + (t : ℂ) * Complex.I
  have hneg : -z = ((-r : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by dsimp only [z]; push_cast; ring
  have hfun_c : (fun ω : RandOmega Fq => ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^ z) =
      fun ω => (zetaPolyAtTwo Fq : ℂ) ^ z * (L1Model (Fq := Fq) ω : ℂ) ^ (-z) := funext fun ω => by
    rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg zetaPolyAtTwo_pos.le
      (inv_nonneg.mpr (L1Model_pos ω).le), Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg (L1Model_pos ω).le, Complex.cpow_neg]
  have hnorm_z : ‖(zetaPolyAtTwo Fq : ℂ) ^ z‖ = zetaPolyAtTwo Fq ^ r := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos zetaPolyAtTwo_pos]; dsimp only [z]; simp
  have hfun_r : (fun ω : RandOmega Fq => (zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω) ^ r) =
      fun ω => zetaPolyAtTwo Fq ^ r * L1Model (Fq := Fq) ω ^ (-r) := funext fun ω => by
    rw [Real.div_rpow zetaPolyAtTwo_pos.le (L1Model_pos ω).le,
      Real.rpow_neg (L1Model_pos ω).le, div_eq_mul_inv]
  refine ⟨?_, ?_⟩
  · rw [hfun_c, integral_const_mul, norm_mul, hnorm_z, hneg]
  · rw [hfun_r, integral_const_mul]

private lemma single_degree_shell_decay {c_q : ℝ} (hcq : c_q = 4 * (Nat.card Fq : ℝ))
    {r t : ℝ} {d : ℕ} (hd1 : 1 ≤ d)
    (hr_qd : |r| ≤ c_q * (Nat.card Fq : ℝ) ^ d)
    (ht_qd : c_q * |t| ≤ (Nat.card Fq : ℝ) ^ d) :
    ∏ P ∈ monicIrredOfNatDegree Fq d,
        (‖EP Fq ((r : ℂ) + (t : ℂ) * Complex.I) P‖ / EPReal Fq r P) ≤
      Real.exp (-(((1 / 36 : ℝ) * Real.exp (-32 * (Nat.card Fq : ℝ))) *
        t ^ 2 / ((d : ℝ) * (Nat.card Fq : ℝ) ^ d))) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : 2 ≤ q := two_le_card_fq_real (Fq := Fq)
  have hcq_pos : 0 < c_q := by rw [hcq]; dsimp only [q] at hq2; linarith
  set b₁ : ℝ := (1 / 9 : ℝ) * Real.exp (-8 * c_q)
  have hb₁_eq : b₁ = (1 / 9 : ℝ) * Real.exp (-32 * q) := by
    dsimp only [b₁]; rw [hcq]; dsimp only [q]; ring_nf
  have hb₁_pos : 0 < b₁ := by positivity
  have hsingle : ∀ P ∈ monicIrredOfNatDegree Fq d,
      ‖EP Fq ((r : ℂ) + (t : ℂ) * Complex.I) P‖ / EPReal Fq r P ≤
        Real.exp (-b₁ * (t ^ 2 / ((q ^ d) ^ 2))) := fun P hP => by
    have hdeg := (mem_monicIrredOfNatDegree d).mp hP
    have hp_eq : (polyNorm P.1 : ℝ) = q ^ d := by
      rw [polyNorm_of_ne_zero P.2.1.ne_zero, hdeg, Nat.cast_pow]
    have hrP : |r| ≤ c_q * (polyNorm P.1 : ℝ) := by rw [hp_eq]; exact hr_qd
    have hratio := norm_EP_div_EPReal_le_of_abs_le (Fq := Fq) hcq_pos t hrP
    set θ : ℝ := t * Real.log (((polyNorm P.1 : ℝ) + 1) / ((polyNorm P.1 : ℝ) - 1))
    have hθ_eq : θ = t * (2 * epDelta P) := by
      dsimp only [θ]; rw [← epDelta_mul_two_eq_log_ratio]
    have hθ_le1 : |θ| ≤ 1 := by
      rw [hθ_eq, abs_mul, abs_of_pos (mul_pos two_pos (epDelta_pos P))]
      have hd_up : 2 * epDelta P ≤ 4 * (q ^ d)⁻¹ := by
        have := epDelta_le_two_inv P
        rw [hp_eq] at this; linarith
      have hcqt : 4 * |t| ≤ q ^ d := by
        have : 4 * |t| ≤ c_q * |t| := by rw [hcq]; dsimp only [q] at hq2; nlinarith [abs_nonneg t]
        exact this.trans ht_qd
      calc |t| * (2 * epDelta P) ≤ |t| * (4 * (q ^ d)⁻¹) :=
            mul_le_mul_of_nonneg_left hd_up (abs_nonneg t)
        _ = (4 * |t|) / q ^ d := by ring
        _ ≤ 1 := (div_le_one (by positivity)).mpr hcqt
    have hθ_lo : t ^ 2 / (q ^ d) ^ 2 ≤ θ ^ 2 / 4 := by
      have hd_lo : 2 * (q ^ d)⁻¹ ≤ 2 * epDelta P := by
        have := inv_polyNorm_le_epDelta P
        rw [hp_eq] at this; linarith
      have hsq : (|t| * (2 * (q ^ d)⁻¹)) ^ 2 ≤ |θ| ^ 2 := by
        rw [hθ_eq, abs_mul, abs_of_pos (mul_pos two_pos (epDelta_pos P))]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hd_lo (abs_nonneg t)) 2
      rw [sq_abs] at hsq
      have halg : (|t| * (2 * (q ^ d)⁻¹)) ^ 2 / 4 = t ^ 2 / (q ^ d) ^ 2 := by
        have hqd_ne : q ^ d ≠ 0 := by positivity
        rw [mul_pow, sq_abs]
        field_simp [hqd_ne]; ring
      linarith
    have hcos_lo : t ^ 2 / (q ^ d) ^ 2 ≤ 1 - Real.cos θ :=
      hθ_lo.trans (one_sub_cos_ge_quarter_sq hθ_le1)
    refine hratio.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonpos_left hcos_lo (neg_nonpos.mpr hb₁_pos.le)
  have hprod := Finset.prod_le_prod₀
    (fun P _ => div_nonneg (norm_nonneg _) (EPReal_pos r P).le) hsingle
  rw [← Real.exp_sum, Finset.sum_const, card_monicIrredOfNatDegree, nsmul_eq_mul] at hprod
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  have hpi := piPoly_ge_pow_div_four_mul (Fq := Fq) hd1
  have hqd_ne : q ^ d ≠ 0 := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hmul := mul_le_mul_of_nonneg_right hpi
    (mul_nonneg hb₁_pos.le (div_nonneg (sq_nonneg t) (sq_nonneg (q ^ d))))
  have halg : (q ^ d / (4 * (d : ℝ))) * (b₁ * (t ^ 2 / (q ^ d) ^ 2)) =
      ((1 / 36 : ℝ) * Real.exp (-32 * q)) * t ^ 2 / ((d : ℝ) * q ^ d) := by
    rw [hb₁_eq]; field_simp [hqd_ne, hd_pos.ne']; ring
  have hpi_eq : (piPoly Fq d : ℝ) * (-b₁ * (t ^ 2 / (q ^ d) ^ 2)) =
      -((piPoly Fq d : ℝ) * (b₁ * (t ^ 2 / (q ^ d) ^ 2))) := by ring
  rw [hpi_eq]
  dsimp only [q] at halg hmul ⊢
  linarith

private noncomputable def charDecayConst (Fq : Type*) : ℝ :=
  (1 / 36 : ℝ) * Real.exp (-32 * (Nat.card Fq : ℝ)) * Real.log (Nat.card Fq : ℝ) /
    (32 * (Nat.card Fq : ℝ) ^ 2)

private lemma charDecayConst_pos : 0 < charDecayConst Fq := by
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real (Fq := Fq)
  have hlq : 0 < Real.log (Nat.card Fq : ℝ) := Real.log_pos (by linarith)
  rw [charDecayConst]; positivity

private lemma moment_decay_small_t {r t : ℝ}
    (hr : 4 * (Nat.card Fq : ℝ) ^ 2 ≤ |r|)
    (ht : |t| ≤ |r| / (4 * (Nat.card Fq : ℝ))) :
    ‖∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I)
        ∂(randSpaceMeasure Fq)‖ ≤
      (∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq)) *
        Real.exp (-charDecayConst Fq * t ^ 2 / (|r| * Real.log |r|)) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  set c_q : ℝ := 4 * q
  set R : ℝ := |r|
  have hq2 : 2 ≤ q := two_le_card_fq_real (Fq := Fq)
  have hq0 : 0 < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  have hR_ge16 : 16 ≤ R := by nlinarith
  have hR_pos : 0 < R := by linarith
  have hlR : 0 < Real.log R := Real.log_pos (by linarith)
  let k : ℕ := Nat.log (Nat.card Fq) (Nat.floor R)
  have hq_le_fl : Nat.card Fq ≤ Nat.floor R :=
    Nat.le_floor (by dsimp only [q] at hq2 hr; nlinarith)
  have hfl_ne : Nat.floor R ≠ 0 :=
    (lt_of_lt_of_le (Finite.one_lt_card (α := Fq)).bot_lt hq_le_fl).ne'
  have hk1 : 1 ≤ k :=
    Nat.le_log_of_pow_le (Finite.one_lt_card (α := Fq)) (by simpa only [pow_one] using hq_le_fl)
  let d : ℕ := k + 1
  have hd1 : 1 ≤ d := by omega
  have hqk_fl : q ^ k ≤ (Nat.floor R : ℝ) := by
    have hnat : ((Nat.card Fq ^ k : ℕ) : ℝ) ≤ (Nat.floor R : ℝ) :=
      Nat.cast_le.mpr (Nat.pow_log_le_self (Nat.card Fq) hfl_ne)
    rwa [Nat.cast_pow] at hnat
  have hqd_lo : R < q ^ d := by
    have h1 : Nat.floor R < Nat.card Fq ^ (k + 1) :=
      Nat.lt_pow_succ_log_self (Finite.one_lt_card (α := Fq)) (Nat.floor R)
    calc R < (Nat.floor R : ℝ) + 1 := Nat.lt_floor_add_one R
      _ ≤ ((Nat.card Fq ^ d : ℕ) : ℝ) := by exact_mod_cast h1
      _ = q ^ d := by push_cast; rfl
  have hqd_hi : q ^ d ≤ q * R := by
    calc q ^ d = q * q ^ k := by dsimp only [d]; rw [pow_succ']
      _ ≤ q * R := mul_le_mul_of_nonneg_left (hqk_fl.trans (Nat.floor_le hR_pos.le)) hq0.le
  have hd_le : (d : ℝ) ≤ 2 * (Real.log R / Real.log q) := by
    have hqk_le : (k : ℝ) ≤ Real.log R / Real.log q := by
      rw [le_div_iff₀ hlq]
      have h1 : q ^ k ≤ R := hqk_fl.trans (Nat.floor_le hR_pos.le)
      calc (k : ℝ) * Real.log q = Real.log (q ^ k) := by rw [Real.log_pow]
        _ ≤ Real.log R := Real.log_le_log (by positivity) h1
    have h1k : (d : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show k + 1 ≤ 2 * k by omega)
    linarith
  have hr_qd : R ≤ c_q * q ^ d := by
    have hc1 : 1 ≤ c_q := by dsimp only [c_q]; linarith
    calc R ≤ q ^ d := hqd_lo.le
      _ ≤ c_q * q ^ d := le_mul_of_one_le_left (by positivity) hc1
  have ht_qd : c_q * |t| ≤ q ^ d := by
    have h1 : c_q * |t| ≤ R := by
      calc c_q * |t| = |t| * c_q := mul_comm _ _
        _ ≤ R := (le_div_iff₀ (by dsimp only [c_q]; positivity)).mp ht
    exact h1.trans hqd_lo.le
  have hshell := single_degree_shell_decay (Fq := Fq) (c_q := c_q) rfl hd1 hr_qd ht_qd
  have hprod_le := norm_moment_le_real_mul_prod (Fq := Fq) r t (monicIrredOfNatDegree Fq d)
  have hint_nn : 0 ≤ ∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq) := by
    rw [← exp_curlyLReal_eq_integral_real]; exact (Real.exp_pos _).le
  refine hprod_le.trans (mul_le_mul_of_nonneg_left (hshell.trans (Real.exp_le_exp.mpr ?_)) hint_nn)
  have hden : (d : ℝ) * q ^ d ≤ (32 * q ^ 2 / Real.log q) * (R * Real.log R) := by
    have hq_sq : 2 * q ≤ 32 * q ^ 2 := by nlinarith [hq2]
    calc (d : ℝ) * q ^ d ≤ (2 * (Real.log R / Real.log q)) * (q * R) :=
          mul_le_mul hd_le hqd_hi (by positivity) (by positivity)
      _ = (2 * q / Real.log q) * (R * Real.log R) := by ring
      _ ≤ (32 * q ^ 2 / Real.log q) * (R * Real.log R) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq_sq hlq.le) (by positivity)
  have hdiv : charDecayConst Fq * t ^ 2 / (R * Real.log R) ≤
      ((1 / 36 : ℝ) * Real.exp (-32 * q)) * t ^ 2 / ((d : ℝ) * q ^ d) := by
    have h1 : charDecayConst Fq * t ^ 2 / (R * Real.log R) =
        (((1 / 36 : ℝ) * Real.exp (-32 * q)) * t ^ 2) /
          ((32 * q ^ 2 / Real.log q) * (R * Real.log R)) := by
      rw [charDecayConst]; dsimp only [q]
      field_simp [hlq.ne', hq0.ne', hR_pos.ne', hlR.ne']
    rw [h1]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  dsimp only [q, R] at hdiv ⊢
  rw [show -charDecayConst Fq * t ^ 2 / (|r| * Real.log |r|) =
      -(charDecayConst Fq * t ^ 2 / (|r| * Real.log |r|)) by ring]
  exact neg_le_neg hdiv

private lemma moment_decay_large_t_core {r t : ℝ}
    (ht_q : (Nat.card Fq : ℝ) ≤ |t|)
    (ht_r : |r| / (4 * (Nat.card Fq : ℝ)) ≤ |t|) :
    ‖∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I)
        ∂(randSpaceMeasure Fq)‖ ≤
      (∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq)) *
        Real.exp (-charDecayConst Fq * |t| / Real.log |t|) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  set c_q : ℝ := 4 * q
  set T : ℝ := |t|
  have hq2 : 2 ≤ q := two_le_card_fq_real (Fq := Fq)
  have hq0 : 0 < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  have hT_pos : 0 < T := by linarith
  have hlT : 0 < Real.log T := Real.log_pos (by linarith)
  set X : ℝ := c_q * T
  have hX_ge_q : q ≤ X := by dsimp only [X, c_q]; nlinarith
  let k : ℕ := Nat.log (Nat.card Fq) (Nat.floor X)
  have hq_le_fl : Nat.card Fq ≤ Nat.floor X :=
    Nat.le_floor (by dsimp only [q] at hX_ge_q; exact hX_ge_q)
  have hfl_ne : Nat.floor X ≠ 0 :=
    (lt_of_lt_of_le (Finite.one_lt_card (α := Fq)).bot_lt hq_le_fl).ne'
  have hk1 : 1 ≤ k :=
    Nat.le_log_of_pow_le (Finite.one_lt_card (α := Fq)) (by simpa only [pow_one] using hq_le_fl)
  let d : ℕ := k + 1
  have hd1 : 1 ≤ d := by omega
  have hqk_fl : q ^ k ≤ (Nat.floor X : ℝ) := by
    have hnat : ((Nat.card Fq ^ k : ℕ) : ℝ) ≤ (Nat.floor X : ℝ) :=
      Nat.cast_le.mpr (Nat.pow_log_le_self (Nat.card Fq) hfl_ne)
    rwa [Nat.cast_pow] at hnat
  have hqd_lo : X < q ^ d := by
    have h1 : Nat.floor X < Nat.card Fq ^ (k + 1) :=
      Nat.lt_pow_succ_log_self (Finite.one_lt_card (α := Fq)) (Nat.floor X)
    calc X < (Nat.floor X : ℝ) + 1 := Nat.lt_floor_add_one X
      _ ≤ ((Nat.card Fq ^ d : ℕ) : ℝ) := by exact_mod_cast h1
      _ = q ^ d := by push_cast; rfl
  have hqd_hi : q ^ d ≤ 4 * q ^ 2 * T := by
    calc q ^ d = q * q ^ k := by dsimp only [d]; rw [pow_succ']
      _ ≤ q * X := mul_le_mul_of_nonneg_left (hqk_fl.trans (Nat.floor_le (by positivity))) hq0.le
      _ = 4 * q ^ 2 * T := by dsimp only [X, c_q]; ring
  have hd_le : (d : ℝ) ≤ (8 / Real.log q) * Real.log T := by
    have hX_pow4 : X ≤ T ^ 4 := by
      have h4 : (4 : ℝ) ≤ T ^ 2 := by nlinarith [hq2, ht_q]
      dsimp only [X, c_q]
      calc 4 * q * T ≤ T ^ 2 * T * T :=
            mul_le_mul_of_nonneg_right (mul_le_mul h4 ht_q hq0.le (by positivity)) hT_pos.le
        _ = T ^ 4 := by ring
    have hqk_le : (k : ℝ) ≤ (4 / Real.log q) * Real.log T := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlq]
      have h1 : q ^ k ≤ T ^ 4 := (hqk_fl.trans (Nat.floor_le (by positivity))).trans hX_pow4
      calc (k : ℝ) * Real.log q = Real.log (q ^ k) := by rw [Real.log_pow]
        _ ≤ Real.log (T ^ 4) := Real.log_le_log (by positivity) h1
        _ = 4 * Real.log T := by rw [Real.log_pow]; norm_num
    have h1k : (d : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show k + 1 ≤ 2 * k by omega)
    calc (d : ℝ) ≤ 2 * (k : ℝ) := h1k
      _ ≤ 2 * ((4 / Real.log q) * Real.log T) := by gcongr
      _ = (8 / Real.log q) * Real.log T := by ring
  have hr_qd : |r| ≤ c_q * q ^ d := by
    have hrX : |r| ≤ X := by
      dsimp only [X, c_q]
      calc |r| ≤ T * (4 * q) := (div_le_iff₀ (by positivity)).mp ht_r
        _ = 4 * q * T := mul_comm _ _
    have hc1 : 1 ≤ c_q := by dsimp only [c_q]; linarith
    exact (hrX.trans hqd_lo.le).trans (le_mul_of_one_le_left (by positivity) hc1)
  have hshell := single_degree_shell_decay (Fq := Fq) (c_q := c_q) rfl hd1 hr_qd hqd_lo.le
  have hprod_le := norm_moment_le_real_mul_prod (Fq := Fq) r t (monicIrredOfNatDegree Fq d)
  have hint_nn : 0 ≤ ∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq) := by
    rw [← exp_curlyLReal_eq_integral_real]; exact (Real.exp_pos _).le
  refine hprod_le.trans (mul_le_mul_of_nonneg_left (hshell.trans (Real.exp_le_exp.mpr ?_)) hint_nn)
  have hden : (d : ℝ) * q ^ d ≤ (32 * q ^ 2 / Real.log q) * (T * Real.log T) := by
    calc (d : ℝ) * q ^ d ≤ ((8 / Real.log q) * Real.log T) * (4 * q ^ 2 * T) :=
          mul_le_mul hd_le hqd_hi (by positivity) (by positivity)
      _ = (32 * q ^ 2 / Real.log q) * (T * Real.log T) := by ring
  have hdiv : charDecayConst Fq * T / Real.log T ≤
      ((1 / 36 : ℝ) * Real.exp (-32 * q)) * t ^ 2 / ((d : ℝ) * q ^ d) := by
    have hT2 : T ^ 2 = t ^ 2 := sq_abs t
    have h1 : charDecayConst Fq * T / Real.log T =
        (((1 / 36 : ℝ) * Real.exp (-32 * q)) * t ^ 2) /
          ((32 * q ^ 2 / Real.log q) * (T * Real.log T)) := by
      rw [charDecayConst, ← hT2]; dsimp only [q]
      field_simp [hlq.ne', hq0.ne', hT_pos.ne', hlT.ne']
    rw [h1]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  dsimp only [q, T] at hdiv ⊢
  rw [show -charDecayConst Fq * |t| / Real.log |t| =
      -(charDecayConst Fq * |t| / Real.log |t|) by ring]
  exact neg_le_neg hdiv

end DecayExpect

/-- **`Lemma 4.6` (upper-tail complex moment decay)**:
for every finite field `Fq`, there exist constants `c_q ≥ |Fq|`, `r₀ > 0`, and `b₂ > 0` such that
for all `r ≥ r₀` and all `t : ℝ`,
`‖E[L(1, X)^{r + i t}]‖ ≤ E[L(1, X)^r] * exp(-b₂ * t² / (r * ln r))` when `|t| ≤ r / c_q`, and
`‖E[L(1, X)^{r + i t}]‖ ≤ E[L(1, X)^r] * exp(-b₂ * |t| / ln |t|)` when `r / c_q < |t|`. -/
theorem norm_moment_div_real_decay (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ c_q r₀ b₂ : ℝ, (Nat.card Fq : ℝ) ≤ c_q ∧ 0 < r₀ ∧ 0 < b₂ ∧
      ∀ {r : ℝ} (t : ℝ), r₀ ≤ r →
        (|t| ≤ r / c_q →
          ‖∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I)
              ∂(randSpaceMeasure Fq)‖ ≤
            (∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq)) *
              Real.exp (-b₂ * t ^ 2 / (r * Real.log r))) ∧
        (r / c_q < |t| →
          ‖∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I)
              ∂(randSpaceMeasure Fq)‖ ≤
            (∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq)) *
              Real.exp (-b₂ * |t| / Real.log |t|)) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : 2 ≤ q := two_le_card_fq_real (Fq := Fq)
  refine ⟨4 * q, 4 * q ^ 2, charDecayConst Fq, by linarith, by positivity,
    charDecayConst_pos, fun {r} t hr => ?_⟩
  have hr_nn : 0 ≤ r := by nlinarith
  have hr_abs : 4 * q ^ 2 ≤ |r| := by rwa [abs_of_nonneg hr_nn]
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have h := moment_decay_small_t (Fq := Fq) (r := r) (t := t) hr_abs
      (by rwa [abs_of_nonneg hr_nn])
    rwa [abs_of_nonneg hr_nn] at h
  · have ht_q : q ≤ |t| := by
      have : q ≤ r / (4 * q) := by rw [le_div_iff₀ (by positivity)]; nlinarith
      exact this.trans ht.le
    exact moment_decay_large_t_core (Fq := Fq) (r := r) (t := t) ht_q
      (by rw [abs_of_nonneg hr_nn]; exact ht.le)

/-- **`Lemma 4.6` (lower-tail complex moment decay)**:
for every finite field `Fq`, there exist constants `c_q ≥ |Fq|`, `r₀ > 0`, and `b₂ > 0` such that
for all `r ≥ r₀` and all `t : ℝ`,
`‖E[(ζ_A(2) / L(1, X))^{r + i t}]‖ ≤ E[(ζ_A(2) / L(1, X))^r] * exp(-b₂ * t² / (r * ln r))` when
`|t| ≤ r / c_q`, and
`‖E[(ζ_A(2) / L(1, X))^{r + i t}]‖ ≤ E[(ζ_A(2) / L(1, X))^r] * exp(-b₂ * |t| / ln |t|)` when
`r / c_q < |t|`. -/
theorem norm_momentPsi_div_real_decay (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ c_q r₀ b₂ : ℝ, (Nat.card Fq : ℝ) ≤ c_q ∧ 0 < r₀ ∧ 0 < b₂ ∧
      ∀ {r : ℝ} (t : ℝ), r₀ ≤ r →
        (|t| ≤ r / c_q →
          ‖∫ ω, ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^
              ((r : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ ≤
            (∫ ω, (zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω) ^ r ∂(randSpaceMeasure Fq)) *
              Real.exp (-b₂ * t ^ 2 / (r * Real.log r))) ∧
        (r / c_q < |t| →
          ‖∫ ω, ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^
              ((r : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ ≤
            (∫ ω, (zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω) ^ r ∂(randSpaceMeasure Fq)) *
              Real.exp (-b₂ * |t| / Real.log |t|)) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : 2 ≤ q := two_le_card_fq_real (Fq := Fq)
  refine ⟨4 * q, 4 * q ^ 2, charDecayConst Fq, by linarith, by positivity,
    charDecayConst_pos, fun {r} t hr => ?_⟩
  have hr_nn : 0 ≤ r := by nlinarith
  obtain ⟨hc_eq, hr_eq⟩ := momentPsi_norm_ratio_eq (Fq := Fq) r t
  have hζ_nn : 0 ≤ zetaPolyAtTwo Fq ^ r := Real.rpow_nonneg zetaPolyAtTwo_pos.le r
  have hr_abs : 4 * q ^ 2 ≤ |-r| := by rw [abs_neg, abs_of_nonneg hr_nn]; exact hr
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have h := moment_decay_small_t (Fq := Fq) (r := -r) (t := -t) hr_abs
      (by simpa [abs_neg, abs_of_nonneg hr_nn] using ht)
    simp only [abs_neg, neg_sq, abs_of_nonneg hr_nn] at h
    rw [hc_eq, hr_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left h hζ_nn
  · have ht_q : q ≤ |-t| := by
      rw [abs_neg]
      have : q ≤ r / (4 * q) := by rw [le_div_iff₀ (by positivity)]; nlinarith
      exact this.trans ht.le
    have h := moment_decay_large_t_core (Fq := Fq) (r := -r) (t := -t) ht_q
      (by simpa [abs_neg, abs_of_nonneg hr_nn] using ht.le)
    simp only [abs_neg] at h
    rw [hc_eq, hr_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left h hζ_nn

/-- **Uniform large-`|t|` characteristic decay for arbitrary `r` (`L(1, X)`)**:
there exists `b₂ > 0` depending only on `Fq` such that for every `r : ℝ`, there exists `T₀ > 0`
(indeed bounded uniformly on compact `r`-sets) such that for all `|t| ≥ T₀`,
`‖E[L(1, X)^{r + i t}]‖ ≤ E[L(1, X)^r] * exp(-b₂ * |t| / ln |t|)`. -/
theorem norm_moment_div_real_decay_large_t (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ b₂ : ℝ, 0 < b₂ ∧ ∀ r : ℝ,
      let T₀ := max (Nat.card Fq : ℝ) (|r| / (4 * (Nat.card Fq : ℝ)))
      0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ |t| →
        ‖∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I)
            ∂(randSpaceMeasure Fq)‖ ≤
          (∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq)) *
            Real.exp (-b₂ * |t| / Real.log |t|) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real (Fq := Fq)
  refine ⟨charDecayConst Fq, charDecayConst_pos, fun r => ⟨lt_of_lt_of_le (by linarith)
    (le_max_left _ _), fun t ht =>
      moment_decay_large_t_core ((le_max_left _ _).trans ht) ((le_max_right _ _).trans ht)⟩⟩

/-- **Uniform large-`|t|` characteristic decay for arbitrary `r` (`ζ_A(2) / L(1, X)`)**:
there exists `b₂ > 0` depending only on `Fq` such that for every `r : ℝ`, with
`T₀ = max |Fq| (|r| / (4 |Fq|)) > 0`, for all `|t| ≥ T₀`,
`‖E[(ζ_A(2) / L(1, X))^{r + i t}]‖ ≤ E[(ζ_A(2) / L(1, X))^r] * exp(-b₂ * |t| / ln |t|)`. -/
theorem norm_momentPsi_div_real_decay_large_t (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ b₂ : ℝ, 0 < b₂ ∧ ∀ r : ℝ,
      let T₀ := max (Nat.card Fq : ℝ) (|r| / (4 * (Nat.card Fq : ℝ)))
      0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ |t| →
        ‖∫ ω, ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^
            ((r : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ ≤
          (∫ ω, (zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω) ^ r ∂(randSpaceMeasure Fq)) *
            Real.exp (-b₂ * |t| / Real.log |t|) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real (Fq := Fq)
  refine ⟨charDecayConst Fq, charDecayConst_pos, fun r => ⟨lt_of_lt_of_le (by linarith)
    (le_max_left _ _), fun t ht => ?_⟩⟩
  obtain ⟨hc_eq, hr_eq⟩ := momentPsi_norm_ratio_eq (Fq := Fq) r t
  have h := moment_decay_large_t_core (Fq := Fq) (r := -r) (t := -t)
    (by simpa [abs_neg] using (le_max_left _ _).trans ht)
    (by simpa [abs_neg] using (le_max_right _ _).trans ht)
  simp only [abs_neg] at h
  rw [hc_eq, hr_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg zetaPolyAtTwo_pos.le r)

/-- Existential `T₀ > 0` form of `norm_moment_div_real_decay_large_t` for `L(1, X)`. -/
theorem exists_large_t_moment_decay (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ b₂ : ℝ, 0 < b₂ ∧ ∀ r : ℝ, ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ |t| →
      ‖∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I)
          ∂(randSpaceMeasure Fq)‖ ≤
        (∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq)) *
          Real.exp (-b₂ * |t| / Real.log |t|) := by
  obtain ⟨b₂, hb₂, h⟩ := norm_moment_div_real_decay_large_t Fq
  exact ⟨b₂, hb₂, fun r => ⟨_, (h r).1, (h r).2⟩⟩

/-- Existential `T₀ > 0` form of `norm_momentPsi_div_real_decay_large_t` for `ζ_A(2) / L(1, X)`. -/
theorem exists_large_t_momentPsi_decay (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ b₂ : ℝ, 0 < b₂ ∧ ∀ r : ℝ, ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ |t| →
      ‖∫ ω, ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^
          ((r : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ ≤
        (∫ ω, (zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω) ^ r ∂(randSpaceMeasure Fq)) *
          Real.exp (-b₂ * |t| / Real.log |t|) := by
  obtain ⟨b₂, hb₂, h⟩ := norm_momentPsi_div_real_decay_large_t Fq
  exact ⟨b₂, hb₂, fun r => ⟨_, (h r).1, (h r).2⟩⟩

end Papers.arxiv_1804_09847
