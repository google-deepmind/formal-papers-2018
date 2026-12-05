module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingo Schoolmann, "On Bohr's theorem for
   general Dirichlet series", arXiv:1812.04925, https://arxiv.org/abs/1812.04925. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1812_04925.PerronFormula

/-!
# Perron–Riesz Convergence Formula for All $k \ge 0$ (Including $k = 0$)

Formalization of the full convergence statement of Lemma 3.6 (Eq. (11), `main.tex:370–375`) of
Ingo Schoolmann, *On Bohr's theorem for general Dirichlet series* (`arXiv:1812.04925v1`),
covering both $k > 0$ and the discontinuous case $k = 0$ ($x \notin \lambda$) via vertical
contour shift and Abel tail estimation.

## Main declarations

- `perron_riesz_tendsto`

## Source correspondence

- `main.tex` (`arXiv:1812.04925v1`), Section 3 (Lemma 3.6, Eq. (11), lines 370–375).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1812_04925

open Filter MeasureTheory Complex Set
open scoped Topology Interval

/-! ### Single-term contour limit and tail estimates for $k = 0$ -/

private lemma perron_riesz_single_term_zero {α u : ℝ} (hα : 0 < α) (hu : u ≠ 0) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) *
      ∫ y in (-T)..T, Complex.exp ((u : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
        ((α : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (if 0 < u then (1 : ℂ) else 0)) := by
  classical
  let hnat : IsFrequency (fun n : ℕ ↦ (n : ℝ)) :=
    ⟨fun _ _ h ↦ Nat.cast_lt.mpr h, by simp, tendsto_natCast_atTop_atTop⟩
  let D₁ : DInftyExt (fun n : ℕ ↦ (n : ℝ)) :=
    ⟨fun n ↦ if n ≤ 0 then 1 else 0, inDInftyExt_finset_trunc hnat (fun _ ↦ 1) 0⟩
  have hD₁_ext : ∀ s ∈ rightHalfPlane, D₁.extFun s = 1 := fun s hs ↦ by
    have h1 := partialSumOp_extFun_eqOn hnat 0 D₁ hs
    have h2 : partialSumOp hnat 0 D₁ = D₁ := by
      apply Subtype.ext; ext n; rw [partialSumOp_def]; simp [D₁]
    rw [h2] at h1; simpa [D₁, partialSum_def, dirichletTerm_def] using h1
  have hz_ne : ∀ y : ℝ, (α : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun y h ↦ by
    have := congr_arg Complex.re h; simp at this; linarith
  have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have h_ibp : ∀ T : ℝ, (∫ y in (-T)..T,
      Complex.exp ((u : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
        ((α : ℂ) + (y : ℂ) * Complex.I)) =
      (Complex.exp ((u : ℂ) * ((α : ℂ) + (T : ℂ) * Complex.I)) /
          (Complex.I * (u : ℂ) * ((α : ℂ) + (T : ℂ) * Complex.I)) -
        Complex.exp ((u : ℂ) * ((α : ℂ) + (-T : ℝ) * Complex.I)) /
          (Complex.I * (u : ℂ) * ((α : ℂ) + (-T : ℝ) * Complex.I))) +
        (1 / (u : ℂ)) * ∫ y in (-T)..T,
          Complex.exp ((u : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
            ((α : ℂ) + (y : ℂ) * Complex.I) ^ (2 : ℕ) := by
    intro T
    let F : ℝ → ℂ := fun y ↦ Complex.exp ((u : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
      (Complex.I * (u : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I))
    have hderiv : ∀ y ∈ uIcc (-T) T, HasDerivAt F
        (Complex.exp ((u : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
            ((α : ℂ) + (y : ℂ) * Complex.I) -
          (1 / (u : ℂ)) * (Complex.exp ((u : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
            ((α : ℂ) + (y : ℂ) * Complex.I) ^ (2 : ℕ))) y := fun y _ ↦ by
      have hd1 : HasDerivAt
          (fun t : ℝ ↦ Complex.exp ((u : ℂ) * ((α : ℂ) + (t : ℂ) * Complex.I)))
          ((u : ℂ) * Complex.I * Complex.exp ((u : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I))) y := by
        have hlin : HasDerivAt (fun t : ℝ ↦ (u : ℂ) * ((α : ℂ) + (t : ℂ) * Complex.I))
            ((u : ℂ) * Complex.I) y := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I |>.const_add
            (α : ℂ) |>.const_mul (u : ℂ))
        simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
          (Complex.hasDerivAt_exp ((u : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I))).comp y hlin
      have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.I * (u : ℂ) * ((α : ℂ) + (t : ℂ) * Complex.I))
          (Complex.I * (u : ℂ) * Complex.I) y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I |>.const_add
          (α : ℂ) |>.const_mul (Complex.I * (u : ℂ)))
      convert hd1.div hd2 (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hu_ne) (hz_ne y)) using 1
      field_simp [hz_ne y, hu_ne, Complex.I_ne_zero]
    have hcont1 : Continuous (fun y : ℝ ↦
        Complex.exp ((u : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
          ((α : ℂ) + (y : ℂ) * Complex.I)) :=
      (by fun_prop :
        Continuous fun y : ℝ ↦ Complex.exp ((u : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I))).div
        (by fun_prop) hz_ne
    have hcont2 : Continuous (fun y : ℝ ↦
        Complex.exp ((u : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
          ((α : ℂ) + (y : ℂ) * Complex.I) ^ (2 : ℕ)) :=
      (by fun_prop :
        Continuous fun y : ℝ ↦ Complex.exp ((u : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I))).div
        (by fun_prop) fun y ↦ pow_ne_zero 2 (hz_ne y)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont1.sub (continuous_const.mul hcont2)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable (-T) T)
      ((hcont2.intervalIntegrable (-T) T).const_mul (1 / (u : ℂ))),
      intervalIntegral.integral_const_mul] at hftc
    exact eq_add_of_sub_eq hftc
  have hbnd_lim : Tendsto (fun T : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) *
      (Complex.exp ((u : ℂ) * ((α : ℂ) + (T : ℂ) * Complex.I)) /
          (Complex.I * (u : ℂ) * ((α : ℂ) + (T : ℂ) * Complex.I)) -
        Complex.exp ((u : ℂ) * ((α : ℂ) + (-T : ℝ) * Complex.I)) /
          (Complex.I * (u : ℂ) * ((α : ℂ) + (-T : ℝ) * Complex.I)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun T : ℝ ↦ (Real.exp (u * α) / (Real.pi * |u|)) * T⁻¹) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      simp only [norm_norm]
      have hterm : ∀ σ_sign : ℝ, |σ_sign| = 1 →
          ‖Complex.exp ((u : ℂ) * ((α : ℂ) + (σ_sign * T : ℝ) * Complex.I)) /
              (Complex.I * (u : ℂ) * ((α : ℂ) + (σ_sign * T : ℝ) * Complex.I))‖ ≤
            Real.exp (u * α) / (|u| * T) := fun σ_sign hsign ↦ by
        rw [norm_div, Complex.norm_exp, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
        simp only [mul_re, ofReal_re, add_re, mul_im, ofReal_im, add_im,
          I_re, I_im, mul_zero, mul_one, zero_mul, sub_self, add_zero, sub_zero]
        have habs : |σ_sign * T| = T := by
          rw [abs_mul, hsign, one_mul, abs_of_pos (by linarith)]
        have him : T ≤ ‖(α : ℂ) + (σ_sign * T : ℝ) * Complex.I‖ := by
          have := norm_vertical_line_ge_max (y := σ_sign * T) hα; rw [habs] at this
          exact (le_max_right α T).trans this
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le
          (mul_pos (abs_pos.mpr hu) (by linarith)) (mul_le_mul_of_nonneg_left him (abs_nonneg u))
      rw [norm_mul, one_div, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have h1 := hterm 1 (by norm_num); have h2 := hterm (-1) (by norm_num)
      simp only [one_mul, neg_one_mul] at h1 h2
      calc (2 * Real.pi)⁻¹ * ‖_ - _‖
          ≤ (2 * Real.pi)⁻¹ * (Real.exp (u * α) / (|u| * T) + Real.exp (u * α) / (|u| * T)) :=
            mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) (by positivity)
        _ = (Real.exp (u * α) / (Real.pi * |u|)) * T⁻¹ := by
            field_simp [Real.pi_pos.ne', abs_ne_zero.mpr hu, show T ≠ 0 by linarith]; ring
    · simpa using tendsto_inv_atTop_zero.const_mul (Real.exp (u * α) / (Real.pi * |u|))
  have hint_lim : Tendsto (fun T : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) * ((1 / (u : ℂ)) *
      ∫ y in (-T)..T, Complex.exp ((u : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
        ((α : ℂ) + (y : ℂ) * Complex.I) ^ (2 : ℕ)))
      atTop (𝓝 (if 0 < u then (1 : ℂ) else 0)) := by
    have hcongr_int : ∀ y : ℝ,
        D₁.extFun ((α : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp ((u : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
          ((α : ℂ) + (y : ℂ) * Complex.I) ^ (1 + (1 : ℂ)) =
        Complex.exp ((u : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
          ((α : ℂ) + (y : ℂ) * Complex.I) ^ (2 : ℕ) := fun y ↦ by
      rw [hD₁_ext _ (by simp [hα]), one_mul,
        show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    have hlim2 := intervalIntegral_tendsto_integral
      ((verticalIntegrable_perron_riesz_integrand D₁ hα zero_lt_one u).congr
        (Eventually.of_forall hcongr_int)) tendsto_neg_atTop_atBot tendsto_id
    have hval : (1 / (2 * (Real.pi : ℂ))) * ((1 / (u : ℂ)) *
        ∫ y : ℝ, Complex.exp ((u : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
          ((α : ℂ) + (y : ℂ) * Complex.I) ^ (2 : ℕ)) = if 0 < u then (1 : ℂ) else 0 := by
      have hvli : (1 / (2 * (Real.pi : ℂ))) *
          ∫ y : ℝ, Complex.exp ((u : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
            ((α : ℂ) + (y : ℂ) * Complex.I) ^ (2 : ℕ) =
          verticalLineIntegral α
            (fun s ↦ D₁.extFun s * Complex.exp ((u : ℂ) * s) / s ^ (1 + (1 : ℂ))) := by
        rw [verticalLineIntegral_def]; congr 2 with y; exact (hcongr_int y).symm
      rw [mul_left_comm, hvli]
      have hpf := perron_riesz_sum_formula hnat D₁ hα zero_lt_one u
      have hgam2 : Complex.Gamma (((1 : ℝ) : ℂ) + 1) = 1 := by
        rw [Complex.ofReal_one, Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, mul_one]
      rw [hgam2, one_mul, Complex.ofReal_one] at hpf; rw [← hpf]
      split_ifs with hu_pos
      · obtain ⟨M, hM⟩ := exists_nat_ge (max u 1)
        have hM1 : 1 ≤ M := by exact_mod_cast (le_max_right u 1).trans hM
        rw [rieszSum_eq_sum_of_le hnat D₁.1 1 u (fun n hn ↦
          (le_max_left u 1).trans (hM.trans (Nat.cast_le.mpr hn)))]
        have hsum0 : ∑ n ∈ (Finset.range M).filter (fun n : ℕ ↦ (n : ℝ) < u),
            D₁.1 n * (((u - (n : ℝ)) ^ (1 : ℝ) : ℝ) : ℂ) = (u : ℂ) := by
          rw [Finset.sum_eq_single 0]
          · simp [D₁]
          · intro n _ hn0; simp [D₁, hn0]
          · intro h0; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM1,
              by simpa using hu_pos⟩) h0
        rw [hsum0, one_div, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hu)]
      · rw [rieszSum_of_nonpos hnat D₁.1 1 (not_lt.mp hu_pos), mul_zero]
    exact hval ▸ ((hlim2.const_mul (1 / (u : ℂ))).const_mul (1 / (2 * (Real.pi : ℂ))))
  have hsum_lim := hbnd_lim.add hint_lim; rw [zero_add] at hsum_lim
  exact hsum_lim.congr fun T ↦ by rw [h_ibp T, mul_add]; ring

private noncomputable def tailW (x δ : ℝ) (cp : ℂ) (p : ℕ) (u y : ℝ) : ℂ :=
  Complex.exp (-((u - x : ℝ) : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I)) /
    (cp * ((u - x : ℝ) : ℂ) ^ p)

private lemma tailW_norm_le {x δ : ℝ} {cp : ℂ} (hcp : ‖cp‖ = 1) (p : ℕ)
    {u : ℝ} (hu : 1 ≤ u - x) (y : ℝ) : ‖tailW x δ cp p u y‖ ≤ Real.exp (-δ * (u - x)) := by
  dsimp [tailW]; rw [norm_div, Complex.norm_exp, norm_mul, hcp, one_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hre : (-((u - x : ℝ) : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I)).re = -(u - x) * δ := by simp
  rw [hre]
  calc Real.exp (-(u - x) * δ) / (u - x) ^ p
      ≤ Real.exp (-(u - x) * δ) / 1 :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le zero_lt_one (one_le_pow₀ hu)
    _ = Real.exp (-δ * (u - x)) := by rw [div_one]; congr 1; ring

private lemma tailW_sub_norm_le {x δ : ℝ} (hδ : 0 < δ) {cp : ℂ} (hcp : ‖cp‖ = 1)
    {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {a b : ℝ} (ha : 1 ≤ a - x) (hab : a ≤ b) (y : ℝ) :
    ‖tailW x δ cp p a y - tailW x δ cp p b y‖ ≤
      ((δ + 2 + |y|) / δ) * (Real.exp (-δ * (a - x)) - Real.exp (-δ * (b - x))) := by
  have hcp_ne : cp ≠ 0 := fun h ↦ by simp [h] at hcp
  let z : ℂ := (δ : ℂ) + (y : ℂ) * Complex.I
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun u : ℝ ↦ tailW x δ cp p u y)
      ((-z * ((t - x : ℝ) : ℂ) - (p : ℂ)) * Complex.exp (-((t - x : ℝ) : ℂ) * z) /
        (cp * ((t - x : ℝ) : ℂ) ^ (p + 1))) t := fun t ht ↦ by
    rw [uIcc_of_le hab] at ht
    have htx1 : 1 ≤ t - x := by linarith [ht.1]
    have ht_ne : ((t - x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hlin : HasDerivAt (fun u : ℝ ↦ -((u - x : ℝ) : ℂ) * z) (-z) t := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).sub_const (x : ℂ)).neg.mul_const z)
    have hd1 : HasDerivAt (fun u : ℝ ↦ Complex.exp (-((u - x : ℝ) : ℂ) * z))
        (-z * Complex.exp (-((t - x : ℝ) : ℂ) * z)) t := by
      simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
        (Complex.hasDerivAt_exp (-((t - x : ℝ) : ℂ) * z)).comp t hlin
    have hd2 : HasDerivAt (fun u : ℝ ↦ cp * ((u - x : ℝ) : ℂ) ^ p)
        (cp * ((p : ℂ) * ((t - x : ℝ) : ℂ) ^ (p - 1) * 1)) t := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).sub_const (x : ℂ)).pow p).const_mul cp
    convert hd1.div hd2 (mul_ne_zero hcp_ne (pow_ne_zero p ht_ne)) using 1
    · rfl
    · have hps1 : ((t - x : ℝ) : ℂ) ^ p = ((t - x : ℝ) : ℂ) ^ (p - 1) * ((t - x : ℝ) : ℂ) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      have hps2 : ((t - x : ℝ) : ℂ) ^ (p + 1) =
          ((t - x : ℝ) : ℂ) ^ (p - 1) * ((t - x : ℝ) : ℂ) ^ (2 : ℕ) := by
        conv_lhs => rw [show p + 1 = (p - 1) + 2 by omega, pow_add]
      rw [hps1, hps2]; field_simp [hcp_ne, ht_ne, pow_ne_zero (p - 1) ht_ne]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hab]; intro t ht
      have htx1 : 1 ≤ t - x := by linarith [ht.1]
      refine ContinuousAt.continuousWithinAt (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
      exact mul_ne_zero hcp_ne (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by linarith)))))
  rw [← neg_sub (tailW x δ cp p b y), ← hftc, norm_neg]
  have heval : ∫ t in a..b, (δ + 2 + |y|) * Real.exp (-δ * (t - x)) =
      ((δ + 2 + |y|) / δ) * (Real.exp (-δ * (a - x)) - Real.exp (-δ * (b - x))) := by
    rw [intervalIntegral.integral_const_mul (μ := volume),
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ Real.exp (-δ * u)) x,
      integral_real_exp_mul_sub (neg_ne_zero.mpr hδ.ne')]; field_simp [hδ.ne']; ring
  refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_
    ((by fun_prop :
      Continuous fun t : ℝ ↦ (δ + 2 + |y|) * Real.exp (-δ * (t - x))).intervalIntegrable
      a b)).trans_eq heval
  filter_upwards with t ht
  have htx1 : 1 ≤ t - x := by linarith [ht.1]
  rw [norm_div, norm_mul, Complex.norm_exp, norm_mul, hcp, one_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hre : (-((t - x : ℝ) : ℂ) * z).re = -δ * (t - x) := by simp [z]; ring
  rw [hre]
  have hz_le : ‖z‖ ≤ δ + |y| := (norm_add_le _ _).trans (by simp [abs_of_pos hδ])
  have hp_real : (p : ℝ) ≤ 2 := by exact_mod_cast hp2
  have hnum : ‖-z * ((t - x : ℝ) : ℂ) - (p : ℂ)‖ ≤ (δ + 2 + |y|) * (t - x) :=
    (norm_sub_le _ _).trans (by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        Complex.norm_natCast]; nlinarith)
  have hden_ge : t - x ≤ (t - x) ^ (p + 1) := by
    rw [pow_succ']; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ htx1)
  calc ‖-z * ((t - x : ℝ) : ℂ) - (p : ℂ)‖ * Real.exp (-δ * (t - x)) / (t - x) ^ (p + 1)
      ≤ ((δ + 2 + |y|) * (t - x) * Real.exp (-δ * (t - x))) / (t - x) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum (Real.exp_pos _).le)
          (by linarith) hden_ge
    _ = (δ + 2 + |y|) * Real.exp (-δ * (t - x)) := by field_simp [show t - x ≠ 0 by linarith]

private lemma abel_tail_exp_bound {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    {σ₁ α x C : ℝ} (hα : σ₁ < α) (hC0 : 0 ≤ C)
    (hS_bdd : ∀ N : ℕ, ‖partialSum lam a N (σ₁ : ℂ)‖ ≤ C)
    {M : ℕ} (hM_gap : x + 1 ≤ lam (M + 1)) {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {cp : ℂ} (hcp : ‖cp‖ = 1) (K : ℕ) (y : ℝ) :
    let δ : ℝ := α - σ₁
    ‖((Real.exp (x * σ₁) : ℝ) : ℂ) *
      ∑ j ∈ Finset.range (K + 1), dirichletTerm lam a (j + M + 1) (σ₁ : ℂ) *
        tailW x δ cp p (lam (j + M + 1)) y‖ ≤
      (4 * C * Real.exp (x * σ₁) * (2 + (δ + 2) / δ + 1 / δ) *
        Real.exp (-δ * (lam (M + 1) - x))) * (1 + |y|) := by
  intro δ; have hδ : 0 < δ := sub_pos.mpr hα
  let B : ℕ → ℂ := fun m ↦ ∑ j ∈ Finset.range (m + 1), dirichletTerm lam a (j + M + 1) (σ₁ : ℂ)
  have h_abel : ∑ j ∈ Finset.range (K + 1),
      dirichletTerm lam a (j + M + 1) (σ₁ : ℂ) * tailW x δ cp p (lam (j + M + 1)) y =
      B K * tailW x δ cp p (lam (K + M + 1)) y + ∑ j ∈ Finset.range K,
        B j * (tailW x δ cp p (lam (j + M + 1)) y - tailW x δ cp p (lam (j + 1 + M + 1)) y) := by
    induction K with
    | zero => simp [B]
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hBdiff : B (K + 1) - B K = dirichletTerm lam a (K + 1 + M + 1) (σ₁ : ℂ) := by
        simp [B, Finset.sum_range_succ]
      rw [← hBdiff]; ring
  have hB_bdd : ∀ m : ℕ, ‖B m‖ ≤ 2 * C := fun m ↦ by
    have hBeq : B m = partialSum lam a (m + M + 1) (σ₁ : ℂ) - partialSum lam a M (σ₁ : ℂ) := by
      rw [show m + M + 1 = M + 1 + m by omega]
      exact (partialSum_sub_partialSum lam a (σ₁ : ℂ) M m).symm
    rw [hBeq]; linarith [norm_sub_le (partialSum lam a (m + M + 1) (σ₁ : ℂ))
      (partialSum lam a M (σ₁ : ℂ)), hS_bdd (m + M + 1), hS_bdd M]
  have hsum_tele : ∑ j ∈ Finset.range K,
      (Real.exp (-δ * (lam (j + M + 1) - x)) - Real.exp (-δ * (lam (j + 1 + M + 1) - x))) =
      Real.exp (-δ * (lam (M + 1) - x)) - Real.exp (-δ * (lam (K + M + 1) - x)) := by
    clear h_abel
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih]; ring
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, h_abel]
  have h1 : ‖B K * tailW x δ cp p (lam (K + M + 1)) y‖ ≤
      2 * C * Real.exp (-δ * (lam (M + 1) - x)) := by
    rw [norm_mul]
    have hleM := hlam.strictMono.monotone (show M + 1 ≤ K + M + 1 by omega)
    exact mul_le_mul (hB_bdd K) ((tailW_norm_le hcp p (by linarith) y).trans
      (Real.exp_le_exp.mpr (by nlinarith))) (norm_nonneg _) (by positivity)
  have h2 : ‖∑ j ∈ Finset.range K, B j * (tailW x δ cp p (lam (j + M + 1)) y -
      tailW x δ cp p (lam (j + 1 + M + 1)) y)‖ ≤
      2 * C * ((δ + 2 + |y|) / δ) * Real.exp (-δ * (lam (M + 1) - x)) := by
    calc ‖∑ j ∈ Finset.range K, _‖
        ≤ ∑ j ∈ Finset.range K, ‖B j‖ * ‖tailW x δ cp p (lam (j + M + 1)) y -
            tailW x δ cp p (lam (j + 1 + M + 1)) y‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
      _ ≤ ∑ j ∈ Finset.range K, (2 * C) * (((δ + 2 + |y|) / δ) *
            (Real.exp (-δ * (lam (j + M + 1) - x)) -
              Real.exp (-δ * (lam (j + 1 + M + 1) - x)))) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul (hB_bdd j)
            (tailW_sub_norm_le hδ hcp hp1 hp2
              (by linarith [hlam.strictMono.monotone (show M + 1 ≤ j + M + 1 by omega)])
              (hlam.strictMono.monotone (by omega)) y) (norm_nonneg _) (by positivity)
      _ = 2 * C * ((δ + 2 + |y|) / δ) * (Real.exp (-δ * (lam (M + 1) - x)) -
            Real.exp (-δ * (lam (K + M + 1) - x))) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_tele]; ring
      _ ≤ 2 * C * ((δ + 2 + |y|) / δ) * Real.exp (-δ * (lam (M + 1) - x)) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-δ * (lam (K + M + 1) - x))])
            (by positivity)
  have hfac : 1 + (δ + 2 + |y|) / δ ≤ 2 * (2 + (δ + 2) / δ + 1 / δ) * (1 + |y|) := by
    have : 0 ≤ (3 + (δ + 2) / δ + 2 / δ) + (2 * (2 + (δ + 2) / δ) + 1 / δ) * |y| := by positivity
    have : 2 * (2 + (δ + 2) / δ + 1 / δ) * (1 + |y|) = (1 + (δ + 2 + |y|) / δ) +
        ((3 + (δ + 2) / δ + 2 / δ) + (2 * (2 + (δ + 2) / δ) + 1 / δ) * |y|) := by ring
    linarith
  calc Real.exp (x * σ₁) * ‖_ + _‖
      ≤ Real.exp (x * σ₁) * (2 * C * Real.exp (-δ * (lam (M + 1) - x)) +
          2 * C * ((δ + 2 + |y|) / δ) * Real.exp (-δ * (lam (M + 1) - x))) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) (Real.exp_pos _).le
    _ = (2 * C * Real.exp (x * σ₁) * Real.exp (-δ * (lam (M + 1) - x))) *
          (1 + (δ + 2 + |y|) / δ) := by ring
    _ ≤ (2 * C * Real.exp (x * σ₁) * Real.exp (-δ * (lam (M + 1) - x))) *
          (2 * (2 + (δ + 2) / δ + 1 / δ) * (1 + |y|)) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = _ := by ring

private lemma perron_riesz_tail_fin_bound {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    {σ₁ α x C I_abs : ℝ} (hα : σ₁ < α) (hα_pos : 0 < α) (hC0 : 0 ≤ C)
    (hS_bdd : ∀ N : ℕ, ‖partialSum lam a N (σ₁ : ℂ)‖ ≤ C)
    (hI_abs_eq : I_abs = ∫ y : ℝ, ((max α |y|) ^ (1 + (1 : ℝ)))⁻¹)
    {M : ℕ} (hM_gap : x + 1 ≤ lam (M + 1)) {T : ℝ} (hT : 1 ≤ T) (K : ℕ) :
    let δ : ℝ := α - σ₁
    ‖∫ y in (-T)..T,
      (partialSum lam a (M + 1 + K) ((α : ℂ) + (y : ℂ) * Complex.I) -
        partialSum lam a M ((α : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp ((x : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
        ((α : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (4 * C * Real.exp (x * σ₁) * (2 + (δ + 2) / δ + 1 / δ) *
        (2 * (α⁻¹ + 1) * (1 + α⁻¹ + I_abs))) * Real.exp (-δ * (lam (M + 1) - x)) := by
  intro δ; have hδ : 0 < δ := sub_pos.mpr hα
  let F₁ : ℝ → ℂ := fun y ↦ ((Real.exp (x * σ₁) : ℝ) : ℂ) *
    ∑ j ∈ Finset.range (K + 1), dirichletTerm lam a (j + M + 1) (σ₁ : ℂ) *
      tailW x δ (-Complex.I) 1 (lam (j + M + 1)) y
  let F₂ : ℝ → ℂ := fun y ↦ ((Real.exp (x * σ₁) : ℝ) : ℂ) *
    ∑ j ∈ Finset.range (K + 1), dirichletTerm lam a (j + M + 1) (σ₁ : ℂ) *
      tailW x δ (-1) 2 (lam (j + M + 1)) y
  let sc : ℝ := 4 * C * Real.exp (x * σ₁) * (2 + (δ + 2) / δ + 1 / δ) *
    Real.exp (-δ * (lam (M + 1) - x))
  have hsc_nonneg : 0 ≤ sc := by positivity
  have hF₁_norm : ∀ y : ℝ, ‖F₁ y‖ ≤ sc * (1 + |y|) := fun y ↦
    abel_tail_exp_bound hlam a hα hC0 hS_bdd hM_gap le_rfl (by omega) (by simp) K y
  have hF₂_norm : ∀ y : ℝ, ‖F₂ y‖ ≤ sc * (1 + |y|) := fun y ↦
    abel_tail_exp_bound hlam a hα hC0 hS_bdd hM_gap (by omega) le_rfl (by simp) K y
  let den : ℝ → ℂ := fun y ↦ (α : ℂ) + (y : ℂ) * Complex.I
  have hden_ne : ∀ y : ℝ, den y ≠ 0 := fun y h ↦ by
    have := congr_arg Complex.re h; simp [den] at this; linarith
  have hden_max : ∀ y : ℝ, max α |y| ≤ ‖den y‖ := fun y ↦ norm_vertical_line_ge_max hα_pos
  have h_exp_d : ∀ j : ℕ, ∀ y : ℝ, HasDerivAt
      (fun t : ℝ ↦
        Complex.exp (-((lam (j + M + 1) - x : ℝ) : ℂ) * ((δ : ℂ) + (t : ℂ) * Complex.I)))
      (-((lam (j + M + 1) - x : ℝ) : ℂ) * Complex.I *
        Complex.exp (-((lam (j + M + 1) - x : ℝ) : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I))) y := by
    intro j y
    have hlin : HasDerivAt
        (fun t : ℝ ↦ -((lam (j + M + 1) - x : ℝ) : ℂ) * ((δ : ℂ) + (t : ℂ) * Complex.I))
        (-((lam (j + M + 1) - x : ℝ) : ℂ) * Complex.I) y := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I |>.const_add
        (δ : ℂ) |>.const_mul (-((lam (j + M + 1) - x : ℝ) : ℂ)))
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      (Complex.hasDerivAt_exp (-((lam (j + M + 1) - x : ℝ) : ℂ) *
        ((δ : ℂ) + (y : ℂ) * Complex.I))).comp y hlin
  have hF₁_deriv : ∀ y ∈ uIcc (-T) T, HasDerivAt F₁
      ((partialSum lam a (M + 1 + K) (den y) - partialSum lam a M (den y)) *
        Complex.exp ((x : ℂ) * den y)) y := fun y _ ↦ by
    have hsum_d : HasDerivAt (fun t : ℝ ↦ ∑ j ∈ Finset.range (K + 1),
        dirichletTerm lam a (j + M + 1) (σ₁ : ℂ) * tailW x δ (-Complex.I) 1 (lam (j + M + 1)) t)
        (∑ j ∈ Finset.range (K + 1), dirichletTerm lam a (j + M + 1) (σ₁ : ℂ) *
          Complex.exp (-((lam (j + M + 1) - x : ℝ) : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I))) y := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hu_ne : ((lam (j + M + 1) - x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
        linarith [hlam.strictMono.monotone (show M + 1 ≤ j + M + 1 by omega)])
      have hw : HasDerivAt (tailW x δ (-Complex.I) 1 (lam (j + M + 1)))
          (Complex.exp (-((lam (j + M + 1) - x : ℝ) : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I))) y := by
        have h1 : tailW x δ (-Complex.I) 1 (lam (j + M + 1)) =
            fun t : ℝ ↦ Complex.exp (-((lam (j + M + 1) - x : ℝ) : ℂ) *
              ((δ : ℂ) + (t : ℂ) * Complex.I)) /
              ((-Complex.I) * ((lam (j + M + 1) - x : ℝ) : ℂ) ^ (1 : ℕ)) := rfl
        rw [h1]
        convert (h_exp_d j y).div_const
          ((-Complex.I) * ((lam (j + M + 1) - x : ℝ) : ℂ) ^ (1 : ℕ)) using 1
        field_simp [Complex.I_ne_zero, hu_ne]
      exact hw.const_mul _
    convert hsum_d.const_mul ((Real.exp (x * σ₁) : ℝ) : ℂ) using 1
    rw [partialSum_sub_partialSum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dirichletTerm_def, dirichletTerm_def, Complex.ofReal_exp]
    have hexp_eq : (x : ℂ) * σ₁ + (-(lam (j + M + 1) : ℂ) * (σ₁ : ℂ) +
        -((lam (j + M + 1) - x : ℝ) : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I)) =
        -(lam (j + M + 1) : ℂ) * den y + (x : ℂ) * den y := by dsimp [δ, den]; push_cast; ring
    calc a (j + M + 1) * Complex.exp (-(lam (j + M + 1) : ℂ) * den y) *
          Complex.exp ((x : ℂ) * den y)
        = a (j + M + 1) * Complex.exp (-(lam (j + M + 1) : ℂ) * den y + (x : ℂ) * den y) := by
          rw [mul_assoc, ← Complex.exp_add]
      _ = a (j + M + 1) * Complex.exp ((x : ℂ) * σ₁ + (-(lam (j + M + 1) : ℂ) * (σ₁ : ℂ) +
            -((lam (j + M + 1) - x : ℝ) : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I))) := by
          rw [hexp_eq]
      _ = Complex.exp ((x : ℂ) * σ₁) *
            (a (j + M + 1) * Complex.exp (-(lam (j + M + 1) : ℂ) * (σ₁ : ℂ)) *
              Complex.exp (-((lam (j + M + 1) - x : ℝ) : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I))) :=
          calc a (j + M + 1) * Complex.exp ((x : ℂ) * σ₁ + (-(lam (j + M + 1) : ℂ) * (σ₁ : ℂ) +
                  -((lam (j + M + 1) - x : ℝ) : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I)))
              = a (j + M + 1) * (Complex.exp ((x : ℂ) * σ₁) *
                  (Complex.exp (-(lam (j + M + 1) : ℂ) * (σ₁ : ℂ)) *
                    Complex.exp (-((lam (j + M + 1) - x : ℝ) : ℂ) *
                      ((δ : ℂ) + (y : ℂ) * Complex.I)))) := by
                rw [Complex.exp_add, Complex.exp_add]
            _ = Complex.exp ((x : ℂ) * σ₁) *
                  (a (j + M + 1) * Complex.exp (-(lam (j + M + 1) : ℂ) * (σ₁ : ℂ)) *
                    Complex.exp (-((lam (j + M + 1) - x : ℝ) : ℂ) *
                      ((δ : ℂ) + (y : ℂ) * Complex.I))) := by ac_rfl
      _ = Complex.exp ((x * σ₁ : ℝ) : ℂ) *
            (a (j + M + 1) * Complex.exp (-(lam (j + M + 1) : ℂ) * (σ₁ : ℂ)) *
              Complex.exp
                (-((lam (j + M + 1) - x : ℝ) : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I))) := by
          rw [Complex.ofReal_mul]
  have hF₂_deriv : ∀ y ∈ uIcc (-T) T, HasDerivAt F₂ (F₁ y) y := fun y _ ↦ by
    dsimp only [F₁, F₂]; refine (HasDerivAt.fun_sum fun j _ ↦ ?_).const_mul _
    have hu_ne : ((lam (j + M + 1) - x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
      linarith [hlam.strictMono.monotone (show M + 1 ≤ j + M + 1 by omega)])
    have hw : HasDerivAt (tailW x δ (-1) 2 (lam (j + M + 1)))
        (tailW x δ (-Complex.I) 1 (lam (j + M + 1)) y) y := by
      have h2 : tailW x δ (-1) 2 (lam (j + M + 1)) =
          fun t : ℝ ↦ Complex.exp (-((lam (j + M + 1) - x : ℝ) : ℂ) *
            ((δ : ℂ) + (t : ℂ) * Complex.I)) /
            ((-1 : ℂ) * ((lam (j + M + 1) - x : ℝ) : ℂ) ^ (2 : ℕ)) := rfl
      rw [h2]
      convert (h_exp_d j y).div_const
        ((-1 : ℂ) * ((lam (j + M + 1) - x : ℝ) : ℂ) ^ (2 : ℕ)) using 1
      dsimp only [tailW]; field_simp [Complex.I_ne_zero, hu_ne]
      exact Complex.I_sq.symm
    exact hw.const_mul _
  have hF₁_cont : Continuous F₁ := by
    have hsum : Continuous fun y : ℝ ↦ ∑ j ∈ Finset.range (K + 1),
        dirichletTerm lam a (j + M + 1) (σ₁ : ℂ) *
          (Complex.exp (-((lam (j + M + 1) - x : ℝ) : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I)) /
            ((-Complex.I) * ((lam (j + M + 1) - x : ℝ) : ℂ) ^ (1 : ℕ))) := by
      fun_prop
    exact continuous_const.mul hsum
  have hF₂_cont : Continuous F₂ := by
    have hsum : Continuous fun y : ℝ ↦ ∑ j ∈ Finset.range (K + 1),
        dirichletTerm lam a (j + M + 1) (σ₁ : ℂ) *
          (Complex.exp (-((lam (j + M + 1) - x : ℝ) : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I)) /
            ((-1 : ℂ) * ((lam (j + M + 1) - x : ℝ) : ℂ) ^ (2 : ℕ))) := by
      fun_prop
    exact continuous_const.mul hsum
  have hFp_cont : Continuous (fun y : ℝ ↦
      (partialSum lam a (M + 1 + K) (den y) - partialSum lam a M (den y)) *
        Complex.exp ((x : ℂ) * den y)) := by
    have hps_c : ∀ N : ℕ, Continuous (fun y : ℝ ↦ partialSum lam a N (den y)) := fun N ↦ by
      change Continuous fun y : ℝ ↦
        ∑ n ∈ Finset.range (N + 1), a n * Complex.exp (-(lam n : ℂ) * den y)
      fun_prop
    exact ((hps_c _).sub (hps_c _)).mul (by fun_prop)
  have hibp_deriv : ∀ y ∈ uIcc (-T) T,
      HasDerivAt (fun t : ℝ ↦ F₁ t / den t + Complex.I * F₂ t / den t ^ (2 : ℕ))
        ((partialSum lam a (M + 1 + K) (den y) - partialSum lam a M (den y)) *
          Complex.exp ((x : ℂ) * den y) / den y + 2 * F₂ y / den y ^ (3 : ℕ)) y := fun y hy ↦ by
    have hden_d : HasDerivAt den Complex.I y := by
      simpa [den] using
        ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I |>.const_add (α : ℂ))
    convert ((hF₁_deriv y hy).div hden_d (hden_ne y)).add
      (((hF₂_deriv y hy).const_mul Complex.I).div
        (hden_d.fun_pow 2) (pow_ne_zero 2 (hden_ne y))) using 1
    have hd_ne : den y ≠ 0 := hden_ne y; dsimp only [den] at hd_ne ⊢
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by simp [Complex.I_sq]
    field_simp [hd_ne]; ring_nf; simp only [Complex.I_sq, hI3]; ring
  have hint1 := (hFp_cont.div (by fun_prop) hden_ne).intervalIntegrable (μ := volume) (-T) T
  have hint2 := (((continuous_const (y := (2 : ℂ))).mul hF₂_cont).div (by fun_prop) fun y ↦
    pow_ne_zero 3 (hden_ne y)).intervalIntegrable (μ := volume) (-T) T
  have heq_ibp : (∫ y in (-T)..T,
      (partialSum lam a (M + 1 + K) (den y) - partialSum lam a M (den y)) *
        Complex.exp ((x : ℂ) * den y) / den y) =
      ((F₁ T / den T + Complex.I * F₂ T / den T ^ (2 : ℕ)) -
        (F₁ (-T) / den (-T) + Complex.I * F₂ (-T) / den (-T) ^ (2 : ℕ))) -
        ∫ y in (-T)..T, 2 * F₂ y / den y ^ (3 : ℕ) :=
    eq_sub_of_add_eq ((intervalIntegral.integral_add hint1 hint2).symm.trans
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hibp_deriv (hint1.add hint2)))
  have hnum_max : ∀ y : ℝ, 1 + |y| ≤ (α⁻¹ + 1) * max α |y| := fun y ↦ by
    have h1 : 1 ≤ α⁻¹ * max α |y| := by
      rw [inv_mul_eq_div, one_le_div hα_pos]; exact le_max_left α |y|
    nlinarith [le_max_right α |y|]
  have hbnd_T : ‖(F₁ T / den T + Complex.I * F₂ T / den T ^ (2 : ℕ)) -
      (F₁ (-T) / den (-T) + Complex.I * F₂ (-T) / den (-T) ^ (2 : ℕ))‖ ≤
      2 * sc * (α⁻¹ + 1) * (1 + α⁻¹) := by
    have hterm : ∀ σ_sign : ℝ, |σ_sign| = 1 →
        ‖F₁ (σ_sign * T) / den (σ_sign * T) +
          Complex.I * F₂ (σ_sign * T) / den (σ_sign * T) ^ (2 : ℕ)‖ ≤
          sc * (α⁻¹ + 1) * (1 + α⁻¹) := fun σ_sign _ ↦ by
      have hm_pos : 0 < max α |σ_sign * T| := lt_of_lt_of_le hα_pos (le_max_left _ _)
      have h1 : ‖F₁ (σ_sign * T) / den (σ_sign * T)‖ ≤ sc * (α⁻¹ + 1) := by
        rw [norm_div]
        calc ‖F₁ (σ_sign * T)‖ / ‖den (σ_sign * T)‖
            ≤ (sc * ((α⁻¹ + 1) * max α |σ_sign * T|)) / max α |σ_sign * T| :=
              div_le_div₀ (by positivity)
                ((hF₁_norm _).trans (mul_le_mul_of_nonneg_left (hnum_max _) hsc_nonneg))
                hm_pos (hden_max _)
          _ = sc * (α⁻¹ + 1) := by rw [← mul_assoc]; exact mul_div_cancel_right₀ _ hm_pos.ne'
      have h2 : ‖Complex.I * F₂ (σ_sign * T) / den (σ_sign * T) ^ (2 : ℕ)‖ ≤
          sc * (α⁻¹ + 1) * α⁻¹ := by
        rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow]
        calc ‖F₂ (σ_sign * T)‖ / ‖den (σ_sign * T)‖ ^ (2 : ℕ)
            ≤ (sc * ((α⁻¹ + 1) * max α |σ_sign * T|)) / (max α |σ_sign * T|) ^ (2 : ℕ) :=
              div_le_div₀ (by positivity)
                ((hF₂_norm _).trans (mul_le_mul_of_nonneg_left (hnum_max _) hsc_nonneg))
                (sq_pos_of_pos hm_pos) (pow_le_pow_left₀ hm_pos.le (hden_max _) 2)
          _ = (sc * (α⁻¹ + 1)) / max α |σ_sign * T| := by
              rw [sq, ← mul_assoc]; exact mul_div_mul_right _ _ hm_pos.ne'
          _ ≤ (sc * (α⁻¹ + 1)) / α :=
              div_le_div_of_nonneg_left (by positivity) hα_pos (le_max_left _ _)
          _ = sc * (α⁻¹ + 1) * α⁻¹ := div_eq_mul_inv _ _
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ sc * (α⁻¹ + 1) + sc * (α⁻¹ + 1) * α⁻¹ := add_le_add h1 h2
        _ = sc * (α⁻¹ + 1) * (1 + α⁻¹) := by ring
    have h1 := hterm 1 (by norm_num); have h2 := hterm (-1) (by norm_num)
    simp only [one_mul, neg_one_mul] at h1 h2
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hbnd_int : ‖∫ y in (-T)..T, 2 * F₂ y / den y ^ (3 : ℕ)‖ ≤ 2 * sc * (α⁻¹ + 1) * I_abs := by
    have hint_max := integrable_one_div_max_rpow hα_pos zero_lt_one
    calc ‖∫ y in (-T)..T, 2 * F₂ y / den y ^ (3 : ℕ)‖
        ≤ ∫ y in (-T)..T, (2 * sc * (α⁻¹ + 1)) * ((max α |y|) ^ (1 + (1 : ℝ)))⁻¹ := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
            ((hint_max.const_mul (2 * sc * (α⁻¹ + 1))).intervalIntegrable)
          filter_upwards with y _
          rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow]
          have hm_pos : 0 < max α |y| := lt_of_lt_of_le hα_pos (le_max_left _ _)
          calc 2 * ‖F₂ y‖ / ‖den y‖ ^ (3 : ℕ)
              ≤ (2 * (sc * ((α⁻¹ + 1) * max α |y|))) / (max α |y|) ^ (3 : ℕ) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
                  ((hF₂_norm y).trans (mul_le_mul_of_nonneg_left (hnum_max y) hsc_nonneg))
                  zero_le_two) (pow_pos hm_pos 3) (pow_le_pow_left₀ hm_pos.le (hden_max y) 3)
            _ = (2 * sc * (α⁻¹ + 1)) * ((max α |y|) ^ (1 + (1 : ℝ)))⁻¹ := by
                rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast,
                  show (max α |y|) ^ (3 : ℕ) = (max α |y|) ^ (2 : ℕ) * max α |y| by ring,
                  div_eq_mul_inv, mul_inv]; field_simp [hm_pos.ne']
      _ ≤ 2 * sc * (α⁻¹ + 1) * I_abs := by
          rw [intervalIntegral.integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [intervalIntegral.integral_of_le (by linarith), hI_abs_eq]
          exact setIntegral_le_integral hint_max (Eventually.of_forall fun _ ↦ by positivity)
  change ‖∫ y in (-T)..T, (partialSum lam a (M + 1 + K) (den y) -
    partialSum lam a M (den y)) * Complex.exp ((x : ℂ) * den y) / den y‖ ≤ _
  rw [heq_ibp]
  calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
    _ ≤ 2 * sc * (α⁻¹ + 1) * (1 + α⁻¹) + 2 * sc * (α⁻¹ + 1) * I_abs := add_le_add hbnd_T hbnd_int
    _ = _ := by dsimp only [sc]; ring

private lemma perron_riesz_tail_bound {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D : DInftyExt lam)
    {σ₁ α x C σ_ext : ℝ} (hα : σ₁ < α) (hα_pos : 0 < α) (hC0 : 0 ≤ C) (hσ_ext : σ_ext < α)
    (hsum_ext : ∀ s ∈ shiftedRightHalfPlane σ_ext,
      Tendsto (fun N ↦ partialSum lam D.1 N s) atTop (𝓝 (D.extFun s)))
    (hS_bdd : ∀ N : ℕ, ‖partialSum lam D.1 N (σ₁ : ℂ)‖ ≤ C)
    (h_partial_bdd : ∀ (N : ℕ) (y : ℝ),
      ‖partialSum lam D.1 N ((α : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C * (1 + ((α - σ₁) + |y|) / (α - σ₁)) * Real.exp (-lam 0 * (α - σ₁)))
    {M : ℕ} (hM_gap : x + 1 ≤ lam (M + 1)) {T : ℝ} (hT : 1 ≤ T) :
    let δ : ℝ := α - σ₁
    let I_abs : ℝ := ∫ y : ℝ, ((max α |y|) ^ (1 + (1 : ℝ)))⁻¹
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y in (-T)..T,
      (D.extFun ((α : ℂ) + (y : ℂ) * Complex.I) -
        partialSum lam D.1 M ((α : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp ((x : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
        ((α : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      ((1 / (2 * Real.pi)) * (4 * C * Real.exp (x * σ₁) * (2 + (δ + 2) / δ + 1 / δ) *
        (2 * (α⁻¹ + 1) * (1 + α⁻¹ + I_abs)))) * Real.exp (-δ * (lam (M + 1) - x)) := by
  intro δ I_abs; have hδ : 0 < δ := sub_pos.mpr hα
  have h_dct : Tendsto (fun K : ℕ ↦ ∫ y in (-T)..T,
      (partialSum lam D.1 (M + 1 + K) ((α : ℂ) + (y : ℂ) * Complex.I) -
        partialSum lam D.1 M ((α : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp ((x : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
        ((α : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y in (-T)..T, (D.extFun ((α : ℂ) + (y : ℂ) * Complex.I) -
        partialSum lam D.1 M ((α : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp ((x : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
        ((α : ℂ) + (y : ℂ) * Complex.I))) := by
    let dom_T : ℝ → ℝ := fun y ↦
      ((C * (1 + (δ + |y|) / δ) * Real.exp (-lam 0 * δ) +
        C * (1 + (δ + |y|) / δ) * Real.exp (-lam 0 * δ)) * Real.exp (x * α)) / α
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence dom_T ?_ ?_
      ((by fun_prop : Continuous dom_T).intervalIntegrable _ _) ?_
    · filter_upwards with K
      refine Continuous.aestronglyMeasurable (Continuous.div (Continuous.mul ?_ (by fun_prop))
        (by fun_prop) fun y h ↦ by have := congr_arg Complex.re h; simp at this; linarith)
      have hps_c : ∀ N : ℕ, Continuous (fun u : ℝ ↦
          partialSum lam D.1 N ((α : ℂ) + (u : ℂ) * Complex.I)) := fun N ↦ by
        change Continuous fun u : ℝ ↦
          ∑ n ∈ Finset.range (N + 1), D.1 n * Complex.exp (-(lam n : ℂ) * ((α : ℂ) + (u : ℂ) *
            Complex.I))
        fun_prop
      exact (hps_c _).sub (hps_c _)
    · filter_upwards with K; filter_upwards with y _
      rw [norm_div, norm_mul, Complex.norm_exp]; simp only [mul_re, ofReal_re, add_re, mul_im,
        ofReal_im, add_im, I_re, I_im, mul_zero, mul_one, zero_mul, sub_self, add_zero, sub_zero]
      have hα_le : α ≤ ‖(α : ℂ) + (y : ℂ) * Complex.I‖ := by
        simpa [abs_of_pos hα_pos] using Complex.abs_re_le_norm ((α : ℂ) + (y : ℂ) * Complex.I)
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
        (add_le_add (h_partial_bdd (M + 1 + K) y) (h_partial_bdd M y))) (Real.exp_pos _).le)
        hα_pos hα_le
    · filter_upwards with y _
      have hmem : (α : ℂ) + (y : ℂ) * Complex.I ∈ shiftedRightHalfPlane σ_ext := by
        simpa [mem_shiftedRightHalfPlane] using hσ_ext
      have hps_lim : Tendsto (fun K : ℕ ↦
          partialSum lam D.1 (M + 1 + K) ((α : ℂ) + (y : ℂ) * Complex.I))
          atTop (𝓝 (D.extFun ((α : ℂ) + (y : ℂ) * Complex.I))) := by
        simp_rw [Nat.add_comm (M + 1)]
        exact (tendsto_add_atTop_iff_nat (M + 1)).mpr (hsum_ext _ hmem)
      exact Tendsto.div ((hps_lim.sub tendsto_const_nhds).mul tendsto_const_nhds)
        tendsto_const_nhds (by intro h; have := congr_arg Complex.re h; simp at this; linarith)
  have hlim_norm := le_of_tendsto h_dct.norm
    (Eventually.of_forall fun K ↦
      perron_riesz_tail_fin_bound hlam D.1 hα hα_pos hC0 hS_bdd rfl hM_gap hT K)
  rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left hlim_norm (by positivity)

/-- **Perron–Riesz formula for all $k \ge 0$** (Lemma 3.6, Eq. (11), `main.tex:372`):
for $D \in \mathcal{D}_\infty^{ext}(\lambda)$, $\varepsilon > 0$, $k \ge 0$, and $x \in \mathbb{R}$
with $x > 0$ when $k > 0$ (and arbitrary $x \notin \lambda$ when $k = 0$), the symmetric
vertical-line integral converges to $R_x^k(D)(0)$. (For $k > 0$ and arbitrary $x \in \mathbb{R}$
in unnormalized $A^k(x)$ form, see `perron_riesz_sum_formula`.) -/
theorem perron_riesz_tendsto {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D : DInftyExt lam)
    {ε : ℝ} (hε : 0 < ε) {k : ℝ} (hk : 0 ≤ k) {x : ℝ} (hx : 0 < k → 0 < x)
    (hx_ne : ∀ n : ℕ, k = 0 → lam n ≠ x) :
    Tendsto (fun T : ℝ ↦ (Complex.Gamma ((k : ℂ) + 1) / ((x ^ k : ℝ) : ℂ)) *
      ((1 / (2 * (Real.pi : ℂ))) * ∫ y in (-T)..T,
        D.extFun ((ε : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp ((x : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I)) /
          ((ε : ℂ) + (y : ℂ) * Complex.I) ^ (1 + (k : ℂ))))
      atTop (𝓝 (rieszMean lam D.1 k x 0)) := by
  classical
  rcases hk.eq_or_lt with rfl | hk_pos
  · have hx_not_lam : ∀ n : ℕ, lam n ≠ x := fun n ↦ hx_ne n rfl
    simp only [Complex.ofReal_zero, zero_add, Complex.Gamma_one, Real.rpow_zero,
      Complex.ofReal_one, div_one, one_mul]
    obtain ⟨s₀, hconv⟩ := D.2.1
    obtain ⟨_, σ_ext, _, hsum_ext⟩ := D.hasBoundedHolomorphicExtOn_extFun
    let σ₁ : ℝ := max 0 (max s₀.re σ_ext) + 1
    let α : ℝ := max ε σ₁ + 1
    have hσ₁_gt : max s₀.re σ_ext < σ₁ := by
      dsimp [σ₁]; linarith [le_max_right (0 : ℝ) (max s₀.re σ_ext)]
    have hα_pos : 0 < α := by dsimp [α]; linarith [le_max_left ε σ₁]
    have hε_le_α : ε ≤ α := by dsimp [α]; linarith [le_max_left ε σ₁]
    have hσ₁_lt_α : σ₁ < α := by dsimp [α]; linarith [le_max_right ε σ₁]
    have hconv₁ : ConvergesAt lam D.1 (σ₁ : ℂ) :=
      convergesOnRightHalfPlane_of_convergesAt hlam D.1 hconv (σ₁ : ℂ)
        (by simp only [mem_shiftedRightHalfPlane, ofReal_re]
            exact (le_max_left s₀.re σ_ext).trans_lt hσ₁_gt)
    suffices h_alpha : Tendsto (fun T : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) *
        ∫ y in (-T)..T, D.extFun ((α : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp ((x : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
          ((α : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (rieszMean lam D.1 0 x 0)) by
      have hshift := (perron_riesz_rect_diff_tendsto D hε hε_le_α le_rfl x).const_mul
        (1 / (2 * (Real.pi : ℂ)))
      simp only [mul_zero, Complex.ofReal_zero] at hshift
      have hsub := h_alpha.sub hshift; rw [sub_zero] at hsub
      exact hsub.congr fun T ↦ by simp only [add_zero, Complex.cpow_one]; ring
    obtain ⟨C, hC0, hS_bdd⟩ := partialSum_bdd_of_convergesAt hconv₁
    let δ : ℝ := α - σ₁; have hδ : 0 < δ := sub_pos.mpr hσ₁_lt_α
    have h_partial_bdd : ∀ (N : ℕ) (y : ℝ),
        ‖partialSum lam D.1 N ((α : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          C * (1 + (δ + |y|) / δ) * Real.exp (-lam 0 * δ) := fun N y ↦ by
      let z : ℂ := ((α : ℂ) + (y : ℂ) * Complex.I) - (σ₁ : ℂ)
      have hz_re : z.re = δ := by simp [z, δ]
      have hz_norm : ‖z‖ ≤ δ + |y| := by
        have h1 : z = (δ : ℂ) + (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [z, δ]
        rw [h1]; exact (norm_add_le _ _).trans (by simp [abs_of_pos hδ])
      have hsum_tele : ∑ n ∈ Finset.range N,
          (Real.exp (-lam n * δ) - Real.exp (-lam (n + 1) * δ)) =
          Real.exp (-lam 0 * δ) - Real.exp (-lam N * δ) := by
        induction N with | zero => simp | succ K ih => rw [Finset.sum_range_succ, ih]; ring
      rw [← add_sub_cancel (σ₁ : ℂ) ((α : ℂ) + (y : ℂ) * Complex.I),
        partialSum_abel_shift lam D.1 (σ₁ : ℂ) z N]
      have hterm1 : ‖partialSum lam D.1 N (σ₁ : ℂ) * Complex.exp (-(lam N : ℂ) * z)‖ ≤
          C * Real.exp (-lam N * δ) := by
        rw [norm_mul, Complex.norm_exp]; simp only [mul_re, neg_re, ofReal_re, neg_im,
          ofReal_im, neg_zero, zero_mul, sub_zero, hz_re]
        exact mul_le_mul_of_nonneg_right (hS_bdd N) (Real.exp_pos _).le
      have hterm2 : ‖∑ n ∈ Finset.range N, partialSum lam D.1 n (σ₁ : ℂ) *
          (Complex.exp (-(lam n : ℂ) * z) - Complex.exp (-(lam (n + 1) : ℂ) * z))‖ ≤
          C * ((δ + |y|) / δ) * (Real.exp (-lam 0 * δ) - Real.exp (-lam N * δ)) := by
        have hsub_nn : 0 ≤ Real.exp (-lam 0 * δ) - Real.exp (-lam N * δ) := by
          linarith [Real.exp_le_exp.mpr (show -lam N * δ ≤ -lam 0 * δ by
            nlinarith [hlam.strictMono.monotone (Nat.zero_le N), hδ])]
        calc ‖∑ n ∈ Finset.range N, _‖
            ≤ ∑ n ∈ Finset.range N, ‖partialSum lam D.1 n (σ₁ : ℂ)‖ *
                ‖Complex.exp (-(lam n : ℂ) * z) - Complex.exp (-(lam (n + 1) : ℂ) * z)‖ :=
              (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
          _ ≤ ∑ n ∈ Finset.range N, C * ((‖z‖ / δ) *
                (Real.exp (-lam n * δ) - Real.exp (-lam (n + 1) * δ))) :=
              Finset.sum_le_sum fun n _ ↦ mul_le_mul (hS_bdd n)
                (hz_re ▸ norm_cexp_neg_mul_sub_le (hz_re ▸ hδ)
                  (hlam.strictMono (Nat.lt_succ_self n)).le) (norm_nonneg _) hC0
          _ = C * (‖z‖ / δ) * (Real.exp (-lam 0 * δ) - Real.exp (-lam N * δ)) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_tele]; ring
          _ ≤ C * ((δ + |y|) / δ) * (Real.exp (-lam 0 * δ) - Real.exp (-lam N * δ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hz_norm hδ.le) hC0) hsub_nn
      have hlam0_ge : Real.exp (-lam N * δ) ≤ Real.exp (-lam 0 * δ) :=
        Real.exp_le_exp.mpr (by nlinarith [hlam.strictMono.monotone (Nat.zero_le N), hδ])
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ C * Real.exp (-lam N * δ) +
              C * ((δ + |y|) / δ) * (Real.exp (-lam 0 * δ) - Real.exp (-lam N * δ)) :=
            add_le_add hterm1 hterm2
        _ ≤ C * Real.exp (-lam 0 * δ) + C * ((δ + |y|) / δ) * Real.exp (-lam 0 * δ) :=
            add_le_add (mul_le_mul_of_nonneg_left hlam0_ge hC0)
              (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-lam N * δ)]) (by positivity))
        _ = C * (1 + (δ + |y|) / δ) * Real.exp (-lam 0 * δ) := by ring
    let I_abs : ℝ := ∫ y : ℝ, ((max α |y|) ^ (1 + (1 : ℝ)))⁻¹
    let K_tail : ℝ := (1 / (2 * Real.pi)) *
      (4 * C * Real.exp (x * σ₁) * (2 + (δ + 2) / δ + 1 / δ) *
        (2 * (α⁻¹ + 1) * (1 + α⁻¹ + I_abs)))
    have hK_tail_nonneg : 0 ≤ K_tail := by
      have : 0 ≤ I_abs := integral_nonneg fun _ ↦ by positivity
      positivity
    rw [Metric.tendsto_atTop]; intro η hη
    have hexp_lim : Tendsto (fun M : ℕ ↦ K_tail * Real.exp (-δ * (lam (M + 1) - x)))
        atTop (𝓝 0) := by
      have hlin : Tendsto (fun M : ℕ ↦ (lam (M + 1) - x) * (-δ)) atTop atBot :=
        ((hlam.tendsto_atTop.comp (tendsto_add_atTop_nat 1)).atTop_add
          tendsto_const_nhds).atTop_mul_const_of_neg (by linarith : -δ < 0)
      simpa using (Real.tendsto_exp_atBot.comp (hlin.congr fun M ↦ by ring)).const_mul K_tail
    obtain ⟨M₁, hM₁⟩ := (tendsto_atTop.mp hlam.tendsto_atTop (x + 1)).exists
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hexp_lim (η / 2) (half_pos hη)
    let M : ℕ := max M₁ M₂
    have hM_gap : x + 1 ≤ lam (M + 1) := hM₁.trans (hlam.strictMono.monotone (by omega))
    have hM_tail : K_tail * Real.exp (-δ * (lam (M + 1) - x)) < η / 2 := by
      have h := hM₂ M (le_max_right M₁ M₂)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK_tail_nonneg (Real.exp_pos _).le)]
        at h
    have h_fin_lim : Tendsto (fun T : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) *
        ∫ y in (-T)..T, partialSum lam D.1 M ((α : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp ((x : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
          ((α : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (rieszMean lam D.1 0 x 0)) := by
      have h_eq_sum : ∀ T : ℝ, (1 / (2 * (Real.pi : ℂ))) *
          ∫ y in (-T)..T, partialSum lam D.1 M ((α : ℂ) + (y : ℂ) * Complex.I) *
            Complex.exp ((x : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
            ((α : ℂ) + (y : ℂ) * Complex.I) =
          ∑ n ∈ Finset.range (M + 1), D.1 n * ((1 / (2 * (Real.pi : ℂ))) * ∫ y in (-T)..T,
            Complex.exp (((x - lam n : ℝ) : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
              ((α : ℂ) + (y : ℂ) * Complex.I)) := fun T ↦ by
        have h_in : ∀ y : ℝ, partialSum lam D.1 M ((α : ℂ) + (y : ℂ) * Complex.I) *
            Complex.exp ((x : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
            ((α : ℂ) + (y : ℂ) * Complex.I) =
            ∑ n ∈ Finset.range (M + 1), D.1 n *
              (Complex.exp (((x - lam n : ℝ) : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
                ((α : ℂ) + (y : ℂ) * Complex.I)) := fun y ↦ by
          rw [partialSum_def, Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [mul_assoc, ← Complex.exp_add]
          have : -(lam n : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I) +
              (x : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I) =
              ((x - lam n : ℝ) : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I) := by push_cast; ring
          rw [this]; ring
        simp_rw [h_in]
        have hsum_int : (∫ y in (-T)..T, ∑ n ∈ Finset.range (M + 1), D.1 n *
              (Complex.exp (((x - lam n : ℝ) : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
                ((α : ℂ) + (y : ℂ) * Complex.I))) =
            ∑ n ∈ Finset.range (M + 1), ∫ y in (-T)..T, D.1 n *
              (Complex.exp (((x - lam n : ℝ) : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
                ((α : ℂ) + (y : ℂ) * Complex.I)) := by
          have hc : ∀ n : ℕ, Continuous fun y : ℝ ↦ D.1 n *
              (Complex.exp (((x - lam n : ℝ) : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
                ((α : ℂ) + (y : ℂ) * Complex.I)) := fun n ↦
            continuous_const.mul
              ((by fun_prop : Continuous fun y : ℝ ↦
                  Complex.exp (((x - lam n : ℝ) : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I))).div
                (by fun_prop : Continuous fun y : ℝ ↦ (α : ℂ) + (y : ℂ) * Complex.I)
                fun y h ↦ by have := congr_arg Complex.re h; simp at this; linarith)
          induction Finset.range (M + 1) using Finset.induction_on with
          | empty => simp
          | insert k s hk ih =>
            simp only [Finset.sum_insert hk]
            have hs_cont : Continuous fun y : ℝ ↦ ∑ n ∈ s, D.1 n *
                (Complex.exp (((x - lam n : ℝ) : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
                  ((α : ℂ) + (y : ℂ) * Complex.I)) := by fun_prop
            rw [intervalIntegral.integral_add ((hc k).intervalIntegrable _ _)
              (hs_cont.intervalIntegrable _ _), ih]
        rw [hsum_int, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]; ring
      simp_rw [h_eq_sum]
      have h_rhs : rieszMean lam D.1 0 x 0 =
          ∑ n ∈ Finset.range (M + 1), D.1 n * (if 0 < x - lam n then (1 : ℂ) else 0) := by
        by_cases hx0 : 0 < x
        · rw [rieszMean_of_pos _ _ _ hx0, sum_filter_lt_eq_of_le hlam (M := M + 1)
            (fun n hn ↦ by have : lam (M + 1) ≤ lam n := hlam.strictMono.monotone hn; linarith),
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          by_cases hnx : lam n < x
          · simp [hnx, sub_pos.mpr hnx, dirichletTerm_def]
          · simp [hnx, not_lt.mpr (sub_nonpos.mpr (not_lt.mp hnx))]
        · push Not at hx0
          rw [rieszMean_of_nonpos _ _ _ hx0]
          symm
          refine Finset.sum_eq_zero fun n _ ↦ ?_
          have hle : x - lam n ≤ 0 := by linarith [hlam.nonneg n]
          simp [not_lt.mpr hle]
      rw [h_rhs]
      induction Finset.range (M + 1) using Finset.induction_on with
      | empty => simp
      | insert m s hm ih =>
        simp only [Finset.sum_insert hm]
        exact ((perron_riesz_single_term_zero hα_pos
          (sub_ne_zero.mpr (hx_not_lam m).symm)).const_mul _).add ih
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp h_fin_lim (η / 2) (half_pos hη)
    refine ⟨max T₀ 1, fun T hT ↦ ?_⟩
    rw [dist_eq_norm]
    have hz_ne : ∀ y : ℝ, (α : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun y h ↦ by
      have := congr_arg Complex.re h; simp at this; linarith
    have hint_D : IntervalIntegrable (fun y : ℝ ↦
        D.extFun ((α : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp ((x : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
          ((α : ℂ) + (y : ℂ) * Complex.I)) volume (-T) T :=
      (Continuous.div
        (Continuous.mul (D.isBoundedHolomorphicOn_extFun.1.continuousOn.comp_continuous
          (by fun_prop) fun _ ↦ by simp [hα_pos]) (by fun_prop))
        (by fun_prop) hz_ne).intervalIntegrable _ _
    have hint_P : IntervalIntegrable (fun y : ℝ ↦
        partialSum lam D.1 M ((α : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp ((x : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
          ((α : ℂ) + (y : ℂ) * Complex.I)) volume (-T) T := by
      have hcontP : Continuous fun y : ℝ ↦
          partialSum lam D.1 M ((α : ℂ) + (y : ℂ) * Complex.I) := by
        have heq : (fun y : ℝ ↦ partialSum lam D.1 M ((α : ℂ) + (y : ℂ) * Complex.I)) =
            fun y : ℝ ↦ ∑ n ∈ Finset.range (M + 1),
              D.1 n * Complex.exp (-(lam n : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) := by
          ext y; simp [partialSum_def]
        rw [heq]; fun_prop
      exact (Continuous.div (Continuous.mul hcontP (by fun_prop))
        (by fun_prop) hz_ne).intervalIntegrable _ _
    have hcongr : (∫ y in (-T)..T, (D.extFun ((α : ℂ) + (y : ℂ) * Complex.I) -
        partialSum lam D.1 M ((α : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp ((x : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
        ((α : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ y in (-T)..T, D.extFun ((α : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp ((x : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
          ((α : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ y in (-T)..T, partialSum lam D.1 M ((α : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp ((x : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
          ((α : ℂ) + (y : ℂ) * Complex.I)) := by
      rw [← intervalIntegral.integral_sub hint_D hint_P]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    let B_val : ℂ := (1 / (2 * (Real.pi : ℂ))) * ∫ y in (-T)..T,
      (D.extFun ((α : ℂ) + (y : ℂ) * Complex.I) -
        partialSum lam D.1 M ((α : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp ((x : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
        ((α : ℂ) + (y : ℂ) * Complex.I)
    let C_val : ℂ := (1 / (2 * (Real.pi : ℂ))) * ∫ y in (-T)..T,
      partialSum lam D.1 M ((α : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp ((x : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
        ((α : ℂ) + (y : ℂ) * Complex.I)
    have hsplit : (1 / (2 * (Real.pi : ℂ))) * (∫ y in (-T)..T,
        D.extFun ((α : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp ((x : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) /
          ((α : ℂ) + (y : ℂ) * Complex.I)) -
        rieszMean lam D.1 0 x 0 = B_val + (C_val - rieszMean lam D.1 0 x 0) := by
      dsimp only [B_val, C_val]; rw [hcongr]; ring
    have htail : ‖B_val‖ ≤ K_tail * Real.exp (-δ * (lam (M + 1) - x)) :=
      perron_riesz_tail_bound hlam D hσ₁_lt_α hα_pos hC0
        ((le_max_right s₀.re σ_ext).trans_lt (hσ₁_gt.trans hσ₁_lt_α))
        hsum_ext hS_bdd h_partial_bdd hM_gap ((le_max_right T₀ 1).trans hT)
    have hfin_err : ‖C_val - rieszMean lam D.1 0 x 0‖ < η / 2 := by
      dsimp only [C_val]; rw [← dist_eq_norm]; exact hT₀ T ((le_max_left T₀ 1).trans hT)
    rw [hsplit]
    calc ‖B_val + (C_val - rieszMean lam D.1 0 x 0)‖
        ≤ ‖B_val‖ + ‖C_val - rieszMean lam D.1 0 x 0‖ := norm_add_le _ _
      _ ≤ K_tail * Real.exp (-δ * (lam (M + 1) - x)) + ‖C_val - rieszMean lam D.1 0 x 0‖ :=
          add_le_add htail le_rfl
      _ < η / 2 + η / 2 := add_lt_add hM_tail hfin_err
      _ = η := add_halves η
  · have hlim := intervalIntegral_tendsto_integral
      (verticalIntegrable_perron_riesz_integrand D hε hk_pos x)
      tendsto_neg_atTop_atBot tendsto_id
    rw [perron_riesz_formula hlam D hε hk_pos (hx hk_pos), verticalLineIntegral_def]
    exact (hlim.const_mul (1 / (2 * (Real.pi : ℂ)))).const_mul
      (Complex.Gamma ((k : ℂ) + 1) / ((x ^ k : ℝ) : ℂ))

end Papers.arxiv_1812_04925
