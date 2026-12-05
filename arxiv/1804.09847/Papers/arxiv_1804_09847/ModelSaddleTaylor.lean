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
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Local Taylor Expansion for the Random Model Saddle Point

This module establishes the local complex Taylor expansion of the random-model moments
`E[L(1, X)^{r + i t}]` and `E[(ζ_A(2) / L(1, X))^{r + i t}]` in the central saddle-point
window `|t| ≤ r^(3/5)` for Lumley (arXiv:1804.09847, Section 4.1.2):

* `moment_saddle_taylor`: `E[L(1, X)^{r + it}] = E[L(1, X)^r] exp(i t L'(r) - (t^2/2) L''(r) + R)`
  with `‖R‖ ≤ C |t|^3 / (r^2 ln r)`.
* `momentPsi_saddle_taylor`: lower-tail analogue for `E[(ζ_A(2) / L(1, X))^{r + it}]`.

All proofs rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_1804_09847

open Filter Topology MeasureTheory Polynomial
open scoped Real

section

variable {Fq : Type*} [Field Fq] [Finite Fq]

private lemma polyNorm_ge_two_real (P : MonicIrred Fq) : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := by
  have h := inv_polyNorm_pos_and_le_half P
  have hp : (0 : ℝ) < (polyNorm P.1 : ℝ) := inv_pos.mp h.1
  have hmul := mul_le_mul_of_nonneg_left h.2 hp.le
  rw [mul_inv_cancel₀ hp.ne'] at hmul; linarith

/-! ### Section 3: Complex local Taylor expansion for `|t| ≤ r^(3/5)` -/

private lemma hasDerivAt_ofReal_mul_I (x : ℝ) :
    HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I x := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I

private lemma norm_of_deriv_le {f g : ℝ → ℂ} {b : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hf0 : f 0 = 0) (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) (hb : Continuous b)
    (hle : ∀ s ∈ Set.Ioc 0 u, ‖g s‖ ≤ b s) : ‖f u‖ ≤ ∫ s in (0 : ℝ)..u, b s := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hg.intervalIntegrable 0 u)
  rw [hf0, sub_zero] at hint; rw [← hint]
  exact intervalIntegral.norm_integral_le_of_norm_le hu (Filter.Eventually.of_forall hle)
    (hb.intervalIntegrable 0 u)

private lemma norm_even_of_conj (f : ℝ → ℂ) (b : ℝ → ℝ)
    (hconj : ∀ θ, starRingEnd ℂ (f θ) = f (-θ)) (hb : ∀ θ, b (-θ) = b θ)
    (hpos : ∀ u : ℝ, 0 ≤ u → ‖f u‖ ≤ b u) (θ : ℝ) : ‖f θ‖ ≤ b θ := by
  rcases le_total 0 θ with h0 | h0
  · exact hpos θ h0
  · rw [← Complex.norm_conj, hconj θ, ← hb θ]; exact hpos (-θ) (neg_nonneg.mpr h0)

private lemma norm_cexp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| :=
  norm_even_of_conj (fun θ => Complex.exp ((θ : ℂ) * Complex.I) - 1) (fun θ => |θ|)
    (fun θ => by simp [map_sub, ← Complex.exp_conj, Complex.conj_ofReal]) abs_neg
    (fun u hu => (norm_of_deriv_le (b := fun _ => (1 : ℝ)) hu (by simp)
      (fun x => ((hasDerivAt_ofReal_mul_I x).cexp).sub_const 1) (by fun_prop) continuous_const
      fun s _ => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]).trans_eq
      (by simp [abs_of_nonneg hu])) θ

private lemma norm_cexp_I_sub_linear_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - (1 + (θ : ℂ) * Complex.I)‖ ≤ θ ^ 2 / 2 :=
  norm_even_of_conj (fun θ => Complex.exp ((θ : ℂ) * Complex.I) - (1 + (θ : ℂ) * Complex.I))
    (fun θ => θ ^ 2 / 2)
    (fun θ => by simp [map_sub, map_add, ← Complex.exp_conj, Complex.conj_ofReal])
    (fun θ => by ring) (fun u hu => (norm_of_deriv_le
      (g := fun s : ℝ => (Complex.exp ((s : ℂ) * Complex.I) - 1) * Complex.I) (b := id) hu (by simp)
      (fun x => (((hasDerivAt_ofReal_mul_I x).cexp).sub
        ((hasDerivAt_const x (1 : ℂ)).add (hasDerivAt_ofReal_mul_I x))).congr_deriv (by ring))
      (by fun_prop) continuous_id fun s hs => by
        rw [norm_mul, Complex.norm_I, mul_one]
        exact (norm_cexp_I_sub_one_le s).trans_eq (abs_of_pos hs.1)).trans_eq
      (by simp [integral_id])) θ

private lemma norm_cexp_I_sub_quad_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) -
      (1 + (θ : ℂ) * Complex.I - ((θ ^ 2 / 2 : ℝ) : ℂ))‖ ≤ |θ| ^ 3 / 6 :=
  norm_even_of_conj
    (fun θ => Complex.exp ((θ : ℂ) * Complex.I) -
      (1 + (θ : ℂ) * Complex.I - ((θ ^ 2 / 2 : ℝ) : ℂ)))
    (fun θ => |θ| ^ 3 / 6)
    (fun θ => by simp [map_sub, map_add, ← Complex.exp_conj, Complex.conj_ofReal, map_ofNat])
    (fun θ => by simp [abs_neg]) (fun u hu => by
      have hderiv : ∀ x : ℝ, HasDerivAt
          (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) -
            (1 + (s : ℂ) * Complex.I - ((s ^ 2 / 2 : ℝ) : ℂ)))
          ((Complex.exp ((x : ℂ) * Complex.I) - (1 + (x : ℂ) * Complex.I)) * Complex.I) x :=
        fun x => by
          have h3 : HasDerivAt (fun s : ℝ => ((s ^ 2 / 2 : ℝ) : ℂ)) (x : ℂ) x := by
            rw [show (fun s : ℝ => ((s ^ 2 / 2 : ℝ) : ℂ)) = fun s : ℝ => (s : ℂ) ^ 2 / 2 from
              funext fun s => by push_cast; rfl]
            exact (((Complex.ofRealCLM.hasDerivAt (x := x)).pow 2).div_const 2).congr_deriv
              (by simp [Complex.ofRealCLM_apply])
          exact (((hasDerivAt_ofReal_mul_I x).cexp).sub
            (((hasDerivAt_const x (1 : ℂ)).add (hasDerivAt_ofReal_mul_I x)).sub h3)).congr_deriv
            (by ring_nf; simp [Complex.I_sq])
      refine (norm_of_deriv_le (b := fun s => s ^ 2 / 2) hu (by simp) hderiv (by fun_prop)
        ((continuous_pow 2).div_const 2) fun s _ => by
          rw [norm_mul, Complex.norm_I, mul_one]; exact norm_cexp_I_sub_linear_le s).trans_eq ?_
      rw [intervalIntegral.integral_div, integral_pow, abs_of_nonneg hu]; norm_num; ring) θ

private lemma norm_three_point_sum_le {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    {z₀ z₁ z₂ : ℂ} {b₀ b₁ b₂ : ℝ} (h₀ : ‖z₀‖ ≤ b₀) (h₁ : ‖z₁‖ ≤ b₁) (h₂ : ‖z₂‖ ≤ b₂) :
    ‖(p₀ : ℂ) * z₀ + (p₁ : ℂ) * z₁ + (p₂ : ℂ) * z₂‖ ≤ p₀ * b₀ + p₁ * b₁ + p₂ * b₂ := by
  have htri := (norm_add_le ((p₀ : ℂ) * z₀ + (p₁ : ℂ) * z₁) ((p₂ : ℂ) * z₂)).trans
    (add_le_add (norm_add_le ((p₀ : ℂ) * z₀) ((p₁ : ℂ) * z₁)) le_rfl)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp₀, abs_of_nonneg hp₁,
    abs_of_nonneg hp₂] at htri
  linarith [mul_le_mul_of_nonneg_left h₀ hp₀, mul_le_mul_of_nonneg_left h₁ hp₁,
    mul_le_mul_of_nonneg_left h₂ hp₂]

private lemma epReal_tilt_eqs (r : ℝ) (P : MonicIrred Fq) :
    let p : ℝ := (polyNorm P.1 : ℝ)
    let a₁ := -Real.log (1 - p⁻¹); let a₂ := -Real.log (1 + p⁻¹)
    let p₀ := (1 / (p + 1)) / EPReal Fq r P
    let p₁ := (p / (2 * (p + 1))) * (1 - p⁻¹) ^ (-r) / EPReal Fq r P
    let p₂ := (p / (2 * (p + 1))) * (1 + p⁻¹) ^ (-r) / EPReal Fq r P
    let μ := logEPRealDeriv1 Fq r P
    0 < p₀ ∧ 0 < p₁ ∧ 0 < p₂ ∧ p₀ + p₁ + p₂ = 1 ∧ μ = p₁ * a₁ + p₂ * a₂ ∧
      logEPRealDeriv2 Fq r P = p₀ * (0 - μ) ^ 2 + p₁ * (a₁ - μ) ^ 2 + p₂ * (a₂ - μ) ^ 2 := by
  intro p a₁ a₂ p₀ p₁ p₂ μ
  have hp0 : 0 < p := by linarith [polyNorm_ge_two_real P]
  have h1 := one_sub_inv_polyNorm_pos P; have h2 := one_add_inv_polyNorm_pos P
  have hEP := EPReal_pos (Fq := Fq) r P
  have hpsum : p₀ + p₁ + p₂ = 1 := by
    simp only [p₀, p₁, p₂]; rw [← add_div, ← add_div, div_eq_one_iff_eq hEP.ne', EPReal_def]; ring
  have hμ : μ = p₁ * a₁ + p₂ * a₂ := by
    simp only [μ, logEPRealDeriv1_def, epRealDeriv1_def, p₁, p₂, a₁, a₂]; ring
  refine ⟨by positivity, by have := Real.rpow_pos_of_pos h1 (-r); positivity,
    by have := Real.rpow_pos_of_pos h2 (-r); positivity, hpsum, hμ, ?_⟩
  have h2m : p₁ * a₁ ^ 2 + p₂ * a₂ ^ 2 = epRealDeriv2 Fq r P / EPReal Fq r P := by
    simp only [p₁, p₂, a₁, a₂, epRealDeriv2_def]; ring
  have hv' : logEPRealDeriv2 Fq r P = epRealDeriv2 Fq r P / EPReal Fq r P - μ ^ 2 := by
    simp only [μ, logEPRealDeriv2_def, logEPRealDeriv1_def]; field_simp [hEP.ne']
  rw [hv', ← h2m]; linear_combination -μ ^ 2 * hpsum - 2 * μ * hμ

private lemma three_point_tilt_bounds (r t : ℝ) (P : MonicIrred Fq) :
    let w := (EP Fq ((r : ℂ) + (t : ℂ) * Complex.I) P / (EPReal Fq r P : ℂ)) *
      Complex.exp (-(Complex.I * (t : ℂ) * (logEPRealDeriv1 Fq r P : ℂ)))
    logEPRealDeriv2 Fq r P ≤
      64 * Real.exp (-|r| / (2 * (polyNorm P.1 : ℝ))) / (polyNorm P.1 : ℝ) ^ 2 ∧
    ‖w - 1‖ ≤ (t ^ 2 / 2) * logEPRealDeriv2 Fq r P ∧
    ‖w - (1 - ((t ^ 2 / 2 * logEPRealDeriv2 Fq r P : ℝ) : ℂ))‖ ≤
      43 * |t| ^ 3 * Real.exp (-|r| / (2 * (polyNorm P.1 : ℝ))) / (polyNorm P.1 : ℝ) ^ 3 := by
  obtain ⟨hp₀, hp₁, hp₂, hpsum, hμ, hv⟩ := epReal_tilt_eqs (Fq := Fq) r P
  set p : ℝ := (polyNorm P.1 : ℝ)
  have hp : 2 ≤ p := polyNorm_ge_two_real P; have hp0 : 0 < p := by linarith
  have h1 : 0 < 1 - p⁻¹ := one_sub_inv_polyNorm_pos P
  have h2 : 0 < 1 + p⁻¹ := one_add_inv_polyNorm_pos P
  set a₁ := -Real.log (1 - p⁻¹); set a₂ := -Real.log (1 + p⁻¹)
  set p₀ := (1 / (p + 1)) / EPReal Fq r P
  set p₁ := (p / (2 * (p + 1))) * (1 - p⁻¹) ^ (-r) / EPReal Fq r P
  set p₂ := (p / (2 * (p + 1))) * (1 + p⁻¹) ^ (-r) / EPReal Fq r P
  set μ := logEPRealDeriv1 Fq r P; set v := logEPRealDeriv2 Fq r P
  have ha₁_bd : p⁻¹ ≤ a₁ ∧ a₁ ≤ 2 * p⁻¹ := abs_log_one_sub_inv_le P
  have ha₂_bd : -p⁻¹ ≤ a₂ ∧ a₂ ≤ -(2 * p)⁻¹ := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h2); rw [Real.log_inv] at hinv
    have hfrac : (2 * p)⁻¹ ≤ 1 - (1 + p⁻¹)⁻¹ := by
      rw [show 1 - (1 + p⁻¹)⁻¹ = 1 / (p + 1) by field_simp [hp0.ne']; ring, one_div]
      exact inv_anti₀ (by linarith) (by linarith)
    exact ⟨by linarith [Real.log_le_sub_one_of_pos h2], by linarith⟩
  have hspread : a₁ - a₂ ≤ 4 / p := by
    rw [show (4 : ℝ) / p = 4 * p⁻¹ by ring]; linarith [inv_pos.mpr hp0]
  have ha_sign : a₂ ≤ 0 ∧ 0 ≤ a₁ :=
    ⟨by linarith [inv_pos.mpr (by linarith : 0 < 2 * p)], by linarith [inv_pos.mpr hp0]⟩
  have hvar_min : ∀ c : ℝ,
      v ≤ p₀ * (0 - c) ^ 2 + p₁ * (a₁ - c) ^ 2 + p₂ * (a₂ - c) ^ 2 := fun c => by
    have hdiff : p₀ * (0 - c) ^ 2 + p₁ * (a₁ - c) ^ 2 + p₂ * (a₂ - c) ^ 2 - v = (μ - c) ^ 2 := by
      rw [hv]; linear_combination (c ^ 2 - μ ^ 2) * hpsum - 2 * (μ - c) * hμ
    linarith [sq_nonneg (μ - c)]
  have hv_le : v ≤ 64 * Real.exp (-|r| / (2 * p)) / p ^ 2 := by
    have hEP_eq : EPReal Fq r P = 1 / (p + 1) +
        (p / (2 * (p + 1))) * ((1 - p⁻¹) ^ (-r) + (1 + p⁻¹) ^ (-r)) := EPReal_def r P
    have hcp : 0 < p / (2 * (p + 1)) := by positivity
    have h2p : 2 / p ≤ 1 := (div_le_one hp0).mpr hp
    have hdiv0 : ∀ {u : ℝ}, 0 < u → (p / (2 * (p + 1))) * u ^ (-r) ≤ EPReal Fq r P →
        u ^ r ≤ Real.exp (-|r| / (2 * p)) → p₀ ≤ Real.exp (-|r| / (2 * p)) :=
      fun {u} hu hE hbu =>
        calc p₀ ≤ (1 / (p + 1)) / ((p / (2 * (p + 1))) * u ^ (-r)) :=
              div_le_div_of_nonneg_left (by positivity) (mul_pos hcp (Real.rpow_pos_of_pos hu _)) hE
          _ = (2 / p) * u ^ r := by
              rw [Real.rpow_neg hu.le]; field_simp [hp0.ne', (by linarith : p + 1 ≠ 0)]
          _ ≤ 1 * Real.exp (-|r| / (2 * p)) :=
              mul_le_mul h2p hbu (Real.rpow_pos_of_pos hu r).le zero_le_one
          _ = _ := one_mul _
    have hsq_le : ∀ {x : ℝ}, |x| ≤ 4 / p → x ^ 2 ≤ 16 / p ^ 2 := fun {x} hx => by
      have := mul_self_le_mul_self (abs_nonneg x) hx
      rw [← sq, sq_abs] at this; exact this.trans_eq (by ring)
    have hcomb : ∀ {q₁ q₂ s₁ s₂ : ℝ}, 0 ≤ q₁ → 0 ≤ q₂ → q₁ ≤ Real.exp (-|r| / (2 * p)) →
        q₂ ≤ Real.exp (-|r| / (2 * p)) → 0 ≤ s₁ → 0 ≤ s₂ → s₁ ≤ 16 / p ^ 2 → s₂ ≤ 16 / p ^ 2 →
        q₁ * s₁ + q₂ * s₂ ≤ 64 * Real.exp (-|r| / (2 * p)) / p ^ 2 :=
      fun {q₁ q₂ s₁ s₂} _ _ h1e h2e hs1 hs2 hs1b hs2b => by
        have hA := mul_le_mul h1e hs1b hs1 (Real.exp_pos _).le
        have hB := mul_le_mul h2e hs2b hs2 (Real.exp_pos _).le
        have hE : 0 ≤ Real.exp (-|r| / (2 * p)) * (16 / p ^ 2) := by positivity
        linarith [show 4 * (Real.exp (-|r| / (2 * p)) * (16 / p ^ 2)) =
          64 * Real.exp (-|r| / (2 * p)) / p ^ 2 by ring]
    rcases le_total 0 r with hr0 | hr0
    · have hEge : (p / (2 * (p + 1))) * (1 - p⁻¹) ^ (-r) ≤ EPReal Fq r P := by
        rw [hEP_eq]; have := Real.rpow_pos_of_pos h2 (-r)
        nlinarith only [hcp, this, show 0 < 1 / (p + 1) by positivity]
      have hbase : (1 - p⁻¹) ^ r ≤ Real.exp (-|r| / (2 * p)) := by
        rw [abs_of_nonneg hr0, Real.rpow_def_of_pos h1]
        exact Real.exp_le_exp.mpr (by
          rw [show Real.log (1 - p⁻¹) * r = -a₁ * r by simp [a₁],
            show -r / (2 * p) = -(p⁻¹ / 2) * r by ring]
          nlinarith only [ha₁_bd.1, hr0, inv_pos.mpr hp0])
      have hp2_le : p₂ ≤ Real.exp (-|r| / (2 * p)) :=
        calc p₂ ≤ ((p / (2 * (p + 1))) * (1 + p⁻¹) ^ (-r)) /
              ((p / (2 * (p + 1))) * (1 - p⁻¹) ^ (-r)) :=
              div_le_div_of_nonneg_left (by have := Real.rpow_pos_of_pos h2 (-r); positivity)
                (mul_pos hcp (Real.rpow_pos_of_pos h1 (-r))) hEge
          _ = (1 - p⁻¹) ^ r / (1 + p⁻¹) ^ r := by
              rw [Real.rpow_neg h1.le, Real.rpow_neg h2.le]
              field_simp [hp0.ne', (by linarith : p + 1 ≠ 0)]
          _ ≤ (1 - p⁻¹) ^ r := div_le_self (Real.rpow_pos_of_pos h1 r).le
              (Real.one_le_rpow (by linarith [inv_pos.mpr hp0]) hr0)
          _ ≤ _ := hbase
      have hv1 := hvar_min a₁; rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at hv1
      exact hv1.trans (hcomb hp₀.le hp₂.le (hdiv0 h1 hEge hbase) hp2_le (sq_nonneg _) (sq_nonneg _)
        (hsq_le (abs_le.mpr ⟨by linarith, by linarith⟩))
        (hsq_le (abs_le.mpr ⟨by linarith, by linarith⟩)))
    · have hy : 0 ≤ -r := neg_nonneg.mpr hr0
      have hEge : (p / (2 * (p + 1))) * (1 + p⁻¹) ^ (-r) ≤ EPReal Fq r P := by
        rw [hEP_eq]; have := Real.rpow_pos_of_pos h1 (-r)
        nlinarith only [hcp, this, show 0 < 1 / (p + 1) by positivity]
      have hbase : (1 + p⁻¹) ^ r ≤ Real.exp (-|r| / (2 * p)) := by
        rw [abs_of_nonpos hr0, Real.rpow_def_of_pos h2]
        exact Real.exp_le_exp.mpr (by
          rw [show Real.log (1 + p⁻¹) * r = a₂ * (-r) by simp [a₂],
            show -(-r) / (2 * p) = -(2 * p)⁻¹ * (-r) by ring]
          exact mul_le_mul_of_nonneg_right ha₂_bd.2 hy)
      have hp1_le : p₁ ≤ Real.exp (-|r| / (2 * p)) :=
        calc p₁ ≤ ((p / (2 * (p + 1))) * (1 - p⁻¹) ^ (-r)) /
              ((p / (2 * (p + 1))) * (1 + p⁻¹) ^ (-r)) :=
              div_le_div_of_nonneg_left (by have := Real.rpow_pos_of_pos h1 (-r); positivity)
                (mul_pos hcp (Real.rpow_pos_of_pos h2 (-r))) hEge
          _ = (1 - p⁻¹) ^ (-r) * (1 + p⁻¹) ^ r := by
              rw [Real.rpow_neg h2.le]; field_simp [hp0.ne', (by linarith : p + 1 ≠ 0)]
          _ ≤ 1 * Real.exp (-|r| / (2 * p)) :=
              mul_le_mul (Real.rpow_le_one h1.le (by linarith [inv_pos.mpr hp0]) hy) hbase
                (Real.rpow_pos_of_pos h2 r).le zero_le_one
          _ = _ := one_mul _
      have hv2 := hvar_min a₂; rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at hv2
      exact hv2.trans (hcomb hp₀.le hp₁.le (hdiv0 h2 hEge hbase) hp1_le (sq_nonneg _) (sq_nonneg _)
        (hsq_le (abs_le.mpr ⟨by linarith, by linarith⟩))
        (hsq_le (abs_le.mpr ⟨by linarith, by linarith⟩)))
  have hm3_le : p₀ * |0 - μ| ^ 3 + p₁ * |a₁ - μ| ^ 3 + p₂ * |a₂ - μ| ^ 3 ≤ (4 / p) * v := by
    have hμ_bd : a₂ ≤ μ ∧ μ ≤ a₁ :=
      ⟨by nlinarith only [hp₀, hp₁, hp₂, hpsum, hμ, ha_sign],
       by nlinarith only [hp₀, hp₁, hp₂, hpsum, hμ, ha_sign]⟩
    have hcub : ∀ x : ℝ, a₂ ≤ x → x ≤ a₁ → |x - μ| ^ 3 ≤ (4 / p) * (x - μ) ^ 2 :=
      fun x h1x h2x => by
        rw [show |x - μ| ^ 3 = |x - μ| * (x - μ) ^ 2 by rw [← sq_abs (x - μ)]; ring]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (sq_nonneg _)
    rw [hv]
    nlinarith only [hp₀, hp₁, hp₂, hcub 0 ha_sign.1 ha_sign.2,
      hcub a₁ (by linarith) le_rfl, hcub a₂ le_rfl (by linarith)]
  set θ₀ := t * (0 - μ); set θ₁ := t * (a₁ - μ); set θ₂ := t * (a₂ - μ)
  have hw_eq : (EP Fq ((r : ℂ) + (t : ℂ) * Complex.I) P / (EPReal Fq r P : ℂ)) *
      Complex.exp (-(Complex.I * (t : ℂ) * (μ : ℂ))) =
      (p₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) +
        (p₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) +
        (p₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    have hcpow : ∀ {u : ℝ}, 0 < u → (u : ℂ) ^ (-((r : ℂ) + (t : ℂ) * Complex.I)) =
        ((u ^ (-r) : ℝ) : ℂ) * Complex.exp ((((-Real.log u) * t : ℝ) : ℂ) * Complex.I) :=
      fun hu => by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
          ← Complex.ofReal_log hu.le, Real.rpow_def_of_pos hu, Complex.ofReal_exp,
          ← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_split : ∀ a : ℝ, Complex.exp (((t * (a - μ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(Complex.I * (t : ℂ) * (μ : ℂ))) := fun a => by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [EP_def, show (1 - (polyNorm P.1 : ℂ)⁻¹) = ((1 - p⁻¹ : ℝ) : ℂ) by push_cast [p]; rfl,
      show (1 + (polyNorm P.1 : ℂ)⁻¹) = ((1 + p⁻¹ : ℝ) : ℂ) by push_cast [p]; rfl,
      hcpow h1, hcpow h2, show θ₀ = t * (0 - μ) from rfl, show θ₁ = t * (a₁ - μ) from rfl,
      show θ₂ = t * (a₂ - μ) from rfl, hexp_split 0, hexp_split a₁, hexp_split a₂]
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul, p₀, p₁, p₂, a₁, a₂]
    push_cast [p]; ring
  have h1c : (p₀ : ℂ) + (p₁ : ℂ) + (p₂ : ℂ) = 1 := by exact_mod_cast hpsum
  have hmean0 : (p₀ : ℂ) * (θ₀ : ℂ) + (p₁ : ℂ) * (θ₁ : ℂ) + (p₂ : ℂ) * (θ₂ : ℂ) = 0 := by
    exact_mod_cast (show p₀ * θ₀ + p₁ * θ₁ + p₂ * θ₂ = 0 by
      dsimp [θ₀, θ₁, θ₂]; linear_combination -t * μ * hpsum - t * hμ)
  refine ⟨hv_le, ?_, ?_⟩
  · rw [hw_eq, show (p₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) +
        (p₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) +
        (p₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) - 1 =
        (p₀ : ℂ) * (Complex.exp ((θ₀ : ℂ) * Complex.I) - (1 + (θ₀ : ℂ) * Complex.I)) +
        (p₁ : ℂ) * (Complex.exp ((θ₁ : ℂ) * Complex.I) - (1 + (θ₁ : ℂ) * Complex.I)) +
        (p₂ : ℂ) * (Complex.exp ((θ₂ : ℂ) * Complex.I) - (1 + (θ₂ : ℂ) * Complex.I)) by
        linear_combination h1c + Complex.I * hmean0]
    exact (norm_three_point_sum_le hp₀.le hp₁.le hp₂.le (norm_cexp_I_sub_linear_le _)
      (norm_cexp_I_sub_linear_le _) (norm_cexp_I_sub_linear_le _)).trans_eq
      (by dsimp [θ₀, θ₁, θ₂]; rw [hv]; ring)
  · have hvarc : (p₀ : ℂ) * ((θ₀ ^ 2 / 2 : ℝ) : ℂ) + (p₁ : ℂ) * ((θ₁ ^ 2 / 2 : ℝ) : ℂ) +
        (p₂ : ℂ) * ((θ₂ ^ 2 / 2 : ℝ) : ℂ) = ((t ^ 2 / 2 * v : ℝ) : ℂ) := by
      exact_mod_cast (show p₀ * (θ₀ ^ 2 / 2) + p₁ * (θ₁ ^ 2 / 2) + p₂ * (θ₂ ^ 2 / 2) =
        t ^ 2 / 2 * v by dsimp [θ₀, θ₁, θ₂]; rw [hv]; ring)
    rw [hw_eq, show (p₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) +
        (p₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) +
        (p₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) - (1 - ((t ^ 2 / 2 * v : ℝ) : ℂ)) =
        (p₀ : ℂ) * (Complex.exp ((θ₀ : ℂ) * Complex.I) -
          (1 + (θ₀ : ℂ) * Complex.I - ((θ₀ ^ 2 / 2 : ℝ) : ℂ))) +
        (p₁ : ℂ) * (Complex.exp ((θ₁ : ℂ) * Complex.I) -
          (1 + (θ₁ : ℂ) * Complex.I - ((θ₁ ^ 2 / 2 : ℝ) : ℂ))) +
        (p₂ : ℂ) * (Complex.exp ((θ₂ : ℂ) * Complex.I) -
          (1 + (θ₂ : ℂ) * Complex.I - ((θ₂ ^ 2 / 2 : ℝ) : ℂ))) by
        linear_combination h1c + Complex.I * hmean0 - hvarc]
    calc _ ≤ p₀ * (|θ₀| ^ 3 / 6) + p₁ * (|θ₁| ^ 3 / 6) + p₂ * (|θ₂| ^ 3 / 6) :=
          norm_three_point_sum_le hp₀.le hp₁.le hp₂.le (norm_cexp_I_sub_quad_le _)
            (norm_cexp_I_sub_quad_le _) (norm_cexp_I_sub_quad_le _)
      _ = (|t| ^ 3 / 6) * (p₀ * |0 - μ| ^ 3 + p₁ * |a₁ - μ| ^ 3 + p₂ * |a₂ - μ| ^ 3) := by
          dsimp [θ₀, θ₁, θ₂]; simp only [abs_mul, mul_pow]; ring
      _ ≤ (|t| ^ 3 / 6) * ((4 / p) * (64 * Real.exp (-|r| / (2 * p)) / p ^ 2)) :=
          mul_le_mul_of_nonneg_left (hm3_le.trans (mul_le_mul_of_nonneg_left hv_le (by positivity)))
            (by positivity)
      _ ≤ 43 * |t| ^ 3 * Real.exp (-|r| / (2 * p)) / p ^ 3 := by
          have : 0 ≤ Real.exp (-|r| / (2 * p)) * (|t| ^ 3 / p ^ 3) := by positivity
          linarith [show (|t| ^ 3 / 6) * ((4 / p) * (64 * Real.exp (-|r| / (2 * p)) / p ^ 2)) =
            (128 / 3) * (Real.exp (-|r| / (2 * p)) * (|t| ^ 3 / p ^ 3)) by ring,
            show 43 * |t| ^ 3 * Real.exp (-|r| / (2 * p)) / p ^ 3 =
            43 * (Real.exp (-|r| / (2 * p)) * (|t| ^ 3 / p ^ 3)) by ring]

private lemma exp_neg_div_p_le {y c p : ℝ} (hy : 0 < y) (hc : 0 < c) (hp : 0 < p) :
    Real.exp (-y / (c * p)) / p ≤ c / y := by
  have hu : 0 < y / (c * p) := by positivity
  have hexp : Real.exp (-(y / (c * p))) ≤ (y / (c * p))⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hu (by linarith [Real.add_one_le_exp (y / (c * p))])
  rw [neg_div]
  exact (div_le_div_of_nonneg_right hexp hp.le).trans_eq (by field_simp [hp.ne', hy.ne'])

end

private lemma tsum_exp_neg_div_cube_le (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ C : ℝ, 0 < C ∧ ∀ {y : ℝ}, 144 ≤ y →
      Summable (fun P : MonicIrred Fq =>
        Real.exp (-y / (2 * (polyNorm P.1 : ℝ))) / (polyNorm P.1 : ℝ) ^ 3) ∧
      ∑' P : MonicIrred Fq,
        Real.exp (-y / (2 * (polyNorm P.1 : ℝ))) / (polyNorm P.1 : ℝ) ^ 3 ≤
          C / (y ^ 2 * Real.log y) := by
  obtain ⟨_, c₂, hc₁, hc₁₂, hd2⟩ := curlyLRealDeriv2_asymp Fq
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  refine ⟨864 * c₂, by positivity, fun {y} hy => ?_⟩
  set s := y / 12
  have hy0 : 0 < y := by linarith
  have hs0 : 0 < s := by dsimp [s]; linarith
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogs : Real.log y / 2 ≤ Real.log s := by
    have h1 := Real.log_le_log hy0 (show y ≤ s ^ 2 by dsimp [s]; nlinarith)
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hpt : ∀ P : MonicIrred Fq,
      Real.exp (-y / (2 * (polyNorm P.1 : ℝ))) / (polyNorm P.1 : ℝ) ^ 3 ≤
        (36 / y) * logEPRealDeriv2 Fq s P := fun P => by
    obtain ⟨hp₀, hp₁, hp₂, hpsum, _, hv⟩ := epReal_tilt_eqs (Fq := Fq) s P
    set p : ℝ := (polyNorm P.1 : ℝ)
    have hp : 2 ≤ p := polyNorm_ge_two_real P; have hp0 : 0 < p := by linarith
    have h1 := one_sub_inv_polyNorm_pos P; have h2 := one_add_inv_polyNorm_pos P
    have hEP := EPReal_pos (Fq := Fq) s P
    set a₁ := -Real.log (1 - p⁻¹); set a₂ := -Real.log (1 + p⁻¹)
    set p₁ := (p / (2 * (p + 1))) * (1 - p⁻¹) ^ (-s) / EPReal Fq s P
    set p₂ := (p / (2 * (p + 1))) * (1 + p⁻¹) ^ (-s) / EPReal Fq s P
    set μ := logEPRealDeriv1 Fq s P
    have hvar_lb : p₁ * p₂ * (a₁ - a₂) ^ 2 ≤ logEPRealDeriv2 Fq s P := by
      have hsq : p₁ * p₂ * (a₁ - a₂) ^ 2 ≤ (p₁ + p₂) * (p₁ * (a₁ - μ) ^ 2 + p₂ * (a₂ - μ) ^ 2) := by
        nlinarith only [sq_nonneg (p₁ * (a₁ - μ) + p₂ * (a₂ - μ))]
      nlinarith only [hv, hsq, hp₀, hpsum, show 0 ≤ p₁ * (a₁ - μ) ^ 2 + p₂ * (a₂ - μ) ^ 2 by
        positivity, show 0 ≤ ((1 / (p + 1)) / EPReal Fq s P) * (0 - μ) ^ 2 by positivity]
    have hEP_le : EPReal Fq s P ≤ (1 - p⁻¹) ^ (-s) := by
      have h1ge := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1 (by linarith [inv_pos.mpr hp0])
        (by linarith : -s ≤ 0)
      have h2le := Real.rpow_le_one_of_one_le_of_nonpos (x := 1 + p⁻¹)
        (by linarith [inv_pos.mpr hp0]) (by linarith : -s ≤ 0)
      rw [EPReal_def]
      have hcoef : 1 / (p + 1) + p / (2 * (p + 1)) * 2 = 1 := by
        field_simp [(by linarith : p + 1 ≠ 0)]; ring
      nlinarith only [h1ge, h2le, hcoef, show (0 : ℝ) < 1 / (p + 1) by positivity,
        show (0 : ℝ) < p / (2 * (p + 1)) by positivity]
    have hpc : (1 / 3 : ℝ) ≤ p / (2 * (p + 1)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hp1_ge : (1 / 3 : ℝ) ≤ p₁ :=
      (hpc.trans_eq (mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos h1 (-s)).ne').symm).trans
        (div_le_div_of_nonneg_left (by have := Real.rpow_pos_of_pos h1 (-s); positivity) hEP hEP_le)
    have ha_ge : p⁻¹ ≤ a₁ - a₂ := by
      linarith [neg_nonpos.mpr (Real.log_nonneg (by linarith [inv_pos.mpr hp0] : 1 ≤ 1 + p⁻¹)),
        (abs_log_one_sub_inv_le P).1]
    have ha_le : a₁ - a₂ ≤ 3 * p⁻¹ := by
      have : -a₂ ≤ p⁻¹ := by simp only [a₂, neg_neg]; linarith [Real.log_le_sub_one_of_pos h2]
      linarith [(abs_log_one_sub_inv_le P).2]
    have hp2_ge : (1 / 3 : ℝ) * Real.exp (-y / (4 * p)) ≤ p₂ := by
      have hratio : Real.exp (-y / (4 * p)) ≤ (1 + p⁻¹) ^ (-s) / (1 - p⁻¹) ^ (-s) := by
        rw [Real.rpow_def_of_pos h2, Real.rpow_def_of_pos h1, ← Real.exp_sub]
        exact Real.exp_le_exp.mpr (by
          rw [show Real.log (1 + p⁻¹) * -s - Real.log (1 - p⁻¹) * -s = -(a₁ - a₂) * s by
              simp only [a₁, a₂]; ring, show -y / (4 * p) = -(3 * p⁻¹) * s by dsimp [s]; ring]
          nlinarith only [ha_le, hs0])
      exact ((mul_le_mul hpc hratio (Real.exp_pos _).le (by positivity)).trans_eq (by ring)).trans
        (div_le_div_of_nonneg_left (by have := Real.rpow_pos_of_pos h2 (-s); positivity) hEP hEP_le)
    have hv_ge : Real.exp (-y / (4 * p)) / p ^ 2 ≤ 9 * logEPRealDeriv2 Fq s P := by
      have hsq : 1 / p ^ 2 ≤ (a₁ - a₂) ^ 2 := by
        rw [one_div, ← inv_pow, sq, sq]; exact mul_self_le_mul_self (inv_nonneg.mpr hp0.le) ha_ge
      have h9 := (show Real.exp (-y / (4 * p)) / (9 * p ^ 2) =
        (1 / 3) * ((1 / 3) * Real.exp (-y / (4 * p))) * (1 / p ^ 2) by ring).le.trans
        ((by gcongr : _ ≤ p₁ * p₂ * (a₁ - a₂) ^ 2).trans hvar_lb)
      linarith [show Real.exp (-y / (4 * p)) / (9 * p ^ 2) =
        (Real.exp (-y / (4 * p)) / p ^ 2) / 9 by ring]
    have hsplit : Real.exp (-y / (2 * p)) / p ^ 3 =
        (Real.exp (-y / (4 * p)) / p) * (Real.exp (-y / (4 * p)) / p ^ 2) := by
      rw [div_mul_div_comm, ← Real.exp_add]; congr 1 <;> ring
    rw [hsplit]
    exact (mul_le_mul (exp_neg_div_p_le hy0 (by norm_num) hp0) hv_ge (by positivity)
      (by positivity)).trans_eq (by ring)
  have hsP : Summable (fun P : MonicIrred Fq =>
      Real.exp (-y / (2 * (polyNorm P.1 : ℝ))) / (polyNorm P.1 : ℝ) ^ 3) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpt
      ((summable_logEPRealDeriv2 (Fq := Fq) s).mul_left (36 / y))
  have hd2_s : curlyLRealDeriv2 Fq s ≤ c₂ / (s * Real.log s) := by
    have := (hd2 s (by rw [abs_of_pos hs0]; dsimp [s]; linarith)).2; rwa [abs_of_pos hs0] at this
  refine ⟨hsP, ?_⟩
  calc _ ≤ (36 / y) * curlyLRealDeriv2 Fq s := by
        rw [curlyLRealDeriv2_def, ← tsum_mul_left]
        exact hsP.tsum_le_tsum hpt ((summable_logEPRealDeriv2 (Fq := Fq) s).mul_left _)
    _ ≤ (36 / y) * (c₂ / (y * Real.log y / 24)) := by
        gcongr; exact hd2_s.trans (by gcongr; dsimp [s]; nlinarith)
    _ = (864 * c₂) / (y ^ 2 * Real.log y) := by field_simp [hy0.ne', hlogy.ne']; ring

private lemma moment_saddle_taylor_abs (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ r₀ C : ℝ, 3 ≤ r₀ ∧ 0 < C ∧ ∀ {r t : ℝ}, r₀ ≤ |r| → |t| ≤ |r| ^ ((3 : ℝ) / 5) →
      ∃ R : ℂ, ‖R‖ ≤ C * (|t| ^ 3 / (|r| ^ 2 * Real.log |r|)) ∧
        ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I)
          ∂(randSpaceMeasure Fq) =
          ((∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (curlyLRealDeriv1 Fq r : ℂ) -
              ((t ^ 2 / 2 * curlyLRealDeriv2 Fq r : ℝ) : ℂ) + R) := by
  obtain ⟨Cs, hCs, hsum_exp⟩ := tsum_exp_neg_div_cube_le Fq
  refine ⟨(10 : ℝ) ^ (5 : ℕ), 1067 * Cs, by norm_num, by positivity, fun {r t} hr ht => ?_⟩
  set y := |r|
  have hy0 : 0 < y := by linarith [show (144 : ℝ) ≤ (10 : ℝ) ^ (5 : ℕ) by norm_num]
  have hsum := hsum_exp (y := y) (by linarith [show (144 : ℝ) ≤ (10 : ℝ) ^ (5 : ℕ) by norm_num])
  have hy_pow_ge : ∀ (k : ℕ) (a : ℝ), 0 ≤ a → (5 : ℝ) * a = k → (10 : ℝ) ^ k ≤ y ^ a :=
    fun k a ha hk => (show (10 : ℝ) ^ k = ((10 : ℝ) ^ (5 : ℕ)) ^ a by
      rw [← Real.rpow_natCast 10 5, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 10 k,
        Nat.cast_ofNat, hk]).le.trans (Real.rpow_le_rpow (by positivity) hr ha)
  let w : MonicIrred Fq → ℂ := fun P =>
    (EP Fq ((r : ℂ) + (t : ℂ) * Complex.I) P / (EPReal Fq r P : ℂ)) *
      Complex.exp (-(Complex.I * (t : ℂ) * (logEPRealDeriv1 Fq r P : ℂ)))
  have hw_half : ∀ P : MonicIrred Fq, ‖w P - 1‖ ≤ 1 / 2 := fun P => by
    have htb := three_point_tilt_bounds r t P; set p := (polyNorm P.1 : ℝ)
    have hp0 : 0 < p := by linarith [polyNorm_ge_two_real P]
    have hexp_p2 : Real.exp (-y / (2 * p)) / p ^ 2 ≤ 16 / y ^ 2 := by
      have hsq := mul_self_le_mul_self (by positivity)
        (exp_neg_div_p_le (c := 4) hy0 (by norm_num) hp0)
      rw [show Real.exp (-y / (2 * p)) / p ^ 2 =
          (Real.exp (-y / (4 * p)) / p) * (Real.exp (-y / (4 * p)) / p) by
        rw [div_mul_div_comm, ← Real.exp_add]; congr 1 <;> ring]
      exact hsq.trans_eq (by ring)
    have ht2 : t ^ 2 ≤ y ^ ((6 : ℝ) / 5) := by
      rw [← sq_abs t, sq]
      exact (mul_self_le_mul_self (abs_nonneg t) ht).trans_eq
        (by rw [← Real.rpow_add hy0]; norm_num)
    have hdiv : y ^ ((6 : ℝ) / 5) / y ^ 2 = (y ^ ((4 : ℝ) / 5))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hy0, ← Real.rpow_neg hy0.le]; norm_num
    have hinv := inv_anti₀ (by positivity) (hy_pow_ge 4 (4 / 5) (by norm_num) (by norm_num))
    have hd2_le : logEPRealDeriv2 Fq r P ≤ 64 * (16 / y ^ 2) :=
      htb.1.trans ((mul_div_assoc 64 _ _).le.trans
        (mul_le_mul_of_nonneg_left hexp_p2 (by norm_num)))
    have h1 := htb.2.1.trans (mul_le_mul (by linarith : t ^ 2 / 2 ≤ y ^ ((6 : ℝ) / 5) / 2)
      hd2_le (logEPRealDeriv2_pos r P).le (by positivity))
    have h2 : (y ^ ((6 : ℝ) / 5) / 2) * (64 * (16 / y ^ 2)) = 512 * (y ^ ((4 : ℝ) / 5))⁻¹ := by
      rw [← hdiv]; ring
    nlinarith
  have hlog_pt : ∀ P : MonicIrred Fq,
      ‖Complex.log (w P) + ((t ^ 2 / 2 * logEPRealDeriv2 Fq r P : ℝ) : ℂ)‖ ≤
        1067 * |t| ^ 3 * (Real.exp (-y / (2 * (polyNorm P.1 : ℝ))) / (polyNorm P.1 : ℝ) ^ 3) := by
    intro P; have htb := three_point_tilt_bounds r t P; have hwh := hw_half P
    set p := (polyNorm P.1 : ℝ); have hp0 : 0 < p := by linarith [polyNorm_ge_two_real P]
    have hlog1 : ‖Complex.log (w P) - (w P - 1)‖ ≤ ‖w P - 1‖ ^ 2 := by
      have h := Complex.norm_log_one_add_sub_self_le (z := w P - 1) (by linarith)
      rw [add_sub_cancel] at h
      have : (1 - ‖w P - 1‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      exact h.trans (by nlinarith [sq_nonneg ‖w P - 1‖])
    have htri : ‖Complex.log (w P) + ((t ^ 2 / 2 * logEPRealDeriv2 Fq r P : ℝ) : ℂ)‖ ≤
        ‖w P - 1‖ ^ 2 + ‖w P - (1 - ((t ^ 2 / 2 * logEPRealDeriv2 Fq r P : ℝ) : ℂ))‖ := by
      rw [show Complex.log (w P) + ((t ^ 2 / 2 * logEPRealDeriv2 Fq r P : ℝ) : ℂ) =
          (Complex.log (w P) - (w P - 1)) +
            (w P - (1 - ((t ^ 2 / 2 * logEPRealDeriv2 Fq r P : ℝ) : ℂ))) by ring]
      exact (norm_add_le _ _).trans (add_le_add hlog1 le_rfl)
    have htexp : |t| * Real.exp (-y / (2 * p)) / p ≤ 1 := by
      have hdiv : y ^ ((3 : ℝ) / 5) / y = (y ^ ((2 : ℝ) / 5))⁻¹ := by
        conv_lhs => arg 2; rw [← Real.rpow_one y]
        rw [← Real.rpow_sub hy0, ← Real.rpow_neg hy0.le]; norm_num
      have hinv := inv_anti₀ (by positivity) (hy_pow_ge 2 (2 / 5) (by norm_num) (by norm_num))
      have h1 := (show |t| * Real.exp (-y / (2 * p)) / p = |t| * (Real.exp (-y / (2 * p)) / p) by
        ring).le.trans (mul_le_mul ht (exp_neg_div_p_le (c := 2) hy0 (by norm_num) hp0)
          (by positivity) (by positivity))
      have h2 : y ^ ((3 : ℝ) / 5) * (2 / y) = 2 * (y ^ ((2 : ℝ) / 5))⁻¹ := by rw [← hdiv]; ring
      nlinarith
    have hw_sq : ‖w P - 1‖ ^ 2 ≤ 1024 * |t| ^ 3 * (Real.exp (-y / (2 * p)) / p ^ 3) := by
      have h1 : ‖w P - 1‖ ≤ 32 * t ^ 2 * Real.exp (-y / (2 * p)) / p ^ 2 :=
        (htb.2.1.trans (mul_le_mul_of_nonneg_left htb.1 (by positivity))).trans_eq (by ring)
      have h2 := (mul_self_le_mul_self (norm_nonneg _) h1).trans_eq (sq _).symm
      rw [← sq] at h2
      have ht4 : (t ^ 2) ^ 2 = |t| ^ 3 * |t| := by rw [← pow_succ, ← sq_abs t]; ring
      have heq : (32 * t ^ 2 * Real.exp (-y / (2 * p)) / p ^ 2) ^ 2 =
          1024 * |t| ^ 3 * (|t| * Real.exp (-y / (2 * p)) / p) *
            (Real.exp (-y / (2 * p)) / p ^ 3) := by
        calc _ = 1024 * (t ^ 2) ^ 2 * Real.exp (-y / (2 * p)) ^ 2 / (p * p ^ 3) := by ring
          _ = _ := by rw [ht4]; ring
      rw [heq] at h2; exact h2.trans ((by gcongr : _ ≤ 1024 * |t| ^ 3 * 1 * _).trans_eq (by ring))
    linarith [htb.2.2, show 43 * |t| ^ 3 * Real.exp (-y / (2 * p)) / p ^ 3 =
      43 * |t| ^ 3 * (Real.exp (-y / (2 * p)) / p ^ 3) by ring]
  let rem : MonicIrred Fq → ℂ := fun P =>
    Complex.log (w P) + ((t ^ 2 / 2 * logEPRealDeriv2 Fq r P : ℝ) : ℂ)
  have hs_norm : Summable (fun P : MonicIrred Fq => ‖rem P‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hlog_pt (hsum.1.mul_left (1067 * |t| ^ 3))
  refine ⟨∑' P : MonicIrred Fq, rem P, ?_, ?_⟩
  · calc ‖∑' P : MonicIrred Fq, rem P‖ ≤ ∑' P : MonicIrred Fq, ‖rem P‖ :=
          norm_tsum_le_tsum_norm hs_norm
      _ ≤ (1067 * |t| ^ 3) * (Cs / (y ^ 2 * Real.log y)) := by
          refine ((hs_norm.tsum_le_tsum (fun P => hlog_pt P)
            (hsum.1.mul_left _)).trans_eq (tsum_mul_left)).trans (by gcongr; exact hsum.2)
      _ = (1067 * Cs) * (|t| ^ 3 / (y ^ 2 * Real.log y)) := by ring
  · have hsum_d1 : HasSum (fun P : MonicIrred Fq =>
        Complex.I * (t : ℂ) * (logEPRealDeriv1 Fq r P : ℂ))
        (Complex.I * (t : ℂ) * (curlyLRealDeriv1 Fq r : ℂ)) := by
      rw [curlyLRealDeriv1_def]
      exact (Complex.hasSum_ofReal.mpr (summable_logEPRealDeriv1 (Fq := Fq) r).hasSum).mul_left _
    have hsum_d2 : HasSum (fun P : MonicIrred Fq => ((t ^ 2 / 2 * logEPRealDeriv2 Fq r P : ℝ) : ℂ))
        ((t ^ 2 / 2 * curlyLRealDeriv2 Fq r : ℝ) : ℂ) := by
      rw [curlyLRealDeriv2_def]
      exact Complex.hasSum_ofReal.mpr
        ((summable_logEPRealDeriv2 (Fq := Fq) r).hasSum.mul_left (t ^ 2 / 2))
    have hprod_ratio : HasProd (fun P : MonicIrred Fq =>
        EP Fq ((r : ℂ) + (t : ℂ) * Complex.I) P / (EPReal Fq r P : ℂ))
        (Complex.exp (Complex.I * (t : ℂ) * (curlyLRealDeriv1 Fq r : ℂ) -
          ((t ^ 2 / 2 * curlyLRealDeriv2 Fq r : ℝ) : ℂ) + ∑' P : MonicIrred Fq, rem P)) := by
      convert ((hsum_d1.sub hsum_d2).add hs_norm.of_norm.hasSum).cexp using 1
      ext P; simp only [Function.comp_apply, rem]
      rw [show Complex.I * (t : ℂ) * (logEPRealDeriv1 Fq r P : ℂ) -
            ((t ^ 2 / 2 * logEPRealDeriv2 Fq r P : ℝ) : ℂ) +
            (Complex.log (w P) + ((t ^ 2 / 2 * logEPRealDeriv2 Fq r P : ℝ) : ℂ)) =
          Complex.log (w P) + Complex.I * (t : ℂ) * (logEPRealDeriv1 Fq r P : ℂ) by ring,
        Complex.exp_add, Complex.exp_log (fun h0 => by
          have := hw_half P; rw [h0, zero_sub, norm_neg, norm_one] at this; norm_num at this)]
      dsimp only [w]; rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hprod_real : HasProd (fun P : MonicIrred Fq => (EPReal Fq r P : ℂ))
        ((Real.exp (curlyLReal Fq r) : ℝ) : ℂ) := by
      rw [curlyLReal_def, Complex.ofReal_exp]
      convert (Complex.hasSum_ofReal.mpr (summable_log_EPReal (Fq := Fq) r).hasSum).cexp using 1
      ext P; simp only [Function.comp_apply, ← Complex.ofReal_exp, Real.exp_log (EPReal_pos r P)]
    have hprod_full : HasProd (fun P : MonicIrred Fq => EP Fq ((r : ℂ) + (t : ℂ) * Complex.I) P)
        (((Real.exp (curlyLReal Fq r) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * (curlyLRealDeriv1 Fq r : ℂ) -
            ((t ^ 2 / 2 * curlyLRealDeriv2 Fq r : ℝ) : ℂ) + ∑' P : MonicIrred Fq, rem P)) := by
      convert hprod_real.mul hprod_ratio using 1
      ext P; exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (EPReal_pos r P).ne')).symm
    rw [integral_L1Model_cpow_eq_tprod, hprod_full.tprod_eq, exp_curlyLReal_eq_integral_real]

/-- Local complex Taylor expansion of `E[L(1, X)^{r + it}]` for `r ≥ r₀` and `|t| ≤ r^(3/5)`. -/
theorem moment_saddle_taylor (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ r₀ C : ℝ, 3 ≤ r₀ ∧ 0 < C ∧ ∀ {r t : ℝ}, r₀ ≤ r → |t| ≤ r ^ ((3 : ℝ) / 5) →
      ∃ R : ℂ, ‖R‖ ≤ C * (|t| ^ 3 / (r ^ 2 * Real.log r)) ∧
        ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I)
          ∂(randSpaceMeasure Fq) =
          ((∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (curlyLRealDeriv1 Fq r : ℂ) -
              ((t ^ 2 / 2 * curlyLRealDeriv2 Fq r : ℝ) : ℂ) + R) := by
  obtain ⟨r₀, C, hr₀, hC, hmain⟩ := moment_saddle_taylor_abs Fq
  refine ⟨r₀, C, hr₀, hC, fun {r t} hr ht => ?_⟩
  have hrpos : 0 < r := by linarith
  have := hmain (r := r) (t := t) (by rwa [abs_of_pos hrpos]) (by rwa [abs_of_pos hrpos])
  rwa [abs_of_pos hrpos] at this

/-- Lower-tail analogue of `moment_saddle_taylor` for `E[(ζ_A(2)/L(1, X))^{r + it}]`
when `r ≥ r₀` and `|t| ≤ r^(3/5)`. -/
theorem momentPsi_saddle_taylor (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ r₀ C : ℝ, 3 ≤ r₀ ∧ 0 < C ∧ ∀ {r t : ℝ}, r₀ ≤ r → |t| ≤ r ^ ((3 : ℝ) / 5) →
      ∃ R : ℂ, ‖R‖ ≤ C * (|t| ^ 3 / (r ^ 2 * Real.log r)) ∧
        ∫ ω, ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I)
          ∂(randSpaceMeasure Fq) =
          ((∫ ω, (zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω) ^ r ∂(randSpaceMeasure Fq) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (curlyLPsiRealDeriv1 Fq r : ℂ) -
              ((t ^ 2 / 2 * curlyLPsiRealDeriv2 Fq r : ℝ) : ℂ) + R) := by
  obtain ⟨r₀, C, hr₀, hC, hmain⟩ := moment_saddle_taylor_abs Fq
  refine ⟨r₀, C, hr₀, hC, fun {r t} hr ht => ?_⟩
  have hrpos : 0 < r := by linarith
  obtain ⟨R, hR, hI⟩ := hmain (r := -r) (t := -t)
    (by rw [abs_neg, abs_of_pos hrpos]; exact hr)
    (by rw [abs_neg, abs_neg, abs_of_pos hrpos]; exact ht)
  rw [abs_neg, abs_neg, abs_of_pos hrpos] at hR; refine ⟨R, hR, ?_⟩
  have hzpos : 0 < zetaPolyAtTwo Fq := zetaPolyAtTwo_pos
  have hpoint : ∀ ω : RandOmega Fq,
      ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I) =
        (zetaPolyAtTwo Fq : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I) *
          (L1Model (Fq := Fq) ω : ℂ) ^ (((-r : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := fun ω => by
    have hLpos := L1Model_pos (Fq := Fq) ω; have hdiv_pos := div_pos hzpos hLpos
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hdiv_pos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hzpos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hLpos.ne'),
      ← Complex.ofReal_log hdiv_pos.le, ← Complex.ofReal_log hzpos.le,
      ← Complex.ofReal_log hLpos.le, Real.log_div hzpos.ne' hLpos.ne', ← Complex.exp_add]
    congr 1; push_cast; ring
  have hreal_int :
      ((∫ ω, (zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω) ^ r ∂(randSpaceMeasure Fq) : ℝ) : ℂ) =
      ((zetaPolyAtTwo Fq ^ r : ℝ) : ℂ) *
        ((∫ ω, L1Model (Fq := Fq) ω ^ (-r) ∂(randSpaceMeasure Fq) : ℝ) : ℂ) := by
    have hpt : ∀ ω : RandOmega Fq,
        (zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω) ^ r =
          zetaPolyAtTwo Fq ^ r * L1Model (Fq := Fq) ω ^ (-r) := fun ω => by
      rw [Real.div_rpow hzpos.le (L1Model_pos (Fq := Fq) ω).le r,
        Real.rpow_neg (L1Model_pos (Fq := Fq) ω).le, div_eq_mul_inv]
    simp_rw [hpt, MeasureTheory.integral_const_mul, Complex.ofReal_mul]
  have hz_cpow : (zetaPolyAtTwo Fq : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I) =
      ((zetaPolyAtTwo Fq ^ r : ℝ) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (Real.log (zetaPolyAtTwo Fq) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hzpos.ne'),
      ← Complex.ofReal_log hzpos.le, Real.rpow_def_of_pos hzpos, Complex.ofReal_exp,
      ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hpoint, MeasureTheory.integral_const_mul, hI, hz_cpow, hreal_int]
  rw [show ∀ a b c d : ℂ, (a * b) * (c * d) = (a * c) * (b * d) by intros; ring, ← Complex.exp_add]
  congr 2; rw [curlyLPsiRealDeriv1_def, curlyLPsiRealDeriv2_def]; push_cast; ring

end Papers.arxiv_1804_09847
