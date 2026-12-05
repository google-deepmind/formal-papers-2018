module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Mário de Oliveira Filho, Frank
   Vallentin, "On the integrality gap of the maximum-cut semidefinite programming relaxation in
   fixed dimension", arXiv:1808.02346v3, https://arxiv.org/abs/1808.02346, DOI:
   https://doi.org/10.19086/da.14164. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1808_02346.Defs
public import Papers.arxiv_1808_02346.Reynolds
public import Papers.arxiv_1808_02346.GoemansWilliamson
public import Papers.arxiv_1808_02346.Discretization

import PaperLib.Analysis.MvPolynomial.Schoenberg
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Upper-Interval Jacobi Domination, Factor-Revealing Tightness ($n \ge 3$), and Gap Criterion

Formalizes Sections 2–3 (Lemma 2.3, Eq. (10)–(12), Theorem 1.1 for $n \ge 3$, and Theorem 3.1,
Eq. (14)–(15)) of de Oliveira Filho and Vallentin, *On the integrality gap of the maximum-cut
semidefinite programming relaxation in fixed dimension* (`arXiv:1808.02346v3`, *Discrete Analysis*
2020:10, `oliveira2020.tex`, lines 610–854):

* Cosine Beta integral (Eq. (12), `integral_rpow_cos_Icc_pi_div_two`), Feldheim–Vilenkin integral
  representation (Eq. (10), `feldheim_vilenkin_integral_rep`), degree-$2$ upper bound (Eq. (11),
  `sphericalGegenbauerPoly_le_upper_bound`), and near-$1$ domination
  (`exists_delta_sphericalGegenbauerPoly_le_self`) for all $n \ge 3$ (including $n = 3$).
* Lemma 2.3 (`upper_interval_of_weak_feasible`) via Schoenberg's theorem (Theorem 2.4,
  `schoenberg_iff`), establishing Theorem 1.1 (`main_theorem_ge_three`) for $n \ge 3$.
* Theorem 3.1 (Eq. (14)–(15), `integralityRatio_gt_alphaGW_iff`) characterizing
  $\alpha_n > \alpha_{\mathrm{GW}}$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Real Topology Polynomial.Chebyshev
open Set hiding pi
open Filter hiding pi
open Polynomial (sphericalGegenbauerPoly jacobiPoly gegenbauerPoly C X)
open scoped BigOperators ENNReal InnerProductSpace Matrix Polynomial RealInnerProductSpace

namespace Papers.arxiv_1808_02346

/-! ### 1. Cosine Beta integral, Feldheim–Vilenkin representation, and near-1 domination -/

private lemma rpow_two_mul_nu_eq_pow {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    x ^ (2 * (((n : ℝ) - 3) / 2)) = x ^ (n - 3) := by
  rw [show 2 * (((n : ℝ) - 3) / 2) = ((n - 3 : ℕ) : ℝ) by
    rw [Nat.cast_sub hn]; push_cast; ring, rpow_natCast]

private lemma integral_cos_pow_pi_div_two_step (m : ℕ) :
    ((m : ℝ) + 2) * ∫ φ in (0 : ℝ)..(Real.pi / 2), (cos φ) ^ (m + 2) =
      ((m : ℝ) + 1) * ∫ φ in (0 : ℝ)..(Real.pi / 2), (cos φ) ^ m := by
  have hDeriv : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt (fun t ↦ (cos t) ^ (m + 1) * sin t)
      (((m : ℝ) + 2) * (cos φ) ^ (m + 2) - ((m : ℝ) + 1) * (cos φ) ^ m) φ := fun φ _ ↦ by
    refine (((hasDerivAt_cos φ).pow (m + 1)).mul (hasDerivAt_sin φ)).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Pi.pow_apply, Nat.cast_add, Nat.cast_one]
    have hpow2 : cos φ ^ m * cos φ ^ 2 = cos φ ^ (m + 2) := (pow_add (cos φ) m 2).symm
    have hpow1 : cos φ ^ (m + 1) * cos φ = cos φ ^ (m + 2) := (pow_succ (cos φ) (m + 1)).symm
    calc ((m : ℝ) + 1) * cos φ ^ m * -sin φ * sin φ + cos φ ^ (m + 1) * cos φ
        = cos φ ^ (m + 1) * cos φ - ((m : ℝ) + 1) * cos φ ^ m * sin φ ^ 2 := by ring
      _ = cos φ ^ (m + 2) - ((m : ℝ) + 1) * cos φ ^ m * (1 - cos φ ^ 2) := by
          rw [hpow1, sin_sq]
      _ = ((m : ℝ) + 2) * cos φ ^ (m + 2) - ((m : ℝ) + 1) * cos φ ^ m := by
          linear_combination ((m : ℝ) + 1) * hpow2
  have hI2 : IntervalIntegrable (fun φ : ℝ ↦ cos φ ^ (m + 2)) volume 0 (Real.pi / 2) :=
    (continuous_cos.pow (m + 2)).intervalIntegrable (μ := volume) 0 (Real.pi / 2)
  have hI0 : IntervalIntegrable (fun φ : ℝ ↦ cos φ ^ m) volume 0 (Real.pi / 2) :=
    (continuous_cos.pow m).intervalIntegrable (μ := volume) 0 (Real.pi / 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
    ((hI2.const_mul _).sub (hI0.const_mul _))
  simp only [cos_pi_div_two, zero_pow (Nat.succ_ne_zero m), zero_mul, sin_zero, mul_zero,
    sub_self, intervalIntegral.integral_sub (hI2.const_mul _) (hI0.const_mul _),
    intervalIntegral.integral_const_mul] at hftc; linarith

private lemma integral_cos_pow_pi_div_two (m : ℕ) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), (cos φ) ^ m =
      Gamma (1 / 2) * Gamma ((m : ℝ) / 2 + 1 / 2) / (2 * Gamma ((m : ℝ) / 2 + 1)) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.cast_zero, zero_div, zero_add, pow_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one, Gamma_one, Gamma_one_half_eq,
      Real.mul_self_sqrt Real.pi_pos.le]
  | one =>
    simp only [pow_one, integral_cos, sin_pi_div_two, sin_zero, sub_zero, Nat.cast_one]
    rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by ring, Gamma_one,
      show (1 : ℝ) / 2 + 1 = (1 / 2 : ℝ) + 1 by ring, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    field_simp [(sqrt_pos.mpr Real.pi_pos).ne']
  | more m ih _ =>
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hstep := integral_cos_pow_pi_div_two_step m; rw [ih] at hstep
    have hval : ∫ φ in (0 : ℝ)..(Real.pi / 2), (cos φ) ^ (m + 2) =
        (((m : ℝ) + 1) *
          (Gamma (1 / 2) * Gamma ((m : ℝ) / 2 + 1 / 2) / (2 * Gamma ((m : ℝ) / 2 + 1)))) /
        ((m : ℝ) + 2) :=
      (eq_div_iff hm2).mpr (by linear_combination hstep)
    have hG_num : Gamma (((m + 2 : ℕ) : ℝ) / 2 + 1 / 2) =
        ((m : ℝ) / 2 + 1 / 2) * Gamma ((m : ℝ) / 2 + 1 / 2) := by
      rw [show ((m + 2 : ℕ) : ℝ) / 2 + 1 / 2 = ((m : ℝ) / 2 + 1 / 2) + 1 by push_cast; ring,
        Gamma_add_one (by positivity)]
    have hG_den : Gamma (((m + 2 : ℕ) : ℝ) / 2 + 1) =
        ((m : ℝ) / 2 + 1) * Gamma ((m : ℝ) / 2 + 1) := by
      rw [show ((m + 2 : ℕ) : ℝ) / 2 + 1 = ((m : ℝ) / 2 + 1) + 1 by push_cast; ring,
        Gamma_add_one (by positivity)]
    have hG1 : Gamma ((m : ℝ) / 2 + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
    have hm12 : (m : ℝ) / 2 + 1 ≠ 0 := by positivity
    rw [hval, hG_num, hG_den]
    field_simp [hm2, hG1, hm12]

/-- **Cosine Beta integral (Eq. (12))**: for $n \ge 3$ and $\nu = (n - 3)/2$,
$$\int_0^{\pi/2} \cos^{2\nu}\phi\, d\phi =
  \frac{\Gamma(1/2)\Gamma(\nu + 1/2)}{2\Gamma(\nu + 1)}.$$ -/
theorem integral_rpow_cos_Icc_pi_div_two {n : ℕ} (hn : 3 ≤ n) :
    let ν : ℝ := ((n : ℝ) - 3) / 2; ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.cos φ) ^ (2 * ν) =
      Real.Gamma (1 / 2) * Real.Gamma (ν + 1 / 2) / (2 * Real.Gamma (ν + 1)) := by
  intro ν
  simp_rw [show ∀ φ : ℝ, (cos φ) ^ (2 * ν) = (cos φ) ^ (n - 3) from
    fun φ ↦ rpow_two_mul_nu_eq_pow hn (cos φ)]
  rw [integral_cos_pow_pi_div_two (n - 3)]
  congr 2 <;> [skip; congr 1] <;> (dsimp only [ν]; rw [Nat.cast_sub hn]; push_cast; ring)

private lemma polynomial_hasDerivAt (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun y ↦ p.eval y) (p.derivative.eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simpa only [Pi.add_def, Polynomial.eval_add, Polynomial.derivative_add] using ihp.add ihq
  | monomial n a =>
    have hd : HasDerivAt (fun y : ℝ ↦ a * y ^ n) (a * ((n : ℝ) * x ^ (n - 1))) x :=
      (hasDerivAt_pow n x).const_mul a
    simpa [Polynomial.eval_monomial, Polynomial.derivative_monomial, mul_assoc, mul_left_comm,
      mul_comm] using hd

private lemma chebyshevT_ode_real (k : ℕ) :
    (1 - X ^ 2) * (T ℝ k).derivative.derivative - X * (T ℝ k).derivative +
      C ((k : ℝ) ^ 2) * T ℝ k = 0 := by
  let P : ℝ[X] := (1 - X ^ 2) * (T ℝ k).derivative.derivative -
    X * (T ℝ k).derivative + C ((k : ℝ) ^ 2) * T ℝ k
  have hVanish : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, P.eval (cos θ) = 0 := fun θ _ ↦ by
    have hf1 : ∀ t : ℝ, (T ℝ k).derivative.eval (cos t) * (-sin t) = -sin ((k : ℝ) * t) * (k : ℝ) :=
      fun t ↦ by
        have hd1 : HasDerivAt (fun s ↦ (T ℝ k).eval (cos s))
            ((T ℝ k).derivative.eval (cos t) * -sin t) t :=
          (polynomial_hasDerivAt (T ℝ k) (cos t)).comp t (hasDerivAt_cos t)
        have hd2 : HasDerivAt (fun s ↦ cos ((k : ℝ) * s)) (-sin ((k : ℝ) * t) * (k : ℝ)) t := by
          have := ((hasDerivAt_cos ((k : ℝ) * t)).comp t ((hasDerivAt_id t).const_mul (k : ℝ)))
          simpa [Function.comp_def, mul_one] using this
        exact hd1.unique (hd2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp))
    have hf2 : HasDerivAt (fun t ↦ (T ℝ k).derivative.eval (cos t) * (-sin t))
        ((T ℝ k).derivative.derivative.eval (cos θ) * -sin θ * -sin θ +
          (T ℝ k).derivative.eval (cos θ) * -cos θ) θ :=
      ((polynomial_hasDerivAt (T ℝ k).derivative (cos θ)).comp θ (hasDerivAt_cos θ)).mul
        (hasDerivAt_sin θ).neg
    have hf2' : HasDerivAt (fun t ↦ -sin ((k : ℝ) * t) * (k : ℝ))
        (-cos ((k : ℝ) * θ) * (k : ℝ) * (k : ℝ)) θ := by
      have := (((hasDerivAt_sin ((k : ℝ) * θ)).comp θ
        ((hasDerivAt_id θ).const_mul (k : ℝ))).neg.mul_const (k : ℝ))
      simpa [Function.comp_def, mul_one] using this
    have h2eq := (hf2.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (hf1 t).symm)).unique hf2'
    have hTc : (T ℝ k).eval (cos θ) = cos ((k : ℝ) * θ) := by simp
    rw [← hTc] at h2eq
    dsimp only [P]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination h2eq - (T ℝ k).derivative.derivative.eval (cos θ) * sin_sq θ
  have hInf : (Ioo (0 : ℝ) Real.pi).Infinite := Ioo_infinite Real.pi_pos
  have hSub : Ioo (0 : ℝ) Real.pi ⊆ Icc (0 : ℝ) Real.pi := fun _ h ↦ ⟨h.1.le, h.2.le⟩
  have hImg : (cos '' Ioo (0 : ℝ) Real.pi).Infinite := hInf.image (injOn_cos.mono hSub)
  exact Polynomial.eq_zero_of_infinite_isRoot P
    (hImg.mono fun y hy ↦ by rcases hy with ⟨θ, hθ, rfl⟩; exact hVanish θ hθ)

private lemma normalized_jacobi_neg_half_eq_chebyshevT (k : ℕ) (u : ℝ) :
    (jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) k).eval u /
      (jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) k).eval 1 = (T ℝ k).eval u := by
  have huniq := Polynomial.eq_C_mul_jacobiPoly_of_ode (K := ℝ) (-(1 / 2)) (-(1 / 2)) k
    (fun d _ ↦ by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      linarith [Nat.cast_nonneg (α := ℝ) d])
    (P := T ℝ k) (by simp) (by
      rw [sub_self, map_zero, zero_sub, show -(1 / 2 : ℝ) + -(1 / 2) + 2 = 1 by ring, map_one,
        one_mul, show (k : ℝ) * ((k : ℝ) + -(1 / 2) + -(1 / 2) + 1) = (k : ℝ) ^ 2 by ring]
      linear_combination chebyshevT_ode_real k)
  have hT1 : (T ℝ k).eval 1 = 1 := by simp
  have hev1 := congrArg (Polynomial.eval (1 : ℝ)) huniq
  simp only [Polynomial.eval_mul, Polynomial.eval_C, hT1] at hev1
  have hc_ne : (T ℝ k).coeff k ≠ 0 := by
    have hlc : (T ℝ k).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro hz; have := congrArg (Polynomial.eval (1 : ℝ)) hz; simp at this)
    rwa [Polynomial.leadingCoeff, show (T ℝ (k : ℤ)).natDegree = k by simp] at hlc
  have hJ1_ne : (jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) k).eval 1 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hev1; norm_num at hev1
  have hevu := congrArg (Polynomial.eval u) huniq
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at hevu; rw [hevu]; field_simp [hc_ne, hJ1_ne]
  linear_combination (jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) k).eval u * hev1

private lemma complex_add_I_mul_pow_re_eq_chebyshevT (k : ℕ) (a b : ℝ) :
    (((a : ℂ) + Complex.I * (b : ℂ)) ^ k).re =
      (a ^ 2 + b ^ 2) ^ ((k : ℝ) / 2) * (T ℝ k).eval (a * (a ^ 2 + b ^ 2) ^ (-(1 / 2 : ℝ))) := by
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by nlinarith [sq_nonneg a, sq_nonneg b],
      by nlinarith [sq_nonneg a, sq_nonneg b]⟩
    rcases k with _ | k
    · simp
    · simp only [Complex.ofReal_zero, mul_zero, add_zero, ne_eq, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, not_false_eq_true, zero_pow, Complex.zero_re]
      rw [show (0 : ℝ) ^ 2 + 0 ^ 2 = 0 by norm_num, Real.zero_rpow (by positivity), zero_mul]
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    let r : ℝ := sqrt (a ^ 2 + b ^ 2); have hr : 0 < r := sqrt_pos.mpr hpos
    have hab_r : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
      field_simp [hr.ne']; exact (sq_sqrt hpos.le).symm
    let α : ℝ := arccos (a / r); have hcosα : Real.cos α = a / r := cos_arccos
      (by nlinarith [sq_nonneg (b / r), sq_nonneg (a / r + 1)])
      (by nlinarith [sq_nonneg (b / r), sq_nonneg (a / r - 1)])
    have hsin2 : Real.sin α ^ 2 = (b / r) ^ 2 := by
      have h1 := sin_sq_add_cos_sq α; rw [hcosα] at h1; linarith
    have hexp : ∀ β : ℝ, (((Real.cos β : ℂ) + Complex.I * (Real.sin β : ℂ)) ^ k).re =
        Real.cos ((k : ℝ) * β) := fun β ↦ by
      rw [show (Real.cos β : ℂ) + Complex.I * (Real.sin β : ℂ) =
            Complex.cos β + Complex.sin β * Complex.I by simp; ring,
          Complex.cos_add_sin_I, ← Complex.exp_nat_mul,
          show (k : ℂ) * ((β : ℂ) * Complex.I) = (((k : ℝ) * β : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.exp_ofReal_mul_I_re]
    have hpow_re : (((Real.cos α : ℂ) + Complex.I * ((b / r : ℝ) : ℂ)) ^ k).re =
        Real.cos ((k : ℝ) * α) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin2.symm with hp | hm; · rw [hp]; exact hexp α
      · rw [hm, Complex.ofReal_neg, show (Real.cos α : ℂ) + Complex.I * -(Real.sin α : ℂ) =
              (Real.cos (-α) : ℂ) + Complex.I * (Real.sin (-α) : ℂ) by
                simp [cos_neg, sin_neg], hexp (-α), mul_neg, cos_neg]
    have hfac : (a : ℂ) + Complex.I * (b : ℂ) =
        (r : ℂ) * ((Real.cos α : ℂ) + Complex.I * ((b / r : ℝ) : ℂ)) := by
      rw [hcosα, mul_add, ← Complex.ofReal_mul, ← mul_assoc, mul_comm (r : ℂ) Complex.I, mul_assoc,
        ← Complex.ofReal_mul, mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne']
    have hTcos : (T ℝ k).eval (Real.cos α) = Real.cos ((k : ℝ) * α) := by simp
    rw [hfac, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, hpow_re, ← hTcos, hcosα,
      show r ^ k = (a ^ 2 + b ^ 2) ^ ((k : ℝ) / 2) by
        dsimp only [r]; rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hpos.le]; ring_nf,
      show a * (a ^ 2 + b ^ 2) ^ (-(1 / 2 : ℝ)) = a / r by
        dsimp only [r]; rw [sqrt_eq_rpow, div_eq_mul_inv a, ← rpow_neg hpos.le]]

private lemma continuous_fv_integrand {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (θ : ℝ) :
    Continuous fun φ : ℝ ↦ (cos φ) ^ (2 * (((n : ℝ) - 3) / 2)) *
      (1 - sin θ ^ 2 * cos φ ^ 2) ^ ((k : ℝ) / 2) *
      (T ℝ k).eval (cos θ * (1 - sin θ ^ 2 * cos φ ^ 2) ^ (-(1 / 2 : ℝ))) := by
  have h1 : Continuous fun φ : ℝ ↦ (cos φ) ^ (2 * (((n : ℝ) - 3) / 2)) := by
    simp_rw [rpow_two_mul_nu_eq_pow hn]; fun_prop
  have h2 : Continuous fun φ : ℝ ↦ (1 - sin θ ^ 2 * cos φ ^ 2) ^ ((k : ℝ) / 2) :=
    (continuous_const.sub (continuous_const.mul (continuous_cos.pow 2))).rpow_const
      fun _ ↦ Or.inr (by positivity)
  refine (h1.mul h2).mul ?_
  rcases eq_or_ne (cos θ) 0 with h0 | hne; · simp [h0, continuous_const]
  · have hsin : sin θ ^ 2 = 1 - cos θ ^ 2 := sin_sq θ
    exact (T ℝ k).continuous.comp (continuous_const.mul
      ((continuous_const.sub (continuous_const.mul (continuous_cos.pow 2))).rpow_const
        fun φ ↦ Or.inl (by
          have hposθ : 0 < cos θ ^ 2 := sq_pos_of_ne_zero hne
          have hc1 : cos φ ^ 2 ≤ 1 := cos_sq_le_one φ
          have hc0 : 0 ≤ cos φ ^ 2 := sq_nonneg _
          have hge : cos θ ^ 2 ≤ 1 - sin θ ^ 2 * cos φ ^ 2 := by rw [hsin]; nlinarith
          exact (lt_of_lt_of_le hposθ hge).ne')))

private lemma eval_gegenbauerPoly_div_one_trig_nat (m k : ℕ) (θ : ℝ) :
    let r : ℝ := ((m : ℝ) + 1) / 2
    let z : ℝ → ℂ := fun ψ ↦ (cos θ : ℂ) + Complex.I * (sin θ : ℂ) * (cos ψ : ℂ)
    (∫ ψ in (0 : ℝ)..Real.pi, (z ψ) ^ k * (((sin ψ) ^ m : ℝ) : ℂ)) =
      (((gegenbauerPoly ℝ r k).eval (cos θ) / (gegenbauerPoly ℝ r k).eval 1 : ℝ) : ℂ) *
        ∫ ψ in (0 : ℝ)..Real.pi, (((sin ψ) ^ m : ℝ) : ℂ) := by
  intro r z; have hr : 0 < r := by dsimp only [r]; positivity
  let c (d : ℕ) : ℝ := (gegenbauerPoly ℝ r d).eval (cos θ) / (gegenbauerPoly ℝ r d).eval 1
  let s (d : ℕ) : ℝ → ℂ := fun ψ ↦ (((sin ψ) ^ d : ℝ) : ℂ)
  let J : ℕ → ℂ := fun d ↦ ∫ ψ in (0 : ℝ)..Real.pi, (z ψ) ^ d * s m ψ
  rw [show (∫ ψ in (0 : ℝ)..Real.pi, s m ψ) = J 0 by simp [J]]
  change J k = ((c k : ℝ) : ℂ) * _; induction k using Nat.strongRecOn with
  | ind k ih => match k with
    | 0 => simp [c, J, Polynomial.gegenbauerPoly_zero]
    | 1 =>
      have h1 : c 1 = cos θ := by
        dsimp only [c]; simp [Polynomial.gegenbauerPoly_one]
        field_simp [(by positivity : 2 * r ≠ 0)]
      have hsin_int : (∫ ψ in (0 : ℝ)..Real.pi, (cos ψ : ℂ) * s m ψ) = 0 := by
        have hd : ∀ ψ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt
            (fun t : ℝ ↦ (((sin t) ^ (m + 1) / ((m : ℝ) + 1) : ℝ) : ℂ))
            ((cos ψ : ℂ) * s m ψ) ψ := fun ψ _ ↦ by
          simpa [s, Complex.ofReal_mul] using
            ((((hasDerivAt_sin ψ).pow (m + 1)).div_const ((m : ℝ) + 1)).congr_deriv (by
              have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
              simp only [Nat.add_sub_cancel]; push_cast; field_simp [hm1])
              : HasDerivAt (fun t : ℝ ↦ (sin t) ^ (m + 1) / ((m : ℝ) + 1))
                (cos ψ * (sin ψ) ^ m) ψ).ofReal_comp
        simpa [s, zero_pow (Nat.succ_ne_zero m)] using
          intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((show Continuous _ by fun_prop).intervalIntegrable 0 Real.pi)
      rw [h1]; dsimp only [J, z]; simp only [pow_one, pow_zero, one_mul]
      rw [show (fun ψ : ℝ ↦ ((cos θ : ℂ) + Complex.I * (sin θ : ℂ) * (cos ψ : ℂ)) * s m ψ) =
            fun ψ : ℝ ↦ (cos θ : ℂ) * s m ψ + Complex.I * (sin θ : ℂ) * ((cos ψ : ℂ) * s m ψ) by
              ext ψ; ring,
        intervalIntegral.integral_add ((show Continuous _ by fun_prop).intervalIntegrable _ _)
          ((show Continuous _ by fun_prop).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hsin_int, mul_zero, add_zero]
    | j + 2 =>
      let H : ℝ → ℂ := fun ψ ↦ -Complex.I * (sin θ : ℂ) * (z ψ) ^ (j + 1) * s (m + 1) ψ
      let G : ℝ → ℂ := fun ψ ↦ (-((j + m + 2 : ℕ) : ℂ) * (z ψ) ^ (j + 2) +
        ((2 * j + m + 3 : ℕ) : ℂ) * (cos θ : ℂ) * (z ψ) ^ (j + 1) -
        ((j + 1 : ℕ) : ℂ) * (z ψ) ^ j) * s m ψ
      have hz_deriv : ∀ ψ : ℝ, HasDerivAt z (-Complex.I * (sin θ : ℂ) * (sin ψ : ℂ)) ψ :=
        fun ψ ↦ (((by simpa using (hasDerivAt_cos ψ).ofReal_comp :
          HasDerivAt (fun t : ℝ ↦ ((cos t : ℝ) : ℂ)) (-(sin ψ : ℂ)) ψ).const_mul
          (Complex.I * (sin θ : ℂ))).const_add (cos θ : ℂ)).congr_deriv (by ring)
      have hH_deriv : ∀ ψ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt H (G ψ) ψ := fun ψ _ ↦ by
        have h2 : HasDerivAt (fun t : ℝ ↦ s (m + 1) t)
            (((m + 1 : ℕ) : ℂ) * s m ψ * (cos ψ : ℂ)) ψ := by
          simpa [s, Complex.ofReal_mul, Complex.ofReal_natCast] using
            (((hasDerivAt_sin ψ).pow (m + 1)).congr_deriv
              (by simp only [Nat.add_sub_cancel]) :
              HasDerivAt (fun t : ℝ ↦ (sin t) ^ (m + 1))
                (((m + 1 : ℕ) : ℝ) * (sin ψ) ^ m * cos ψ) ψ).ofReal_comp
        refine (((((hz_deriv ψ).pow (j + 1)).const_mul (-Complex.I * (sin θ : ℂ))).mul
          h2).congr_deriv ?_)
        dsimp only [G, s]; simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one]
        have htrig1 : -(sin θ : ℂ) ^ 2 * (sin ψ : ℂ) ^ 2 =
            -(z ψ) ^ 2 + 2 * (cos θ : ℂ) * (z ψ) - 1 := by
          have hsc : (cos ψ : ℂ) ^ 2 + (sin ψ : ℂ) ^ 2 = 1 := by exact_mod_cast cos_sq_add_sin_sq ψ
          have hscθ : (cos θ : ℂ) ^ 2 + (sin θ : ℂ) ^ 2 = 1 := by exact_mod_cast cos_sq_add_sin_sq θ
          dsimp only [z]; linear_combination -(sin θ : ℂ) ^ 2 * hsc - hscθ +
            (sin θ : ℂ) ^ 2 * (cos ψ : ℂ) ^ 2 * Complex.I_sq
        have hterm1 : (-Complex.I * (sin θ : ℂ)) * (((j : ℂ) + 1) * (z ψ) ^ j *
              (-Complex.I * (sin θ : ℂ) * (sin ψ : ℂ))) * (((sin ψ) ^ (m + 1) : ℝ) : ℂ) =
            ((j : ℂ) + 1) * (z ψ) ^ j * (((sin ψ) ^ m : ℝ) : ℂ) *
              (-(z ψ) ^ 2 + 2 * (cos θ : ℂ) * (z ψ) - 1) := by
          rw [← htrig1, show (-Complex.I * (sin θ : ℂ)) * (((j : ℂ) + 1) * (z ψ) ^ j *
                (-Complex.I * (sin θ : ℂ) * (sin ψ : ℂ))) * (((sin ψ) ^ (m + 1) : ℝ) : ℂ) =
              ((j : ℂ) + 1) * (z ψ) ^ j * (Complex.I ^ 2 * (sin θ : ℂ) ^ 2) *
                ((((sin ψ) ^ (m + 1) : ℝ) : ℂ) * (sin ψ : ℂ)) by ring,
            Complex.I_sq, show (((sin ψ) ^ (m + 1) : ℝ) : ℂ) * (sin ψ : ℂ) =
              (((sin ψ) ^ m : ℝ) : ℂ) * (sin ψ : ℂ) ^ 2 by rw [pow_succ, Complex.ofReal_mul]; ring]
          ring
        have hterm2 : (-Complex.I * (sin θ : ℂ)) * (z ^ (j + 1)) ψ *
              (((m : ℂ) + 1) * (((sin ψ) ^ m : ℝ) : ℂ) * (cos ψ : ℂ)) =
            ((m : ℂ) + 1) * (z ψ) ^ (j + 1) * (((sin ψ) ^ m : ℝ) : ℂ) * ((cos θ : ℂ) - z ψ) := by
          rw [← (show -Complex.I * (sin θ : ℂ) * (cos ψ : ℂ) = (cos θ : ℂ) - z ψ by
            dsimp only [z]; ring)]
          change (-Complex.I * (sin θ : ℂ)) * (z ψ) ^ (j + 1) * _ = _; ring
        rw [hterm1, hterm2, show (z ψ) ^ (j + 2) = (z ψ) ^ j * (z ψ) ^ 2 by ring,
          show (z ψ) ^ (j + 1) = (z ψ) ^ j * z ψ by ring]; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
        ((show Continuous G by fun_prop).intervalIntegrable 0 Real.pi)
      have hInt_d : ∀ d : ℕ, IntervalIntegrable (fun ψ : ℝ ↦ (z ψ) ^ d * s m ψ) volume 0 Real.pi :=
        fun d ↦ (show Continuous fun ψ : ℝ ↦ (z ψ) ^ d * s m ψ by fun_prop).intervalIntegrable
          0 Real.pi
      rw [show H Real.pi - H 0 = 0 by simp [H, s, zero_pow (Nat.succ_ne_zero m)],
          show G = fun ψ : ℝ ↦ (-((j + m + 2 : ℕ) : ℂ)) * ((z ψ) ^ (j + 2) * s m ψ) +
            (((2 * j + m + 3 : ℕ) : ℂ) * (cos θ : ℂ)) * ((z ψ) ^ (j + 1) * s m ψ) -
            ((j + 1 : ℕ) : ℂ) * ((z ψ) ^ j * s m ψ) by ext ψ; dsimp only [G]; ring,
        intervalIntegral.integral_sub (((hInt_d (j + 2)).const_mul _).add
          ((hInt_d (j + 1)).const_mul _)) ((hInt_d j).const_mul _),
        intervalIntegral.integral_add ((hInt_d (j + 2)).const_mul _) ((hInt_d (j + 1)).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hftc
      have hftc' : -((j + m + 2 : ℕ) : ℂ) * J (j + 2) +
          ((2 * j + m + 3 : ℕ) : ℂ) * (cos θ : ℂ) * J (j + 1) - ((j + 1 : ℕ) : ℂ) * J j = 0 := hftc
      rw [ih (j + 1) (by omega), ih j (by omega)] at hftc'
      have hc1_pos := Polynomial.eval_one_gegenbauerPoly_pos hr (j + 1)
      have hch2 : ((j : ℝ) + 2) * Ring.choose ((j : ℝ) + 2 * r + 1) (j + 2) =
          ((j : ℝ) + 2 * r + 1) * Ring.choose ((j : ℝ) + 2 * r) (j + 1) := by
        simpa [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_add,
          Nat.cast_one, add_sub_assoc] using
          Ring.choose_smul_choose ((j : ℝ) + 2 * r + 1) (show 1 ≤ j + 2 by omega)
      have hch1 : ((j : ℝ) + 1) * Ring.choose ((j : ℝ) + 2 * r) (j + 1) =
          ((j : ℝ) + 2 * r) * Ring.choose ((j : ℝ) + 2 * r - 1) j := by
        simpa [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_add,
          Nat.cast_one, add_sub_assoc] using
          Ring.choose_smul_choose ((j : ℝ) + 2 * r) (show 1 ≤ j + 1 by omega)
      have hev_j2 : (gegenbauerPoly ℝ r (j + 2)).eval 1 =
          Ring.choose ((j : ℝ) + 2 * r + 1) (j + 2) := by
        rw [Polynomial.eval_one_gegenbauerPoly]; congr 1; push_cast; ring
      have hev_j1 : (gegenbauerPoly ℝ r (j + 1)).eval 1 =
          Ring.choose ((j : ℝ) + 2 * r) (j + 1) := by
        rw [Polynomial.eval_one_gegenbauerPoly]; congr 1; push_cast; ring
      have hev_j0 : (gegenbauerPoly ℝ r j).eval 1 = Ring.choose ((j : ℝ) + 2 * r - 1) j :=
        Polynomial.eval_one_gegenbauerPoly ℝ r j
      have hrec_div : ((j : ℝ) + 1 + 2 * r) * c (j + 2) =
          2 * ((j : ℝ) + 1 + r) * cos θ * c (j + 1) - ((j : ℝ) + 1) * c j := by
        dsimp only [c]; rw [hev_j2, hev_j1, hev_j0]
        have hc2_ne : Ring.choose ((j : ℝ) + 2 * r + 1) (j + 2) ≠ 0 := fun h0 ↦ by
          rw [h0, mul_zero] at hch2; have : 0 < ((j : ℝ) + 2 * r + 1) *
            (gegenbauerPoly ℝ r (j + 1)).eval 1 := mul_pos (by positivity) hc1_pos
          rw [hev_j1] at this; linarith
        have hc0_ne : Ring.choose ((j : ℝ) + 2 * r - 1) j ≠ 0 := fun h0 ↦ by
          rw [h0, mul_zero] at hch1; have : 0 < ((j : ℝ) + 1) *
            (gegenbauerPoly ℝ r (j + 1)).eval 1 := mul_pos (by positivity) hc1_pos
          rw [hev_j1] at this; linarith
        field_simp [hc2_ne, hev_j1 ▸ hc1_pos.ne', hc0_ne]
        linear_combination (Ring.choose ((j : ℝ) + 2 * r + 1) (j + 2)) *
          (Ring.choose ((j : ℝ) + 2 * r - 1) j) * (-Polynomial.eval_gegenbauerPoly_recurrence
            ℝ r j (cos θ)) -
          (gegenbauerPoly ℝ r (j + 2)).eval (cos θ) * (Ring.choose ((j : ℝ) + 2 * r - 1) j) * hch2 +
          (Ring.choose ((j : ℝ) + 2 * r + 1) (j + 2)) * (gegenbauerPoly ℝ r j).eval (cos θ) * hch1
      have hrec_c : (((j + m + 2 : ℕ) : ℂ)) * (c (j + 2) : ℂ) =
          ((2 * j + m + 3 : ℕ) : ℂ) * (cos θ : ℂ) * (c (j + 1) : ℂ) -
            ((j + 1 : ℕ) : ℂ) * (c j : ℂ) := by
        exact_mod_cast (show ((j + m + 2 : ℕ) : ℝ) * c (j + 2) =
            ((2 * j + m + 3 : ℕ) : ℝ) * cos θ * c (j + 1) - ((j + 1 : ℕ) : ℝ) * c j by
          rw [show ((j + m + 2 : ℕ) : ℝ) = (j : ℝ) + 1 + 2 * r by dsimp only [r]; push_cast; ring,
            show ((2 * j + m + 3 : ℕ) : ℝ) = 2 * ((j : ℝ) + 1 + r) by
              dsimp only [r]; push_cast; ring,
            Nat.cast_add, Nat.cast_one]
          exact hrec_div)
      exact sub_eq_zero.mp (mul_left_cancel₀
        (by exact_mod_cast Nat.succ_ne_zero (j + m + 1) : ((j + m + 2 : ℕ) : ℂ) ≠ 0)
        (by linear_combination -hftc' - hrec_c * J 0))

/-- **Feldheim–Vilenkin integral representation (Eq. (10))**: for $n \ge 3$, $\nu = (n - 3)/2$,
$k \in \mathbb{N}$, and $\theta \in \mathbb{R}$,
$$P_k^{(\nu, \nu)}(\cos\theta) = \frac{2\Gamma(\nu+1)}{\Gamma(1/2)\Gamma(\nu+1/2)}
  \int_0^{\pi/2} \cos^{2\nu}\phi\, (1 - \sin^2\theta \cos^2\phi)^{k/2}\,
  P_k^{(-1/2, -1/2)}\bigl(\cos\theta (1 - \sin^2\theta \cos^2\phi)^{-1/2}\bigr)\, d\phi.$$ -/
theorem feldheim_vilenkin_integral_rep {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (θ : ℝ) :
    let ν : ℝ := ((n : ℝ) - 3) / 2; (Polynomial.sphericalGegenbauerPoly ℝ n k).eval (Real.cos θ) =
      (2 * Real.Gamma (ν + 1) / (Real.Gamma (1 / 2) * Real.Gamma (ν + 1 / 2))) *
        ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.cos φ) ^ (2 * ν) *
            (1 - Real.sin θ ^ 2 * Real.cos φ ^ 2) ^ ((k : ℝ) / 2) *
            ((Polynomial.jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) k).eval
              (Real.cos θ * (1 - Real.sin θ ^ 2 * Real.cos φ ^ 2) ^ (-(1 / 2 : ℝ))) /
             (Polynomial.jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) k).eval 1) := by
  intro ν; have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have htrig := congrArg Complex.re (eval_gegenbauerPoly_div_one_trig_nat (n - 3) k θ)
  dsimp only at htrig; rw [Complex.re_ofReal_mul,
    show (((n - 3 : ℕ) : ℝ) + 1) / 2 = ((n : ℝ) - 2) / 2 by rw [Nat.cast_sub hn]; push_cast; ring]
    at htrig
  let z : ℝ → ℂ := fun ψ ↦ (cos θ : ℂ) + Complex.I * (sin θ : ℂ) * (cos ψ : ℂ)
  let F : ℝ → ℝ := fun φ ↦ (cos φ) ^ (2 * ν) * (1 - sin θ ^ 2 * cos φ ^ 2) ^ ((k : ℝ) / 2) *
    (T ℝ k).eval (cos θ * (1 - sin θ ^ 2 * cos φ ^ 2) ^ (-(1 / 2 : ℝ)))
  have hcomm1 := Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
    ((show Continuous fun ψ : ℝ ↦ (z ψ) ^ k * (((sin ψ) ^ (n - 3) : ℝ) : ℂ) by
      fun_prop).intervalIntegrable 0 Real.pi)
  have hcomm0 := Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
    ((show Continuous fun ψ : ℝ ↦ (((sin ψ) ^ (n - 3) : ℝ) : ℂ) by
      fun_prop).intervalIntegrable 0 Real.pi)
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hcomm1 hcomm0
  rw [← hcomm1, ← hcomm0] at htrig
  have hsplit_even : ∀ H : ℝ → ℝ, Continuous H → (∀ x, H (-x) = H x) →
      (∫ ψ in (0 : ℝ)..Real.pi, H (Real.pi / 2 - ψ)) = 2 * ∫ φ in (0 : ℝ)..(Real.pi / 2), H φ :=
    fun H hH hEven ↦ by
      have hHc : Continuous fun ψ : ℝ ↦ H (Real.pi / 2 - ψ) :=
        hH.comp (continuous_const.sub continuous_id)
      have h1 : (∫ ψ in (0 : ℝ)..(Real.pi / 2), H (Real.pi / 2 - ψ)) =
          ∫ φ in (0 : ℝ)..(Real.pi / 2), H φ := by
        rw [intervalIntegral.integral_comp_sub_left H (Real.pi / 2), sub_zero, sub_self]
      have h2 : (∫ ψ in (Real.pi / 2)..Real.pi, H (Real.pi / 2 - ψ)) =
          ∫ φ in (0 : ℝ)..(Real.pi / 2), H φ := by
        rw [intervalIntegral.integral_comp_sub_left H (Real.pi / 2), sub_self,
          show Real.pi / 2 - Real.pi = -(Real.pi / 2) by ring,
          intervalIntegral.integral_congr (fun φ _ ↦ by dsimp only; exact (hEven φ).symm :
            EqOn H (fun φ ↦ H (-φ)) (uIcc (-(Real.pi / 2)) 0)),
          intervalIntegral.integral_comp_neg (f := H), neg_zero, neg_neg]
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hHc.intervalIntegrable 0 (Real.pi / 2)) (hHc.intervalIntegrable (Real.pi / 2) Real.pi),
        h1, h2, two_mul]
  rw [show (fun ψ : ℝ ↦ ((z ψ) ^ k * (((sin ψ) ^ (n - 3) : ℝ) : ℂ)).re) =
        fun ψ ↦ F (Real.pi / 2 - ψ) by
      ext ψ; dsimp only [z, F, ν]
      rw [Complex.re_mul_ofReal, rpow_two_mul_nu_eq_pow hn,
        show (cos θ : ℂ) + Complex.I * (sin θ : ℂ) * (cos ψ : ℂ) =
          (cos θ : ℂ) + Complex.I * ((sin θ * cos ψ : ℝ) : ℂ) by rw [Complex.ofReal_mul]; ring,
        complex_add_I_mul_pow_re_eq_chebyshevT, cos_pi_div_two_sub,
        show cos θ ^ 2 + (sin θ * cos ψ) ^ 2 = 1 - sin θ ^ 2 * sin ψ ^ 2 by
          have h1 := cos_sq_add_sin_sq θ; have h2 := cos_sq_add_sin_sq ψ
          linear_combination h1 + sin θ ^ 2 * h2]; ring,
    hsplit_even F (continuous_fv_integrand hn k θ) (fun x ↦ by dsimp only [F]; rw [cos_neg]),
    show (fun ψ : ℝ ↦ (sin ψ) ^ (n - 3)) = fun ψ : ℝ ↦ (cos (Real.pi / 2 - ψ)) ^ (n - 3) by
      ext ψ; rw [cos_pi_div_two_sub],
    hsplit_even (fun φ : ℝ ↦ (cos φ) ^ (n - 3)) (continuous_cos.pow _)
      (fun x ↦ by rw [cos_neg]),
    show (fun φ : ℝ ↦ (cos φ) ^ (n - 3)) = fun φ : ℝ ↦ (cos φ) ^ (2 * ν) by
      ext φ; exact (rpow_two_mul_nu_eq_pow hn _).symm,
    integral_rpow_cos_Icc_pi_div_two hn] at htrig
  have hcongr : (∫ φ in (0 : ℝ)..(Real.pi / 2), F φ) =
      ∫ φ in (0 : ℝ)..(Real.pi / 2), (cos φ) ^ (2 * ν) *
        (1 - sin θ ^ 2 * cos φ ^ 2) ^ ((k : ℝ) / 2) *
        ((jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) k).eval
          (cos θ * (1 - sin θ ^ 2 * cos φ ^ 2) ^ (-(1 / 2 : ℝ))) /
         (jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) k).eval 1) :=
    intervalIntegral.integral_congr fun φ _ ↦ by
      dsimp only [F]; rw [← normalized_jacobi_neg_half_eq_chebyshevT]
  rw [hcongr] at htrig
  have htrig' : (∫ φ in (0 : ℝ)..(Real.pi / 2), (cos φ) ^ (2 * ν) *
        (1 - sin θ ^ 2 * cos φ ^ 2) ^ ((k : ℝ) / 2) *
        ((jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) k).eval
          (cos θ * (1 - sin θ ^ 2 * cos φ ^ 2) ^ (-(1 / 2 : ℝ))) /
         (jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) k).eval 1)) =
      ((gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k).eval (cos θ) /
        (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k).eval 1) *
      (Gamma (1 / 2) * Gamma (((n : ℝ) - 3) / 2 + 1 / 2) /
        (2 * Gamma (((n : ℝ) - 3) / 2 + 1))) :=
    mul_left_cancel₀ (two_ne_zero (α := ℝ)) (by linear_combination htrig)
  rw [Polynomial.sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ hn k,
    Polynomial.eval_mul, Polynomial.eval_C, inv_mul_eq_div, htrig']
  have hG0 : Gamma (1 / 2) ≠ 0 := (Gamma_pos_of_pos (by norm_num)).ne'
  have hG1 : Gamma (ν + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by dsimp only [ν]; linarith)).ne'
  have hG2 : Gamma (ν + 1) ≠ 0 := (Gamma_pos_of_pos (by dsimp only [ν]; linarith)).ne'
  dsimp only [ν] at hG1 hG2 ⊢; field_simp [hG0, hG1, hG2]

private lemma feldheim_vilenkin_le_integral_pow {n : ℕ} (hn : 3 ≤ n) {k m : ℕ} (hm : 2 * m ≤ k)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let ν : ℝ := ((n : ℝ) - 3) / 2; (sphericalGegenbauerPoly ℝ n k).eval t ≤
      (2 * Gamma (ν + 1) / (Gamma (1 / 2) * Gamma (ν + 1 / 2))) *
        ∫ φ in (0 : ℝ)..(Real.pi / 2), (cos φ) ^ (2 * ν) * (1 - (1 - t ^ 2) * cos φ ^ 2) ^ m := by
  intro ν; have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let θ : ℝ := arccos t; have hcosθ : cos θ = t := cos_arccos (by linarith [ht.1]) ht.2
  have hrep := feldheim_vilenkin_integral_rep hn k θ; dsimp only at hrep; rw [hcosθ] at hrep
  have hc_pos : 0 < 2 * Gamma (ν + 1) / (Gamma (1 / 2) * Gamma (ν + 1 / 2)) :=
    div_pos (mul_pos two_pos (Gamma_pos_of_pos (by dsimp only [ν]; linarith)))
      (mul_pos (Gamma_pos_of_pos (by norm_num)) (Gamma_pos_of_pos (by dsimp only [ν]; linarith)))
  have h2nu_pt : ∀ φ : ℝ, (cos φ) ^ (2 * ν) = (cos φ) ^ (n - 3) :=
    fun φ ↦ rpow_two_mul_nu_eq_pow hn (cos φ)
  rw [hrep]; refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (μ := volume)
    (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    (by simpa only [hcosθ, normalized_jacobi_neg_half_eq_chebyshevT] using
      (continuous_fv_integrand hn k θ).intervalIntegrable 0 (Real.pi / 2))
    (((by simp_rw [h2nu_pt]; fun_prop : Continuous fun φ : ℝ ↦ (cos φ) ^ (2 * ν)).mul
      ((continuous_const.sub (continuous_const.mul (continuous_cos.pow 2))).pow
        m)).intervalIntegrable _ _) fun φ hφ ↦ ?_) hc_pos.le
  dsimp only [ν]; have hcosφ_pow : 0 ≤ (cos φ) ^ (2 * ν) := by
    rw [h2nu_pt]; exact pow_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩) _
  set B : ℝ := 1 - sin θ ^ 2 * cos φ ^ 2
  have hB_eq : B = 1 - (1 - t ^ 2) * cos φ ^ 2 := by dsimp only [B]; rw [sin_sq, hcosθ]
  have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hB_nn : 0 ≤ B := by rw [hB_eq]; nlinarith [cos_sq_le_one φ, sq_nonneg (cos φ)]
  have hB_le1 : B ≤ 1 := by rw [hB_eq]; linarith [mul_nonneg h1t2 (sq_nonneg (cos φ))]
  have hk_ge : ((m : ℝ)) ≤ (k : ℝ) / 2 := by
    have : (2 * m : ℝ) ≤ k := by exact_mod_cast hm
    linarith
  have hB_rpow : B ^ ((k : ℝ) / 2) ≤ B ^ m :=
    (rpow_le_rpow_of_exponent_ge' hB_nn hB_le1 (Nat.cast_nonneg m) hk_ge).trans_eq
      (rpow_natCast B m)
  have hu_bound : -1 ≤ t * B ^ (-(1 / 2 : ℝ)) ∧ t * B ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rcases eq_or_lt_of_le hB_nn with hB0 | hBpos
    · rw [← hB0, zero_rpow (by norm_num), mul_zero]; exact ⟨by norm_num, by norm_num⟩
    · have hB_ge_t2 : t ^ 2 ≤ B := by
        rw [hB_eq]; linarith [mul_le_mul_of_nonneg_left (cos_sq_le_one φ) h1t2]
      have hu_sq : (t * B ^ (-(1 / 2 : ℝ))) ^ 2 ≤ 1 := by
        rw [mul_pow, ← rpow_natCast (B ^ (-(1 / 2 : ℝ))) 2, ← rpow_mul hB_nn,
          show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, rpow_neg_one]
        exact (mul_le_mul_of_nonneg_right hB_ge_t2 (inv_nonneg.mpr hB_nn)).trans_eq
          (mul_inv_cancel₀ hBpos.ne')
      exact abs_le_of_sq_le_sq' (by simpa using hu_sq) zero_le_one
  have hT_le : (jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) k).eval (t * B ^ (-(1 / 2 : ℝ))) /
      (jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) k).eval 1 ≤ 1 := by
    rw [normalized_jacobi_neg_half_eq_chebyshevT, ← cos_arccos hu_bound.1 hu_bound.2]
    have hTc : (T ℝ k).eval (cos (arccos (t * B ^ (-(1 / 2 : ℝ))))) =
        cos ((k : ℝ) * arccos (t * B ^ (-(1 / 2 : ℝ)))) := by simp
    rw [hTc]; exact cos_le_one _
  rw [mul_assoc ((cos φ) ^ (2 * ν)), ← hB_eq]; exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (rpow_nonneg hB_nn _) hT_le).trans hB_rpow) hcosφ_pow

/-- **Degree-2 upper bound (Eq. (11))**: for $n \ge 3$, $\nu = (n - 3)/2$, $k \ge 2$,
and $t \in [0, 1]$,
$$P_k^{(\nu, \nu)}(t) \le \frac{2\nu + 1}{2(\nu + 1)} t^2 + \frac{1}{2(\nu + 1)}.$$ -/
theorem sphericalGegenbauerPoly_le_upper_bound {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : 2 ≤ k)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let ν : ℝ := ((n : ℝ) - 3) / 2; (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t ≤
      ((2 * ν + 1) / (2 * (ν + 1))) * t ^ 2 + 1 / (2 * (ν + 1)) := by
  intro ν; have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hbase := feldheim_vilenkin_le_integral_pow hn (m := 1) (by omega) ht; dsimp only at hbase
  have h2nu : ∀ φ : ℝ, (cos φ) ^ (2 * ν) = (cos φ) ^ (n - 3) :=
    fun φ ↦ rpow_two_mul_nu_eq_pow hn (cos φ)
  have h2nu1 : ∀ φ : ℝ, (cos φ) ^ (2 * (ν + 1)) = (cos φ) ^ (n - 1) := fun φ ↦ by
    rw [show 2 * (ν + 1) = ((n - 1 : ℕ) : ℝ) by
      dsimp only [ν]; rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring, rpow_natCast]
  have hval0 := integral_rpow_cos_Icc_pi_div_two hn
  have hval1 := integral_rpow_cos_Icc_pi_div_two (show 3 ≤ n + 2 by omega)
  dsimp only at hval0 hval1
  rw [show (((n + 2 : ℕ) : ℝ) - 3) / 2 = ν + 1 by dsimp only [ν]; push_cast; ring] at hval1
  have hi0 : IntervalIntegrable (fun φ : ℝ ↦ (cos φ) ^ (2 * ν)) volume 0 (Real.pi / 2) := by
    simp_rw [h2nu]; exact (continuous_cos.pow _).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun φ : ℝ ↦ (cos φ) ^ (2 * (ν + 1))) volume 0 (Real.pi / 2) := by
    simp_rw [h2nu1]; exact (continuous_cos.pow _).intervalIntegrable _ _
  rw [show (fun ψ : ℝ ↦ (cos ψ) ^ (2 * ν) * (1 - (1 - t ^ 2) * cos ψ ^ 2) ^ 1) =
        fun ψ : ℝ ↦ (cos ψ) ^ (2 * ν) - (1 - t ^ 2) * (cos ψ) ^ (2 * (ν + 1)) by
          ext ψ; rw [pow_one, h2nu, h2nu1, show n - 1 = (n - 3) + 2 by omega, pow_add]; ring,
    intervalIntegral.integral_sub hi0 (hi1.const_mul _), intervalIntegral.integral_const_mul,
    hval0, hval1, show ν + 1 + 1 / 2 = (ν + 1 / 2) + 1 by ring,
    Gamma_add_one (by dsimp only [ν]; linarith : ν + 1 / 2 ≠ 0),
    Gamma_add_one (by dsimp only [ν]; linarith : ν + 1 ≠ 0)] at hbase
  dsimp only [ν] at hbase ⊢; have hG0 : Gamma (1 / 2) ≠ 0 := (Gamma_pos_of_pos (by norm_num)).ne'
  have hG1 : Gamma (((n : ℝ) - 3) / 2 + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Gamma (((n : ℝ) - 3) / 2 + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  refine hbase.trans_eq ?_; field_simp [hG0, hG1, hG2, (by linarith : ((n : ℝ) - 3) / 2 + 1 ≠ 0)]
  ring

/-- Near-$1$ domination of higher-degree spherical Gegenbauer polynomials: for every $n \ge 3$,
there exists $\delta \in (0, 1]$ such that $P_k^{(\nu, \nu)}(t) \le t$ for all $k \ge 2$ and all
$t \in [1 - \delta, 1]$. -/
theorem exists_delta_sphericalGegenbauerPoly_le_self {n : ℕ} (hn : 3 ≤ n) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ {k : ℕ}, 2 ≤ k → ∀ {t : ℝ}, t ∈ Icc (1 - δ) 1 →
      (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t ≤ t := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun {k} hk {t} ht ↦ ?_⟩
    rcases eq_or_lt_of_le hk with rfl | hk3
    · rw [Polynomial.sphericalGegenbauerPoly_three_two]; simp; nlinarith [ht.1, ht.2]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk3) with hk_eq | hk4
      · subst hk_eq
        have h33 : sphericalGegenbauerPoly ℝ 3 3 = C (5 / 2 : ℝ) * X ^ 3 - C (3 / 2 : ℝ) * X := by
          rw [Polynomial.sphericalGegenbauerPoly_add_two (K := ℝ) 3 1,
            Polynomial.sphericalGegenbauerPoly_three_two, Polynomial.sphericalGegenbauerPoly_one]
          ext i; simp only [Nat.cast_one, Nat.cast_ofNat, mul_assoc, Polynomial.coeff_sub,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X]; rcases i with _ | _ | _ | _ | i <;> simp <;> norm_num
        rw [h33]; simp; nlinarith [ht.1, ht.2, sq_nonneg t]
      · have hbase := feldheim_vilenkin_le_integral_pow (n := 3) (k := k) (m := 2) (by norm_num)
          (by omega) ⟨by linarith [ht.1], ht.2⟩
        dsimp only at hbase; rw [show (((3 : ℕ) : ℝ) - 3) / 2 = 0 by norm_num] at hbase
        have hcos2 : ∫ φ in (0 : ℝ)..(Real.pi / 2), cos φ ^ 2 = Real.pi / 4 := by
          have h := integral_cos_pow_pi_div_two 2
          simp only [Nat.cast_ofNat, Gamma_one_half_eq] at h
          rw [show (2 : ℝ) / 2 + 1 / 2 = (1 / 2 : ℝ) + 1 by ring, Gamma_add_one (by norm_num),
            Gamma_one_half_eq, show (2 : ℝ) / 2 + 1 = 2 by ring, Gamma_two] at h
          rw [h]; nlinarith [sq_sqrt Real.pi_pos.le]
        have hcos4 : ∫ φ in (0 : ℝ)..(Real.pi / 2), cos φ ^ 4 = 3 * Real.pi / 16 := by
          have hstep := integral_cos_pow_pi_div_two_step 2
          simp only [Nat.cast_ofNat] at hstep; rw [hcos2] at hstep; linarith
        have hic : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (Real.pi / 2) :=
          continuous_const.intervalIntegrable (μ := volume) 0 (Real.pi / 2)
        have hi2 : IntervalIntegrable (fun φ : ℝ ↦ cos φ ^ 2) volume 0 (Real.pi / 2) :=
          (continuous_cos.pow 2).intervalIntegrable (μ := volume) 0 (Real.pi / 2)
        have hi4 : IntervalIntegrable (fun φ : ℝ ↦ cos φ ^ 4) volume 0 (Real.pi / 2) :=
          (continuous_cos.pow 4).intervalIntegrable (μ := volume) 0 (Real.pi / 2)
        have hpref : 2 * Gamma ((0 : ℝ) + 1) / (Gamma (1 / 2) * Gamma ((0 : ℝ) + 1 / 2)) =
            2 / Real.pi := by
          rw [zero_add, zero_add, Gamma_one, Gamma_one_half_eq, mul_one, ← sq,
            sq_sqrt Real.pi_pos.le]
        have hint : (∫ φ in (0 : ℝ)..(Real.pi / 2), (cos φ) ^ (2 * (0 : ℝ)) *
              (1 - (1 - t ^ 2) * cos φ ^ 2) ^ 2) =
            Real.pi / 2 - 2 * (1 - t ^ 2) * (Real.pi / 4) +
              (1 - t ^ 2) ^ 2 * (3 * Real.pi / 16) := by
          rw [show (fun φ : ℝ ↦ (cos φ) ^ (2 * (0 : ℝ)) * (1 - (1 - t ^ 2) * cos φ ^ 2) ^ 2) =
                fun φ : ℝ ↦ 1 - 2 * (1 - t ^ 2) * cos φ ^ 2 + (1 - t ^ 2) ^ 2 * cos φ ^ 4 by
                  ext φ; simp; ring,
            intervalIntegral.integral_add (hic.sub (hi2.const_mul _)) (hi4.const_mul _),
            intervalIntegral.integral_sub hic (hi2.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, hcos2, hcos4]
        rw [hpref, hint] at hbase
        have h4 : (sphericalGegenbauerPoly ℝ 3 k).eval t ≤ t ^ 2 + 3 * (1 - t ^ 2) ^ 2 / 8 := by
          refine hbase.trans_eq ?_; field_simp [Real.pi_ne_zero]; ring
        have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have hpoly : 0 ≤ 3 * t ^ 3 + 3 * t ^ 2 + 5 * t - 3 := by
          nlinarith [sq_nonneg (t - 1 / 2), ht.1]
        have hdiff : 8 * (t - (t ^ 2 + 3 * (1 - t ^ 2) ^ 2 / 8)) =
            (1 - t) * (3 * t ^ 3 + 3 * t ^ 2 + 5 * t - 3) := by ring
        have hprod := mul_nonneg h1mt hpoly
        linarith
  · have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    let δ : ℝ := ((n : ℝ) - 3) / ((n : ℝ) - 2); refine ⟨δ, ⟨div_pos (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩, fun {k} hk {t} ht ↦ ?_⟩
    have h1 : 1 - δ = 1 / ((n : ℝ) - 2) := by
      dsimp only [δ]; field_simp [(by linarith : (n : ℝ) - 2 ≠ 0)]; ring
    have hub := sphericalGegenbauerPoly_le_upper_bound hn hk
      ⟨by have : 0 ≤ 1 / ((n : ℝ) - 2) := div_nonneg zero_le_one (by linarith); linarith [ht.1],
       ht.2⟩
    dsimp only at hub; set ν : ℝ := ((n : ℝ) - 3) / 2
    have hnu1 : 0 < 2 * (ν + 1) := by dsimp only [ν]; linarith
    have ht_low : 1 / (2 * ν + 1) ≤ t := by
      rw [show 2 * ν + 1 = (n : ℝ) - 2 by dsimp only [ν]; ring, ← h1]; exact ht.1
    have hquad : ((2 * ν + 1) / (2 * (ν + 1))) * t ^ 2 + 1 / (2 * (ν + 1)) ≤ t := by
      rw [div_mul_eq_mul_div, ← add_div, div_le_iff₀ hnu1]
      have hmul := (div_le_iff₀ (by dsimp only [ν]; linarith : 0 < 2 * ν + 1)).mp ht_low
      have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      nlinarith
    exact hub.trans hquad


/-! ### 2. Lemma 2.3 and Theorem 1.1 for $n \ge 3$ -/

private lemma inner_stdSphereVec₀_stdSphereVec₁ {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    ⟪(stdSphereVec₀ hn : EuclideanSpace ℝ (Fin n)),
      (stdSphereVec₁ hn hs : EuclideanSpace ℝ (Fin n))⟫ = s := by
  change ⟪EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ),
      WithLp.toLp 2 (fun i : Fin n ↦ if i = ⟨0, by omega⟩ then s
        else if i = ⟨1, by omega⟩ then sqrt (1 - s ^ 2) else 0)⟫ = s
  rw [PiLp.inner_apply, Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
  · simp [RCLike.inner_apply]
  · intro i _ hi
    simp [RCLike.inner_apply, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Lemma 2.3**: For every $n \ge 3$, there exists $\delta \in (0, 1]$ such
that every feasible solution $(K, \alpha)$ of the restricted factor-revealing problem on
$[-1, 1 - \delta]$ satisfies $1 - K(t) \ge \alpha(1 - t)$ on $[1 - \delta, 1]$. -/
theorem upper_interval_of_weak_feasible {n : ℕ} (hn : 3 ≤ n) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ {K : UnitSphere n → UnitSphere n → ℝ} {α : ℝ},
      IsWeakMainFeasible n δ K α → ∀ t ∈ Icc (1 - δ) 1, α * (1 - t) ≤ 1 - kernelProfile n K t := by
  obtain ⟨δ, hδ, hdom⟩ := exists_delta_sphericalGegenbauerPoly_le_self hn
  refine ⟨δ, hδ, fun {K} {α} ⟨hK_cut, hK_inv, hK_weak⟩ t ht ↦ ?_⟩; have hn2 : 2 ≤ n := by omega
  have hpsd : InnerProductSpace.IsPosSemidefKernel K := fun _ hm x ↦
    posSemidef_of_mem_sphereCutPolytope hK_cut hm x
  have hinv : InnerProductSpace.IsOrthoInvariantKernel K := fun U x y ↦ hK_inv U x y
  obtain ⟨a, ha_nn, hsumm, hK_ser⟩ :=
    (InnerProductSpace.schoenberg_iff hn2 K).mp ⟨hK_cut.1, hpsd, hinv⟩
  have hsum_one : ∑' k, a k = 1 :=
    (InnerProductSpace.tsum_schoenberg_coeff_eq_apply_self hn2 hK_ser (stdSphereVec₀ hn2)).trans
      (diag_eq_one_of_mem_sphereCutPolytope hK_cut (stdSphereVec₀ hn2))
  have hprof_ser : ∀ s ∈ Icc (-1 : ℝ) 1,
      kernelProfile n K s = ∑' k, a k * (sphericalGegenbauerPoly ℝ n k).eval s := fun s hs ↦ by
    rw [kernelProfile_apply hn2 K hs, hK_ser]; refine tsum_congr fun k ↦ ?_
    rw [inner_stdSphereVec₀_stdSphereVec₁ hn2 hs]
  have h_at_neg1 := hK_weak (-1) ⟨le_rfl, by linarith [hδ.2]⟩
  rw [hprof_ser (-1) ⟨le_rfl, by norm_num⟩] at h_at_neg1
  have hsumm_shift : Summable (fun k ↦ a (k + 1)) := (summable_nat_add_iff 1).mpr hsumm
  have habs_sg : ∀ k, ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 →
      |(sphericalGegenbauerPoly ℝ n k).eval s| ≤ 1 := fun k {s} hs ↦ by
    have hpsd_k := (InnerProductSpace.isPosSemidefKernel_iff _).mp
      (InnerProductSpace.isPosSemidefKernel_sphericalGegenbauerPoly hn2 k)
    have h1 := hpsd_k.2 2 ![stdSphereVec₀ hn2, stdSphereVec₁ hn2 hs] ![1, 1]
    have h2 := hpsd_k.2 2 ![stdSphereVec₀ hn2, stdSphereVec₁ hn2 hs] ![1, -1]
    have hdiag (z : UnitSphere n) : (sphericalGegenbauerPoly ℝ n k).eval
        ⟪(z : EuclideanSpace ℝ (Fin n)), (z : EuclideanSpace ℝ (Fin n))⟫ = 1 := by
      rw [UnitSphere.inner_self_coe, Polynomial.eval_one_sphericalGegenbauerPoly ℝ hn2 k]
    have hin : ⟪(stdSphereVec₀ hn2 : EuclideanSpace ℝ (Fin n)),
        (stdSphereVec₁ hn2 hs : EuclideanSpace ℝ (Fin n))⟫ = s :=
      inner_stdSphereVec₀_stdSphereVec₁ hn2 hs
    have hin' : ⟪(stdSphereVec₁ hn2 hs : EuclideanSpace ℝ (Fin n)),
        (stdSphereVec₀ hn2 : EuclideanSpace ℝ (Fin n))⟫ = s := (real_inner_comm _ _).trans hin
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hdiag, hin,
      hin'] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsumm_orig : ∀ s ∈ Icc (-1 : ℝ) 1, Summable (fun k ↦
      a k * (sphericalGegenbauerPoly ℝ n k).eval s) := fun s hs ↦
    Summable.of_norm_bounded hsumm fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nn k)]
      exact mul_le_of_le_one_right (ha_nn k) (habs_sg k hs)
  have hsumm_eval : ∀ s ∈ Icc (-1 : ℝ) 1, Summable (fun k ↦
      a (k + 1) * (sphericalGegenbauerPoly ℝ n (k + 1)).eval s) := fun s hs ↦
    (summable_nat_add_iff 1).mpr (hsumm_orig s hs)
  have hsplit : ∀ s ∈ Icc (-1 : ℝ) 1, (∑' k, a k * (sphericalGegenbauerPoly ℝ n k).eval s) =
      a 0 + ∑' k, a (k + 1) * (sphericalGegenbauerPoly ℝ n (k + 1)).eval s := fun s hs ↦ by
    rw [(hsumm_orig s hs).tsum_eq_zero_add]
    simp [Polynomial.sphericalGegenbauerPoly_zero]
  have hsplit_one : ∑' k, a k = a 0 + ∑' k, a (k + 1) := Summable.tsum_eq_zero_add hsumm
  have hKm1_ge : 2 * a 0 - 1 ≤ ∑' k, a k * (sphericalGegenbauerPoly ℝ n k).eval (-1) := by
    have htsum_ge := hsumm_shift.neg.tsum_le_tsum (fun k ↦ by
      have hlo := (abs_le.mp (habs_sg (k + 1) ⟨le_rfl, by norm_num⟩)).1
      nlinarith [ha_nn (k + 1)]) (hsumm_eval (-1) ⟨le_rfl, by norm_num⟩)
    rw [tsum_neg] at htsum_ge; rw [hsplit (-1) ⟨le_rfl, by norm_num⟩]; linarith
  have ha0_le : a 0 ≤ 1 - α := by linarith
  have ht_Icc : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1, hδ.2], ht.2⟩
  have hKt_le : kernelProfile n K t ≤ a 0 + (1 - a 0) * t := by
    rw [hprof_ser t ht_Icc, hsplit t ht_Icc]
    have htsum_le := (hsumm_eval t ht_Icc).tsum_le_tsum (fun k ↦ by
      rcases k with _ | k; · simp [Polynomial.sphericalGegenbauerPoly_one]
      · exact mul_le_mul_of_nonneg_left (hdom (by omega) ht) (ha_nn (k + 2)))
      (hsumm_shift.mul_right t)
    rw [tsum_mul_right] at htsum_le; have hrest : ∑' k, a (k + 1) = 1 - a 0 := by linarith
    rw [hrest] at htsum_le; linarith
  calc α * (1 - t) ≤ (1 - a 0) * (1 - t) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr ht.2)
    _ = 1 - (a 0 + (1 - a 0) * t) := by ring
    _ ≤ 1 - kernelProfile n K t := by linarith

/-- **Theorem 1.1 (case $n \ge 3$)**: For every $n \ge 3$, the optimal value of the
factor-revealing optimization problem equals the integrality ratio $\alpha_n$. -/
theorem main_theorem_ge_three {n : ℕ} (hn : 3 ≤ n) : mainOptValue n = integralityRatio n := by
  apply le_antisymm (mainOptValue_le_integralityRatio (by omega : 2 ≤ n))
  obtain ⟨δ, hδ, hup⟩ := upper_interval_of_weak_feasible hn
  exact (integralityRatio_le_sSup_isWeakMainFeasible (by omega : 2 ≤ n) hδ.1 hδ.2).trans
    (csSup_le_csSup
      ⟨integralityRatio n, fun _ ⟨_, hfeas⟩ ↦ main_upper_bound (by omega : 2 ≤ n) hfeas⟩
      ⟨0, fun _ _ ↦ 1, (isMainFeasible_const_one n).1, (isMainFeasible_const_one n).2.1,
        fun t ht ↦ (isMainFeasible_const_one n).2.2 t ⟨ht.1, by linarith [ht.2, hδ.1]⟩⟩
      fun α ⟨K, hK⟩ ↦ ⟨K, hK.1, hK.2.1, fun t ht ↦
        (le_or_gt t (1 - δ)).elim (fun hle ↦ hK.2.2 t ⟨ht.1, hle⟩)
          (fun hgt ↦ hup hK t ⟨hgt.le, ht.2⟩)⟩)

/-! ### 3. Theorem 3.1 -/

private lemma continuous_stdSphereVec₁_profile {n : ℕ} (hn : 2 ≤ n) :
    Continuous (fun p : Icc (-1 : ℝ) 1 ↦ stdSphereVec₁ hn p.2) := by
  have heq : (fun p : Icc (-1 : ℝ) 1 ↦ (stdSphereVec₁ hn p.2 : EuclideanSpace ℝ (Fin n))) =
      fun p ↦ WithLp.toLp 2 fun i : Fin n ↦
        if i = ⟨0, by omega⟩ then p.1
        else if i = ⟨1, by omega⟩ then sqrt (1 - p.1 ^ 2) else 0 := rfl
  refine Continuous.subtype_mk (heq ▸ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  by_cases hi0 : i = ⟨0, by omega⟩
  · subst hi0; simp only [↓reduceIte]; exact continuous_subtype_val
  · by_cases hi1 : i = ⟨1, by omega⟩
    · subst hi1; simp only [hi0, ↓reduceIte]
      exact continuous_sqrt.comp (continuous_const.sub (continuous_subtype_val.pow 2))
    · simp [hi0, hi1, continuous_const]

/-- **Theorem 3.1 (Eq. (14))**: For $n \ge 2$, $\alpha_n > \alpha_{\mathrm{GW}}$ if and
only if there exists an orthogonally invariant kernel $K \in \mathrm{CUT}_\square(S^{n-1})$ with
$1 - K(t_{\mathrm{GW}}) > 1 - \frac{2}{\pi}\arcsin t_{\mathrm{GW}}$; moreover, when
$\alpha_n > \alpha_{\mathrm{GW}}$, such a kernel is realized as $R(f \otimes f^*)$ for a measurable
function $f \colon S^{n-1} \to \{-1, 1\}$. -/
theorem integralityRatio_gt_alphaGW_iff {n : ℕ} (hn : 2 ≤ n) : (alphaGW < integralityRatio n ↔
      ∃ K, K ∈ sphereCutPolytope n ∧ IsOrthoInvariant n K ∧
        1 - kernelProfile n K tGW > 1 - (2 / Real.pi) * Real.arcsin tGW) ∧
    (alphaGW < integralityRatio n →
      ∃ f : UnitSphere n → ℝ, Measurable f ∧ (∀ x, f x = 1 ∨ f x = -1) ∧
        1 - kernelProfile n (reynoldsOp n (outerSelf f)) tGW >
          1 - (2 / Real.pi) * Real.arcsin tGW) := by
  have htGW := tGW_mem_Ioo; have htGW_Icc : tGW ∈ Icc (-1 : ℝ) 1 := ⟨htGW.1.le, htGW.2.le⟩
  have h1tGW : 0 < 1 - tGW := sub_pos.mpr htGW.2
  have hgw_def : ∀ s : ℝ, gwRatio s = (1 - (2 / Real.pi) * arcsin s) / (1 - s) := fun _ ↦ rfl
  have hGW_eq : 1 - (2 / Real.pi) * arcsin tGW = alphaGW * (1 - tGW) := by
    have h := gwRatio_tGW_eq_alphaGW; rw [hgw_def] at h; exact (div_eq_iff h1tGW.ne').mp h
  have hdir_meas : alphaGW < integralityRatio n →
      ∃ f : UnitSphere n → ℝ, Measurable f ∧ (∀ x, f x = 1 ∨ f x = -1) ∧
        1 - kernelProfile n (reynoldsOp n (outerSelf f)) tGW >
          1 - (2 / Real.pi) * Real.arcsin tGW := fun hgt ↦ by
    obtain ⟨m, P, _, hpart⟩ := additive_error_partition hn
      (by positivity : 0 < (integralityRatio n - alphaGW) * (1 - tGW) / 2)
    have hsing : ∀ t ∈ ({tGW} : Finset ℝ), t ∈ Icc (-1 : ℝ) 1 := fun t ht ↦ by
      simp only [Finset.mem_singleton] at ht; subst ht; exact htGW_Icc
    obtain ⟨f, hf_meas, hf_sign, _, hf_ge⟩ := hpart {tGW} hsing (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
    have hattach : (∑ t ∈ ({tGW} : Finset ℝ).attach,
        (1 - reynoldsOp n (outerSelf f) (stdSphereVec₀ hn)
          (stdSphereVec₁ hn (hsing t.1 t.2)))) =
        1 - reynoldsOp n (outerSelf f) (stdSphereVec₀ hn) (stdSphereVec₁ hn htGW_Icc) := by
      rw [Finset.sum_eq_single ⟨tGW, Finset.mem_singleton_self tGW⟩]
      · intro x _ hx; exact absurd (Subtype.ext (Finset.mem_singleton.mp x.2)) hx
      · intro h; exact absurd (Finset.mem_attach _ _) h
    simp only [Finset.sum_singleton, one_mul] at hf_ge
    rw [hattach] at hf_ge
    have hdiff_pos : 0 < (integralityRatio n - alphaGW) * (1 - tGW) :=
      mul_pos (sub_pos.mpr hgt) h1tGW
    exact ⟨f, hf_meas, hf_sign, by rw [kernelProfile_apply hn _ htGW_Icc, hGW_eq]; linarith⟩
  refine ⟨⟨fun hgt ↦ ?_, fun ⟨K, hK_cut, hK_inv, hK_gt⟩ ↦ ?_⟩, hdir_meas⟩
  · obtain ⟨f, hf_meas, hf_sign, hf_gt⟩ := hdir_meas hgt; exact ⟨reynoldsOp n (outerSelf f),
      mem_sphereCutPolytope_reynoldsOp_outerSelf (by omega : 1 ≤ n) hf_meas hf_sign,
      fun U x y ↦ reynoldsOp_ortho_invariant n (outerSelf f) U x y, hf_gt⟩
  · let φ : Icc (-1 : ℝ) 1 → ℝ := fun p ↦ (1 - kernelProfile n K p.1) - alphaGW * (1 - p.1)
    have hφ_cont : Continuous φ := by
      have heq : (fun p : Icc (-1 : ℝ) 1 ↦ 1 - kernelProfile n K p.1 - alphaGW * (1 - p.1)) =
          fun p ↦ (1 - K (stdSphereVec₀ hn) (stdSphereVec₁ hn p.2)) - alphaGW * (1 - p.1) :=
        funext fun p ↦ by rw [kernelProfile_apply hn K p.2]
      change Continuous (fun p : Icc (-1 : ℝ) 1 ↦
        1 - kernelProfile n K p.1 - alphaGW * (1 - p.1))
      rw [heq]; exact (continuous_const.sub (hK_cut.1.comp
        ((continuous_const (y := stdSphereVec₀ hn)).prodMk
          (continuous_stdSphereVec₁_profile hn)))).sub
        (continuous_const.mul (continuous_const.sub continuous_subtype_val))
    have hφ_pos : 0 < φ ⟨tGW, htGW_Icc⟩ := by dsimp only [φ]; linarith
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp
      (hφ_cont.continuousAt (x := ⟨tGW, htGW_Icc⟩)) (φ ⟨tGW, htGW_Icc⟩ / 2) (half_pos hφ_pos)
    let r : ℝ := min (δ / 2) (min ((tGW + 1) / 2) ((1 - tGW) / 2)); have hr_pos : 0 < r :=
      lt_min (half_pos hδ_pos) (lt_min (half_pos (by linarith [htGW.1])) (half_pos h1tGW))
    have hr1 : r ≤ (tGW + 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr2 : r ≤ (1 - tGW) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    let I : Set ℝ := Icc (tGW - r) (tGW + r)
    have hI_sub : ∀ {t}, t ∈ I → t ∈ Ioo (-1 : ℝ) 1 := fun ht ↦
      ⟨by linarith [ht.1, htGW.1], by linarith [ht.2, htGW.2]⟩
    have hφ_on_I : ∀ {t} (ht : t ∈ I),
        φ ⟨tGW, htGW_Icc⟩ / 2 ≤ φ ⟨t, Ioo_subset_Icc_self (hI_sub ht)⟩ := fun {t} ht ↦ by
      have hsub := hδ_ball (x := ⟨t, Ioo_subset_Icc_self (hI_sub ht)⟩)
        (by rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
            have := min_le_left (δ / 2) (min ((tGW + 1) / 2) ((1 - tGW) / 2))
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rw [Real.dist_eq, abs_lt] at hsub; linarith [hsub.1]
    have hNearOne : ∀ s ∈ Icc (1 / 2 : ℝ) 1, 1 - s ≤ 1 - (2 / Real.pi) * arcsin s := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hs1; · simp [arcsin_one]
      · set θ := arccos s; have hθ0 : 0 < θ := arccos_pos.mpr hs1
        have hcosθ : cos θ = s := cos_arccos (by linarith [hs.1]) hs.2
        have hθ_le : θ ≤ Real.pi / 3 := by
          rw [← strictAntiOn_cos.le_iff_ge ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨hθ0.le, arccos_le_pi s⟩, hcosθ, cos_pi_div_three]; exact hs.1
        have hSub : 1 - s = 2 * sin (θ / 2) ^ 2 := by
          have h := cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring, hcosθ] at h
          have := sin_sq_add_cos_sq (θ / 2); linarith
        have hsin_nn : 0 ≤ sin (θ / 2) :=
          sin_nonneg_of_mem_Icc ⟨by positivity, by linarith [Real.pi_pos]⟩
        have hsin_lt : sin (θ / 2) < θ / 2 := sin_lt (half_pos hθ0)
        have hsin_sq : sin (θ / 2) ^ 2 < (θ / 2) ^ 2 := by nlinarith
        have hpi2 : Real.pi ^ 2 < 12 := by nlinarith [pi_lt_d2]
        have hprod : 2 * θ ^ 2 / 4 * Real.pi ≤ 2 * θ := by
          have h1 : θ * Real.pi < 12 / 3 := by nlinarith [Real.pi_pos]
          nlinarith
        rw [arcsin_eq_pi_div_two_sub_arccos, show 1 - 2 / Real.pi * (Real.pi / 2 - θ) =
          2 * θ / Real.pi by field_simp [Real.pi_ne_zero]; ring, le_div_iff₀ Real.pi_pos]
        nlinarith [Real.pi_pos]
    let J₁ : Set ℝ := Icc (-1 : ℝ) (tGW - r) ∪ Icc (tGW + r) (1 / 2)
    have hJ₁_sub : ∀ {t}, t ∈ J₁ → t ∈ Ico (-1 : ℝ) 1 := by rintro t (ht1 | ht2); exacts
      [⟨ht1.1, by linarith [ht1.2, htGW.2]⟩, ⟨by linarith [ht2.1, htGW.1], by linarith [ht2.2]⟩]
    have hcontJ₁ : ContinuousOn gwRatio J₁ := fun t ht ↦
      (ContinuousAt.div
        (continuousAt_const.sub (continuousAt_const.mul continuous_arcsin.continuousAt))
        (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr (hJ₁_sub ht).2.ne')).continuousWithinAt
    obtain ⟨t₁, ht₁J, ht₁Min⟩ := (isCompact_Icc.union isCompact_Icc).exists_isMinOn
      ⟨-1, Or.inl ⟨le_rfl, by linarith [htGW.1]⟩⟩ hcontJ₁
    have ht₁_gt : alphaGW < gwRatio t₁ := by
      have ht₁Ico := hJ₁_sub ht₁J; refine lt_of_le_of_ne (alphaGW_le_gwRatio ht₁Ico) fun heq ↦ ?_
      have hgw_neg1 : gwRatio (-1) = 1 := by
        rw [hgw_def, arcsin_neg, arcsin_one]; field_simp [Real.pi_ne_zero]
      have ht₁_ne : t₁ ≠ -1 := fun h ↦ by
        rw [h, hgw_neg1] at heq; exact absurd heq alphaGW_lt_one.ne
      have huniq_t₁ := (Classical.choose_spec exists_unique_tGW).2 t₁
        ⟨ht₁Ico, heq.symm, ⟨lt_of_le_of_ne ht₁Ico.1 ht₁_ne.symm, ht₁Ico.2⟩⟩
      have huniq_gw := (Classical.choose_spec exists_unique_tGW).2 tGW
        ⟨⟨htGW.1.le, htGW.2⟩, gwRatio_tGW_eq_alphaGW, htGW⟩
      have ht₁_eq : t₁ = tGW := huniq_t₁.trans huniq_gw.symm
      rw [ht₁_eq] at ht₁J
      rcases ht₁J with h1 | h2
      · linarith [h1.2]
      · linarith [h2.1]
    let ε₀ : ℝ := min (gwRatio t₁ - alphaGW) (1 - alphaGW)
    have hε₀ : 0 < ε₀ := lt_min (sub_pos.mpr ht₁_gt) (sub_pos.mpr alphaGW_lt_one)
    let ε : ℝ := min (ε₀ / 2) (φ ⟨tGW, htGW_Icc⟩ / 4); have hε : 0 < ε := by positivity
    let lam : ℝ := ε₀ / (2 * (alphaGW + ε₀))
    have hlam_pos : 0 < lam := div_pos hε₀ (by linarith [alphaGW_pos, hε₀])
    have hlam_lt_one : lam < 1 :=
      (div_lt_one (by linarith [alphaGW_pos, hε₀])).mpr (by linarith [alphaGW_pos, hε₀])
    let ε' : ℝ := min (lam * ε) (ε₀ / 2); have hε' : 0 < ε' := by positivity
    let K' : UnitSphere n → UnitSphere n → ℝ := lam • K + (1 - lam) • gwKernel
    have hfeas' : IsMainFeasible n K' (alphaGW + ε') := by
      refine ⟨convex_sphereCutPolytope n hK_cut (gwKernel_mem_sphereCutPolytope hn)
          hlam_pos.le (by linarith) (by ring), fun U x y ↦ ?_, fun t ht ↦ ?_⟩
      · simp only [K', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hK_inv U x y, gwKernel_isOrthoInvariant n U x y]
      · rw [kernelProfile_apply hn K' ht, show K' (stdSphereVec₀ hn) (stdSphereVec₁ hn ht) =
            lam * kernelProfile n K t + (1 - lam) * ((2 / Real.pi) * arcsin t) by
            rw [← kernelProfile_gwKernel hn ht, kernelProfile_apply hn K ht,
              kernelProfile_apply hn gwKernel ht]; rfl,
          show 1 - (lam * kernelProfile n K t + (1 - lam) * ((2 / Real.pi) * arcsin t)) =
            lam * (1 - kernelProfile n K t) + (1 - lam) * (1 - (2 / Real.pi) * arcsin t) by ring]
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have hε'_le1 : ε' ≤ lam * ε := min_le_left (lam * ε) (ε₀ / 2)
        have hε'_le2 : ε' ≤ ε₀ / 2 := min_le_right (lam * ε) (ε₀ / 2)
        by_cases htI : t ∈ I
        · have hφ_lo := hφ_on_I htI
          dsimp only [φ] at hφ_lo
          have hε_le : ε ≤ φ ⟨tGW, htGW_Icc⟩ / 4 := min_le_right (ε₀ / 2) (φ ⟨tGW, htGW_Icc⟩ / 4)
          have hε_prod : ε * (1 - t) ≤ φ ⟨tGW, htGW_Icc⟩ / 2 := by
            nlinarith [show 1 - t ≤ 2 by linarith [ht.1]]
          have hK_step : (alphaGW + ε) * (1 - t) ≤ 1 - kernelProfile n K t := by linarith
          have h1 := mul_le_mul_of_nonneg_right hε'_le1 h1t
          have h2 := mul_le_mul_of_nonneg_left hK_step hlam_pos.le
          have h3 := mul_le_mul_of_nonneg_left (one_sub_gwKernel_ge_alphaGW ht)
            (by linarith : 0 ≤ 1 - lam)
          have h4 : lam * ((alphaGW + ε) * (1 - t)) + (1 - lam) * (alphaGW * (1 - t)) =
              (alphaGW + lam * ε) * (1 - t) := by ring
          linarith
        · have hK_le1 : K (stdSphereVec₀ hn) (stdSphereVec₁ hn ht) ≤ 1 :=
            (abs_le.mp (abs_le_one_of_mem_sphereCutPolytope hK_cut
              (stdSphereVec₀ hn) (stdSphereVec₁ hn ht))).2
          have hK_nn : 0 ≤ 1 - kernelProfile n K t := by
            rw [kernelProfile_apply hn K ht]; linarith
          have hGW_J : (alphaGW + ε₀) * (1 - t) ≤ 1 - (2 / Real.pi) * arcsin t := by
            by_cases htb : (1 / 2 : ℝ) ≤ t
            · have hε₀_le : ε₀ ≤ 1 - alphaGW := min_le_right _ _
              have hα_eps : alphaGW + ε₀ ≤ 1 := by linarith
              exact (mul_le_mul_of_nonneg_right hα_eps h1t).trans
                (by simpa using hNearOne t ⟨htb, ht.2⟩)
            · push Not at htb
              have htJ₁ : t ∈ J₁ := by
                simp only [I, J₁, mem_Icc, mem_union, not_and_or, not_le] at htI ⊢
                rcases htI with hlt | hgt; exacts [Or.inl ⟨ht.1, hlt.le⟩, Or.inr ⟨hgt.le, htb.le⟩]
              have hmin : gwRatio t₁ ≤ gwRatio t := ht₁Min htJ₁
              rw [hgw_def t] at hmin
              have hε₀_le : ε₀ ≤ gwRatio t₁ - alphaGW := min_le_left _ _
              exact (le_div_iff₀ (sub_pos.mpr (by linarith))).mp (by linarith)
          have hlam_eq : lam * (alphaGW + ε₀) = ε₀ / 2 := by
            dsimp only [lam]; field_simp [(by linarith [alphaGW_pos, hε₀] : alphaGW + ε₀ ≠ 0)]
          have h1 := mul_le_mul_of_nonneg_right hε'_le2 h1t
          have h2 := mul_nonneg hlam_pos.le hK_nn
          have h3 := mul_le_mul_of_nonneg_left hGW_J (by linarith : 0 ≤ 1 - lam)
          have h4 : (1 - lam) * ((alphaGW + ε₀) * (1 - t)) = (alphaGW + ε₀ / 2) * (1 - t) := by
            linear_combination -(1 - t) * hlam_eq
          linarith
    linarith [main_upper_bound hn hfeas']


end Papers.arxiv_1808_02346
