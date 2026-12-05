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

public import Papers.arxiv_1804_09847.ModelLogMGF

import Papers.arxiv_1804_09847.ModelOscillatory
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Smoothness, Integral Identities, and Local Euler Estimates for `curlyLReal`

This module proves:
* uniform $|P|^{-2}$-dominated convergence on every bounded interval $(-R, R)$ for $\ln E_P(r)$
  and its first three derivatives, yielding term-by-term differentiability (`hasDerivAt_curlyLReal`,
  `hasDerivAt_curlyLRealDeriv1`, `hasDerivAt_curlyLRealDeriv2`), strict convexity
  `curlyLRealDeriv2_pos` ($\mathcal{L}''(r) > 0$), and exact lower-tail analogues for
  `curlyLPsiReal`;
* the exponential moment identities $\exp(\mathcal{L}(r)) = \mathbb{E}[L(1, \mathbb{X})^r]$ and
  $\exp(\mathcal{L}_{\Psi}(r)) = \mathbb{E}[(\zeta_q(2)/L(1, \mathbb{X}))^r]$;
* `Lemma 4.4`: effective small-prime ($|P| \le r^{2/3}$) and large-prime
  ($|P| > r^{2/3}$) approximations for $\ln E_P(r)$ and $(E_P'/E_P)(r)$ for $r \ge 8$.

## Main declarations

* `Papers.arxiv_1804_09847.hasDerivAt_curlyLReal`,
  `Papers.arxiv_1804_09847.hasDerivAt_curlyLRealDeriv1`,
  `Papers.arxiv_1804_09847.hasDerivAt_curlyLRealDeriv2`,
  `Papers.arxiv_1804_09847.curlyLRealDeriv2_pos`: $C^3$ regularity and strict convexity of
  $\mathcal{L}$.
* `Papers.arxiv_1804_09847.hasDerivAt_curlyLPsiReal`,
  `Papers.arxiv_1804_09847.hasDerivAt_curlyLPsiRealDeriv1`,
  `Papers.arxiv_1804_09847.hasDerivAt_curlyLPsiRealDeriv2`,
  `Papers.arxiv_1804_09847.curlyLPsiRealDeriv2_pos`: $C^3$ regularity and strict convexity of
  $\mathcal{L}_{\Psi}$.
* `Papers.arxiv_1804_09847.exp_curlyLReal_eq_integral`,
  `Papers.arxiv_1804_09847.exp_curlyLPsiReal_eq_integral`: moment generating function identities.
* `Papers.arxiv_1804_09847.abs_log_EPReal_sub_of_le_rpow`,
  `Papers.arxiv_1804_09847.abs_log_EPReal_sub_log_cosh_of_gt_rpow`,
  `Papers.arxiv_1804_09847.abs_logEPRealDeriv1_sub_of_le_rpow`,
  `Papers.arxiv_1804_09847.abs_logEPRealDeriv1_sub_tanh_of_gt_rpow`: `Lemma 4.4`.

## Source correspondence

* Section 4 (`Eq. (4.1)`): `exp_curlyLReal_eq_integral`, `hasDerivAt_curlyLReal`,
  `curlyLRealDeriv2_pos`.
* Section 4.1 (`Lemma 4.4`): `abs_log_EPReal_sub_of_le_rpow`,
  `abs_log_EPReal_sub_log_cosh_of_gt_rpow`, `abs_logEPRealDeriv1_sub_of_le_rpow`,
  `abs_logEPRealDeriv1_sub_tanh_of_gt_rpow`.

-/

public section

namespace Papers.arxiv_1804_09847

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Topology

/-! ### 1. Uniform Bounds, Term-by-Term Differentiation, and MGF Identities -/

section UniformSmoothness

variable {Fq : Type*} [Field Fq] [Finite Fq]

private lemma exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith [Real.exp_pos (1 / 2)]

private lemma abs_exp_sub_one_sub_id_le_sq {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1 - x| ≤ x ^ 2 := by
  simpa [Real.norm_eq_abs] using
    Real.norm_exp_sub_one_sub_id_le (by simpa [Real.norm_eq_abs] using hx)

private lemma abs_exp_sub_one_le_two_mul {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  have h1 := abs_exp_sub_one_sub_id_le_sq hx
  have h2 : x ^ 2 ≤ |x| := by nlinarith [sq_abs x, abs_nonneg x]
  have htri : |Real.exp x - 1| ≤ |Real.exp x - 1 - x| + |x| := by
    calc |Real.exp x - 1| = |(Real.exp x - 1 - x) + x| := by ring_nf
      _ ≤ |Real.exp x - 1 - x| + |x| := abs_add_le _ _
  linarith

private lemma abs_log_le_two_mul_abs_sub_one {y : ℝ} (hy : 1 / 2 ≤ y) :
    |Real.log y| ≤ 2 * |y - 1| := by
  by_cases hy1 : 1 ≤ y
  · rw [abs_of_nonneg (Real.log_nonneg hy1), abs_of_nonneg (sub_nonneg.mpr hy1)]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < y), sub_nonneg.mpr hy1]
  · have hlt : y < 1 := lt_of_not_ge hy1
    have hy0 : 0 < y := by linarith
    rw [abs_of_neg (Real.log_neg hy0 hlt), abs_of_neg (sub_neg.mpr hlt), ← Real.log_inv]
    calc Real.log y⁻¹ ≤ y⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy0)
      _ = (1 - y) / y := by field_simp [hy0.ne']
      _ ≤ (1 - y) / (1 / 2) := div_le_div_of_nonneg_left (by linarith) (by norm_num) hy
      _ = 2 * -(y - 1) := by ring

private lemma logEPRealDeriv1_abs_le {E E1 lo M1 : ℝ} (hlo : 0 < lo) (hE : lo ≤ E)
    (h1 : |E1| ≤ M1) : |E1 / E| ≤ M1 / lo := by
  rw [abs_div, abs_of_pos (hlo.trans_le hE)]
  exact div_le_div₀ ((abs_nonneg E1).trans h1) h1 hlo hE

private lemma logEPRealDeriv2_abs_le {E E1 E2 lo hi M1 M2 : ℝ} (hlo : 0 < lo)
    (hElo : lo ≤ E) (hEhi : E ≤ hi) (h1 : |E1| ≤ M1) (h2 : |E2| ≤ M2) :
    |(E2 * E - E1 ^ 2) / E ^ 2| ≤ (M2 * hi + M1 ^ 2) / lo ^ 2 := by
  have hE_pos : 0 < E := hlo.trans_le hElo
  have hM1 : 0 ≤ M1 := (abs_nonneg E1).trans h1
  have hM2 : 0 ≤ M2 := (abs_nonneg E2).trans h2
  have hhi_nn : 0 ≤ hi := hE_pos.le.trans hEhi
  have hnum : |E2 * E - E1 ^ 2| ≤ M2 * hi + M1 ^ 2 := by
    calc |E2 * E - E1 ^ 2| ≤ |E2 * E| + |E1 ^ 2| := abs_sub _ _
      _ = |E2| * E + |E1| ^ 2 := by rw [abs_mul, abs_of_pos hE_pos, abs_pow]
      _ ≤ M2 * hi + M1 ^ 2 := add_le_add
          (mul_le_mul h2 hEhi hE_pos.le hM2) (pow_le_pow_left₀ (abs_nonneg _) h1 2)
  rw [abs_div, abs_of_pos (sq_pos_of_pos hE_pos)]
  exact div_le_div₀ (add_nonneg (mul_nonneg hM2 hhi_nn) (sq_nonneg M1)) hnum
    (sq_pos_of_pos hlo) (pow_le_pow_left₀ hlo.le hElo 2)

private lemma logEPRealDeriv3_abs_le {E E1 E2 E3 lo hi M1 M2 M3 : ℝ} (hlo : 0 < lo)
    (hElo : lo ≤ E) (hEhi : E ≤ hi) (h1 : |E1| ≤ M1) (h2 : |E2| ≤ M2) (h3 : |E3| ≤ M3) :
    |(E3 * E ^ 2 - 3 * E1 * E2 * E + 2 * E1 ^ 3) / E ^ 3| ≤
      (M3 * hi ^ 2 + 3 * M1 * M2 * hi + 2 * M1 ^ 3) / lo ^ 3 := by
  have hE_pos : 0 < E := hlo.trans_le hElo
  have hM1 : 0 ≤ M1 := (abs_nonneg E1).trans h1
  have hM2 : 0 ≤ M2 := (abs_nonneg E2).trans h2
  have hM3 : 0 ≤ M3 := (abs_nonneg E3).trans h3
  have hhi_nn : 0 ≤ hi := hE_pos.le.trans hEhi
  have htri : |E3 * E ^ 2 - 3 * E1 * E2 * E + 2 * E1 ^ 3| ≤
      |E3| * E ^ 2 + 3 * |E1| * |E2| * E + 2 * |E1| ^ 3 := by
    have hA : |E3 * E ^ 2 - 3 * E1 * E2 * E| ≤ |E3| * E ^ 2 + 3 * |E1| * |E2| * E := by
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_mul E3 (E ^ 2), abs_of_nonneg (sq_nonneg E), abs_mul (3 * E1 * E2) E,
        abs_mul (3 * E1) E2, abs_mul 3 E1, show |(3 : ℝ)| = 3 by norm_num, abs_of_pos hE_pos]
    have hB : |2 * E1 ^ 3| = 2 * |E1| ^ 3 := by
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_pow]
    exact (abs_add_le _ _).trans (add_le_add hA hB.le)
  have hnum : |E3 * E ^ 2 - 3 * E1 * E2 * E + 2 * E1 ^ 3| ≤
      M3 * hi ^ 2 + 3 * M1 * M2 * hi + 2 * M1 ^ 3 := by
    refine htri.trans ?_
    have ht1 : |E3| * E ^ 2 ≤ M3 * hi ^ 2 :=
      mul_le_mul h3 (pow_le_pow_left₀ hE_pos.le hEhi 2) (sq_nonneg _) hM3
    have ht2 : 3 * |E1| * |E2| * E ≤ 3 * M1 * M2 * hi :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (abs_nonneg _)
        (by positivity)) hEhi hE_pos.le (by positivity)
    have ht3 : 2 * |E1| ^ 3 ≤ 2 * M1 ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 3) (by norm_num)
    linarith
  have hrhs_nn : 0 ≤ M3 * hi ^ 2 + 3 * M1 * M2 * hi + 2 * M1 ^ 3 :=
    add_nonneg (add_nonneg (mul_nonneg hM3 (sq_nonneg hi))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1) hM2) hhi_nn))
      (mul_nonneg (by norm_num) (pow_nonneg hM1 3))
  rw [abs_div, abs_of_pos (pow_pos hE_pos 3)]
  exact div_le_div₀ hrhs_nn hnum (pow_pos hlo 3) (pow_le_pow_left₀ hlo.le hElo 3)

private lemma uniform_logEPReal_big {R : ℝ} (hR : 1 ≤ R) (P : MonicIrred Fq) {r : ℝ}
    (hr : |r| < R) (hp : 4 * R ≤ (polyNorm P.1 : ℝ)) :
    |Real.log (EPReal Fq r P)| ≤ 2 * (2 * R + 5 * R ^ 2) * (polyNorm P.1 : ℝ)⁻¹ ^ 2 ∧
    |logEPRealDeriv1 Fq r P| ≤ 2 * (4 + 12 * R) * (polyNorm P.1 : ℝ)⁻¹ ^ 2 ∧
    |logEPRealDeriv2 Fq r P| ≤ 4 * (20 + (4 + 12 * R) ^ 2) * (polyNorm P.1 : ℝ)⁻¹ ^ 2 ∧
    |logEPRealDeriv3 Fq r P| ≤
      8 * (36 + 60 * (4 + 12 * R) + 2 * (4 + 12 * R) ^ 3) * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
  set p : ℝ := (polyNorm P.1 : ℝ)
  have hp0 : 0 < p := by linarith
  have hpinv := inv_polyNorm_pos_and_le_half P
  have h1p := one_sub_inv_polyNorm_pos P
  have h2p := one_add_inv_polyNorm_pos P
  set w0 : ℝ := 1 / (p + 1)
  set w : ℝ := p / (2 * (p + 1))
  set a : ℝ := -Real.log (1 - p⁻¹)
  set b : ℝ := -Real.log (1 + p⁻¹)
  set ea : ℝ := (1 - p⁻¹) ^ (-r)
  set eb : ℝ := (1 + p⁻¹) ^ (-r)
  have hw_nn : 0 ≤ w := by positivity
  have hw_le : w ≤ 1 := by dsimp only [w]; rw [div_le_one (by linarith)]; linarith
  have hw0_nn : 0 ≤ w0 := by dsimp only [w0]; positivity
  have hw_sum : w0 + 2 * w = 1 := by
    dsimp only [w0, w]
    have hp1 : p + 1 ≠ 0 := by linarith
    field_simp [hp1]; ring
  have ha_bounds : 0 ≤ a ∧ a ≤ 2 * p⁻¹ :=
    ⟨(hpinv.1.le).trans (abs_log_one_sub_inv_le P).1, (abs_log_one_sub_inv_le P).2⟩
  have hba_abs : |b| ≤ p⁻¹ := by
    dsimp only [b]
    rw [abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith [hpinv.1]))]
    simpa using Real.log_le_sub_one_of_pos h2p
  have hab_sum : 0 ≤ a + b ∧ a + b ≤ 2 * p⁻¹ ^ 2 := by
    have hmu : a + b = 2 * epMu P := by
      dsimp only [a, b, p]; rw [← epMu_add_epDelta P, ← epMu_sub_epDelta P]; ring
    rw [hmu]; exact ⟨mul_nonneg two_pos.le (epMu_pos P).le, by linarith [epMu_le P]⟩
  have hea_eq : ea = Real.exp (a * r) := by
    dsimp only [ea, a]; rw [Real.rpow_def_of_pos h1p]; congr 1; ring
  have heb_eq : eb = Real.exp (b * r) := by
    dsimp only [eb, b]; rw [Real.rpow_def_of_pos h2p]; congr 1; ring
  have har : |a * r| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg ha_bounds.1]
    calc a * |r| ≤ (2 * p⁻¹) * R := mul_le_mul ha_bounds.2 hr.le (abs_nonneg _) (by positivity)
      _ = 2 * R * p⁻¹ := by ring
      _ ≤ 2 * R * (4 * R)⁻¹ := by gcongr
      _ = 1 / 2 := by field_simp; norm_num
  have hbr : |b * r| ≤ 1 / 4 := by
    rw [abs_mul]
    calc |b| * |r| ≤ p⁻¹ * R := mul_le_mul hba_abs hr.le (abs_nonneg _) (by positivity)
      _ ≤ (4 * R)⁻¹ * R := by gcongr
      _ = 1 / 4 := by field_simp
  have hea_bnd : 1 / 2 ≤ ea ∧ ea ≤ 2 := by
    rw [hea_eq]
    have hu : Real.exp (a * r) ≤ 2 :=
      (Real.exp_le_exp.mpr (le_abs_self _ |>.trans har)).trans exp_half_lt_two.le
    have hl : Real.exp (-(a * r)) ≤ 2 :=
      (Real.exp_le_exp.mpr ((neg_le_abs _).trans har)).trans exp_half_lt_two.le
    refine ⟨?_, hu⟩
    calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      _ ≤ (Real.exp (-(a * r)))⁻¹ := inv_anti₀ (Real.exp_pos _) hl
      _ = Real.exp (a * r) := by rw [Real.exp_neg, inv_inv]
  have heb_bnd : 1 / 2 ≤ eb ∧ eb ≤ 2 := by
    rw [heb_eq]
    have hu : Real.exp (b * r) ≤ 2 :=
      (Real.exp_le_exp.mpr (le_abs_self _ |>.trans hbr |>.trans (by norm_num))).trans
        exp_half_lt_two.le
    have hl : Real.exp (-(b * r)) ≤ 2 :=
      (Real.exp_le_exp.mpr ((neg_le_abs _).trans hbr |>.trans (by norm_num))).trans
        exp_half_lt_two.le
    refine ⟨?_, hu⟩
    calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      _ ≤ (Real.exp (-(b * r)))⁻¹ := inv_anti₀ (Real.exp_pos _) hl
      _ = Real.exp (b * r) := by rw [Real.exp_neg, inv_inv]
  have hEP_bnd : 1 / 2 ≤ EPReal Fq r P ∧ EPReal Fq r P ≤ 2 := by
    rw [EPReal_def]
    change 1 / 2 ≤ w0 + w * (ea + eb) ∧ w0 + w * (ea + eb) ≤ 2
    refine ⟨?_, ?_⟩
    · calc (1 / 2 : ℝ) = w0 * (1 / 2) + w * (1 / 2 + 1 / 2) := by linarith [hw_sum]
        _ ≤ w0 + w * (ea + eb) := by nlinarith [hw0_nn, hw_nn, hea_bnd.1, heb_bnd.1]
    · have hup : w0 + w * (ea + eb) ≤ w0 * 2 + w * (2 + 2) := by
        nlinarith [hw0_nn, hw_nn, hea_bnd.2, heb_bnd.2]
      linarith [hw_sum]
  have hlog_bd : |Real.log (EPReal Fq r P)| ≤ 2 * (2 * R + 5 * R ^ 2) * p⁻¹ ^ 2 := by
    have heq : EPReal Fq r P - 1 = w * ((ea - 1) + (eb - 1)) := by
      rw [EPReal_def]; change w0 + w * (ea + eb) - 1 = w * ((ea - 1) + (eb - 1))
      linarith [hw_sum]
    have hea1 : |ea - 1 - a * r| ≤ 4 * R ^ 2 * p⁻¹ ^ 2 := by
      have h1 : |ea - 1 - a * r| ≤ (a * r) ^ 2 := by
        rw [hea_eq]; exact abs_exp_sub_one_sub_id_le_sq (by linarith)
      have h2 : |a * r| ≤ 2 * R * p⁻¹ := by
        rw [abs_mul, abs_of_nonneg ha_bounds.1]
        calc a * |r| ≤ (2 * p⁻¹) * R := mul_le_mul ha_bounds.2 hr.le (abs_nonneg _) (by positivity)
          _ = 2 * R * p⁻¹ := by ring
      calc |ea - 1 - a * r| ≤ |a * r| ^ 2 := h1.trans_eq (sq_abs _).symm
        _ ≤ (2 * R * p⁻¹) ^ 2 := by gcongr
        _ = 4 * R ^ 2 * p⁻¹ ^ 2 := by ring
    have heb1 : |eb - 1 - b * r| ≤ R ^ 2 * p⁻¹ ^ 2 := by
      have h1 : |eb - 1 - b * r| ≤ (b * r) ^ 2 := by
        rw [heb_eq]; exact abs_exp_sub_one_sub_id_le_sq (by linarith)
      have h2 : |b * r| ≤ R * p⁻¹ := by
        rw [abs_mul]
        calc |b| * |r| ≤ p⁻¹ * R := mul_le_mul hba_abs hr.le (abs_nonneg _) (by positivity)
          _ = R * p⁻¹ := by ring
      calc |eb - 1 - b * r| ≤ |b * r| ^ 2 := h1.trans_eq (sq_abs _).symm
        _ ≤ (R * p⁻¹) ^ 2 := by gcongr
        _ = R ^ 2 * p⁻¹ ^ 2 := by ring
    have habr : |(a + b) * r| ≤ 2 * R * p⁻¹ ^ 2 := by
      rw [abs_mul, abs_of_nonneg hab_sum.1]
      calc (a + b) * |r| ≤ (2 * p⁻¹ ^ 2) * R :=
            mul_le_mul hab_sum.2 hr.le (abs_nonneg _) (by positivity)
        _ = 2 * R * p⁻¹ ^ 2 := by ring
    have hsum_abs : |(ea - 1) + (eb - 1)| ≤ (2 * R + 5 * R ^ 2) * p⁻¹ ^ 2 := by
      have hid : (ea - 1) + (eb - 1) = (a + b) * r + (ea - 1 - a * r) + (eb - 1 - b * r) := by
        ring
      rw [hid]
      calc |(a + b) * r + (ea - 1 - a * r) + (eb - 1 - b * r)|
          ≤ |(a + b) * r| + |ea - 1 - a * r| + |eb - 1 - b * r| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ 2 * R * p⁻¹ ^ 2 + 4 * R ^ 2 * p⁻¹ ^ 2 + R ^ 2 * p⁻¹ ^ 2 :=
            add_le_add (add_le_add habr hea1) heb1
        _ = (2 * R + 5 * R ^ 2) * p⁻¹ ^ 2 := by ring
    have hEP_sub : |EPReal Fq r P - 1| ≤ (2 * R + 5 * R ^ 2) * p⁻¹ ^ 2 := by
      rw [heq, abs_mul, abs_of_nonneg hw_nn]
      exact (mul_le_mul hw_le hsum_abs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    calc |Real.log (EPReal Fq r P)| ≤ 2 * |EPReal Fq r P - 1| :=
          abs_log_le_two_mul_abs_sub_one hEP_bnd.1
      _ ≤ 2 * ((2 * R + 5 * R ^ 2) * p⁻¹ ^ 2) := by gcongr
      _ = 2 * (2 * R + 5 * R ^ 2) * p⁻¹ ^ 2 := by ring
  have hd1_bd : |epRealDeriv1 Fq r P| ≤ (4 + 12 * R) * p⁻¹ ^ 2 := by
    have hba_le : |b - a| ≤ 3 * p⁻¹ := by
      have ha_abs : |a| ≤ 2 * p⁻¹ := by rw [abs_of_nonneg ha_bounds.1]; exact ha_bounds.2
      exact (abs_sub b a).trans (add_le_add hba_abs ha_abs |>.trans_eq (by ring))
    have hbar3 : |(b - a) * r| ≤ 3 * R * p⁻¹ := by
      rw [abs_mul]
      exact (mul_le_mul hba_le hr.le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hbar1 : |(b - a) * r| ≤ 1 := by
      calc |(b - a) * r| ≤ 3 * R * p⁻¹ := hbar3
        _ ≤ 3 * R * (4 * R)⁻¹ := by gcongr
        _ = 3 / 4 := by field_simp
        _ ≤ 1 := by norm_num
    have hdiff_exp : |eb - ea| ≤ 12 * R * p⁻¹ := by
      have hid : eb - ea = ea * (Real.exp ((b - a) * r) - 1) := by
        rw [hea_eq, heb_eq, mul_sub, mul_one, ← Real.exp_add]; congr 1
        simp [sub_eq_add_neg, add_mul]
      rw [hid, abs_mul, abs_of_nonneg (by linarith [hea_bnd.1] : 0 ≤ ea)]
      calc ea * |Real.exp ((b - a) * r) - 1|
          ≤ 2 * (2 * |(b - a) * r|) :=
            mul_le_mul hea_bnd.2 (abs_exp_sub_one_le_two_mul hbar1) (abs_nonneg _) zero_le_two
        _ ≤ 2 * (2 * (3 * R * p⁻¹)) := by gcongr
        _ = 12 * R * p⁻¹ := by ring
    have hsum_d1 : |a * ea + b * eb| ≤ (4 + 12 * R) * p⁻¹ ^ 2 := by
      have hid : a * ea + b * eb = (a + b) * ea + b * (eb - ea) := by ring
      rw [hid]
      calc |(a + b) * ea + b * (eb - ea)| ≤ |(a + b) * ea| + |b * (eb - ea)| := abs_add_le _ _
        _ = (a + b) * ea + |b| * |eb - ea| := by
            rw [abs_mul (a + b) ea, abs_mul b (eb - ea), abs_of_nonneg hab_sum.1,
              abs_of_nonneg (by linarith [hea_bnd.1] : 0 ≤ ea)]
        _ ≤ (2 * p⁻¹ ^ 2) * 2 + p⁻¹ * (12 * R * p⁻¹) := add_le_add
            (mul_le_mul hab_sum.2 hea_bnd.2 (by linarith [hea_bnd.1]) (by positivity))
            (mul_le_mul hba_abs hdiff_exp (abs_nonneg _) (by positivity))
        _ = (4 + 12 * R) * p⁻¹ ^ 2 := by ring
    rw [epRealDeriv1_def]
    change |w * (a * ea + b * eb)| ≤ (4 + 12 * R) * p⁻¹ ^ 2
    rw [abs_mul, abs_of_nonneg hw_nn]
    exact (mul_le_mul hw_le hsum_d1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hd2_bd : |epRealDeriv2 Fq r P| ≤ 10 * p⁻¹ ^ 2 := by
    rw [epRealDeriv2_def]
    change |w * (a ^ 2 * ea + b ^ 2 * eb)| ≤ 10 * p⁻¹ ^ 2
    rw [abs_mul, abs_of_nonneg hw_nn]
    have ha2 : a ^ 2 ≤ 4 * p⁻¹ ^ 2 :=
      (pow_le_pow_left₀ ha_bounds.1 ha_bounds.2 2).trans_eq (by ring)
    have hb2 : b ^ 2 ≤ p⁻¹ ^ 2 := by
      rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hba_abs 2
    calc w * |a ^ 2 * ea + b ^ 2 * eb| ≤ 1 * (|a ^ 2 * ea| + |b ^ 2 * eb|) :=
          mul_le_mul hw_le (abs_add_le _ _) (abs_nonneg _) zero_le_one
      _ = a ^ 2 * ea + b ^ 2 * eb := by
          rw [one_mul, abs_mul (a ^ 2) ea, abs_mul (b ^ 2) eb, abs_sq a, abs_sq b,
            abs_of_nonneg (by linarith [hea_bnd.1] : 0 ≤ ea),
            abs_of_nonneg (by linarith [heb_bnd.1] : 0 ≤ eb)]
      _ ≤ (4 * p⁻¹ ^ 2) * 2 + p⁻¹ ^ 2 * 2 := add_le_add
          (mul_le_mul ha2 hea_bnd.2 (by linarith [hea_bnd.1]) (by positivity))
          (mul_le_mul hb2 heb_bnd.2 (by linarith [heb_bnd.1]) (by positivity))
      _ = 10 * p⁻¹ ^ 2 := by ring
  have hd3_bd : |epRealDeriv3 Fq r P| ≤ 9 * p⁻¹ ^ 2 := by
    rw [epRealDeriv3_def]
    change |w * (a ^ 3 * ea + b ^ 3 * eb)| ≤ 9 * p⁻¹ ^ 2
    rw [abs_mul, abs_of_nonneg hw_nn]
    have ha3 : |a ^ 3| ≤ 8 * p⁻¹ ^ 3 := by
      rw [abs_pow, abs_of_nonneg ha_bounds.1]
      exact (pow_le_pow_left₀ ha_bounds.1 ha_bounds.2 3).trans_eq (by ring)
    have hb3 : |b ^ 3| ≤ p⁻¹ ^ 3 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hba_abs 3
    have hcube : p⁻¹ ^ 3 ≤ (1 / 2) * p⁻¹ ^ 2 := by
      calc p⁻¹ ^ 3 = p⁻¹ * p⁻¹ ^ 2 := by ring
        _ ≤ (1 / 2) * p⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hpinv.2 (sq_nonneg _)
    calc w * |a ^ 3 * ea + b ^ 3 * eb| ≤ 1 * (|a ^ 3 * ea| + |b ^ 3 * eb|) :=
          mul_le_mul hw_le (abs_add_le _ _) (abs_nonneg _) zero_le_one
      _ = |a ^ 3| * ea + |b ^ 3| * eb := by
          rw [one_mul, abs_mul (a ^ 3) ea, abs_mul (b ^ 3) eb,
            abs_of_nonneg (by linarith [hea_bnd.1] : 0 ≤ ea),
            abs_of_nonneg (by linarith [heb_bnd.1] : 0 ≤ eb)]
      _ ≤ (8 * p⁻¹ ^ 3) * 2 + p⁻¹ ^ 3 * 2 := add_le_add
          (mul_le_mul ha3 hea_bnd.2 (by linarith [hea_bnd.1]) (by positivity))
          (mul_le_mul hb3 heb_bnd.2 (by linarith [heb_bnd.1]) (by positivity))
      _ = 18 * p⁻¹ ^ 3 := by ring
      _ ≤ 18 * ((1 / 2) * p⁻¹ ^ 2) := by gcongr
      _ = 9 * p⁻¹ ^ 2 := by ring
  have hp2_le : p⁻¹ ^ 2 ≤ 1 := by
    calc p⁻¹ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hpinv.1.le hpinv.2 2
      _ ≤ 1 := by norm_num
  have hp4_le : p⁻¹ ^ 4 ≤ p⁻¹ ^ 2 := by
    calc p⁻¹ ^ 4 = p⁻¹ ^ 2 * p⁻¹ ^ 2 := by ring
      _ ≤ 1 * p⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hp2_le (sq_nonneg _)
      _ = p⁻¹ ^ 2 := one_mul _
  have hld1 : |logEPRealDeriv1 Fq r P| ≤ 2 * (4 + 12 * R) * p⁻¹ ^ 2 := by
    rw [logEPRealDeriv1_def]
    exact (logEPRealDeriv1_abs_le (by norm_num) hEP_bnd.1 hd1_bd).trans_eq (by ring)
  have hld2 : |logEPRealDeriv2 Fq r P| ≤ 4 * (20 + (4 + 12 * R) ^ 2) * p⁻¹ ^ 2 := by
    have hsq1 : ((4 + 12 * R) * p⁻¹ ^ 2) ^ 2 ≤ (4 + 12 * R) ^ 2 * p⁻¹ ^ 2 := by
      calc ((4 + 12 * R) * p⁻¹ ^ 2) ^ 2 = (4 + 12 * R) ^ 2 * p⁻¹ ^ 4 := by ring
        _ ≤ (4 + 12 * R) ^ 2 * p⁻¹ ^ 2 := by gcongr
    rw [logEPRealDeriv2_def]
    refine (logEPRealDeriv2_abs_le (by norm_num) hEP_bnd.1 hEP_bnd.2 hd1_bd hd2_bd).trans ?_
    calc (10 * p⁻¹ ^ 2 * 2 + ((4 + 12 * R) * p⁻¹ ^ 2) ^ 2) / (1 / 2) ^ 2
        ≤ (10 * p⁻¹ ^ 2 * 2 + (4 + 12 * R) ^ 2 * p⁻¹ ^ 2) / (1 / 4) := by gcongr; norm_num
      _ = 4 * (20 + (4 + 12 * R) ^ 2) * p⁻¹ ^ 2 := by ring
  have hld3 : |logEPRealDeriv3 Fq r P| ≤
      8 * (36 + 60 * (4 + 12 * R) + 2 * (4 + 12 * R) ^ 3) * p⁻¹ ^ 2 := by
    rw [logEPRealDeriv3_def]
    refine (logEPRealDeriv3_abs_le (by norm_num) hEP_bnd.1 hEP_bnd.2 hd1_bd hd2_bd hd3_bd).trans ?_
    have hterm2 : 3 * ((4 + 12 * R) * p⁻¹ ^ 2) * (10 * p⁻¹ ^ 2) * 2 ≤
        3 * (4 + 12 * R) * (10 * p⁻¹ ^ 2) * 2 := by
      have : (4 + 12 * R) * p⁻¹ ^ 2 ≤ 4 + 12 * R := mul_le_of_le_one_right (by positivity) hp2_le
      gcongr
    have hterm3 : ((4 + 12 * R) * p⁻¹ ^ 2) ^ 3 ≤ (4 + 12 * R) ^ 3 * p⁻¹ ^ 2 := by
      have hp4_1 : p⁻¹ ^ 4 ≤ 1 := hp4_le.trans hp2_le
      calc ((4 + 12 * R) * p⁻¹ ^ 2) ^ 3 = (4 + 12 * R) ^ 3 * p⁻¹ ^ 2 * p⁻¹ ^ 4 := by ring
        _ ≤ (4 + 12 * R) ^ 3 * p⁻¹ ^ 2 * 1 := by gcongr
        _ = (4 + 12 * R) ^ 3 * p⁻¹ ^ 2 := mul_one _
    have h24 : (2 : ℝ) ^ 2 = 4 := by norm_num
    have h18 : (1 / 2 : ℝ) ^ 3 = 1 / 8 := by norm_num
    calc (9 * p⁻¹ ^ 2 * 2 ^ 2 + 3 * ((4 + 12 * R) * p⁻¹ ^ 2) * (10 * p⁻¹ ^ 2) * 2 +
          2 * ((4 + 12 * R) * p⁻¹ ^ 2) ^ 3) / (1 / 2) ^ 3
        ≤ (9 * p⁻¹ ^ 2 * 4 + 3 * (4 + 12 * R) * (10 * p⁻¹ ^ 2) * 2 +
          2 * ((4 + 12 * R) ^ 3 * p⁻¹ ^ 2)) / (1 / 8) := by
            rw [h24, h18]
            exact div_le_div_of_nonneg_right
              (add_le_add (add_le_add le_rfl hterm2) (mul_le_mul_of_nonneg_left hterm3 zero_le_two))
              (by norm_num)
      _ = 8 * (36 + 60 * (4 + 12 * R) + 2 * (4 + 12 * R) ^ 3) * p⁻¹ ^ 2 := by ring
  exact ⟨hlog_bd, hld1, hld2, hld3⟩

private lemma uniform_logEPReal_small {R : ℝ} (hR : 1 ≤ R) (P : MonicIrred Fq) {r : ℝ}
    (hr : |r| < R) (hp : (polyNorm P.1 : ℝ) < 4 * R) :
    let lo := 1 / (4 * R + 1)
    let hi := 1 + 2 * Real.exp R
    let K := (4 * R) ^ 2
    let D := 2 * Real.exp R
    |Real.log (EPReal Fq r P)| ≤ K * max (-Real.log lo) (Real.log hi) * (polyNorm P.1 : ℝ)⁻¹ ^ 2 ∧
    |logEPRealDeriv1 Fq r P| ≤ K * ((4 * R + 1) * D) * (polyNorm P.1 : ℝ)⁻¹ ^ 2 ∧
    |logEPRealDeriv2 Fq r P| ≤
      K * ((4 * R + 1) ^ 2 * (D * hi + D ^ 2)) * (polyNorm P.1 : ℝ)⁻¹ ^ 2 ∧
    |logEPRealDeriv3 Fq r P| ≤
      K * ((4 * R + 1) ^ 3 * (D * hi ^ 2 + 3 * D ^ 2 * hi + 2 * D ^ 3)) *
        (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
  intro lo hi K D
  set p : ℝ := (polyNorm P.1 : ℝ)
  have hp2 : 2 ≤ p := two_le_polyNorm_monicIrred_real P
  have hpinv := inv_polyNorm_pos_and_le_half P
  have h1p := one_sub_inv_polyNorm_pos P
  have h2p := one_add_inv_polyNorm_pos P
  set w0 : ℝ := 1 / (p + 1)
  set w : ℝ := p / (2 * (p + 1))
  set a : ℝ := -Real.log (1 - p⁻¹)
  set b : ℝ := -Real.log (1 + p⁻¹)
  set ea : ℝ := (1 - p⁻¹) ^ (-r)
  set eb : ℝ := (1 + p⁻¹) ^ (-r)
  have hw_nn : 0 ≤ w := by positivity
  have hw_le : w ≤ 1 := by dsimp only [w]; rw [div_le_one (by linarith)]; linarith
  have ha_bounds : 0 ≤ a ∧ a ≤ 1 :=
    ⟨(hpinv.1.le).trans (abs_log_one_sub_inv_le P).1,
      (abs_log_one_sub_inv_le P).2.trans (by linarith [hpinv.2])⟩
  have hba_abs : |b| ≤ 1 := by
    dsimp only [b]
    rw [abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith [hpinv.1]))]
    exact (Real.log_le_sub_one_of_pos h2p).trans (by linarith [hpinv.2])
  have hea_bnd : 0 < ea ∧ ea ≤ Real.exp R := by
    dsimp only [ea]; rw [Real.rpow_def_of_pos h1p]
    refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_⟩
    calc Real.log (1 - p⁻¹) * (-r) = a * r := by dsimp only [a]; ring
      _ ≤ |a * r| := le_abs_self _
      _ = a * |r| := by rw [abs_mul, abs_of_nonneg ha_bounds.1]
      _ ≤ 1 * R := mul_le_mul ha_bounds.2 hr.le (abs_nonneg _) zero_le_one
      _ = R := one_mul R
  have heb_bnd : 0 < eb ∧ eb ≤ Real.exp R := by
    dsimp only [eb]; rw [Real.rpow_def_of_pos h2p]
    refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_⟩
    calc Real.log (1 + p⁻¹) * (-r) = b * r := by dsimp only [b]; ring
      _ ≤ |b * r| := le_abs_self _
      _ = |b| * |r| := abs_mul _ _
      _ ≤ 1 * R := mul_le_mul hba_abs hr.le (abs_nonneg _) zero_le_one
      _ = R := one_mul R
  have hk_ge1 : 1 ≤ K * p⁻¹ ^ 2 := by
    dsimp only [K]
    rw [inv_pow, ← div_eq_mul_inv, one_le_div (sq_pos_of_pos (by linarith : 0 < p))]
    nlinarith [hp2, hp]
  have hlo_pos : 0 < lo := by dsimp only [lo]; positivity
  have hEP_lo : lo ≤ EPReal Fq r P := by
    rw [EPReal_def]; change lo ≤ w0 + w * (ea + eb)
    have hlo1 : lo ≤ w0 := by
      dsimp only [lo, w0]; exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
    linarith [mul_nonneg hw_nn (by linarith [hea_bnd.1, heb_bnd.1] : 0 ≤ ea + eb)]
  have hEP_hi : EPReal Fq r P ≤ hi := by
    rw [EPReal_def]; change w0 + w * (ea + eb) ≤ 1 + 2 * Real.exp R
    have hw0_le : w0 ≤ 1 := by dsimp only [w0]; rw [div_le_one (by linarith)]; linarith
    have hwea : w * (ea + eb) ≤ 1 * (Real.exp R + Real.exp R) :=
      mul_le_mul hw_le (add_le_add hea_bnd.2 heb_bnd.2)
        (by linarith [hea_bnd.1, heb_bnd.1]) zero_le_one
    linarith
  have hd1_sm : |epRealDeriv1 Fq r P| ≤ D := by
    rw [epRealDeriv1_def]; change |w * (a * ea + b * eb)| ≤ D
    rw [abs_mul, abs_of_nonneg hw_nn]
    have h1 : |a * ea + b * eb| ≤ D := by
      calc |a * ea + b * eb| ≤ |a * ea| + |b * eb| := abs_add_le _ _
        _ = a * ea + |b| * eb := by
            rw [abs_mul a ea, abs_mul b eb, abs_of_nonneg ha_bounds.1,
              abs_of_nonneg hea_bnd.1.le, abs_of_nonneg heb_bnd.1.le]
        _ ≤ 1 * Real.exp R + 1 * Real.exp R := add_le_add
            (mul_le_mul ha_bounds.2 hea_bnd.2 hea_bnd.1.le zero_le_one)
            (mul_le_mul hba_abs heb_bnd.2 heb_bnd.1.le zero_le_one)
        _ = D := by dsimp only [D]; ring
    exact (mul_le_mul hw_le h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hd2_sm : |epRealDeriv2 Fq r P| ≤ D := by
    rw [epRealDeriv2_def]; change |w * (a ^ 2 * ea + b ^ 2 * eb)| ≤ D
    rw [abs_mul, abs_of_nonneg hw_nn]
    have ha2 : a ^ 2 ≤ 1 := by nlinarith [ha_bounds.1, ha_bounds.2]
    have hb2 : b ^ 2 ≤ 1 := by rw [← sq_abs b]; nlinarith [hba_abs, abs_nonneg b]
    have h1 : |a ^ 2 * ea + b ^ 2 * eb| ≤ D := by
      calc |a ^ 2 * ea + b ^ 2 * eb| ≤ |a ^ 2 * ea| + |b ^ 2 * eb| := abs_add_le _ _
        _ = a ^ 2 * ea + b ^ 2 * eb := by
            rw [abs_mul (a ^ 2) ea, abs_mul (b ^ 2) eb, abs_sq a, abs_sq b,
              abs_of_nonneg hea_bnd.1.le, abs_of_nonneg heb_bnd.1.le]
        _ ≤ 1 * Real.exp R + 1 * Real.exp R := add_le_add
            (mul_le_mul ha2 hea_bnd.2 hea_bnd.1.le zero_le_one)
            (mul_le_mul hb2 heb_bnd.2 heb_bnd.1.le zero_le_one)
        _ = D := by dsimp only [D]; ring
    exact (mul_le_mul hw_le h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hd3_sm : |epRealDeriv3 Fq r P| ≤ D := by
    rw [epRealDeriv3_def]; change |w * (a ^ 3 * ea + b ^ 3 * eb)| ≤ D
    rw [abs_mul, abs_of_nonneg hw_nn]
    have ha3 : |a ^ 3| ≤ 1 := by
      rw [abs_pow, abs_of_nonneg ha_bounds.1]; exact pow_le_one₀ ha_bounds.1 ha_bounds.2
    have hb3 : |b ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hba_abs
    have h1 : |a ^ 3 * ea + b ^ 3 * eb| ≤ D := by
      calc |a ^ 3 * ea + b ^ 3 * eb| ≤ |a ^ 3 * ea| + |b ^ 3 * eb| := abs_add_le _ _
        _ = |a ^ 3| * ea + |b ^ 3| * eb := by
            rw [abs_mul (a ^ 3) ea, abs_mul (b ^ 3) eb, abs_of_nonneg hea_bnd.1.le,
              abs_of_nonneg heb_bnd.1.le]
        _ ≤ 1 * Real.exp R + 1 * Real.exp R := add_le_add
            (mul_le_mul ha3 hea_bnd.2 hea_bnd.1.le zero_le_one)
            (mul_le_mul hb3 heb_bnd.2 heb_bnd.1.le zero_le_one)
        _ = D := by dsimp only [D]; ring
    exact (mul_le_mul hw_le h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hlog_bd : |Real.log (EPReal Fq r P)| ≤ K * max (-Real.log lo) (Real.log hi) * p⁻¹ ^ 2 := by
    have h1 : Real.log lo ≤ Real.log (EPReal Fq r P) := Real.log_le_log hlo_pos hEP_lo
    have h2 : Real.log (EPReal Fq r P) ≤ Real.log hi := Real.log_le_log (EPReal_pos r P) hEP_hi
    have hm : |Real.log (EPReal Fq r P)| ≤ max (-Real.log lo) (Real.log hi) :=
      abs_le.mpr ⟨by linarith [le_max_left (-Real.log lo) (Real.log hi)],
        h2.trans (le_max_right _ _)⟩
    have hM_nn : 0 ≤ max (-Real.log lo) (Real.log hi) :=
      (Real.log_nonneg (by dsimp only [hi]; linarith [Real.exp_pos R])).trans (le_max_right _ _)
    calc |Real.log (EPReal Fq r P)| ≤ max (-Real.log lo) (Real.log hi) := hm
      _ ≤ max (-Real.log lo) (Real.log hi) * (K * p⁻¹ ^ 2) :=
          le_mul_of_one_le_right hM_nn hk_ge1
      _ = K * max (-Real.log lo) (Real.log hi) * p⁻¹ ^ 2 := by ring
  have hld1 : |logEPRealDeriv1 Fq r P| ≤ K * ((4 * R + 1) * D) * p⁻¹ ^ 2 := by
    rw [logEPRealDeriv1_def]
    have h1 := logEPRealDeriv1_abs_le hlo_pos hEP_lo hd1_sm
    have hD_nn : 0 ≤ (4 * R + 1) * D := by dsimp only [D]; positivity
    calc |epRealDeriv1 Fq r P / EPReal Fq r P| ≤ D / lo := h1
      _ = (4 * R + 1) * D := by dsimp only [lo]; simp only [one_div, div_inv_eq_mul]; ring
      _ ≤ ((4 * R + 1) * D) * (K * p⁻¹ ^ 2) := le_mul_of_one_le_right hD_nn hk_ge1
      _ = K * ((4 * R + 1) * D) * p⁻¹ ^ 2 := by ring
  have hld2 : |logEPRealDeriv2 Fq r P| ≤ K * ((4 * R + 1) ^ 2 * (D * hi + D ^ 2)) * p⁻¹ ^ 2 := by
    rw [logEPRealDeriv2_def]
    have h1 := logEPRealDeriv2_abs_le hlo_pos hEP_lo hEP_hi hd1_sm hd2_sm
    have hD_nn : 0 ≤ (4 * R + 1) ^ 2 * (D * hi + D ^ 2) := by dsimp only [D, hi]; positivity
    calc |(epRealDeriv2 Fq r P * EPReal Fq r P - epRealDeriv1 Fq r P ^ 2) / EPReal Fq r P ^ 2|
        ≤ (D * hi + D ^ 2) / lo ^ 2 := h1
      _ = (4 * R + 1) ^ 2 * (D * hi + D ^ 2) := by
          dsimp only [lo]; simp only [one_div, inv_pow, div_inv_eq_mul]; ring
      _ ≤ ((4 * R + 1) ^ 2 * (D * hi + D ^ 2)) * (K * p⁻¹ ^ 2) :=
          le_mul_of_one_le_right hD_nn hk_ge1
      _ = K * ((4 * R + 1) ^ 2 * (D * hi + D ^ 2)) * p⁻¹ ^ 2 := by ring
  have hld3 : |logEPRealDeriv3 Fq r P| ≤
      K * ((4 * R + 1) ^ 3 * (D * hi ^ 2 + 3 * D ^ 2 * hi + 2 * D ^ 3)) * p⁻¹ ^ 2 := by
    rw [logEPRealDeriv3_def]
    have h1 := logEPRealDeriv3_abs_le hlo_pos hEP_lo hEP_hi hd1_sm hd2_sm hd3_sm
    have hD_nn : 0 ≤ (4 * R + 1) ^ 3 * (D * hi ^ 2 + 3 * D ^ 2 * hi + 2 * D ^ 3) := by
      dsimp only [D, hi]; positivity
    calc _ ≤ (D * hi ^ 2 + 3 * D * D * hi + 2 * D ^ 3) / lo ^ 3 := h1
      _ = (4 * R + 1) ^ 3 * (D * hi ^ 2 + 3 * D ^ 2 * hi + 2 * D ^ 3) := by
          dsimp only [lo]; simp only [one_div, inv_pow, div_inv_eq_mul]; ring
      _ ≤ ((4 * R + 1) ^ 3 * (D * hi ^ 2 + 3 * D ^ 2 * hi + 2 * D ^ 3)) * (K * p⁻¹ ^ 2) :=
          le_mul_of_one_le_right hD_nn hk_ge1
      _ = K * ((4 * R + 1) ^ 3 * (D * hi ^ 2 + 3 * D ^ 2 * hi + 2 * D ^ 3)) * p⁻¹ ^ 2 := by ring
  exact ⟨hlog_bd, hld1, hld2, hld3⟩

private lemma uniform_logEPReal_bounds {R : ℝ} (hR : 1 ≤ R) :
    ∃ C0 C1 C2 C3 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ C3 ∧
      ∀ (P : MonicIrred Fq) {r : ℝ}, r ∈ Set.Ioo (-R) R →
        |Real.log (EPReal Fq r P)| ≤ C0 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 ∧
        |logEPRealDeriv1 Fq r P| ≤ C1 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 ∧
        |logEPRealDeriv2 Fq r P| ≤ C2 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 ∧
        |logEPRealDeriv3 Fq r P| ≤ C3 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
  let lo := 1 / (4 * R + 1)
  let hi := 1 + 2 * Real.exp R
  let K := (4 * R) ^ 2
  let D := 2 * Real.exp R
  refine ⟨max (2 * (2 * R + 5 * R ^ 2)) (K * max (-Real.log lo) (Real.log hi)),
    max (2 * (4 + 12 * R)) (K * ((4 * R + 1) * D)),
    max (4 * (20 + (4 + 12 * R) ^ 2)) (K * ((4 * R + 1) ^ 2 * (D * hi + D ^ 2))),
    max (8 * (36 + 60 * (4 + 12 * R) + 2 * (4 + 12 * R) ^ 3))
      (K * ((4 * R + 1) ^ 3 * (D * hi ^ 2 + 3 * D ^ 2 * hi + 2 * D ^ 3))),
    le_max_of_le_left (by positivity), le_max_of_le_left (by positivity),
    le_max_of_le_left (by positivity), le_max_of_le_left (by positivity), fun P {r} hr => ?_⟩
  by_cases hp : 4 * R ≤ (polyNorm P.1 : ℝ)
  · obtain ⟨h0, h1, h2, h3⟩ := uniform_logEPReal_big hR P (abs_lt.mpr hr) hp
    exact ⟨h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
      h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  · obtain ⟨h0, h1, h2, h3⟩ := uniform_logEPReal_small hR P (abs_lt.mpr hr) (lt_of_not_ge hp)
    exact ⟨h0.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)),
      h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)),
      h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

theorem summable_log_EPReal (r : ℝ) :
    Summable (fun P : MonicIrred Fq => Real.log (EPReal Fq r P)) := by
  obtain ⟨C0, _, _, _, _, _, _, _, hbd⟩ := uniform_logEPReal_bounds (Fq := Fq)
    (R := max 1 (|r| + 1)) (le_max_left _ _)
  have hdom : Summable (fun P : MonicIrred Fq => C0 * (polyNorm P.1 : ℝ)⁻¹ ^ 2) :=
    (summable_polyNorm_inv_sq_monicIrred (Fq := Fq)).mul_left C0
  exact Summable.of_norm_bounded hdom fun P => by
    rw [Real.norm_eq_abs]
    exact (hbd P (abs_lt.mp (by linarith [le_max_right 1 (|r| + 1)]))).1

theorem summable_logEPRealDeriv1 (r : ℝ) :
    Summable (fun P : MonicIrred Fq => logEPRealDeriv1 Fq r P) := by
  obtain ⟨_, C1, _, _, _, _, _, _, hbd⟩ := uniform_logEPReal_bounds (Fq := Fq)
    (R := max 1 (|r| + 1)) (le_max_left _ _)
  have hdom : Summable (fun P : MonicIrred Fq => C1 * (polyNorm P.1 : ℝ)⁻¹ ^ 2) :=
    (summable_polyNorm_inv_sq_monicIrred (Fq := Fq)).mul_left C1
  exact Summable.of_norm_bounded hdom fun P => by
    rw [Real.norm_eq_abs]
    exact (hbd P (abs_lt.mp (by linarith [le_max_right 1 (|r| + 1)]))).2.1

theorem summable_logEPRealDeriv2 (r : ℝ) :
    Summable (fun P : MonicIrred Fq => logEPRealDeriv2 Fq r P) := by
  obtain ⟨_, _, C2, _, _, _, _, _, hbd⟩ := uniform_logEPReal_bounds (Fq := Fq)
    (R := max 1 (|r| + 1)) (le_max_left _ _)
  have hdom : Summable (fun P : MonicIrred Fq => C2 * (polyNorm P.1 : ℝ)⁻¹ ^ 2) :=
    (summable_polyNorm_inv_sq_monicIrred (Fq := Fq)).mul_left C2
  exact Summable.of_norm_bounded hdom fun P => by
    rw [Real.norm_eq_abs]
    exact (hbd P (abs_lt.mp (by linarith [le_max_right 1 (|r| + 1)]))).2.2.1

theorem summable_logEPRealDeriv3 (r : ℝ) :
    Summable (fun P : MonicIrred Fq => logEPRealDeriv3 Fq r P) := by
  obtain ⟨_, _, _, C3, _, _, _, _, hbd⟩ := uniform_logEPReal_bounds (Fq := Fq)
    (R := max 1 (|r| + 1)) (le_max_left _ _)
  have hdom : Summable (fun P : MonicIrred Fq => C3 * (polyNorm P.1 : ℝ)⁻¹ ^ 2) :=
    (summable_polyNorm_inv_sq_monicIrred (Fq := Fq)).mul_left C3
  exact Summable.of_norm_bounded hdom fun P => by
    rw [Real.norm_eq_abs]
    exact (hbd P (abs_lt.mp (by linarith [le_max_right 1 (|r| + 1)]))).2.2.2

/-- First derivative of `curlyLReal Fq` everywhere on `ℝ`. -/
theorem hasDerivAt_curlyLReal (r : ℝ) :
    HasDerivAt (curlyLReal Fq) (curlyLRealDeriv1 Fq r) r := by
  set R : ℝ := max 1 (|r| + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  obtain ⟨_, C1, _, _, _, _, _, _, hbd⟩ := uniform_logEPReal_bounds (Fq := Fq) hR1
  have hu : Summable (fun P : MonicIrred Fq => C1 * (polyNorm P.1 : ℝ)⁻¹ ^ 2) :=
    (summable_polyNorm_inv_sq_monicIrred (Fq := Fq)).mul_left C1
  have hr_mem : r ∈ Set.Ioo (-R) R := abs_lt.mp (by linarith [le_max_right 1 (|r| + 1)])
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR_pos⟩
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun P x _ => hasDerivAt_log_EPReal x P)
    (fun P x hx => by rw [Real.norm_eq_abs]; exact (hbd P hx).2.1)
    h0_mem (summable_log_EPReal 0) hr_mem
  have hfun : (fun x : ℝ => ∑' P : MonicIrred Fq, Real.log (EPReal Fq x P)) = curlyLReal Fq :=
    funext fun x => (curlyLReal_def x).symm
  rw [hfun, ← curlyLRealDeriv1_def] at h
  convert h

/-- Second derivative of `curlyLReal Fq` everywhere on `ℝ`. -/
theorem hasDerivAt_curlyLRealDeriv1 (r : ℝ) :
    HasDerivAt (curlyLRealDeriv1 Fq) (curlyLRealDeriv2 Fq r) r := by
  set R : ℝ := max 1 (|r| + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  obtain ⟨_, _, C2, _, _, _, _, _, hbd⟩ := uniform_logEPReal_bounds (Fq := Fq) hR1
  have hu : Summable (fun P : MonicIrred Fq => C2 * (polyNorm P.1 : ℝ)⁻¹ ^ 2) :=
    (summable_polyNorm_inv_sq_monicIrred (Fq := Fq)).mul_left C2
  have hr_mem : r ∈ Set.Ioo (-R) R := abs_lt.mp (by linarith [le_max_right 1 (|r| + 1)])
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR_pos⟩
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun P x _ => hasDerivAt_logEPRealDeriv1 x P)
    (fun P x hx => by rw [Real.norm_eq_abs]; exact (hbd P hx).2.2.1)
    h0_mem (summable_logEPRealDeriv1 0) hr_mem
  have hfun : (fun x : ℝ => ∑' P : MonicIrred Fq, logEPRealDeriv1 Fq x P) = curlyLRealDeriv1 Fq :=
    funext fun x => (curlyLRealDeriv1_def x).symm
  rw [hfun, ← curlyLRealDeriv2_def] at h
  convert h

/-- Third derivative of `curlyLReal Fq` everywhere on `ℝ`. -/
theorem hasDerivAt_curlyLRealDeriv2 (r : ℝ) :
    HasDerivAt (curlyLRealDeriv2 Fq) (curlyLRealDeriv3 Fq r) r := by
  set R : ℝ := max 1 (|r| + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  obtain ⟨_, _, _, C3, _, _, _, _, hbd⟩ := uniform_logEPReal_bounds (Fq := Fq) hR1
  have hu : Summable (fun P : MonicIrred Fq => C3 * (polyNorm P.1 : ℝ)⁻¹ ^ 2) :=
    (summable_polyNorm_inv_sq_monicIrred (Fq := Fq)).mul_left C3
  have hr_mem : r ∈ Set.Ioo (-R) R := abs_lt.mp (by linarith [le_max_right 1 (|r| + 1)])
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR_pos⟩
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun P x _ => hasDerivAt_logEPRealDeriv2 x P)
    (fun P x hx => by rw [Real.norm_eq_abs]; exact (hbd P hx).2.2.2)
    h0_mem (summable_logEPRealDeriv2 0) hr_mem
  have hfun : (fun x : ℝ => ∑' P : MonicIrred Fq, logEPRealDeriv2 Fq x P) = curlyLRealDeriv2 Fq :=
    funext fun x => (curlyLRealDeriv2_def x).symm
  rw [hfun, ← curlyLRealDeriv3_def] at h
  convert h

/-- Strict convexity: `\mathcal{L}''(r) > 0` for all `r : ℝ`. -/
theorem curlyLRealDeriv2_pos (r : ℝ) : 0 < curlyLRealDeriv2 Fq r := by
  let P0 : MonicIrred Fq := ⟨Polynomial.X, Polynomial.monic_X, Polynomial.irreducible_X⟩
  have hle : logEPRealDeriv2 Fq r P0 ≤ curlyLRealDeriv2 Fq r := by
    rw [curlyLRealDeriv2_def]
    simpa using (summable_logEPRealDeriv2 (Fq := Fq) r).sum_le_tsum {P0}
      fun P _ => (logEPRealDeriv2_pos (Fq := Fq) r P).le
  exact (logEPRealDeriv2_pos (Fq := Fq) r P0).trans_le hle

/-- Strict monotonicity of `\mathcal{L}'(r)`. -/
theorem strictMono_curlyLRealDeriv1 : StrictMono (curlyLRealDeriv1 Fq) :=
  strictMono_of_deriv_pos (fun r => (hasDerivAt_curlyLRealDeriv1 (Fq := Fq) r).deriv ▸
    curlyLRealDeriv2_pos (Fq := Fq) r)

/-- First derivative of `curlyLPsiReal Fq` everywhere on `ℝ`. -/
theorem hasDerivAt_curlyLPsiReal (r : ℝ) :
    HasDerivAt (curlyLPsiReal Fq) (curlyLPsiRealDeriv1 Fq r) r := by
  have h1 : HasDerivAt (fun x : ℝ => x * Real.log (zetaPolyAtTwo Fq))
      (Real.log (zetaPolyAtTwo Fq)) r := by
    simpa using (hasDerivAt_id r).mul_const (Real.log (zetaPolyAtTwo Fq))
  have h2 := ((hasDerivAt_curlyLReal (Fq := Fq) (-r)).comp r (hasDerivAt_neg r)).congr_deriv
    (show curlyLRealDeriv1 Fq (-r) * -1 = -curlyLRealDeriv1 Fq (-r) by ring)
  have hsum := h1.add h2
  refine hsum.congr_deriv ?_
  rw [curlyLPsiRealDeriv1_def]; ring

/-- Second derivative of `curlyLPsiReal Fq` everywhere on `ℝ`. -/
theorem hasDerivAt_curlyLPsiRealDeriv1 (r : ℝ) :
    HasDerivAt (curlyLPsiRealDeriv1 Fq) (curlyLPsiRealDeriv2 Fq r) r := by
  have h2 := ((hasDerivAt_curlyLRealDeriv1 (Fq := Fq) (-r)).comp r (hasDerivAt_neg r)).congr_deriv
    (show curlyLRealDeriv2 Fq (-r) * -1 = -curlyLRealDeriv2 Fq (-r) by ring)
  have htot := (hasDerivAt_const r (Real.log (zetaPolyAtTwo Fq))).sub h2
  refine htot.congr_deriv ?_
  rw [curlyLPsiRealDeriv2_def]; ring

/-- Third derivative of `curlyLPsiReal Fq` everywhere on `ℝ`. -/
theorem hasDerivAt_curlyLPsiRealDeriv2 (r : ℝ) :
    HasDerivAt (curlyLPsiRealDeriv2 Fq) (curlyLPsiRealDeriv3 Fq r) r := by
  have h := (hasDerivAt_curlyLRealDeriv2 (Fq := Fq) (-r)).comp r (hasDerivAt_neg r)
  refine h.congr_deriv ?_
  rw [curlyLPsiRealDeriv3_def]; ring

/-- Strict convexity of the lower-tail log-MGF: `\mathcal{L}_{\Psi}''(r) > 0` for all `r : ℝ`. -/
theorem curlyLPsiRealDeriv2_pos (r : ℝ) : 0 < curlyLPsiRealDeriv2 Fq r := by
  rw [curlyLPsiRealDeriv2_def]; exact curlyLRealDeriv2_pos (Fq := Fq) (-r)

/-- Strict monotonicity of `\mathcal{L}_{\Psi}'(r)`. -/
theorem strictMono_curlyLPsiRealDeriv1 : StrictMono (curlyLPsiRealDeriv1 Fq) :=
  strictMono_of_deriv_pos (fun r => (hasDerivAt_curlyLPsiRealDeriv1 (Fq := Fq) r).deriv ▸
    curlyLPsiRealDeriv2_pos (Fq := Fq) r)

/-- Exact MGF identity `\exp(\mathcal{L}(r)) = \mathbb{E}[L(1, \mathbb{X})^r]` for `r : ℝ`. -/
theorem exp_curlyLReal_eq_integral (r : ℝ) :
    (Real.exp (curlyLReal Fq r) : ℂ) =
      ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ (r : ℂ) ∂(randSpaceMeasure Fq) := by
  classical
  have h1 : Tendsto (fun M => Real.exp (∑ P ∈ monicIrredUpTo Fq M, Real.log (EPReal Fq r P)))
      atTop (𝓝 (Real.exp (curlyLReal Fq r))) :=
    (Real.continuous_exp.continuousAt.tendsto).comp
      ((summable_log_EPReal r).hasSum.comp tendsto_monicIrredUpTo)
  have h1c : Tendsto (fun M =>
      ((Real.exp (∑ P ∈ monicIrredUpTo Fq M, Real.log (EPReal Fq r P)) : ℝ) : ℂ))
      atTop (𝓝 (Real.exp (curlyLReal Fq r) : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto).comp h1
  have h2 : Tendsto (fun M => ∏ P ∈ monicIrredUpTo Fq M, EP Fq (r : ℂ) P)
      atTop (𝓝 (∏' P : MonicIrred Fq, EP Fq (r : ℂ) P)) :=
    (multipliable_EP (r : ℂ)).hasProd.comp tendsto_monicIrredUpTo
  have heq : ∀ M : ℕ,
      ((Real.exp (∑ P ∈ monicIrredUpTo Fq M, Real.log (EPReal Fq r P)) : ℝ) : ℂ) =
        ∏ P ∈ monicIrredUpTo Fq M, EP Fq (r : ℂ) P := fun M => by
    rw [Real.exp_sum]
    have hprod : ∏ P ∈ monicIrredUpTo Fq M, Real.exp (Real.log (EPReal Fq r P)) =
        ∏ P ∈ monicIrredUpTo Fq M, EPReal Fq r P :=
      Finset.prod_congr rfl fun P _ => Real.exp_log (EPReal_pos r P)
    rw [hprod, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun P _ => (EP_ofReal r P).symm
  rw [integral_L1Model_cpow_eq_tprod (r : ℂ)]
  exact tendsto_nhds_unique (h1c.congr heq) h2

/-- Real-valued form `\exp(\mathcal{L}(r)) = \int L(1, \mathbb{X})^r` for `r : ℝ`. -/
theorem exp_curlyLReal_eq_integral_real (r : ℝ) :
    Real.exp (curlyLReal Fq r) =
      ∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq) := by
  have h := congrArg Complex.re (exp_curlyLReal_eq_integral (Fq := Fq) r)
  rw [Complex.ofReal_re] at h
  refine h.trans ?_
  have hint := integrable_L1Model_cpow (Fq := Fq) (r : ℂ)
  change (Complex.reCLM (∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ (r : ℂ) ∂(randSpaceMeasure Fq))) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  change ((L1Model (Fq := Fq) ω : ℂ) ^ (r : ℂ)).re = L1Model (Fq := Fq) ω ^ r
  rw [← Complex.ofReal_cpow (L1Model_pos ω).le, Complex.ofReal_re]

/-- Exact lower-tail MGF identity
`\exp(\mathcal{L}_{\Psi}(r)) = \mathbb{E}[(\zeta_q(2) / L(1, \mathbb{X}))^r]`. -/
theorem exp_curlyLPsiReal_eq_integral (r : ℝ) :
    (Real.exp (curlyLPsiReal Fq r) : ℂ) =
      ∫ ω, ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^ (r : ℂ)
        ∂(randSpaceMeasure Fq) := by
  have hfun : (fun ω : RandOmega Fq =>
        ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^ (r : ℂ)) =
      fun ω => (zetaPolyAtTwo Fq : ℂ) ^ (r : ℂ) * (L1Model (Fq := Fq) ω : ℂ) ^ ((-r : ℝ) : ℂ) :=
    funext fun ω => by
      rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg zetaPolyAtTwo_pos.le
        (inv_nonneg.mpr (L1Model_pos ω).le), Complex.ofReal_inv,
        Complex.inv_cpow_ofReal_nonneg (L1Model_pos ω).le, ← Complex.cpow_neg]
      push_cast; rfl
  rw [hfun, integral_const_mul, ← exp_curlyLReal_eq_integral (-r),
    ← Complex.ofReal_cpow zetaPolyAtTwo_pos.le, ← Complex.ofReal_mul, curlyLPsiReal_def,
    Real.exp_add, Real.rpow_def_of_pos zetaPolyAtTwo_pos]
  congr 1; ring_nf

end UniformSmoothness

/-! ### 2. `Lemma 4.4`: Small-Prime and Large-Prime Local Bounds -/

section LemmaLogEPReal

variable {Fq : Type*} [Field Fq] [Finite Fq]

private lemma two_le_rpow_one_third {r : ℝ} (hr : 8 ≤ r) :
    2 ≤ r ^ ((1 : ℝ) / 3) := by
  have h8 : (2 : ℝ) ^ ((3 : ℝ)) = 8 := by norm_num
  calc (2 : ℝ) = ((2 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
    _ = (8 : ℝ) ^ ((1 : ℝ) / 3) := by rw [h8]
    _ ≤ r ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by norm_num) hr (by norm_num)

private lemma r_div_polyNorm_ge_rpow_one_third {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p)
    (hp : p ≤ r ^ ((2 : ℝ) / 3)) : r ^ ((1 : ℝ) / 3) ≤ r / p := by
  rw [le_div_iff₀ hp0]
  calc r ^ ((1 : ℝ) / 3) * p ≤ r ^ ((1 : ℝ) / 3) * r ^ ((2 : ℝ) / 3) := by gcongr
    _ = r ^ ((1 : ℝ) / 3 + (2 : ℝ) / 3) := (Real.rpow_add hr _ _).symm
    _ = r := by norm_num

private lemma r_div_polyNorm_sq_le_rpow_neg_one_third {r p : ℝ} (hr : 0 < r)
    (hp : r ^ ((2 : ℝ) / 3) < p) : r / p ^ 2 ≤ r ^ (-(1 : ℝ) / 3) := by
  have hp0 : 0 < p := (Real.rpow_pos_of_pos hr _).trans hp
  have hsq : r ^ ((4 : ℝ) / 3) ≤ p ^ 2 := by
    calc r ^ ((4 : ℝ) / 3) = (r ^ ((2 : ℝ) / 3)) ^ (2 : ℝ) := by
          rw [← Real.rpow_mul hr.le]; norm_num
      _ = (r ^ ((2 : ℝ) / 3)) ^ 2 := Real.rpow_two _
      _ ≤ p ^ 2 := by gcongr
  calc r / p ^ 2 ≤ r / r ^ ((4 : ℝ) / 3) := by gcongr
    _ = r ^ (1 : ℝ) / r ^ ((4 : ℝ) / 3) := by rw [Real.rpow_one]
    _ = r ^ ((1 : ℝ) - (4 : ℝ) / 3) := (Real.rpow_sub hr _ _).symm
    _ = r ^ (-(1 : ℝ) / 3) := by norm_num

private lemma two_mul_exp_neg_rpow_le_half {r : ℝ} (hr : 8 ≤ r) :
    2 * Real.exp (-r ^ ((1 : ℝ) / 3)) ≤ 1 / 2 := by
  have h2 : 2 ≤ r ^ ((1 : ℝ) / 3) := two_le_rpow_one_third hr
  have hexp2 : 7 < Real.exp 2 := by
    have h1 := Real.exp_one_gt_d9
    have heq : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [heq]; nlinarith
  have hle : Real.exp (-r ^ ((1 : ℝ) / 3)) ≤ (Real.exp 2)⁻¹ := by
    rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
  have hinv : (Real.exp 2)⁻¹ ≤ 1 / 7 := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hexp2.le
  linarith

private lemma one_sub_inv_rpow_le_exp_neg {r p : ℝ} (hr : 0 ≤ r) (hp1 : 0 < 1 - p⁻¹) :
    (1 - p⁻¹) ^ r ≤ Real.exp (-r * p⁻¹) := by
  have hle : 1 - p⁻¹ ≤ Real.exp (-p⁻¹) := by linarith [Real.add_one_le_exp (-p⁻¹)]
  calc (1 - p⁻¹) ^ r ≤ (Real.exp (-p⁻¹)) ^ r := Real.rpow_le_rpow hp1.le hle hr
    _ = Real.exp (-p⁻¹ * r) := by rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    _ = Real.exp (-r * p⁻¹) := by ring_nf

/-- **`Lemma 4.4` (small primes, log factor)**:
for $r \ge 8$ and $|P| \le r^{2/3}$, $|\ln E_P(r) - (-r \ln(1 - |P|^{-1}))| \le 3$. -/
theorem abs_log_EPReal_sub_of_le_rpow {r : ℝ} (hr : 8 ≤ r) {P : MonicIrred Fq}
    (hP : (polyNorm P.1 : ℝ) ≤ r ^ ((2 : ℝ) / 3)) :
    |Real.log (EPReal Fq r P) - (-r * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹))| ≤ 3 := by
  set p : ℝ := (polyNorm P.1 : ℝ)
  have hp2 : 2 ≤ p := two_le_polyNorm_monicIrred_real P
  have hp0 : 0 < p := by linarith
  have h1p := one_sub_inv_polyNorm_pos P
  have h2p := one_add_inv_polyNorm_pos P
  have hr_pos : 0 < r := by linarith
  set w : ℝ := p / (2 * (p + 1))
  set u : ℝ := (1 + p⁻¹) ^ (-r) * (1 - p⁻¹) ^ r
  set v : ℝ := (2 / p) * (1 - p⁻¹) ^ r
  have hw_pos : 0 < w := by positivity
  have hfactor : EPReal Fq r P = w * (1 - p⁻¹) ^ (-r) * (1 + u + v) := by
    rw [EPReal_def]
    change 1 / (p + 1) + w * ((1 - p⁻¹) ^ (-r) + (1 + p⁻¹) ^ (-r)) =
      w * (1 - p⁻¹) ^ (-r) * (1 + u + v)
    have hinv_r : (1 - p⁻¹) ^ (-r) * (1 - p⁻¹) ^ r = 1 := by
      rw [← Real.rpow_add h1p, neg_add_cancel, Real.rpow_zero]
    have hp_ne : p ≠ 0 := hp0.ne'
    have hp1_ne : p + 1 ≠ 0 := by linarith
    have hw_id : 1 / (p + 1) = w * (2 / p) := by dsimp only [w]; field_simp [hp_ne, hp1_ne]
    have h2_id : (1 + p⁻¹) ^ (-r) = (1 - p⁻¹) ^ (-r) * u := by
      dsimp only [u]; rw [mul_comm ((1 + p⁻¹) ^ (-r)) ((1 - p⁻¹) ^ r), ← mul_assoc, hinv_r, one_mul]
    have hv_id : 2 / p = (1 - p⁻¹) ^ (-r) * v := by
      dsimp only [v]; rw [← mul_assoc, mul_comm ((1 - p⁻¹) ^ (-r)) (2 / p), mul_assoc, hinv_r,
        mul_one]
    rw [hw_id, hv_id, h2_id]; ring
  have hu_eq : u = Real.exp (-2 * epDelta P * r) := by
    dsimp only [u]
    rw [Real.rpow_def_of_pos h2p, Real.rpow_def_of_pos h1p, ← Real.exp_add]
    congr 1
    have h1 := epMu_add_epDelta P
    have h2 := epMu_sub_epDelta P
    have hsub : Real.log (1 - p⁻¹) - Real.log (1 + p⁻¹) = -2 * epDelta P := by
      dsimp only [p]; linarith
    calc Real.log (1 + p⁻¹) * (-r) + Real.log (1 - p⁻¹) * r
        = (Real.log (1 - p⁻¹) - Real.log (1 + p⁻¹)) * r := by ring
      _ = -2 * epDelta P * r := by rw [hsub]
  have hv_le : v ≤ Real.exp (-r ^ ((1 : ℝ) / 3)) := by
    have h2p_le : 2 / p ≤ 1 := by rw [div_le_one hp0]; exact hp2
    have hrp : r ^ ((1 : ℝ) / 3) ≤ r * p⁻¹ := by
      rw [← div_eq_mul_inv]; exact r_div_polyNorm_ge_rpow_one_third hr_pos hp0 hP
    calc v = (2 / p) * (1 - p⁻¹) ^ r := rfl
      _ ≤ 1 * Real.exp (-r * p⁻¹) :=
          mul_le_mul h2p_le (one_sub_inv_rpow_le_exp_neg hr_pos.le h1p)
            (Real.rpow_nonneg h1p.le _) zero_le_one
      _ = Real.exp (-r * p⁻¹) := one_mul _
      _ ≤ Real.exp (-r ^ ((1 : ℝ) / 3)) := Real.exp_le_exp.mpr (by linarith)
  have hu_le : u ≤ Real.exp (-r ^ ((1 : ℝ) / 3)) := by
    rw [hu_eq]
    have hd : p⁻¹ ≤ epDelta P := inv_polyNorm_le_epDelta P
    have hrp : r ^ ((1 : ℝ) / 3) ≤ r * p⁻¹ := by
      rw [← div_eq_mul_inv]; exact r_div_polyNorm_ge_rpow_one_third hr_pos hp0 hP
    have hmul : r * p⁻¹ ≤ epDelta P * r := by
      rw [mul_comm r p⁻¹]; exact mul_le_mul_of_nonneg_right hd hr_pos.le
    have hrp_nn : 0 ≤ r ^ ((1 : ℝ) / 3) := by positivity
    exact Real.exp_le_exp.mpr (by linarith)
  have huv_nn : 0 ≤ u + v := by
    dsimp only [u, v]
    exact add_nonneg (mul_nonneg (Real.rpow_nonneg h2p.le _) (Real.rpow_nonneg h1p.le _))
      (mul_nonneg (by positivity) (Real.rpow_nonneg h1p.le _))
  have huv_le : u + v ≤ 1 / 2 := by
    linarith [two_mul_exp_neg_rpow_le_half hr, hu_le, hv_le]
  have hlog_rem : 0 ≤ Real.log (1 + u + v) ∧ Real.log (1 + u + v) ≤ 1 / 2 :=
    ⟨Real.log_nonneg (by linarith),
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩
  have hlog_w : -Real.log 3 ≤ Real.log w ∧ Real.log w ≤ 0 := by
    have hw_lo : (1 / 3 : ℝ) ≤ w := by
      dsimp only [w]; rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hw_hi : w ≤ 1 := by dsimp only [w]; rw [div_le_one (by linarith)]; linarith
    refine ⟨?_, Real.log_nonpos hw_pos.le hw_hi⟩
    calc -Real.log 3 = Real.log (1 / 3) := by rw [one_div, Real.log_inv]
      _ ≤ Real.log w := Real.log_le_log (by norm_num) hw_lo
  have hlog3 : Real.log 3 ≤ 2 := by
    have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.exp_one_gt_d9
      have heq : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [heq]; nlinarith
    calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) hexp2
      _ = 2 := Real.log_exp 2
  have hlog_eq : Real.log (EPReal Fq r P) =
      Real.log w + (-r * Real.log (1 - p⁻¹)) + Real.log (1 + u + v) := by
    have hpow : Real.log ((1 - p⁻¹) ^ (-r)) = -r * Real.log (1 - p⁻¹) := by
      rw [Real.rpow_def_of_pos h1p, Real.log_exp]; ring
    rw [hfactor, Real.log_mul (mul_pos hw_pos (Real.rpow_pos_of_pos h1p _)).ne' (by linarith),
      Real.log_mul hw_pos.ne' (Real.rpow_pos_of_pos h1p _).ne', hpow]
  rw [hlog_eq, show Real.log w + -r * Real.log (1 - p⁻¹) + Real.log (1 + u + v) -
      (-r * Real.log (1 - p⁻¹)) = Real.log w + Real.log (1 + u + v) by ring, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **`Lemma 4.4` (small primes, log-derivative)**:
for $r \ge 8$ and $|P| \le r^{2/3}$,
$|(E_P'/E_P)(r) - (-\ln(1 - |P|^{-1}))| \le 3 (-\ln(1 - |P|^{-1})) e^{-r^{1/3}}$. -/
theorem abs_logEPRealDeriv1_sub_of_le_rpow {r : ℝ} (hr : 8 ≤ r) {P : MonicIrred Fq}
    (hP : (polyNorm P.1 : ℝ) ≤ r ^ ((2 : ℝ) / 3)) :
    |logEPRealDeriv1 Fq r P - (-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹))| ≤
      3 * (-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) * Real.exp (-r ^ ((1 : ℝ) / 3)) := by
  set p : ℝ := (polyNorm P.1 : ℝ)
  have hp2 : 2 ≤ p := two_le_polyNorm_monicIrred_real P
  have hp0 : 0 < p := by linarith
  have h1p := one_sub_inv_polyNorm_pos P
  have h2p := one_add_inv_polyNorm_pos P
  have hr_pos : 0 < r := by linarith
  set w : ℝ := p / (2 * (p + 1))
  set a : ℝ := -Real.log (1 - p⁻¹)
  set b : ℝ := -Real.log (1 + p⁻¹)
  set u : ℝ := (1 + p⁻¹) ^ (-r) * (1 - p⁻¹) ^ r
  set v : ℝ := (2 / p) * (1 - p⁻¹) ^ r
  have ha_pos : 0 < a := (inv_polyNorm_pos_and_le_half P).1.trans_le (abs_log_one_sub_inv_le P).1
  have hb_abs : |b| ≤ a := by
    have hb_neg : b < 0 := by
      dsimp only [b]
      linarith [Real.log_pos (by linarith [(inv_polyNorm_pos_and_le_half P).1] : 1 < 1 + p⁻¹)]
    have hlog2 : Real.log (1 + p⁻¹) ≤ p⁻¹ := by simpa using Real.log_le_sub_one_of_pos h2p
    calc |b| = Real.log (1 + p⁻¹) := by
          dsimp only [b]
          rw [abs_neg, abs_of_nonneg
            (Real.log_nonneg (by linarith [(inv_polyNorm_pos_and_le_half P).1]))]
      _ ≤ p⁻¹ := hlog2
      _ ≤ a := (abs_log_one_sub_inv_le P).1
  have hw_pos : 0 < w := by positivity
  have hinv_r : (1 - p⁻¹) ^ (-r) * (1 - p⁻¹) ^ r = 1 := by
    rw [← Real.rpow_add h1p, neg_add_cancel, Real.rpow_zero]
  have hp_ne : p ≠ 0 := hp0.ne'
  have hp1_ne : p + 1 ≠ 0 := by linarith
  have hw_id : 1 / (p + 1) = w * (2 / p) := by dsimp only [w]; field_simp [hp_ne, hp1_ne]
  have h2_id : (1 + p⁻¹) ^ (-r) = (1 - p⁻¹) ^ (-r) * u := by
    dsimp only [u]
    rw [mul_comm ((1 + p⁻¹) ^ (-r)) ((1 - p⁻¹) ^ r), ← mul_assoc, hinv_r, one_mul]
  have hv_id : 2 / p = (1 - p⁻¹) ^ (-r) * v := by
    dsimp only [v]; rw [← mul_assoc, mul_comm ((1 - p⁻¹) ^ (-r)) (2 / p), mul_assoc, hinv_r,
      mul_one]
  have hEP_fac : EPReal Fq r P = w * (1 - p⁻¹) ^ (-r) * (1 + u + v) := by
    rw [EPReal_def]
    change 1 / (p + 1) + w * ((1 - p⁻¹) ^ (-r) + (1 + p⁻¹) ^ (-r)) =
      w * (1 - p⁻¹) ^ (-r) * (1 + u + v)
    rw [hw_id, hv_id, h2_id]
    ring
  have hd1_fac : epRealDeriv1 Fq r P = w * (1 - p⁻¹) ^ (-r) * (a + b * u) := by
    rw [epRealDeriv1_def]
    change w * (a * (1 - p⁻¹) ^ (-r) + b * (1 + p⁻¹) ^ (-r)) =
      w * (1 - p⁻¹) ^ (-r) * (a + b * u)
    rw [h2_id]; ring
  have hu_eq : u = Real.exp (-2 * epDelta P * r) := by
    dsimp only [u]
    rw [Real.rpow_def_of_pos h2p, Real.rpow_def_of_pos h1p, ← Real.exp_add]
    congr 1
    have h1 := epMu_add_epDelta P
    have h2 := epMu_sub_epDelta P
    have hsub : Real.log (1 - p⁻¹) - Real.log (1 + p⁻¹) = -2 * epDelta P := by
      dsimp only [p]; linarith
    calc Real.log (1 + p⁻¹) * (-r) + Real.log (1 - p⁻¹) * r
        = (Real.log (1 - p⁻¹) - Real.log (1 + p⁻¹)) * r := by ring
      _ = -2 * epDelta P * r := by rw [hsub]
  have hv_le : v ≤ Real.exp (-r ^ ((1 : ℝ) / 3)) := by
    have h2p_le : 2 / p ≤ 1 := by rw [div_le_one hp0]; exact hp2
    have hrp : r ^ ((1 : ℝ) / 3) ≤ r * p⁻¹ := by
      rw [← div_eq_mul_inv]; exact r_div_polyNorm_ge_rpow_one_third hr_pos hp0 hP
    calc v = (2 / p) * (1 - p⁻¹) ^ r := rfl
      _ ≤ 1 * Real.exp (-r * p⁻¹) :=
          mul_le_mul h2p_le (one_sub_inv_rpow_le_exp_neg hr_pos.le h1p)
            (Real.rpow_nonneg h1p.le _) zero_le_one
      _ = Real.exp (-r * p⁻¹) := one_mul _
      _ ≤ Real.exp (-r ^ ((1 : ℝ) / 3)) := Real.exp_le_exp.mpr (by linarith)
  have hu_le : u ≤ Real.exp (-r ^ ((1 : ℝ) / 3)) := by
    rw [hu_eq]
    have hd : p⁻¹ ≤ epDelta P := inv_polyNorm_le_epDelta P
    have hrp : r ^ ((1 : ℝ) / 3) ≤ r * p⁻¹ := by
      rw [← div_eq_mul_inv]; exact r_div_polyNorm_ge_rpow_one_third hr_pos hp0 hP
    have hmul : r * p⁻¹ ≤ epDelta P * r := by
      rw [mul_comm r p⁻¹]; exact mul_le_mul_of_nonneg_right hd hr_pos.le
    have hrp_nn : 0 ≤ r ^ ((1 : ℝ) / 3) := by positivity
    exact Real.exp_le_exp.mpr (by linarith)
  have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
  have hv_nn : 0 ≤ v := by dsimp only [v]; positivity
  have hden_ge : 1 ≤ 1 + u + v := by linarith
  have hC_ne : w * (1 - p⁻¹) ^ (-r) ≠ 0 :=
    (mul_pos hw_pos (Real.rpow_pos_of_pos h1p _)).ne'
  have hdiff : logEPRealDeriv1 Fq r P - a = (b * u - a * u - a * v) / (1 + u + v) := by
    rw [logEPRealDeriv1_def, hd1_fac, hEP_fac, mul_div_mul_left _ _ hC_ne,
      div_sub' (by linarith : 1 + u + v ≠ 0)]
    ring
  have hden_pos : 0 < 1 + u + v := by linarith
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  calc |b * u - a * u - a * v| / (1 + u + v)
      ≤ |b * u - a * u - a * v| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden_ge
    _ = |b * u - a * u - a * v| := div_one _
    _ ≤ |b * u| + |a * u| + |a * v| := by
        linarith [abs_sub (b * u - a * u) (a * v), abs_sub (b * u) (a * u)]
    _ = |b| * u + a * u + a * v := by
        rw [abs_mul b u, abs_mul a u, abs_mul a v, abs_of_nonneg hu_nn,
          abs_of_nonneg ha_pos.le, abs_of_nonneg hv_nn]
    _ ≤ a * Real.exp (-r ^ ((1 : ℝ) / 3)) + a * Real.exp (-r ^ ((1 : ℝ) / 3)) +
          a * Real.exp (-r ^ ((1 : ℝ) / 3)) := by
        gcongr
    _ = 3 * a * Real.exp (-r ^ ((1 : ℝ) / 3)) := by ring

/-- **`Lemma 4.4` (large primes, log factor)**:
for $r \ge 8$ and $|P| > r^{2/3}$, $|\ln E_P(r) - \ln\cosh(r/|P|)| \le 12 r / |P|^2$. -/
theorem abs_log_EPReal_sub_log_cosh_of_gt_rpow {r : ℝ} (hr : 8 ≤ r) {P : MonicIrred Fq}
    (hP : r ^ ((2 : ℝ) / 3) < (polyNorm P.1 : ℝ)) :
    |Real.log (EPReal Fq r P) - Real.log (Real.cosh (r / (polyNorm P.1 : ℝ)))| ≤
      12 * (r / (polyNorm P.1 : ℝ) ^ 2) := by
  set p : ℝ := (polyNorm P.1 : ℝ)
  have hp2 : 2 ≤ p := two_le_polyNorm_monicIrred_real P
  have hp0 : 0 < p := by linarith
  have hr_pos : 0 < r := by linarith
  set x : ℝ := r / p
  set mu : ℝ := epMu P * r
  set eta : ℝ := (epDelta P - p⁻¹) * r
  have hx_nn : 0 ≤ x := by positivity
  have hrp_le : r / p ^ 2 ≤ 1 / 2 := by
    have h1 := r_div_polyNorm_sq_le_rpow_neg_one_third hr_pos hP
    have h2 : r ^ (-(1 : ℝ) / 3) ≤ 1 / 2 := by
      have : r ^ (-(1 : ℝ) / 3) = (r ^ ((1 : ℝ) / 3))⁻¹ := by
        rw [← Real.rpow_neg hr_pos.le]; congr 1; ring
      rw [this, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hr_pos _)]
      linarith [two_le_rpow_one_third hr]
    exact h1.trans h2
  have hmu_bounds : 0 ≤ mu ∧ mu ≤ r / p ^ 2 := by
    dsimp only [mu]
    refine ⟨mul_nonneg (epMu_pos P).le hr_pos.le, ?_⟩
    calc epMu P * r ≤ p⁻¹ ^ 2 * r := mul_le_mul_of_nonneg_right (epMu_le P) hr_pos.le
      _ = r / p ^ 2 := by rw [inv_pow, div_eq_mul_inv]; ring
  have heta_bounds : 0 ≤ eta ∧ eta ≤ r / p ^ 3 := by
    dsimp only [eta]
    refine ⟨mul_nonneg (sub_nonneg.mpr (inv_polyNorm_le_epDelta P)) hr_pos.le, ?_⟩
    calc (epDelta P - p⁻¹) * r ≤ p⁻¹ ^ 3 * r :=
          mul_le_mul_of_nonneg_right (by linarith [epDelta_le P]) hr_pos.le
      _ = r / p ^ 3 := by rw [inv_pow, div_eq_mul_inv]; ring
  have heta_le_half : eta ≤ 1 / 2 := by
    calc eta ≤ r / p ^ 3 := heta_bounds.2
      _ = (r / p ^ 2) * p⁻¹ := by ring
      _ ≤ (1 / 2) * (1 / 2) := mul_le_mul hrp_le (inv_polyNorm_pos_and_le_half P).2
          (inv_polyNorm_pos_and_le_half P).1.le (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have hcosh_eta : 1 ≤ Real.cosh eta ∧ Real.cosh eta - 1 ≤ eta ^ 2 := by
    refine ⟨Real.one_le_cosh eta, ?_⟩
    rw [Real.cosh_eq]
    have h1 := abs_exp_sub_one_sub_id_le_sq (by rw [abs_of_nonneg heta_bounds.1]; linarith)
    have h2 := abs_exp_sub_one_sub_id_le_sq (by rw [abs_neg, abs_of_nonneg heta_bounds.1]; linarith)
    rw [abs_le] at h1 h2
    linarith
  have hsinh_eta : 0 ≤ Real.sinh eta ∧ Real.sinh eta ≤ 2 * eta := by
    refine ⟨Real.sinh_nonneg_iff.mpr heta_bounds.1, ?_⟩
    rw [Real.sinh_eq]
    have h1 := abs_exp_sub_one_sub_id_le_sq (by rw [abs_of_nonneg heta_bounds.1]; linarith)
    have h2 := abs_exp_sub_one_sub_id_le_sq (by rw [abs_neg, abs_of_nonneg heta_bounds.1]; linarith)
    rw [abs_le] at h1 h2
    have hsq : eta ^ 2 ≤ eta := by nlinarith [heta_bounds.1, heta_le_half]
    linarith
  have hc_pos : 0 < Real.cosh x := Real.cosh_pos x
  have hc_ratio : |Real.cosh (epDelta P * r) / Real.cosh x - 1| ≤ 3 * (r / p ^ 3) := by
    have harg : epDelta P * r = x + eta := by dsimp only [x, eta]; ring
    have hadd : Real.cosh (x + eta) / Real.cosh x =
        Real.cosh eta + Real.tanh x * Real.sinh eta := by
      rw [Real.cosh_add, add_div, mul_div_cancel_left₀ _ hc_pos.ne',
        Real.tanh_eq_sinh_div_cosh]
      ring
    have hge1 : 1 ≤ Real.cosh (epDelta P * r) / Real.cosh x := by
      rw [harg, hadd]
      have ht : 0 ≤ Real.tanh x := tanh_nonneg_of_nonneg hx_nn
      nlinarith [hcosh_eta.1, hsinh_eta.1]
    rw [harg, hadd, abs_of_nonneg (sub_nonneg.mpr (by rw [← hadd, ← harg]; exact hge1))]
    have ht1 : Real.tanh x ≤ 1 := (tanh_lt_one x).le
    have ht0 : 0 ≤ Real.tanh x := tanh_nonneg_of_nonneg hx_nn
    have hts : Real.tanh x * Real.sinh eta ≤ 1 * (2 * eta) :=
      mul_le_mul ht1 hsinh_eta.2 hsinh_eta.1 zero_le_one
    calc Real.cosh eta + Real.tanh x * Real.sinh eta - 1
        = (Real.cosh eta - 1) + Real.tanh x * Real.sinh eta := by ring
      _ ≤ eta ^ 2 + 1 * (2 * eta) := add_le_add hcosh_eta.2 hts
      _ ≤ eta + 2 * eta := by nlinarith [heta_bounds.1, heta_le_half]
      _ = 3 * eta := by ring
      _ ≤ 3 * (r / p ^ 3) := by gcongr; exact heta_bounds.2
  have hexp_mu : 0 ≤ Real.exp mu - 1 ∧ Real.exp mu - 1 ≤ 2 * (r / p ^ 2) ∧ Real.exp mu ≤ 2 := by
    have hle1 : |mu| ≤ 1 := by rw [abs_of_nonneg hmu_bounds.1]; linarith [hmu_bounds.2, hrp_le]
    have h1 := abs_exp_sub_one_le_two_mul hle1
    have hnn : 0 ≤ Real.exp mu - 1 := sub_nonneg.mpr (Real.one_le_exp hmu_bounds.1)
    rw [abs_of_nonneg hnn, abs_of_nonneg hmu_bounds.1] at h1
    have h2 : Real.exp mu ≤ 2 :=
      (Real.exp_le_exp.mpr (hmu_bounds.2.trans hrp_le)).trans exp_half_lt_two.le
    exact ⟨hnn, h1.trans (by gcongr; exact hmu_bounds.2), h2⟩
  have hprod_err : |Real.exp mu * (Real.cosh (epDelta P * r) / Real.cosh x) - 1| ≤
      5 * (r / p ^ 2) := by
    have hid : Real.exp mu * (Real.cosh (epDelta P * r) / Real.cosh x) - 1 =
        (Real.exp mu - 1) + Real.exp mu * (Real.cosh (epDelta P * r) / Real.cosh x - 1) := by ring
    rw [hid]
    have hp3 : r / p ^ 3 ≤ (1 / 2) * (r / p ^ 2) := by
      have : p⁻¹ ≤ 1 / 2 := (inv_polyNorm_pos_and_le_half P).2
      calc r / p ^ 3 = (r / p ^ 2) * p⁻¹ := by ring
        _ ≤ (r / p ^ 2) * (1 / 2) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = (1 / 2) * (r / p ^ 2) := by ring
    calc |(Real.exp mu - 1) + Real.exp mu * (Real.cosh (epDelta P * r) / Real.cosh x - 1)|
        ≤ |Real.exp mu - 1| + |Real.exp mu| * |Real.cosh (epDelta P * r) / Real.cosh x - 1| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 * (r / p ^ 2) + 2 * (3 * (r / p ^ 3)) := by
          rw [abs_of_nonneg hexp_mu.1, abs_of_pos (Real.exp_pos _)]
          exact add_le_add hexp_mu.2.1
            (mul_le_mul hexp_mu.2.2 hc_ratio (abs_nonneg _) zero_le_two)
      _ ≤ 2 * (r / p ^ 2) + 2 * (3 * ((1 / 2) * (r / p ^ 2))) := by gcongr
      _ = 5 * (r / p ^ 2) := by ring
  have h1c_err : (1 / (p + 1)) * |1 / Real.cosh x - 1| ≤ r / p ^ 2 := by
    have h1_le : 1 / Real.cosh x ≤ 1 := (div_le_one hc_pos).mpr (Real.one_le_cosh x)
    rw [abs_of_nonpos (sub_nonpos.mpr h1_le)]
    have hsub_le : -(1 / Real.cosh x - 1) ≤ x := by
      by_cases hx1 : 1 ≤ x
      · have hpos : 0 < 1 / Real.cosh x := by positivity
        linarith
      · have hlt : x < 1 := lt_of_not_ge hx1
        have hlc : Real.cosh x - 1 ≤ x ^ 2 := by
          rw [Real.cosh_eq]
          have h1 := abs_exp_sub_one_sub_id_le_sq (by rw [abs_of_nonneg hx_nn]; linarith)
          have h2 := abs_exp_sub_one_sub_id_le_sq (by rw [abs_neg, abs_of_nonneg hx_nn]; linarith)
          rw [abs_le] at h1 h2; linarith
        calc -(1 / Real.cosh x - 1) = (Real.cosh x - 1) / Real.cosh x := by
              field_simp [hc_pos.ne']; ring
          _ ≤ (Real.cosh x - 1) / 1 :=
              div_le_div_of_nonneg_left (sub_nonneg.mpr (Real.one_le_cosh x)) zero_lt_one
                (Real.one_le_cosh x)
          _ = Real.cosh x - 1 := div_one _
          _ ≤ x ^ 2 := hlc
          _ ≤ x := by nlinarith [hx_nn, hlt]
    calc (1 / (p + 1)) * -(1 / Real.cosh x - 1) ≤ (1 / p) * x :=
          mul_le_mul (div_le_div_of_nonneg_left zero_le_one hp0 (by linarith)) hsub_le
            (by linarith) (by positivity)
      _ = r / p ^ 2 := by dsimp only [x]; ring
  have hratio_err : |EPReal Fq r P / Real.cosh x - 1| ≤ 6 * (r / p ^ 2) := by
    have heq : EPReal Fq r P / Real.cosh x - 1 =
        (1 / (p + 1)) * (1 / Real.cosh x - 1) +
          (p / (p + 1)) * (Real.exp mu * (Real.cosh (epDelta P * r) / Real.cosh x) - 1) := by
      rw [EPReal_eq_mu_delta_cosh]
      change (1 / (p + 1) + (p / (p + 1)) * Real.exp mu * Real.cosh (epDelta P * r)) /
          Real.cosh x - 1 = _
      have hp1_ne : p + 1 ≠ 0 := by linarith
      field_simp [hp1_ne, hc_pos.ne']
      ring
    have hp_le1 : p / (p + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    rw [heq]
    calc |(1 / (p + 1)) * (1 / Real.cosh x - 1) +
            (p / (p + 1)) * (Real.exp mu * (Real.cosh (epDelta P * r) / Real.cosh x) - 1)|
        ≤ (1 / (p + 1)) * |1 / Real.cosh x - 1| +
            (p / (p + 1)) * |Real.exp mu * (Real.cosh (epDelta P * r) / Real.cosh x) - 1| := by
          have := abs_add_le ((1 / (p + 1)) * (1 / Real.cosh x - 1))
            ((p / (p + 1)) * (Real.exp mu * (Real.cosh (epDelta P * r) / Real.cosh x) - 1))
          rwa [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (p + 1)),
            abs_of_nonneg (by positivity : 0 ≤ p / (p + 1))] at this
      _ ≤ r / p ^ 2 + 1 * (5 * (r / p ^ 2)) :=
          add_le_add h1c_err (mul_le_mul hp_le1 hprod_err (abs_nonneg _) zero_le_one)
      _ = 6 * (r / p ^ 2) := by ring
  have hratio_ge : 1 / 2 ≤ EPReal Fq r P / Real.cosh x := by
    rw [EPReal_eq_mu_delta_cosh]
    change 1 / 2 ≤ (1 / (p + 1) + (p / (p + 1)) * Real.exp mu * Real.cosh (epDelta P * r)) /
        Real.cosh x
    have hc_le : Real.cosh x ≤ Real.cosh (epDelta P * r) := by
      have harg : x ≤ epDelta P * r := by
        dsimp only [x]
        rw [div_eq_mul_inv, mul_comm r p⁻¹]
        exact mul_le_mul_of_nonneg_right (inv_polyNorm_le_epDelta P) hr_pos.le
      exact Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg hx_nn,
        abs_of_nonneg (mul_nonneg (epDelta_pos P).le hr_pos.le)])
    have hp_half : (1 / 2 : ℝ) ≤ p / (p + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hmu1 : 1 ≤ Real.exp mu := Real.one_le_exp hmu_bounds.1
    rw [le_div_iff₀ hc_pos]
    calc (1 / 2 : ℝ) * Real.cosh x ≤ (p / (p + 1)) * (Real.exp mu * Real.cosh (epDelta P * r)) :=
          mul_le_mul hp_half (by nlinarith [hc_le, hmu1, hc_pos]) hc_pos.le (by positivity)
      _ ≤ 1 / (p + 1) + (p / (p + 1)) * Real.exp mu * Real.cosh (epDelta P * r) := by
          linarith [show (0 : ℝ) ≤ 1 / (p + 1) by positivity]
  have hlog_sub : Real.log (EPReal Fq r P) - Real.log (Real.cosh x) =
      Real.log (EPReal Fq r P / Real.cosh x) :=
    (Real.log_div (EPReal_pos r P).ne' hc_pos.ne').symm
  rw [hlog_sub]
  calc |Real.log (EPReal Fq r P / Real.cosh x)|
      ≤ 2 * |EPReal Fq r P / Real.cosh x - 1| := abs_log_le_two_mul_abs_sub_one hratio_ge
    _ ≤ 2 * (6 * (r / p ^ 2)) := by gcongr
    _ = 12 * (r / p ^ 2) := by ring

/-- **`Lemma 4.4` (large primes, log-derivative)**:
for $r \ge 8$ and $|P| > r^{2/3}$,
$|(E_P'/E_P)(r) - \frac{1}{|P|}\tanh(r/|P|)| \le 6 (|P|^{-2} + r / |P|^3)$. -/
theorem abs_logEPRealDeriv1_sub_tanh_of_gt_rpow {r : ℝ} (hr : 8 ≤ r) {P : MonicIrred Fq}
    (hP : r ^ ((2 : ℝ) / 3) < (polyNorm P.1 : ℝ)) :
    |logEPRealDeriv1 Fq r P - (polyNorm P.1 : ℝ)⁻¹ * Real.tanh (r / (polyNorm P.1 : ℝ))| ≤
      6 * ((polyNorm P.1 : ℝ)⁻¹ ^ 2 + r / (polyNorm P.1 : ℝ) ^ 3) := by
  set p : ℝ := (polyNorm P.1 : ℝ)
  have hp2 : 2 ≤ p := two_le_polyNorm_monicIrred_real P
  have hp0 : 0 < p := by linarith
  have hp1_pos : 0 < p + 1 := by linarith
  have hr_pos : 0 < r := by linarith
  have h1p := one_sub_inv_polyNorm_pos P
  have h2p := one_add_inv_polyNorm_pos P
  set x : ℝ := r / p
  set mu : ℝ := epMu P * r
  set eta : ℝ := (epDelta P - p⁻¹) * r
  set y : ℝ := epDelta P * r
  set a : ℝ := -Real.log (1 - p⁻¹)
  set b : ℝ := -Real.log (1 + p⁻¹)
  set Q : ℝ := Real.exp mu * Real.cosh y
  have hQ_ge1 : 1 ≤ Q :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg (epMu_pos P).le hr_pos.le))
      (Real.one_le_cosh y)
  have hQ_pos : 0 < Q := by linarith
  have hcosh_y : Real.cosh y = (Real.exp y + Real.exp (-y)) / 2 := Real.cosh_eq y
  have hsinh_y : Real.sinh y = (Real.exp y - Real.exp (-y)) / 2 := Real.sinh_eq y
  have ha_eq : a = epMu P + epDelta P := by dsimp only [a, p]; exact (epMu_add_epDelta P).symm
  have hb_eq : b = epMu P - epDelta P := by dsimp only [b, p]; exact (epMu_sub_epDelta P).symm
  have hea_eq : (1 - p⁻¹) ^ (-r) = Real.exp mu * Real.exp y := by
    rw [Real.rpow_def_of_pos h1p, ← Real.exp_add]
    congr 1; dsimp only [mu, y]
    rw [show Real.log (1 - p⁻¹) * (-r) = (-Real.log (1 - p⁻¹)) * r by ring]
    have hsum : -Real.log (1 - p⁻¹) = epMu P + epDelta P := by
      dsimp only [p]; exact (epMu_add_epDelta P).symm
    rw [hsum]; ring
  have heb_eq : (1 + p⁻¹) ^ (-r) = Real.exp mu * Real.exp (-y) := by
    rw [Real.rpow_def_of_pos h2p, ← Real.exp_add]
    congr 1; dsimp only [mu, y]
    rw [show Real.log (1 + p⁻¹) * (-r) = (-Real.log (1 + p⁻¹)) * r by ring]
    have hdiff : -Real.log (1 + p⁻¹) = epMu P - epDelta P := by
      dsimp only [p]; exact (epMu_sub_epDelta P).symm
    rw [hdiff]; ring
  have hEP_Q : EPReal Fq r P / Q = 1 / ((p + 1) * Q) + p / (p + 1) := by
    rw [EPReal_eq_mu_delta_cosh]
    dsimp only [p, Q, mu, y]
    field_simp [hp1_pos.ne', hQ_pos.ne']
  have hd1_Q : epRealDeriv1 Fq r P / Q =
      (p / (p + 1)) * (epMu P + epDelta P * Real.tanh y) := by
    rw [epRealDeriv1_def]
    have hfac_eq : ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1)) *
        (-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) * (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) +
         -Real.log (1 + (polyNorm P.1 : ℝ)⁻¹) * (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r))) =
        (p / (2 * (p + 1))) * (a * (1 - p⁻¹) ^ (-r) + b * (1 + p⁻¹) ^ (-r)) := rfl
    rw [hfac_eq, ha_eq, hb_eq, hea_eq, heb_eq, Real.tanh_eq_sinh_div_cosh, hcosh_y, hsinh_y]
    have hcy_ne : (Real.exp y + Real.exp (-y)) / 2 ≠ 0 := by positivity
    dsimp only [Q]; rw [hcosh_y]
    field_simp [hp1_pos.ne', (Real.exp_pos mu).ne', hcy_ne]
    ring
  have hden'_ge : (2 / 3 : ℝ) ≤ EPReal Fq r P / Q := by
    rw [hEP_Q]
    have hp_ge : (2 / 3 : ℝ) ≤ p / (p + 1) := by
      rw [div_le_div_iff₀ (by norm_num) hp1_pos]; linarith
    have hnn : 0 ≤ 1 / ((p + 1) * Q) := by positivity
    linarith
  have hratio : logEPRealDeriv1 Fq r P - p⁻¹ * Real.tanh x =
      (epRealDeriv1 Fq r P / Q - (EPReal Fq r P / Q) * (p⁻¹ * Real.tanh x)) /
        (EPReal Fq r P / Q) := by
    rw [logEPRealDeriv1_def]
    field_simp [hQ_pos.ne', (EPReal_pos r P).ne']
  have hsplit : epRealDeriv1 Fq r P / Q - (EPReal Fq r P / Q) * (p⁻¹ * Real.tanh x) =
      (p / (p + 1)) * epMu P +
        (p / (p + 1)) * epDelta P * (Real.tanh y - Real.tanh x) +
        ((p / (p + 1)) * (epDelta P - p⁻¹) - 1 / (p * (p + 1) * Q)) * Real.tanh x := by
    rw [hd1_Q, hEP_Q]
    field_simp [hp0.ne', hp1_pos.ne', hQ_pos.ne']
    ring
  have heta_bounds : 0 ≤ eta ∧ eta ≤ r / p ^ 3 := by
    dsimp only [eta]
    refine ⟨mul_nonneg (sub_nonneg.mpr (inv_polyNorm_le_epDelta P)) hr_pos.le, ?_⟩
    calc (epDelta P - p⁻¹) * r ≤ p⁻¹ ^ 3 * r :=
          mul_le_mul_of_nonneg_right (by linarith [epDelta_le P]) hr_pos.le
      _ = r / p ^ 3 := by rw [inv_pow, div_eq_mul_inv]; ring
  have htanh_diff : |Real.tanh y - Real.tanh x| ≤ r / p ^ 3 := by
    have hxy : x ≤ y := by
      dsimp only [x, y]
      rw [div_eq_mul_inv, mul_comm r p⁻¹]
      exact mul_le_mul_of_nonneg_right (inv_polyNorm_le_epDelta P) hr_pos.le
    have hdiff_yx : y - x = eta := by dsimp only [x, y, eta]; ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hasDerivAt_tanh u).hasDerivWithinAt)
      (fun u _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh u)))
      convex_univ (Set.mem_univ x) (Set.mem_univ y)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff_yx, abs_of_nonneg heta_bounds.1] at hmvt
    linarith [hmvt, heta_bounds.2]
  have htanh_abs : |Real.tanh x| ≤ 1 := by
    rw [abs_of_nonneg (tanh_nonneg_of_nonneg (by positivity))]
    exact (tanh_lt_one x).le
  have hp_le1 : p / (p + 1) ≤ 1 := by rw [div_le_one hp1_pos]; linarith
  have hterm1 : |(p / (p + 1)) * epMu P| ≤ p⁻¹ ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (epMu_pos P).le)]
    calc (p / (p + 1)) * epMu P ≤ 1 * p⁻¹ ^ 2 :=
          mul_le_mul hp_le1 (epMu_le P) (epMu_pos P).le zero_le_one
      _ = p⁻¹ ^ 2 := one_mul _
  have hterm2 : |(p / (p + 1)) * epDelta P * (Real.tanh y - Real.tanh x)| ≤ r / p ^ 3 := by
    have hr_lt : r ^ ((2 : ℝ) / 3) < p := hP
    have h2delta : (p / (p + 1)) * epDelta P ≤ 1 := by
      have hp_div : p / (p + 1) ≤ 1 := hp_le1
      have hd : epDelta P ≤ 2 * p⁻¹ := epDelta_le_two_inv P
      calc (p / (p + 1)) * epDelta P ≤ (p / (p + 1)) * (2 * p⁻¹) :=
            mul_le_mul_of_nonneg_left hd (by positivity)
        _ = 2 / (p + 1) := by field_simp [hp0.ne']
        _ ≤ 1 := by rw [div_le_one hp1_pos]; linarith
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (epDelta_pos P).le)]
    calc (p / (p + 1)) * epDelta P * |Real.tanh y - Real.tanh x| ≤ 1 * (r / p ^ 3) :=
          mul_le_mul h2delta htanh_diff (abs_nonneg _) zero_le_one
      _ = r / p ^ 3 := one_mul _
  have hterm3 :
      |((p / (p + 1)) * (epDelta P - p⁻¹) - 1 / (p * (p + 1) * Q)) * Real.tanh x| ≤
        2 * p⁻¹ ^ 2 := by
    have hsub : |(p / (p + 1)) * (epDelta P - p⁻¹) - 1 / (p * (p + 1) * Q)| ≤ 2 * p⁻¹ ^ 2 := by
      have ha1 : |(p / (p + 1)) * (epDelta P - p⁻¹)| ≤ p⁻¹ ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (inv_polyNorm_le_epDelta P)))]
        have hcube : p⁻¹ ^ 3 ≤ p⁻¹ ^ 2 := by
          have := inv_polyNorm_pos_and_le_half P; nlinarith
        calc (p / (p + 1)) * (epDelta P - p⁻¹) ≤ 1 * p⁻¹ ^ 3 :=
              mul_le_mul hp_le1 (by linarith [epDelta_le P])
                (sub_nonneg.mpr (inv_polyNorm_le_epDelta P)) zero_le_one
          _ = p⁻¹ ^ 3 := one_mul _
          _ ≤ p⁻¹ ^ 2 := hcube
      have ha2 : |1 / (p * (p + 1) * Q)| ≤ p⁻¹ ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        calc 1 / (p * (p + 1) * Q) ≤ 1 / (p * p * 1) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [hQ_ge1])
          _ = p⁻¹ ^ 2 := by rw [inv_pow, one_div]; ring
      exact (abs_sub _ _).trans (add_le_add ha1 ha2 |>.trans_eq (by ring))
    rw [abs_mul]
    calc |(p / (p + 1)) * (epDelta P - p⁻¹) - 1 / (p * (p + 1) * Q)| * |Real.tanh x|
        ≤ (2 * p⁻¹ ^ 2) * 1 := mul_le_mul hsub htanh_abs (abs_nonneg _) (by positivity)
      _ = 2 * p⁻¹ ^ 2 := mul_one _
  have hnum_le : |epRealDeriv1 Fq r P / Q - (EPReal Fq r P / Q) * (p⁻¹ * Real.tanh x)| ≤
      4 * (p⁻¹ ^ 2 + r / p ^ 3) := by
    rw [hsplit]
    calc |(p / (p + 1)) * epMu P +
            (p / (p + 1)) * epDelta P * (Real.tanh y - Real.tanh x) +
            ((p / (p + 1)) * (epDelta P - p⁻¹) - 1 / (p * (p + 1) * Q)) * Real.tanh x|
        ≤ |(p / (p + 1)) * epMu P| +
            |(p / (p + 1)) * epDelta P * (Real.tanh y - Real.tanh x)| +
            |((p / (p + 1)) * (epDelta P - p⁻¹) - 1 / (p * (p + 1) * Q)) * Real.tanh x| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ p⁻¹ ^ 2 + r / p ^ 3 + 2 * p⁻¹ ^ 2 := by gcongr
      _ ≤ 4 * (p⁻¹ ^ 2 + r / p ^ 3) := by
          have : 0 ≤ p⁻¹ ^ 2 := sq_nonneg _
          have : 0 ≤ r / p ^ 3 := by positivity
          linarith
  have hden'_pos : 0 < EPReal Fq r P / Q := by linarith
  rw [hratio, abs_div, abs_of_pos hden'_pos]
  calc |epRealDeriv1 Fq r P / Q - (EPReal Fq r P / Q) * (p⁻¹ * Real.tanh x)| / (EPReal Fq r P / Q)
      ≤ (4 * (p⁻¹ ^ 2 + r / p ^ 3)) / (2 / 3) :=
        div_le_div₀ (by positivity) hnum_le (by norm_num) hden'_ge
    _ = 6 * (p⁻¹ ^ 2 + r / p ^ 3) := by ring

end LemmaLogEPReal

end Papers.arxiv_1804_09847
