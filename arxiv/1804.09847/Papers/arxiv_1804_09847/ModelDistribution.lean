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

public import Papers.arxiv_1804_09847.ModelDistributionSaddle

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Distribution of the Random Model (`Theorem 4.1` & `Theorem 1.3`)

This module completes the distribution analysis of the random Euler-product model $L(1, \mathbb{X})$
for Allysa Lumley, *Complex Moments and the distribution of Values of $L(1, \chi_D)$ over Function
Fields with Applications to Class Numbers* (`arXiv:1804.09847`, Section 1 and Section 4.1).

Re-exporting the Fubini smooth-Perron bridge (`ModelDistributionCore`) and the saddle-point
asymptotics and positivity (`ModelDistributionSaddle`), this file proves:

1. Large-$\tau$ and small-$\tau$ multiplicative shift bounds for $\Phi_{\mathbb{X}}$ and
   $\Psi_{\mathbb{X}}$ (`distnsig1X_PhiX_shift`, `distnsig1X_PsiX_shift`,
   `PhiX_shift_small_tau`, `PsiX_shift_small_tau`).
2. `Theorem 1.3`: the doubly-exponential asymptotic formulas for
   $\Phi_{\mathbb{X}}(\tau)$ and $\Psi_{\mathbb{X}}(\tau)$ (`PhiX_asymp`, `PsiX_asymp`), the
   explicit bounds on $-C_1(q^{\{\log_q \kappa(\tau)\}})$ (`distfuncX_C1_bounds`), and the
   repaired shift bounds with $q^\tau$ in place of $e^\tau$ (`PhiX_shift_repaired`,
   `PsiX_shift_repaired`).

All proofs rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_1804_09847

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped Real

section ShiftBounds

private noncomputable def shiftKernelConst (B : ℝ) : ℝ :=
  max 2 (Real.exp B + 1) * max 4 (2 * Real.exp B)

private lemma shiftKernelConst_pos (B : ℝ) : 0 < shiftKernelConst B := by
  unfold shiftKernelConst
  exact mul_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    (lt_of_lt_of_le (by norm_num) (le_max_left _ _))

private lemma norm_diff_kernel_le {c lam B : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hB : lam * c ≤ B) (t : ℝ) :
    ‖((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
        ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) *
      (Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.exp (-((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)))) /
      ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ lam * shiftKernelConst B := by
  set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
  set w : ℂ := (lam : ℂ) * s
  have hs_ne : s ≠ 0 := fun h => hc.ne' (by simpa [s] using congrArg Complex.re h)
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hw_ne : w ≠ 0 := mul_ne_zero hlam_ne hs_ne
  have hw_re : w.re = lam * c := by simp [w, s]
  have hre_le : w.re ≤ B := by linarith
  have habs_re : |w.re| ≤ B := by rw [hw_re, abs_of_pos (mul_pos hlam hc)]; exact hB
  have h1 : ‖(Complex.exp w - 1) / w‖ ≤ max 2 (Real.exp B + 1) :=
    norm_exp_sub_one_div_le_of_re_le hw_ne hre_le
  have h2 : ‖(Complex.exp w - Complex.exp (-w)) / w‖ ≤ max 4 (2 * Real.exp B) :=
    norm_exp_sub_exp_neg_div_le_of_abs_re_le hw_ne habs_re
  have hrew : ((Complex.exp w - 1) / w) * (Complex.exp w - Complex.exp (-w)) / s =
      (lam : ℂ) * (((Complex.exp w - 1) / w) * ((Complex.exp w - Complex.exp (-w)) / w)) := by
    simp only [w]; field_simp [hlam_ne, hs_ne]
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le, norm_mul]
  unfold shiftKernelConst
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul h1 h2 (norm_nonneg _) (le_trans (by norm_num) (le_max_left _ _))) hlam.le

private lemma exp_neg_abs_div_log_le_inv_sq {b₂ t : ℝ} (hb₂ : 0 < b₂) (ht : 2 ≤ |t|) :
    Real.exp (-b₂ * |t| / Real.log |t|) ≤ (1296 / b₂ ^ 3) * (t ^ 2)⁻¹ := by
  have ht_pos : 0 < |t| := by linarith
  have ht1 : 1 < |t| := by linarith
  have hlog_pos : 0 < Real.log |t| := Real.log_pos ht1
  have hlog_le : Real.log |t| ≤ 6 * |t| ^ ((1 : ℝ) / 6) := by
    have h := real_log_le_mul_rpow ht_pos (by norm_num : (0 : ℝ) < 1 / 6)
    have hinv : ((1 : ℝ) / 6)⁻¹ = 6 := by norm_num
    rwa [hinv] at h
  set u : ℝ := b₂ * |t| / Real.log |t|
  have hu_pos : 0 < u := div_pos (mul_pos hb₂ ht_pos) hlog_pos
  have hu_ge : (b₂ / 6) * |t| ^ ((5 : ℝ) / 6) ≤ u := by
    rw [show u = b₂ * |t| / Real.log |t| from rfl, le_div_iff₀ hlog_pos]
    calc (b₂ / 6) * |t| ^ ((5 : ℝ) / 6) * Real.log |t|
        ≤ (b₂ / 6) * |t| ^ ((5 : ℝ) / 6) * (6 * |t| ^ ((1 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = b₂ * (|t| ^ ((5 : ℝ) / 6) * |t| ^ ((1 : ℝ) / 6)) := by ring
      _ = b₂ * |t| := by rw [← Real.rpow_add ht_pos]; norm_num
  have hpow3 : (b₂ / 6) ^ 3 * t ^ 2 ≤ u ^ 3 := by
    have h1 : ((b₂ / 6) * |t| ^ ((5 : ℝ) / 6)) ^ 3 ≤ u ^ 3 :=
      pow_le_pow_left₀ (by positivity) hu_ge 3
    have h2 : ((b₂ / 6) * |t| ^ ((5 : ℝ) / 6)) ^ 3 = (b₂ / 6) ^ 3 * |t| ^ ((5 : ℝ) / 2) := by
      rw [mul_pow, ← Real.rpow_natCast (|t| ^ ((5 : ℝ) / 6)) 3, ← Real.rpow_mul ht_pos.le]
      norm_num
    have h3 : t ^ 2 ≤ |t| ^ ((5 : ℝ) / 2) := by
      rw [← sq_abs, ← Real.rpow_natCast |t| 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_left h3 (by positivity)) (h2 ▸ h1)
  have hexp := exp_neg_mul_pow_le hu_pos.le 3
  have hfact : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [hfact] at hexp
  have hneg : -b₂ * |t| / Real.log |t| = -u := by simp only [u]; ring
  rw [hneg]
  have ht2_pos : 0 < t ^ 2 := by nlinarith [sq_abs t]
  have hprod : (b₂ / 6) ^ 3 * t ^ 2 * Real.exp (-u) ≤ 6 :=
    le_trans (mul_le_mul_of_nonneg_right hpow3 (Real.exp_pos _).le) hexp
  have hden_pos : 0 < (b₂ / 6) ^ 3 * t ^ 2 := by positivity
  calc Real.exp (-u) ≤ 6 / ((b₂ / 6) ^ 3 * t ^ 2) := (le_div_iff₀' hden_pos).mpr hprod
    _ = (1296 / b₂ ^ 3) * (t ^ 2)⁻¹ := by field_simp [hb₂.ne', ht2_pos.ne']; ring

private lemma one_le_log_of_three_le' {r : ℝ} (hr : 3 ≤ r) : 1 ≤ Real.log r := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (le_trans (by linarith [Real.exp_one_lt_d9]) hr)

private lemma mul_sqrt_logQ_div_le_half' {Fq : Type*} [Field Fq] [Finite Fq]
    {C κ : ℝ} (hC : 0 < C)
    (hκ : max 4 ((8 * C ^ 2 / Real.log (Nat.card Fq : ℝ)) ^ 2) ≤ κ) :
    C * Real.sqrt (logQ Fq κ / κ) ≤ 1 / 2 := by
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real (Fq := Fq)
  have hlogq_pos : 0 < Real.log (Nat.card Fq : ℝ) := Real.log_pos (by linarith)
  have hκ4 : 4 ≤ κ := (le_max_left _ _).trans hκ
  have hκ_pos : 0 < κ := by linarith
  have hlog_le : Real.log κ ≤ 2 * Real.sqrt κ := by
    have h := real_log_le_mul_rpow hκ_pos (by norm_num : (0 : ℝ) < 1 / 2)
    norm_num at h; rw [← Real.sqrt_eq_rpow] at h; exact h
  have hlogQ_div : logQ Fq κ / κ ≤ 2 / (Real.log (Nat.card Fq : ℝ) * Real.sqrt κ) := by
    rw [logQ_def, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc Real.log κ * (Real.log (Nat.card Fq : ℝ) * Real.sqrt κ)
        ≤ (2 * Real.sqrt κ) * (Real.log (Nat.card Fq : ℝ) * Real.sqrt κ) :=
          mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ = 2 * (Real.log (Nat.card Fq : ℝ) * κ) := by
          nlinarith [Real.mul_self_sqrt hκ_pos.le]
  have hκ_sq : 8 * C ^ 2 / Real.log (Nat.card Fq : ℝ) ≤ Real.sqrt κ :=
    Real.le_sqrt_of_sq_le ((le_max_right 4 _).trans hκ)
  have hsq_le : C ^ 2 * (logQ Fq κ / κ) ≤ (1 / 2 : ℝ) ^ 2 := by
    calc C ^ 2 * (logQ Fq κ / κ)
        ≤ C ^ 2 * (2 / (Real.log (Nat.card Fq : ℝ) * Real.sqrt κ)) :=
          mul_le_mul_of_nonneg_left hlogQ_div (by positivity)
      _ ≤ C ^ 2 * (2 / (Real.log (Nat.card Fq : ℝ) *
            (8 * C ^ 2 / Real.log (Nat.card Fq : ℝ)))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hκ_sq hlogq_pos.le)) (by positivity)
      _ = (1 / 2 : ℝ) ^ 2 := by field_simp [hC.ne', hlogq_pos.ne']; norm_num
  have hlogQ_nn : 0 ≤ logQ Fq κ / κ := by
    rw [logQ_def]
    exact div_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hlogq_pos.le) hκ_pos.le
  nlinarith [Real.sq_sqrt hlogQ_nn, Real.sqrt_nonneg (logQ Fq κ / κ)]

private lemma tailProb_shift_large_tau {Fq : Type*} [Field Fq] [Finite Fq]
    {Y : RandOmega Fq → ℝ} (hY_meas : Measurable Y) (hY_pos : ∀ ω, 0 < Y ω)
    {k L2 : ℝ → ℝ} (hk_top : Tendsto k atTop atTop)
    (hY_int : ∀ r : ℝ, Integrable (fun ω => Y ω ^ r) (randSpaceMeasure Fq))
    (hL2_asymp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ y : ℝ, 3 ≤ |y| →
      c₁ / (|y| * Real.log |y|) ≤ L2 y ∧ L2 y ≤ c₂ / (|y| * Real.log |y|))
    (hdecay : ∃ c_q r₀ b₂ : ℝ, (Nat.card Fq : ℝ) ≤ c_q ∧ 0 < r₀ ∧ 0 < b₂ ∧
      ∀ {r : ℝ} (t : ℝ), r₀ ≤ r →
        (|t| ≤ r / c_q →
          ‖∫ ω, (Y ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ ≤
            (∫ ω, Y ω ^ r ∂(randSpaceMeasure Fq)) *
              Real.exp (-b₂ * t ^ 2 / (r * Real.log r))) ∧
        (r / c_q < |t| →
          ‖∫ ω, (Y ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ ≤
            (∫ ω, Y ω ^ r ∂(randSpaceMeasure Fq)) *
              Real.exp (-b₂ * |t| / Real.log |t|)))
    (hasymp : ∃ τ₁ C₁ : ℝ, 1 < τ₁ ∧ 0 < C₁ ∧ ∀ {τ : ℝ}, τ₁ ≤ τ →
      let r := k τ
      let M := (∫ ω, Y ω ^ r ∂(randSpaceMeasure Fq)) *
        (Real.exp Real.eulerMascheroniConstant * τ) ^ (-r) /
        (r * Real.sqrt (2 * Real.pi * L2 r))
      |(randSpaceMeasure Fq).real {ω | Real.exp Real.eulerMascheroniConstant * τ < Y ω} - M| ≤
        C₁ * Real.sqrt (logQ Fq r / r) * M)
    (B : ℝ) :
    ∃ τ₀ C : ℝ, 1 < τ₀ ∧ 0 < C ∧ ∀ {τ lam : ℝ}, τ₀ ≤ τ → 0 ≤ lam → lam ≤ B * (k τ)⁻¹ →
      |(randSpaceMeasure Fq).real
          {ω | Real.exp Real.eulerMascheroniConstant * (Real.exp (-lam) * τ) < Y ω} -
        (randSpaceMeasure Fq).real
          {ω | Real.exp Real.eulerMascheroniConstant * τ < Y ω}| ≤
        C * (lam * k τ) *
          (randSpaceMeasure Fq).real {ω | Real.exp Real.eulerMascheroniConstant * τ < Y ω} := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hL2⟩ := hL2_asymp
  obtain ⟨c_q, r_dec, b₂, hcq_q, hr_dec, hb₂, hdec⟩ := hdecay
  obtain ⟨τ₁, C₁, hτ₁, hC₁, hsad⟩ := hasymp
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real (Fq := Fq)
  have hcq_pos : 0 < c_q := by linarith
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  set R_min : ℝ := max (max r_dec (2 * c_q))
    (max 4 ((8 * C₁ ^ 2 / Real.log (Nat.card Fq : ℝ)) ^ 2))
  obtain ⟨τ₂, hτ₂⟩ := Filter.eventually_atTop.mp
    (hk_top.eventually (Filter.eventually_ge_atTop R_min))
  set K_B : ℝ := shiftKernelConst B
  set C_tail : ℝ := 1296 / b₂ ^ 3
  set C_int : ℝ := Real.sqrt (Real.pi / b₂) + 2 * C_tail * c_q
  set C_fin : ℝ := 2 * ((1 / (2 * Real.pi)) * K_B * C_int) * Real.sqrt (2 * Real.pi * c₂)
  have hK_B : 0 < K_B := shiftKernelConst_pos B
  have hC_tail : 0 < C_tail := by positivity
  have hC_int : 0 < C_int := by positivity
  have hC_fin : 0 < C_fin := by positivity
  refine ⟨max τ₁ τ₂, C_fin, lt_of_lt_of_le hτ₁ (le_max_left _ _), hC_fin,
    fun {τ lam} hτ hlam_nn hlam_le => ?_⟩
  have hτ_gt1 : 1 < τ := lt_of_lt_of_le (lt_of_lt_of_le hτ₁ (le_max_left _ _)) hτ
  have hτ_pos : 0 < τ := by linarith
  set r : ℝ := k τ
  have hr_ge : R_min ≤ r := hτ₂ τ ((le_max_right _ _).trans hτ)
  have hr_dec_le : r_dec ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hr_ge
  have hr_cq : 2 * c_q ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr_ge
  have hr_4 : 4 ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr_ge
  have hr_pos : 0 < r := by linarith
  have hlogr_ge1 : 1 ≤ Real.log r := one_le_log_of_three_le' (by linarith)
  have hlogr_pos : 0 < Real.log r := by linarith
  rcases eq_or_lt_of_le hlam_nn with rfl | hlam_pos
  · simp only [neg_zero, Real.exp_zero, one_mul, sub_self, abs_zero, zero_mul]
    exact mul_nonneg (by positivity) measureReal_nonneg
  set A : ℝ := Real.exp Real.eulerMascheroniConstant * τ
  have hA_pos : 0 < A := mul_pos (Real.exp_pos _) hτ_pos
  have hmono : (randSpaceMeasure Fq).real {ω | A < Y ω} ≤
      (randSpaceMeasure Fq).real {ω | Real.exp (-lam) * A < Y ω} := by
    refine measureReal_mono fun ω hω => ?_
    have hexp_le : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact lt_of_le_of_lt (mul_le_of_le_one_left hA_pos.le hexp_le) hω
  have hrewA : Real.exp Real.eulerMascheroniConstant * (Real.exp (-lam) * τ) =
      Real.exp (-lam) * A := by simp only [A]; ring
  rw [hrewA, abs_of_nonneg (sub_nonneg.mpr hmono)]
  have hdiff := tailProb_sub_le_smoothPerron_diff hY_meas hY_pos hr_pos hlam_pos hA_pos (hY_int r)
  set M_r : ℝ := ∫ ω, Y ω ^ r ∂(randSpaceMeasure Fq)
  have hMr_nn : 0 ≤ M_r := integral_nonneg fun ω => Real.rpow_nonneg (hY_pos ω).le r
  set a : ℝ := b₂ / (r * Real.log r)
  have ha_pos : 0 < a := by positivity
  set T : ℝ := r / c_q
  have hT_ge2 : 2 ≤ T := by rw [le_div_iff₀ hcq_pos]; linarith
  have hT_pos : 0 < T := by linarith
  have hlamr_le : lam * r ≤ B := by
    have h := mul_le_mul_of_nonneg_right hlam_le hr_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ hr_pos.ne', mul_one] at h
  set g1 : ℝ → ℝ := fun t => Real.exp (-a * t ^ 2)
  set g2 : ℝ → ℝ := Set.indicator {t : ℝ | T < |t|} (fun t => C_tail * (t ^ 2)⁻¹)
  have hg1_int : Integrable g1 volume := integrable_exp_neg_mul_sq ha_pos
  have hS_meas : MeasurableSet {t : ℝ | T < |t|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hg2_int : Integrable g2 volume :=
    (integrable_indicator_iff hS_meas).mpr ((integrableOn_inv_sq_abs_gt hT_pos).const_mul C_tail)
  have hdom_int : Integrable (fun t => M_r * A ^ (-r) * (lam * K_B) * (g1 t + g2 t)) volume :=
    (hg1_int.add hg2_int).const_mul _
  have hpt : ∀ t : ℝ,
      ‖∫ ω, (Y ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ * A ^ (-r) *
        ‖((Complex.exp ((lam : ℂ) * ((r : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * ((r : ℂ) + (t : ℂ) * Complex.I))) *
          (Complex.exp ((lam : ℂ) * ((r : ℂ) + (t : ℂ) * Complex.I)) -
            Complex.exp (-((lam : ℂ) * ((r : ℂ) + (t : ℂ) * Complex.I)))) /
          ((r : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      M_r * A ^ (-r) * (lam * K_B) * (g1 t + g2 t) := by
    intro t
    have hk_le := norm_diff_kernel_le hr_pos hlam_pos hlamr_le t
    have hmom_le : ‖∫ ω, (Y ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ ≤
        M_r * (g1 t + g2 t) := by
      by_cases ht : |t| ≤ T
      · have h1 := (hdec t hr_dec_le).1 ht
        have hrew : -b₂ * t ^ 2 / (r * Real.log r) = -a * t ^ 2 := by simp only [a]; ring
        rw [hrew] at h1
        have hg2_nn : 0 ≤ g2 t :=
          Set.indicator_nonneg (fun x _ => by positivity) t
        exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hg2_nn) hMr_nn)
      · push Not at ht
        have h1 := (hdec t hr_dec_le).2 ht
        have h2 := exp_neg_abs_div_log_le_inv_sq hb₂ (hT_ge2.trans ht.le)
        have hmem : t ∈ {x : ℝ | T < |x|} := ht
        have hg2_eq : g2 t = C_tail * (t ^ 2)⁻¹ := Set.indicator_of_mem hmem _
        have hg1_nn : 0 ≤ g1 t := (Real.exp_pos _).le
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 hMr_nn).trans
          (mul_le_mul_of_nonneg_left (by rw [← hg2_eq]; linarith) hMr_nn))
    have hA_nn : 0 ≤ A ^ (-r) := Real.rpow_nonneg hA_pos.le _
    have hg_nn : 0 ≤ g1 t + g2 t :=
      add_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ => by positivity) t)
    calc ‖∫ ω, (Y ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ * A ^ (-r) *
          ‖((Complex.exp ((lam : ℂ) * ((r : ℂ) + (t : ℂ) * Complex.I)) - 1) /
              ((lam : ℂ) * ((r : ℂ) + (t : ℂ) * Complex.I))) *
            (Complex.exp ((lam : ℂ) * ((r : ℂ) + (t : ℂ) * Complex.I)) -
              Complex.exp (-((lam : ℂ) * ((r : ℂ) + (t : ℂ) * Complex.I)))) /
            ((r : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (M_r * (g1 t + g2 t)) * A ^ (-r) * (lam * K_B) := by
          gcongr
      _ = M_r * A ^ (-r) * (lam * K_B) * (g1 t + g2 t) := by ring
  have hint_le : ∫ t : ℝ,
      ‖∫ ω, (Y ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ * A ^ (-r) *
        ‖((Complex.exp ((lam : ℂ) * ((r : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * ((r : ℂ) + (t : ℂ) * Complex.I))) *
          (Complex.exp ((lam : ℂ) * ((r : ℂ) + (t : ℂ) * Complex.I)) -
            Complex.exp (-((lam : ℂ) * ((r : ℂ) + (t : ℂ) * Complex.I)))) /
          ((r : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      M_r * A ^ (-r) * (lam * K_B) * (C_int * Real.sqrt (r * Real.log r)) := by
    have hmono_int := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun t => by positivity) hdom_int
      (Filter.Eventually.of_forall hpt)
    rw [integral_const_mul, integral_add hg1_int hg2_int] at hmono_int
    have hg1_val : ∫ t : ℝ, g1 t = Real.sqrt (Real.pi / b₂) * Real.sqrt (r * Real.log r) := by
      simp only [g1, integral_gaussian]
      rw [show Real.pi / a = (Real.pi / b₂) * (r * Real.log r) by
        simp only [a]; field_simp [hb₂.ne', hr_pos.ne', hlogr_pos.ne']]
      exact Real.sqrt_mul (by positivity) _
    have hg2_val : ∫ t : ℝ, g2 t = 2 * C_tail * c_q / r := by
      simp only [g2]
      rw [integral_indicator hS_meas, integral_const_mul, setIntegral_inv_sq_abs_gt hT_pos]
      simp only [T]; field_simp [hr_pos.ne', hcq_pos.ne']
    have hg2_le : 2 * C_tail * c_q / r ≤ 2 * C_tail * c_q * Real.sqrt (r * Real.log r) := by
      have h1 : 1 / r ≤ Real.sqrt (r * Real.log r) := by
        have hinv : 1 / r ≤ 1 := by rw [div_le_one hr_pos]; linarith
        have hsq : 1 ≤ Real.sqrt (r * Real.log r) :=
          Real.one_le_sqrt.mpr (by nlinarith)
        exact hinv.trans hsq
      calc 2 * C_tail * c_q / r = 2 * C_tail * c_q * (1 / r) := by ring
        _ ≤ 2 * C_tail * c_q * Real.sqrt (r * Real.log r) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    have hsum_le : (∫ t : ℝ, g1 t) + (∫ t : ℝ, g2 t) ≤ C_int * Real.sqrt (r * Real.log r) := by
      rw [hg1_val, hg2_val]; simp only [C_int]; linarith
    exact hmono_int.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
  have hL2_bounds := hL2 r (by rw [abs_of_pos hr_pos]; linarith)
  rw [abs_of_pos hr_pos] at hL2_bounds
  have hL2_pos : 0 < L2 r := lt_of_lt_of_le (by positivity) hL2_bounds.1
  set M : ℝ := M_r * A ^ (-r) / (r * Real.sqrt (2 * Real.pi * L2 r))
  have herr_le : C₁ * Real.sqrt (logQ Fq r / r) ≤ 1 / 2 :=
    mul_sqrt_logQ_div_le_half' hC₁ ((le_max_right _ _).trans hr_ge)
  have hM_nn : 0 ≤ M := by positivity
  have hP_ge : (1 / 2 : ℝ) * M ≤ (randSpaceMeasure Fq).real {ω | A < Y ω} := by
    have h := (abs_le.mp (hsad ((le_max_left _ _).trans hτ))).1
    nlinarith
  have hMrA_le : M_r * A ^ (-r) ≤ 2 * (randSpaceMeasure Fq).real {ω | A < Y ω} *
      (r * Real.sqrt (2 * Real.pi * c₂) / Real.sqrt (r * Real.log r)) := by
    have hsqrt_le : Real.sqrt (2 * Real.pi * L2 r) ≤
        Real.sqrt (2 * Real.pi * c₂) / Real.sqrt (r * Real.log r) := by
      rw [← Real.sqrt_div (by positivity)]
      exact Real.sqrt_le_sqrt (by
        calc 2 * Real.pi * L2 r ≤ 2 * Real.pi * (c₂ / (r * Real.log r)) :=
              mul_le_mul_of_nonneg_left hL2_bounds.2 (by positivity)
          _ = 2 * Real.pi * c₂ / (r * Real.log r) := by ring)
    have hden_pos : 0 < r * Real.sqrt (2 * Real.pi * L2 r) := by positivity
    have hM_eq : M_r * A ^ (-r) = M * (r * Real.sqrt (2 * Real.pi * L2 r)) := by
      simp only [M]; field_simp [hden_pos.ne']
    calc M_r * A ^ (-r) = M * (r * Real.sqrt (2 * Real.pi * L2 r)) := hM_eq
      _ ≤ (2 * (randSpaceMeasure Fq).real {ω | A < Y ω}) *
          (r * (Real.sqrt (2 * Real.pi * c₂) / Real.sqrt (r * Real.log r))) := by
        gcongr; linarith
      _ = 2 * (randSpaceMeasure Fq).real {ω | A < Y ω} *
          (r * Real.sqrt (2 * Real.pi * c₂) / Real.sqrt (r * Real.log r)) := by ring
  have hsqrt_pos : 0 < Real.sqrt (r * Real.log r) := Real.sqrt_pos.mpr (by positivity)
  calc (randSpaceMeasure Fq).real {ω | Real.exp (-lam) * A < Y ω} -
        (randSpaceMeasure Fq).real {ω | A < Y ω}
      ≤ (1 / (2 * Real.pi)) * (M_r * A ^ (-r) * (lam * K_B) *
          (C_int * Real.sqrt (r * Real.log r))) :=
        hdiff.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))
    _ = ((1 / (2 * Real.pi)) * K_B * C_int) * lam * Real.sqrt (r * Real.log r) *
          (M_r * A ^ (-r)) := by ring
    _ ≤ ((1 / (2 * Real.pi)) * K_B * C_int) * lam * Real.sqrt (r * Real.log r) *
          (2 * (randSpaceMeasure Fq).real {ω | A < Y ω} *
            (r * Real.sqrt (2 * Real.pi * c₂) / Real.sqrt (r * Real.log r))) := by
        gcongr
    _ = C_fin * (lam * r) * (randSpaceMeasure Fq).real {ω | A < Y ω} := by
        simp only [C_fin]; field_simp [hsqrt_pos.ne']

private lemma tailProb_shift_small_tau {Fq : Type*} [Field Fq]
    {Y : RandOmega Fq → ℝ} (hY_meas : Measurable Y) (hY_pos : ∀ ω, 0 < Y ω)
    (hY_int : Integrable (fun ω => Y ω ^ (1 : ℝ)) (randSpaceMeasure Fq))
    (hdecay_large : ∃ b₂ : ℝ, 0 < b₂ ∧ ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ |t| →
      ‖∫ ω, (Y ω : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ ≤
        (∫ ω, Y ω ^ (1 : ℝ) ∂(randSpaceMeasure Fq)) * Real.exp (-b₂ * |t| / Real.log |t|))
    (hP_pos : ∀ {τ : ℝ}, 0 < τ →
      0 < (randSpaceMeasure Fq).real {ω | Real.exp Real.eulerMascheroniConstant * τ < Y ω})
    {τ₀ : ℝ} (hτ₀ : 1 ≤ τ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ lam : ℝ}, 1 ≤ τ → τ ≤ τ₀ → 0 ≤ lam → lam ≤ 1 →
      |(randSpaceMeasure Fq).real
          {ω | Real.exp Real.eulerMascheroniConstant * (Real.exp (-lam) * τ) < Y ω} -
        (randSpaceMeasure Fq).real
          {ω | Real.exp Real.eulerMascheroniConstant * τ < Y ω}| ≤
        C * lam *
          (randSpaceMeasure Fq).real {ω | Real.exp Real.eulerMascheroniConstant * τ < Y ω} := by
  obtain ⟨b₂, hb₂, T₀, hT₀, hdec⟩ := hdecay_large
  set T : ℝ := max T₀ 2
  have hT_ge2 : 2 ≤ T := le_max_right _ _
  have hT_pos : 0 < T := by linarith
  set M₁ : ℝ := ∫ ω, Y ω ^ (1 : ℝ) ∂(randSpaceMeasure Fq)
  have hM₁_nn : 0 ≤ M₁ := integral_nonneg fun ω => Real.rpow_nonneg (hY_pos ω).le 1
  set K₁ : ℝ := shiftKernelConst 1
  set C_tail : ℝ := 1296 / b₂ ^ 3
  set P₀ : ℝ := (randSpaceMeasure Fq).real {ω | Real.exp Real.eulerMascheroniConstant * τ₀ < Y ω}
  have hP₀_pos : 0 < P₀ := hP_pos (by linarith)
  set eγ_inv : ℝ := (Real.exp Real.eulerMascheroniConstant)⁻¹
  have heγ_inv_pos : 0 < eγ_inv := inv_pos.mpr (Real.exp_pos _)
  set C_fin : ℝ :=
    (1 / (2 * Real.pi)) * M₁ * eγ_inv * K₁ * (2 * T + C_tail * (2 * T⁻¹)) / P₀ + 1
  have hK₁ : 0 < K₁ := shiftKernelConst_pos 1
  have hC_tail : 0 < C_tail := by positivity
  have hC_fin : 0 < C_fin := by positivity
  refine ⟨C_fin, hC_fin, fun {τ lam} hτ1 hτ_le hlam_nn hlam_le => ?_⟩
  rcases eq_or_lt_of_le hlam_nn with rfl | hlam_pos
  · simp only [neg_zero, Real.exp_zero, one_mul, sub_self, abs_zero, mul_zero, zero_mul, le_refl]
  set A : ℝ := Real.exp Real.eulerMascheroniConstant * τ
  have hA_ge : Real.exp Real.eulerMascheroniConstant ≤ A :=
    le_mul_of_one_le_right (Real.exp_pos _).le hτ1
  have hA_pos : 0 < A := lt_of_lt_of_le (Real.exp_pos _) hA_ge
  have hA_inv_le : A ^ (-(1 : ℝ)) ≤ eγ_inv := by
    rw [Real.rpow_neg_one]; exact inv_anti₀ (Real.exp_pos _) hA_ge
  have hmono : (randSpaceMeasure Fq).real {ω | A < Y ω} ≤
      (randSpaceMeasure Fq).real {ω | Real.exp (-lam) * A < Y ω} := by
    refine measureReal_mono fun ω hω => ?_
    have hexp_le : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact lt_of_le_of_lt (mul_le_of_le_one_left hA_pos.le hexp_le) hω
  have hrewA : Real.exp Real.eulerMascheroniConstant * (Real.exp (-lam) * τ) =
      Real.exp (-lam) * A := by simp only [A]; ring
  rw [hrewA, abs_of_nonneg (sub_nonneg.mpr hmono)]
  have hdiff := tailProb_sub_le_smoothPerron_diff hY_meas hY_pos one_pos hlam_pos hA_pos hY_int
  set S_in : Set ℝ := Set.Icc (-T) T
  set S_out : Set ℝ := {t : ℝ | T < |t|}
  have hSin_meas : MeasurableSet S_in := measurableSet_Icc
  have hSout_meas : MeasurableSet S_out :=
    measurableSet_lt measurable_const continuous_abs.measurable
  set g1 : ℝ → ℝ := Set.indicator S_in (fun _ => (1 : ℝ))
  set g2 : ℝ → ℝ := Set.indicator S_out (fun t => C_tail * (t ^ 2)⁻¹)
  have hg1_int : Integrable g1 volume :=
    (integrable_indicator_iff hSin_meas).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hg2_int : Integrable g2 volume :=
    (integrable_indicator_iff hSout_meas).mpr
      ((integrableOn_inv_sq_abs_gt hT_pos).const_mul C_tail)
  have hdom_int : Integrable (fun t => M₁ * eγ_inv * (lam * K₁) * (g1 t + g2 t)) volume :=
    (hg1_int.add hg2_int).const_mul _
  have hpt : ∀ t : ℝ,
      ‖∫ ω, (Y ω : ℂ) ^ (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ *
          A ^ (-(1 : ℝ)) *
        ‖((Complex.exp ((lam : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
          (Complex.exp ((lam : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
            Complex.exp (-((lam : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) /
          (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      M₁ * eγ_inv * (lam * K₁) * (g1 t + g2 t) := by
    intro t
    have hk_le := norm_diff_kernel_le one_pos hlam_pos (by linarith : lam * 1 ≤ 1) t
    have hmom_le :
        ‖∫ ω, (Y ω : ℂ) ^ (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ ≤
        M₁ * (g1 t + g2 t) := by
      by_cases ht : |t| ≤ T
      · have hmem : t ∈ S_in := abs_le.mp ht
        have hg1_eq : g1 t = 1 := Set.indicator_of_mem hmem _
        have hg2_nn : 0 ≤ g2 t := Set.indicator_nonneg (fun x _ => by positivity) t
        have htri : ‖∫ ω, (Y ω : ℂ) ^ (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
              ∂(randSpaceMeasure Fq)‖ ≤ M₁ := by
          calc ‖∫ ω, (Y ω : ℂ) ^ (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
                ∂(randSpaceMeasure Fq)‖
              ≤ ∫ ω, ‖(Y ω : ℂ) ^ (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
                ∂(randSpaceMeasure Fq) := norm_integral_le_integral_norm _
            _ = M₁ := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
              dsimp only
              rw [Complex.norm_cpow_eq_rpow_re_of_pos (hY_pos ω)]; simp
        exact htri.trans (by rw [hg1_eq]; nlinarith)
      · push Not at ht
        have ht_T0 : T₀ ≤ |t| := (le_max_left T₀ 2).trans ht.le
        have h1 := hdec t ht_T0
        simp only [Complex.ofReal_one]
        have h2 := exp_neg_abs_div_log_le_inv_sq hb₂ (hT_ge2.trans ht.le)
        have hmem : t ∈ S_out := ht
        have hg2_eq : g2 t = C_tail * (t ^ 2)⁻¹ := Set.indicator_of_mem hmem _
        have hg1_nn : 0 ≤ g1 t := Set.indicator_nonneg (fun _ _ => zero_le_one) t
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 hM₁_nn).trans
          (mul_le_mul_of_nonneg_left (by rw [← hg2_eq]; linarith) hM₁_nn))
    have hA_nn : 0 ≤ A ^ (-(1 : ℝ)) := Real.rpow_nonneg hA_pos.le _
    have hg_nn : 0 ≤ g1 t + g2 t :=
      add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
        (Set.indicator_nonneg (fun _ _ => by positivity) t)
    calc ‖∫ ω, (Y ω : ℂ) ^ (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ *
            A ^ (-(1 : ℝ)) *
          ‖((Complex.exp ((lam : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) - 1) /
              ((lam : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
            (Complex.exp ((lam : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
              Complex.exp (-((lam : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) /
            (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (M₁ * (g1 t + g2 t)) * eγ_inv * (lam * K₁) := by gcongr
      _ = M₁ * eγ_inv * (lam * K₁) * (g1 t + g2 t) := by ring
  have hint_le : ∫ t : ℝ,
      ‖∫ ω, (Y ω : ℂ) ^ (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ *
          A ^ (-(1 : ℝ)) *
        ‖((Complex.exp ((lam : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
          (Complex.exp ((lam : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
            Complex.exp (-((lam : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) /
          (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      M₁ * eγ_inv * (lam * K₁) * (2 * T + C_tail * (2 * T⁻¹)) := by
    have hmono_int := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun t => by positivity) hdom_int
      (Filter.Eventually.of_forall hpt)
    rw [integral_const_mul, integral_add hg1_int hg2_int] at hmono_int
    have hg1_val : ∫ t : ℝ, g1 t = 2 * T := by
      simp only [g1, S_in, integral_indicator hSin_meas, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ T - (-T))]
      ring
    have hg2_val : ∫ t : ℝ, g2 t = C_tail * (2 * T⁻¹) := by
      simp only [g2, S_out, integral_indicator hSout_meas, integral_const_mul,
        setIntegral_inv_sq_abs_gt hT_pos]
    rw [hg1_val, hg2_val] at hmono_int
    exact hmono_int
  have hP_ge : P₀ ≤ (randSpaceMeasure Fq).real {ω | A < Y ω} := by
    refine measureReal_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hτ_le (Real.exp_pos _).le) hω
  calc (randSpaceMeasure Fq).real {ω | Real.exp (-lam) * A < Y ω} -
        (randSpaceMeasure Fq).real {ω | A < Y ω}
      ≤ (1 / (2 * Real.pi)) * (M₁ * eγ_inv * (lam * K₁) * (2 * T + C_tail * (2 * T⁻¹))) :=
        hdiff.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))
    _ = ((1 / (2 * Real.pi)) * M₁ * eγ_inv * K₁ * (2 * T + C_tail * (2 * T⁻¹)) / P₀) *
          lam * P₀ := by
        field_simp [hP₀_pos.ne']
    _ ≤ C_fin * lam * (randSpaceMeasure Fq).real {ω | A < Y ω} := by
        have hC_ge :
            (1 / (2 * Real.pi)) * M₁ * eγ_inv * K₁ * (2 * T + C_tail * (2 * T⁻¹)) / P₀ ≤
            C_fin := by simp only [C_fin]; linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_right hC_ge hlam_pos.le) hP_ge hP₀_pos.le
          (by positivity)

private lemma set_PsiX_eq {Fq : Type*} [Field Fq] [Finite Fq] {τ : ℝ} (hτ : 0 < τ) :
    {ω : RandOmega Fq | L1Model ω < zetaPolyAtTwo Fq /
        (Real.exp Real.eulerMascheroniConstant * τ)} =
      {ω : RandOmega Fq | Real.exp Real.eulerMascheroniConstant * τ <
        zetaPolyAtTwo Fq / L1Model ω} := by
  have hA : 0 < Real.exp Real.eulerMascheroniConstant * τ :=
    mul_pos (Real.exp_pos _) hτ
  ext ω
  simp only [Set.mem_ofPred_eq, lt_div_iff₀ hA, lt_div_iff₀ (L1Model_pos ω)]
  rw [mul_comm]

end ShiftBounds

/-- `Theorem 4.1`, upper-tail multiplicative shift bound:
for large `τ` and `0 ≤ λ ≤ κ(τ)⁻¹`,
`|Φ_X(e^{-λ} τ) - Φ_X(τ)| ≤ C (λ κ(τ)) Φ_X(τ)`. -/
theorem distnsig1X_PhiX_shift (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ τ₀ C : ℝ, 1 < τ₀ ∧ 0 < C ∧ ∀ {τ lam : ℝ}, τ₀ ≤ τ → 0 ≤ lam → lam ≤ (kappa Fq τ)⁻¹ →
      |PhiX Fq (Real.exp (-lam) * τ) - PhiX Fq τ| ≤ C * (lam * kappa Fq τ) * PhiX Fq τ := by
  obtain ⟨τ₀, C, hτ₀, hC, hmain⟩ := tailProb_shift_large_tau (Fq := Fq)
    measurable_L1Model L1Model_pos tendsto_kappa_atTop integrable_L1Model_rpow
    (curlyLRealDeriv2_asymp Fq) (norm_moment_div_real_decay Fq)
    (by
      obtain ⟨τ₁, C₁, hτ₁, hC₁, h⟩ := distnsig1X_PhiX Fq
      exact ⟨τ₁, C₁, hτ₁, hC₁, fun hτ => by simpa [PhiX_def] using h hτ⟩)
    1
  refine ⟨τ₀, C, hτ₀, hC, fun {τ lam} hτ hlam_nn hlam_le => ?_⟩
  simpa [PhiX_def] using hmain hτ hlam_nn (by simpa using hlam_le)

/-- `Theorem 4.1`, lower-tail multiplicative shift bound:
for large `τ` and `0 ≤ λ ≤ κ_Ψ(τ)⁻¹`,
`|Ψ_X(e^{-λ} τ) - Ψ_X(τ)| ≤ C (λ κ_Ψ(τ)) Ψ_X(τ)`. -/
theorem distnsig1X_PsiX_shift (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ τ₀ C : ℝ, 1 < τ₀ ∧ 0 < C ∧ ∀ {τ lam : ℝ}, τ₀ ≤ τ → 0 ≤ lam → lam ≤ (kappaPsi Fq τ)⁻¹ →
      |PsiX Fq (Real.exp (-lam) * τ) - PsiX Fq τ| ≤ C * (lam * kappaPsi Fq τ) * PsiX Fq τ := by
  obtain ⟨τ₀, C, hτ₀, hC, hmain⟩ := tailProb_shift_large_tau (Fq := Fq)
    (Y := fun ω => zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω)
    (measurable_const.div measurable_L1Model)
    (fun ω => div_pos zetaPolyAtTwo_pos (L1Model_pos ω))
    tendsto_kappaPsi_atTop integrable_zetaPolyAtTwo_div_L1Model_rpow
    (curlyLPsiRealDeriv2_asymp Fq) (norm_momentPsi_div_real_decay Fq)
    (by
      obtain ⟨τ₁, C₁, hτ₁, hC₁, h⟩ := distnsig1X_PsiX Fq
      refine ⟨τ₁, C₁, hτ₁, hC₁, fun {τ} hτ => ?_⟩
      have hτp : 0 < τ := by linarith
      simpa [PsiX_def, set_PsiX_eq hτp] using h hτ)
    1
  refine ⟨τ₀, C, hτ₀, hC, fun {τ lam} hτ hlam_nn hlam_le => ?_⟩
  have hτp : 0 < τ := by linarith
  have hτ' : 0 < Real.exp (-lam) * τ := mul_pos (Real.exp_pos _) hτp
  rw [PsiX_def, PsiX_def, set_PsiX_eq hτ', set_PsiX_eq hτp]
  exact hmain hτ hlam_nn (by simpa using hlam_le)

/-- Bounded-`τ` multiplicative shift bound for `PhiX Fq`:
for `1 ≤ τ ≤ τ₀` and `0 ≤ λ ≤ 1`, `|Φ_X(e^{-λ} τ) - Φ_X(τ)| ≤ C λ Φ_X(τ)`. -/
theorem PhiX_shift_small_tau (Fq : Type*) [Field Fq] [Finite Fq] {τ₀ : ℝ} (hτ₀ : 1 ≤ τ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ lam : ℝ}, 1 ≤ τ → τ ≤ τ₀ → 0 ≤ lam → lam ≤ 1 →
      |PhiX Fq (Real.exp (-lam) * τ) - PhiX Fq τ| ≤ C * lam * PhiX Fq τ := by
  obtain ⟨b₂, hb₂, hdec⟩ := exists_large_t_moment_decay Fq
  obtain ⟨C, hC, hmain⟩ := tailProb_shift_small_tau (Fq := Fq)
    measurable_L1Model L1Model_pos (integrable_L1Model_rpow 1)
    ⟨b₂, hb₂, hdec 1⟩
    (fun hτ => by simpa [PhiX_def] using PhiX_pos Fq hτ) hτ₀
  refine ⟨C, hC, fun hτ1 hτ_le hlam_nn hlam_le => ?_⟩
  simpa [PhiX_def] using hmain hτ1 hτ_le hlam_nn hlam_le

/-- Bounded-`τ` multiplicative shift bound for `PsiX Fq`:
for `1 ≤ τ ≤ τ₀` and `0 ≤ λ ≤ 1`, `|Ψ_X(e^{-λ} τ) - Ψ_X(τ)| ≤ C λ Ψ_X(τ)`. -/
theorem PsiX_shift_small_tau (Fq : Type*) [Field Fq] [Finite Fq] {τ₀ : ℝ} (hτ₀ : 1 ≤ τ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ lam : ℝ}, 1 ≤ τ → τ ≤ τ₀ → 0 ≤ lam → lam ≤ 1 →
      |PsiX Fq (Real.exp (-lam) * τ) - PsiX Fq τ| ≤ C * lam * PsiX Fq τ := by
  obtain ⟨b₂, hb₂, hdec⟩ := exists_large_t_momentPsi_decay Fq
  obtain ⟨C, hC, hmain⟩ := tailProb_shift_small_tau (Fq := Fq)
    (Y := fun ω => zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω)
    (measurable_const.div measurable_L1Model)
    (fun ω => div_pos zetaPolyAtTwo_pos (L1Model_pos ω))
    (integrable_zetaPolyAtTwo_div_L1Model_rpow 1)
    ⟨b₂, hb₂, hdec 1⟩
    (fun hτ => by simpa [PsiX_def, set_PsiX_eq hτ] using PsiX_pos Fq hτ) hτ₀
  refine ⟨C, hC, fun {τ lam} hτ1 hτ_le hlam_nn hlam_le => ?_⟩
  have hτp : 0 < τ := by linarith
  have hτ' : 0 < Real.exp (-lam) * τ := mul_pos (Real.exp_pos _) hτp
  rw [PsiX_def, PsiX_def, set_PsiX_eq hτ', set_PsiX_eq hτp]
  exact hmain hτ1 hτ_le hlam_nn hlam_le

/-- Repaired `Eq. (1.11)` (`Theorem 1.3`) for `PhiX Fq`, with base `q^τ`
in place of `e^τ`: for large `τ` and `0 ≤ λ ≤ q^{-τ}`,
`|Φ_X(e^{-λ} τ) - Φ_X(τ)| ≤ C (λ q^τ) Φ_X(τ)`. -/
theorem PhiX_shift_repaired (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ τ₀ C : ℝ, 1 < τ₀ ∧ 0 < C ∧ ∀ {τ lam : ℝ}, τ₀ ≤ τ → 0 ≤ lam →
      lam ≤ (Nat.card Fq : ℝ) ^ (-τ) →
      |PhiX Fq (Real.exp (-lam) * τ) - PhiX Fq τ| ≤
        C * (lam * (Nat.card Fq : ℝ) ^ τ) * PhiX Fq τ := by
  obtain ⟨τ₁, c₁, c₂, hτ₁, hc₁, hc₁₂, hk_asymp⟩ := kappa_asymp_q_rpow Fq
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  obtain ⟨τ₂, C₂, hτ₂, hC₂, hshift⟩ := tailProb_shift_large_tau (Fq := Fq)
    measurable_L1Model L1Model_pos tendsto_kappa_atTop integrable_L1Model_rpow
    (curlyLRealDeriv2_asymp Fq) (norm_moment_div_real_decay Fq)
    (by
      obtain ⟨τ₃, C₃, hτ₃, hC₃, h⟩ := distnsig1X_PhiX Fq
      exact ⟨τ₃, C₃, hτ₃, hC₃, fun hτ => by simpa [PhiX_def] using h hτ⟩)
    c₂
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real (Fq := Fq)
  have hq_pos : (0 : ℝ) < (Nat.card Fq : ℝ) := by linarith
  refine ⟨max τ₁ τ₂, C₂ * c₂, lt_of_lt_of_le hτ₁ (le_max_left _ _), by positivity,
    fun {τ lam} hτ hlam_nn hlam_le => ?_⟩
  obtain ⟨hk_lo, hk_hi⟩ := hk_asymp ((le_max_left _ _).trans hτ)
  have hqτ_pos : 0 < (Nat.card Fq : ℝ) ^ τ := Real.rpow_pos_of_pos hq_pos τ
  have hk_pos : 0 < kappa Fq τ := lt_of_lt_of_le (by positivity) hk_lo
  have hlam_k : lam ≤ c₂ * (kappa Fq τ)⁻¹ := by
    calc lam ≤ (Nat.card Fq : ℝ) ^ (-τ) := hlam_le
      _ = ((Nat.card Fq : ℝ) ^ τ)⁻¹ := Real.rpow_neg hq_pos.le τ
      _ = c₂ * (c₂ * (Nat.card Fq : ℝ) ^ τ)⁻¹ := by
        field_simp [hc₂.ne', hqτ_pos.ne']
      _ ≤ c₂ * (kappa Fq τ)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hk_pos hk_hi) hc₂.le
  have h1 := hshift ((le_max_right _ _).trans hτ) hlam_nn hlam_k
  rw [← PhiX_def, ← PhiX_def] at h1
  have hPhi_nn : 0 ≤ PhiX Fq τ := by rw [PhiX_def]; exact measureReal_nonneg
  calc |PhiX Fq (Real.exp (-lam) * τ) - PhiX Fq τ|
      ≤ C₂ * (lam * kappa Fq τ) * PhiX Fq τ := h1
    _ ≤ C₂ * (lam * (c₂ * (Nat.card Fq : ℝ) ^ τ)) * PhiX Fq τ := by gcongr
    _ = C₂ * c₂ * (lam * (Nat.card Fq : ℝ) ^ τ) * PhiX Fq τ := by ring

/-- Repaired `Eq. (1.11)` (`Theorem 1.3`) for `PsiX Fq`, with base `q^τ`
in place of `e^τ`: for large `τ` and `0 ≤ λ ≤ q^{-τ}`,
`|Ψ_X(e^{-λ} τ) - Ψ_X(τ)| ≤ C (λ q^τ) Ψ_X(τ)`. -/
theorem PsiX_shift_repaired (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ τ₀ C : ℝ, 1 < τ₀ ∧ 0 < C ∧ ∀ {τ lam : ℝ}, τ₀ ≤ τ → 0 ≤ lam →
      lam ≤ (Nat.card Fq : ℝ) ^ (-τ) →
      |PsiX Fq (Real.exp (-lam) * τ) - PsiX Fq τ| ≤
        C * (lam * (Nat.card Fq : ℝ) ^ τ) * PsiX Fq τ := by
  obtain ⟨τ₁, c₁, c₂, hτ₁, hc₁, hc₁₂, hk_asymp⟩ := kappaPsi_asymp_q_rpow Fq
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  obtain ⟨τ₂, C₂, hτ₂, hC₂, hshift⟩ := tailProb_shift_large_tau (Fq := Fq)
    (Y := fun ω => zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω)
    (measurable_const.div measurable_L1Model)
    (fun ω => div_pos zetaPolyAtTwo_pos (L1Model_pos ω))
    tendsto_kappaPsi_atTop integrable_zetaPolyAtTwo_div_L1Model_rpow
    (curlyLPsiRealDeriv2_asymp Fq) (norm_momentPsi_div_real_decay Fq)
    (by
      obtain ⟨τ₃, C₃, hτ₃, hC₃, h⟩ := distnsig1X_PsiX Fq
      refine ⟨τ₃, C₃, hτ₃, hC₃, fun {τ} hτ => ?_⟩
      have hτp : 0 < τ := by linarith
      simpa [PsiX_def, set_PsiX_eq hτp] using h hτ)
    c₂
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real (Fq := Fq)
  have hq_pos : (0 : ℝ) < (Nat.card Fq : ℝ) := by linarith
  refine ⟨max τ₁ τ₂, C₂ * c₂, lt_of_lt_of_le hτ₁ (le_max_left _ _), by positivity,
    fun {τ lam} hτ hlam_nn hlam_le => ?_⟩
  obtain ⟨hk_lo, hk_hi⟩ := hk_asymp ((le_max_left _ _).trans hτ)
  have hqτ_pos : 0 < (Nat.card Fq : ℝ) ^ τ := Real.rpow_pos_of_pos hq_pos τ
  have hk_pos : 0 < kappaPsi Fq τ := lt_of_lt_of_le (by positivity) hk_lo
  have hlam_k : lam ≤ c₂ * (kappaPsi Fq τ)⁻¹ := by
    calc lam ≤ (Nat.card Fq : ℝ) ^ (-τ) := hlam_le
      _ = ((Nat.card Fq : ℝ) ^ τ)⁻¹ := Real.rpow_neg hq_pos.le τ
      _ = c₂ * (c₂ * (Nat.card Fq : ℝ) ^ τ)⁻¹ := by
        field_simp [hc₂.ne', hqτ_pos.ne']
      _ ≤ c₂ * (kappaPsi Fq τ)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hk_pos hk_hi) hc₂.le
  have hτp : 0 < τ := by linarith [lt_of_lt_of_le hτ₁ ((le_max_left τ₁ τ₂).trans hτ)]
  have hτ' : 0 < Real.exp (-lam) * τ := mul_pos (Real.exp_pos _) hτp
  have h1 := hshift ((le_max_right _ _).trans hτ) hlam_nn hlam_k
  rw [← set_PsiX_eq hτ', ← set_PsiX_eq hτp, ← PsiX_def, ← PsiX_def] at h1
  have hPsi_nn : 0 ≤ PsiX Fq τ := by rw [PsiX_def]; exact measureReal_nonneg
  calc |PsiX Fq (Real.exp (-lam) * τ) - PsiX Fq τ|
      ≤ C₂ * (lam * kappaPsi Fq τ) * PsiX Fq τ := h1
    _ ≤ C₂ * (lam * (c₂ * (Nat.card Fq : ℝ) ^ τ)) * PsiX Fq τ := by gcongr
    _ = C₂ * c₂ * (lam * (Nat.card Fq : ℝ) ^ τ) * PsiX Fq τ := by ring

section DistFuncX

private lemma logQ_div_tendsto_zero (Fq : Type*) [Field Fq] [Finite Fq] :
    Tendsto (fun τ : ℝ => logQ Fq τ / τ) atTop (𝓝 0) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real (Fq := Fq)
  have hlogq_pos : 0 < Real.log (Nat.card Fq : ℝ) := Real.log_pos (by linarith)
  have hlim : Tendsto (fun τ : ℝ => (Real.log (Nat.card Fq : ℝ))⁻¹ * (Real.log τ / τ))
      atTop (𝓝 ((Real.log (Nat.card Fq : ℝ))⁻¹ * 0)) := by
    have hlog_div : Tendsto (fun τ : ℝ => Real.log τ / τ) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact tendsto_const_nhds.mul hlog_div
  simp only [mul_zero] at hlim
  refine hlim.congr fun τ => ?_
  rw [logQ_def]; ring

private lemma abs_log_div_le_one_of_half_le {x y : ℝ} (hy : 0 < y) (h : |x - y| ≤ (1 / 2) * y) :
    0 < x ∧ |Real.log x - Real.log y| ≤ 1 := by
  have hx_lo : (1 / 2 : ℝ) * y ≤ x := by linarith [(abs_le.mp h).1]
  have hx_hi : x ≤ (3 / 2 : ℝ) * y := by linarith [(abs_le.mp h).2]
  have hx_pos : 0 < x := by linarith
  refine ⟨hx_pos, ?_⟩
  rw [← Real.log_div hx_pos.ne' hy.ne', abs_le]
  have hrat_lo : (1 / 2 : ℝ) ≤ x / y := (le_div_iff₀ hy).mpr hx_lo
  have hrat_hi : x / y ≤ 3 / 2 := (div_le_iff₀ hy).mpr hx_hi
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
  constructor
  · calc (-1 : ℝ) ≤ -Real.log 2 := by linarith
      _ = Real.log (1 / 2) := by rw [one_div, Real.log_inv]
      _ ≤ Real.log (x / y) := Real.log_le_log (by norm_num) hrat_lo
  · calc Real.log (x / y) ≤ Real.log 2 := Real.log_le_log (by positivity) (by linarith)
      _ ≤ 1 := hlog2_le1

private lemma abs_log_den_add_one_le {Fq : Type*} [Field Fq] [Finite Fq]
    {c₁ c₂ r y : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hr_q2 : (Nat.card Fq : ℝ) ^ 2 ≤ r) (hr_16 : 16 ≤ r)
    (hy_lo : c₁ / (r * Real.log r) ≤ y) (hy_hi : y ≤ c₂ / (r * Real.log r)) :
    |Real.log (r * Real.sqrt (2 * Real.pi * y))| + 1 ≤
      ((|Real.log (Real.sqrt (2 * Real.pi * c₁))| +
          |Real.log (Real.sqrt (2 * Real.pi * c₂))| + 2) *
        (64 / (Real.log (Nat.card Fq : ℝ)) ^ 2) / logQ Fq 2) *
      (r * logQ2 Fq r / (logQ Fq r) ^ 2) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real (Fq := Fq)
  have hq_pos : 0 < q := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hr_pos : 0 < r := by linarith
  have hlogr_ge1 : 1 ≤ Real.log r := one_le_log_of_three_le' (by linarith)
  have hlogr_pos : 0 < Real.log r := by linarith
  have hlogQr_ge2 : 2 ≤ logQ Fq r := by
    rw [logQ_def, le_div_iff₀ hlogq_pos]
    calc 2 * Real.log q = Real.log (q ^ 2) := by rw [Real.log_pow]; ring
      _ ≤ Real.log r := Real.log_le_log (by positivity) hr_q2
  have hlogQ2_pos : 0 < logQ Fq 2 := by
    rw [logQ_def]; exact div_pos (Real.log_pos (by norm_num)) hlogq_pos
  have hlogQ2r_ge : logQ Fq 2 ≤ logQ2 Fq r := by
    rw [logQ2_def, logQ_def, logQ_def]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) hlogQr_ge2) hlogq_pos.le
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have hlogr_le_r : Real.log r ≤ r := by linarith [Real.log_le_sub_one_of_pos hr_pos]
  have hlo : Real.sqrt (2 * Real.pi * c₁) ≤ r * Real.sqrt (2 * Real.pi * y) := by
    have h1 : Real.sqrt (2 * Real.pi * c₁ / (r * Real.log r)) ≤ Real.sqrt (2 * Real.pi * y) :=
      Real.sqrt_le_sqrt (by
        calc 2 * Real.pi * c₁ / (r * Real.log r) = 2 * Real.pi * (c₁ / (r * Real.log r)) := by ring
          _ ≤ 2 * Real.pi * y := mul_le_mul_of_nonneg_left hy_lo (by positivity))
    have h2 : 1 ≤ r / Real.sqrt (r * Real.log r) := by
      rw [one_le_div (Real.sqrt_pos.mpr (by positivity))]
      exact Real.sqrt_le_iff.mpr ⟨hr_pos.le, by nlinarith⟩
    calc Real.sqrt (2 * Real.pi * c₁)
        ≤ (r / Real.sqrt (r * Real.log r)) * Real.sqrt (2 * Real.pi * c₁) :=
          le_mul_of_one_le_left (Real.sqrt_nonneg _) h2
      _ = r * Real.sqrt (2 * Real.pi * c₁ / (r * Real.log r)) := by
          rw [Real.sqrt_div (by positivity)]; ring
      _ ≤ r * Real.sqrt (2 * Real.pi * y) := mul_le_mul_of_nonneg_left h1 hr_pos.le
  have hhi : r * Real.sqrt (2 * Real.pi * y) ≤ r * Real.sqrt (2 * Real.pi * c₂) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hr_pos.le
    calc 2 * Real.pi * y ≤ 2 * Real.pi * (c₂ / (r * Real.log r)) :=
          mul_le_mul_of_nonneg_left hy_hi (by positivity)
      _ ≤ 2 * Real.pi * c₂ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_self hc₂.le (by nlinarith)
  have habs_log : |Real.log (r * Real.sqrt (2 * Real.pi * y))| ≤
      |Real.log (Real.sqrt (2 * Real.pi * c₁))| +
        |Real.log (Real.sqrt (2 * Real.pi * c₂))| + Real.log r := by
    have h1 : Real.log (Real.sqrt (2 * Real.pi * c₁)) ≤
        Real.log (r * Real.sqrt (2 * Real.pi * y)) :=
      Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hlo
    have h2 : Real.log (r * Real.sqrt (2 * Real.pi * y)) ≤
        Real.log r + Real.log (Real.sqrt (2 * Real.pi * c₂)) := by
      rw [← Real.log_mul hr_pos.ne' (Real.sqrt_pos.mpr (by positivity)).ne']
      exact Real.log_le_log (by positivity) hhi
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (Real.sqrt (2 * Real.pi * c₁))),
        abs_nonneg (Real.log (Real.sqrt (2 * Real.pi * c₂)))]
    · linarith [le_abs_self (Real.log (Real.sqrt (2 * Real.pi * c₂))),
        abs_nonneg (Real.log (Real.sqrt (2 * Real.pi * c₁)))]
  have hlogr3 : (Real.log r) ^ 3 ≤ 64 * r := by
    have h := real_log_le_mul_rpow hr_pos (by norm_num : (0 : ℝ) < 1 / 4)
    have hinv : ((1 : ℝ) / 4)⁻¹ = 4 := by norm_num
    rw [hinv] at h
    have h3 : (Real.log r) ^ 3 ≤ (4 * r ^ ((1 : ℝ) / 4)) ^ 3 :=
      pow_le_pow_left₀ hlogr_pos.le h 3
    have h4 : (4 * r ^ ((1 : ℝ) / 4)) ^ 3 = 64 * r ^ ((3 : ℝ) / 4) := by
      rw [mul_pow, ← Real.rpow_natCast (r ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul hr_pos.le]
      norm_num
    have h5 : r ^ ((3 : ℝ) / 4) ≤ r := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ r)
        (by norm_num : (3 : ℝ) / 4 ≤ 1)
    linarith
  have hlogr_le_quot : Real.log r ≤ (64 / (Real.log q) ^ 2) * (r / (logQ Fq r) ^ 2) := by
    rw [logQ_def, div_pow, div_div_eq_mul_div]
    rw [show (64 / Real.log q ^ 2) * (r * Real.log q ^ 2 / Real.log r ^ 2) =
      64 * r / Real.log r ^ 2 by field_simp [hlogq_pos.ne', hlogr_pos.ne']]
    rw [le_div_iff₀ (by positivity)]
    linarith [show Real.log r * Real.log r ^ 2 = Real.log r ^ 3 by ring]
  have h1_le_logQ2 : 1 ≤ logQ2 Fq r / logQ Fq 2 := (one_le_div hlogQ2_pos).mpr hlogQ2r_ge
  set K_log : ℝ := |Real.log (Real.sqrt (2 * Real.pi * c₁))| +
    |Real.log (Real.sqrt (2 * Real.pi * c₂))| + 1
  have hK_log_pos : 0 < K_log := by positivity
  calc |Real.log (r * Real.sqrt (2 * Real.pi * y))| + 1
      ≤ K_log + Real.log r := by simp only [K_log]; linarith
    _ ≤ (K_log + 1) * Real.log r := by nlinarith
    _ ≤ (K_log + 1) * ((64 / (Real.log q) ^ 2) * (r / (logQ Fq r) ^ 2)) :=
        mul_le_mul_of_nonneg_left hlogr_le_quot (by positivity)
    _ ≤ (K_log + 1) * ((64 / (Real.log q) ^ 2) * (r / (logQ Fq r) ^ 2)) *
        (logQ2 Fq r / logQ Fq 2) :=
        le_mul_of_one_le_right (by positivity) h1_le_logQ2
    _ = ((|Real.log (Real.sqrt (2 * Real.pi * c₁))| +
          |Real.log (Real.sqrt (2 * Real.pi * c₂))| + 2) *
          (64 / (Real.log q) ^ 2) / logQ Fq 2) *
        (r * logQ2 Fq r / (logQ Fq r) ^ 2) := by simp only [K_log]; ring

private lemma ratio_r_div_logQ_bounds {Fq : Type*} [Field Fq] [Finite Fq]
    {r τ C_k M_G2 : ℝ} (hr_pos : 0 < r) (hτ_gtq : (Nat.card Fq : ℝ) < τ)
    (hτ_geM : 2 * M_G2 + 4 ≤ τ) (hC_k : 0 < C_k) (hM_G2 : 0 ≤ M_G2)
    (hδ_bd : |logQ Fq r - (τ - C0 Fq (fracLogQ Fq r))| ≤ C_k * (logQ Fq τ / τ))
    (hδ_small : C_k * (logQ Fq τ / τ) * max 1 (Real.log (Nat.card Fq : ℝ)) ≤ 1)
    (hC0_bd : |C0 Fq (fracLogQ Fq r)| ≤ M_G2) :
    let Q_main := (Nat.card Fq : ℝ) ^ (τ - C0 Fq (fracLogQ Fq r)) / τ
    |(r / logQ Fq r) / Q_main - 1| ≤
        (6 * (M_G2 + 1) + 2 * C_k * Real.log (Nat.card Fq : ℝ)) * (logQ Fq τ / τ) ∧
      r * logQ2 Fq r / (logQ Fq r) ^ 2 ≤ 24 * Q_main * (logQ Fq τ / τ) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real (Fq := Fq)
  have hq_pos : 0 < q := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hτ_pos : 0 < τ := by linarith
  have hlogQτ_ge1 : 1 ≤ logQ Fq τ := by
    rw [logQ_def, one_le_div hlogq_pos]; exact Real.log_le_log hq_pos hτ_gtq.le
  set δ : ℝ := logQ Fq r - (τ - C0 Fq (fracLogQ Fq r))
  have hδ_le1 : |δ| ≤ 1 :=
    hδ_bd.trans (le_trans (le_mul_of_one_le_right (by positivity) (le_max_left 1 (Real.log q)))
      hδ_small)
  have hδ_logq_le1 : |δ * Real.log q| ≤ 1 := by
    rw [abs_mul, abs_of_pos hlogq_pos]
    exact (mul_le_mul_of_nonneg_right hδ_bd hlogq_pos.le).trans
      ((mul_le_mul_of_nonneg_left (le_max_right 1 (Real.log q)) (by positivity)).trans hδ_small)
  have hlogQr_lo : τ / 2 ≤ logQ Fq r := by
    have h1 := (abs_le.mp hδ_le1).1
    have h2 := (abs_le.mp hC0_bd).2
    simp only [δ] at h1; linarith
  have hlogQr_hi : logQ Fq r ≤ 2 * τ := by
    have h1 := (abs_le.mp hδ_le1).2
    have h2 := (abs_le.mp hC0_bd).1
    simp only [δ] at h1; linarith
  have hlogQr_pos : 0 < logQ Fq r := by linarith
  have hlogQ2r_hi : logQ2 Fq r ≤ 2 * logQ Fq τ := by
    rw [logQ2_def, logQ_def]
    have h1 : Real.log (logQ Fq r) ≤ Real.log (2 * τ) := Real.log_le_log hlogQr_pos hlogQr_hi
    have h2 : Real.log (2 * τ) / Real.log q = logQ Fq 2 + logQ Fq τ := by
      rw [Real.log_mul (by norm_num) hτ_pos.ne', add_div, logQ_def, logQ_def]
    have hlogQ2_le1 : logQ Fq 2 ≤ 1 := by
      rw [logQ_def, div_le_one hlogq_pos]; exact Real.log_le_log (by norm_num) hq2
    calc Real.log (logQ Fq r) / Real.log q ≤ Real.log (2 * τ) / Real.log q :=
          div_le_div_of_nonneg_right h1 hlogq_pos.le
      _ = logQ Fq 2 + logQ Fq τ := h2
      _ ≤ 2 * logQ Fq τ := by linarith
  set Q_main : ℝ := q ^ (τ - C0 Fq (fracLogQ Fq r)) / τ
  have hQ_main_pos : 0 < Q_main := div_pos (Real.rpow_pos_of_pos hq_pos _) hτ_pos
  have hr_eq_q : r = q ^ (τ - C0 Fq (fracLogQ Fq r)) * Real.exp (δ * Real.log q) := by
    have h1 : q ^ (logQ Fq r) = r := by
      rw [Real.rpow_def_of_pos hq_pos, logQ_def, mul_div_cancel₀ _ hlogq_pos.ne',
        Real.exp_log hr_pos]
    have h2 : q ^ δ = Real.exp (δ * Real.log q) := by
      rw [Real.rpow_def_of_pos hq_pos, mul_comm]
    calc r = q ^ (logQ Fq r) := h1.symm
      _ = q ^ ((τ - C0 Fq (fracLogQ Fq r)) + δ) := by congr 1; simp only [δ]; ring
      _ = q ^ (τ - C0 Fq (fracLogQ Fq r)) * q ^ δ := Real.rpow_add hq_pos _ _
      _ = q ^ (τ - C0 Fq (fracLogQ Fq r)) * Real.exp (δ * Real.log q) := by rw [h2]
  have hrat_eq : (r / logQ Fq r) / Q_main = Real.exp (δ * Real.log q) * (τ / logQ Fq r) := by
    have hdiv : r / logQ Fq r =
        (q ^ (τ - C0 Fq (fracLogQ Fq r)) * Real.exp (δ * Real.log q)) / logQ Fq r :=
      congrArg (· / logQ Fq r) hr_eq_q
    rw [hdiv]
    simp only [Q_main]
    field_simp [hlogQr_pos.ne', hτ_pos.ne', (Real.rpow_pos_of_pos hq_pos _).ne']
  have hexp_le3 : Real.exp (δ * Real.log q) ≤ 3 := by
    calc Real.exp (δ * Real.log q) ≤ Real.exp 1 := Real.exp_le_exp.mpr (abs_le.mp hδ_logq_le1).2
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hexp_sub : |Real.exp (δ * Real.log q) - 1| ≤ 2 * C_k * Real.log q * (logQ Fq τ / τ) := by
    calc |Real.exp (δ * Real.log q) - 1| ≤ 2 * |δ * Real.log q| :=
          Real.abs_exp_sub_one_le hδ_logq_le1
      _ = 2 * (|δ| * Real.log q) := by rw [abs_mul, abs_of_pos hlogq_pos]
      _ ≤ 2 * (C_k * (logQ Fq τ / τ) * Real.log q) := by gcongr
      _ = 2 * C_k * Real.log q * (logQ Fq τ / τ) := by ring
  have hτ_div_sub : |τ / logQ Fq r - 1| ≤ 2 * (M_G2 + 1) * (logQ Fq τ / τ) := by
    have hrew : τ / logQ Fq r - 1 = (C0 Fq (fracLogQ Fq r) - δ) / logQ Fq r := by
      simp only [δ]; field_simp [hlogQr_pos.ne']; ring
    rw [hrew, abs_div, abs_of_pos hlogQr_pos]
    calc |C0 Fq (fracLogQ Fq r) - δ| / logQ Fq r
        ≤ (M_G2 + 1) / (τ / 2) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hlogQr_lo
          linarith [abs_sub (C0 Fq (fracLogQ Fq r)) δ]
      _ = 2 * (M_G2 + 1) * (1 / τ) := by ring
      _ ≤ 2 * (M_G2 + 1) * (logQ Fq τ / τ) := by gcongr
  constructor
  · rw [hrat_eq, show Real.exp (δ * Real.log q) * (τ / logQ Fq r) - 1 =
      Real.exp (δ * Real.log q) * (τ / logQ Fq r - 1) + (Real.exp (δ * Real.log q) - 1) by ring]
    calc |Real.exp (δ * Real.log q) * (τ / logQ Fq r - 1) + (Real.exp (δ * Real.log q) - 1)|
        ≤ |Real.exp (δ * Real.log q) * (τ / logQ Fq r - 1)| + |Real.exp (δ * Real.log q) - 1| :=
          abs_add_le _ _
      _ ≤ 3 * (2 * (M_G2 + 1) * (logQ Fq τ / τ)) + 2 * C_k * Real.log q * (logQ Fq τ / τ) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact add_le_add (mul_le_mul hexp_le3 hτ_div_sub (abs_nonneg _) (by norm_num)) hexp_sub
      _ = (6 * (M_G2 + 1) + 2 * C_k * Real.log q) * (logQ Fq τ / τ) := by ring
  · have hτ_div_le2 : τ / logQ Fq r ≤ 2 := (div_le_iff₀ hlogQr_pos).mpr (by linarith)
    have hr_div_le : r / logQ Fq r ≤ 6 * Q_main := by
      calc r / logQ Fq r = ((r / logQ Fq r) / Q_main) * Q_main := by
            field_simp [hQ_main_pos.ne']
        _ = Real.exp (δ * Real.log q) * (τ / logQ Fq r) * Q_main := by rw [hrat_eq]
        _ ≤ 3 * 2 * Q_main := by gcongr
        _ = 6 * Q_main := by ring
    have hlogQ2r_nn : 0 ≤ logQ2 Fq r := by
      rw [logQ2_def, logQ_def]
      exact div_nonneg (Real.log_nonneg (by linarith)) hlogq_pos.le
    have hq2_div : logQ2 Fq r / logQ Fq r ≤ 4 * (logQ Fq τ / τ) := by
      calc logQ2 Fq r / logQ Fq r ≤ (2 * logQ Fq τ) / (τ / 2) :=
            div_le_div₀ (by positivity) hlogQ2r_hi (by positivity) hlogQr_lo
        _ = 4 * (logQ Fq τ / τ) := by ring
    calc r * logQ2 Fq r / (logQ Fq r) ^ 2 = (r / logQ Fq r) * (logQ2 Fq r / logQ Fq r) := by ring
      _ ≤ (6 * Q_main) * (4 * (logQ Fq τ / τ)) := by gcongr
      _ = 24 * Q_main * (logQ Fq τ / τ) := by ring

private lemma tailProb_asymp_with_k {Fq : Type*} [Field Fq] [Finite Fq]
    {P k L L1 L2 : ℝ → ℝ}
    (hL1_k : ∀ τ, L1 (k τ) = Real.log τ + Real.eulerMascheroniConstant)
    (hk_top : Tendsto k atTop atTop)
    (hL_asymp : ∃ r₀ C : ℝ, (Nat.card Fq : ℝ) ≤ r₀ ∧ 0 < C ∧ ∀ {r : ℝ}, r₀ ≤ r →
      |L r - (r * (Real.log (logQ Fq r) + Real.eulerMascheroniConstant) +
          (r / logQ Fq r) * G1 Fq (fracLogQ Fq r))| ≤
        C * (r * logQ2 Fq r / (logQ Fq r) ^ 2))
    (hL1_asymp : ∃ r₀ C : ℝ, (Nat.card Fq : ℝ) ≤ r₀ ∧ 0 < C ∧ ∀ {r : ℝ}, r₀ ≤ r →
      |L1 r - (Real.log (logQ Fq r) + Real.eulerMascheroniConstant +
          (1 / logQ Fq r) * G2 Fq (fracLogQ Fq r))| ≤
        C * (logQ2 Fq r / (logQ Fq r) ^ 2))
    (hL2_asymp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ y : ℝ, 3 ≤ |y| →
      c₁ / (|y| * Real.log |y|) ≤ L2 y ∧ L2 y ≤ c₂ / (|y| * Real.log |y|))
    (hlogQ_k : ∃ τ₀ C : ℝ, 1 < τ₀ ∧ 0 < C ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      |logQ Fq (k τ) - (τ - G2 Fq (fracLogQ Fq (k τ)))| ≤ C * (logQ Fq τ / τ))
    (hsaddle : ∃ τ₀ C : ℝ, 1 < τ₀ ∧ 0 < C ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      let r := k τ
      let M := Real.exp (L r) * (Real.exp Real.eulerMascheroniConstant * τ) ^ (-r) /
        (r * Real.sqrt (2 * Real.pi * L2 r))
      |P τ - M| ≤ C * Real.sqrt (logQ Fq r / r) * M) :
    ∃ τ₀ C : ℝ, (Nat.card Fq : ℝ) < τ₀ ∧ 0 < C ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      ∃ E : ℝ, |E| ≤ C * (logQ Fq τ / τ) ∧
        P τ = Real.exp (-C1 Fq (fracLogQ Fq (k τ)) *
          ((Nat.card Fq : ℝ) ^ (τ - C0 Fq (fracLogQ Fq (k τ))) / τ) * (1 + E)) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real (Fq := Fq)
  have hq_pos : 0 < q := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  obtain ⟨r_L, C_L, _, hC_L, hL⟩ := hL_asymp
  obtain ⟨r_L1, C_L1, _, hC_L1, hL1⟩ := hL1_asymp
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hL2⟩ := hL2_asymp
  obtain ⟨τ_k, C_k, hτ_k, hC_k, hlogk⟩ := hlogQ_k
  obtain ⟨τ_s, C_s, hτ_s, hC_s, hsad⟩ := hsaddle
  obtain ⟨M_G2, hM_G2, hG2_bd⟩ := bounded_G2_on_Ico (Fq := Fq)
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  set R_min : ℝ := max (max r_L r_L1)
    (max (max (q ^ 2) 16) ((8 * C_s ^ 2 / Real.log q) ^ 2))
  obtain ⟨τ_r, hτ_r⟩ := Filter.eventually_atTop.mp
    (hk_top.eventually (Filter.eventually_ge_atTop R_min))
  obtain ⟨τ_eps, hτ_eps⟩ := Filter.eventually_atTop.mp
    ((logQ_div_tendsto_zero Fq).eventually
      (Metric.ball_mem_nhds 0 (by positivity : 0 < (C_k * max 1 (Real.log q))⁻¹)))
  set τ₀ : ℝ := max (max (max τ_k τ_s) (max τ_r τ_eps)) (max (q + 1) (2 * M_G2 + 4))
  set C_2 : ℝ := (|Real.log (Real.sqrt (2 * Real.pi * c₁))| +
    |Real.log (Real.sqrt (2 * Real.pi * c₂))| + 2) * (64 / (Real.log q) ^ 2) / logQ Fq 2
  set C_3 : ℝ := C_L + C_L1 + C_2
  set C_4 : ℝ := 6 * (M_G2 + 1) + 2 * C_k * Real.log q
  set c_min : ℝ := -modelG q
  have hc_min_pos : 0 < c_min := neg_pos.mpr (modelG_neg hq_pos)
  have hlogQ2_pos : 0 < logQ Fq 2 := by
    rw [logQ_def]; exact div_pos (Real.log_pos (by norm_num)) hlogq_pos
  have hC_3_pos : 0 < C_3 := by positivity
  have hC_4_pos : 0 < C_4 := by positivity
  set C_fin : ℝ := 24 * C_3 / c_min + C_4
  have hC_fin_pos : 0 < C_fin := by positivity
  refine ⟨τ₀, C_fin, lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _)),
    hC_fin_pos, fun {τ} hτ => ?_⟩
  have hτ_gtq : q < τ := lt_of_lt_of_le (by linarith)
    (((le_max_left _ _).trans (le_max_right _ _)).trans hτ)
  have hτ_geM : 2 * M_G2 + 4 ≤ τ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hτ
  have hτ_pos : 0 < τ := by linarith
  have hlogQτ_ge1 : 1 ≤ logQ Fq τ := by
    rw [logQ_def, one_le_div hlogq_pos]; exact Real.log_le_log hq_pos hτ_gtq.le
  set r : ℝ := k τ
  have hr_ge : R_min ≤ r := hτ_r τ
    (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hτ))
  have hr_L : r_L ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hr_ge
  have hr_L1 : r_L1 ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr_ge
  have hr_q2 : q ^ 2 ≤ r :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hr_ge
  have hr_16 : 16 ≤ r :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hr_ge
  have hr_pos : 0 < r := by linarith
  have hlogr_pos : 0 < Real.log r :=
    lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le' (by linarith))
  have hL2_bd := hL2 r (by rw [abs_of_pos hr_pos]; linarith)
  rw [abs_of_pos hr_pos] at hL2_bd
  have hL2_pos : 0 < L2 r := lt_of_lt_of_le (by positivity) hL2_bd.1
  set M : ℝ := Real.exp (L r) * (Real.exp Real.eulerMascheroniConstant * τ) ^ (-r) /
    (r * Real.sqrt (2 * Real.pi * L2 r))
  have hM_pos : 0 < M := by
    have hA_pos : 0 < Real.exp Real.eulerMascheroniConstant * τ := mul_pos (Real.exp_pos _) hτ_pos
    positivity
  have herr_half : C_s * Real.sqrt (logQ Fq r / r) ≤ 1 / 2 :=
    mul_sqrt_logQ_div_le_half' hC_s (max_le (by linarith)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hr_ge)))
  have hsad_tau := hsad
    (((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hτ))
  obtain ⟨hP_pos, hlogPM⟩ := abs_log_div_le_one_of_half_le hM_pos
    (hsad_tau.trans (mul_le_mul_of_nonneg_right herr_half hM_pos.le))
  have hlogM : Real.log M = L r - r * L1 r - Real.log (r * Real.sqrt (2 * Real.pi * L2 r)) := by
    have hA_pos : 0 < Real.exp Real.eulerMascheroniConstant * τ := mul_pos (Real.exp_pos _) hτ_pos
    have hden_pos : 0 < r * Real.sqrt (2 * Real.pi * L2 r) := by positivity
    simp only [M]
    rw [Real.log_div (by positivity) hden_pos.ne', Real.log_mul (Real.exp_pos _).ne'
        (Real.rpow_pos_of_pos hA_pos _).ne', Real.log_exp, Real.log_rpow hA_pos,
      Real.log_mul (Real.exp_pos _).ne' hτ_pos.ne', Real.log_exp, hL1_k τ]
    ring
  have hLr_sub : |L r - r * L1 r - (-(r / logQ Fq r) * C1 Fq (fracLogQ Fq r))| ≤
      (C_L + C_L1) * (r * logQ2 Fq r / (logQ Fq r) ^ 2) := by
    have h1 := hL hr_L
    have h2 := hL1 hr_L1
    have hrew : L r - r * L1 r - (-(r / logQ Fq r) * C1 Fq (fracLogQ Fq r)) =
        (L r - (r * (Real.log (logQ Fq r) + Real.eulerMascheroniConstant) +
          (r / logQ Fq r) * G1 Fq (fracLogQ Fq r))) -
        r * (L1 r - (Real.log (logQ Fq r) + Real.eulerMascheroniConstant +
          (1 / logQ Fq r) * G2 Fq (fracLogQ Fq r))) := by
      rw [C1_def]; ring
    rw [hrew]
    calc |L r - (r * (Real.log (logQ Fq r) + Real.eulerMascheroniConstant) +
            (r / logQ Fq r) * G1 Fq (fracLogQ Fq r)) -
          r * (L1 r - (Real.log (logQ Fq r) + Real.eulerMascheroniConstant +
            (1 / logQ Fq r) * G2 Fq (fracLogQ Fq r)))|
        ≤ |L r - (r * (Real.log (logQ Fq r) + Real.eulerMascheroniConstant) +
            (r / logQ Fq r) * G1 Fq (fracLogQ Fq r))| +
          |r * (L1 r - (Real.log (logQ Fq r) + Real.eulerMascheroniConstant +
            (1 / logQ Fq r) * G2 Fq (fracLogQ Fq r)))| := abs_sub _ _
      _ ≤ C_L * (r * logQ2 Fq r / (logQ Fq r) ^ 2) +
          r * (C_L1 * (logQ2 Fq r / (logQ Fq r) ^ 2)) := by
        rw [abs_mul, abs_of_pos hr_pos]; gcongr
      _ = (C_L + C_L1) * (r * logQ2 Fq r / (logQ Fq r) ^ 2) := by ring
  have hlog_den_bd : |Real.log (r * Real.sqrt (2 * Real.pi * L2 r))| + 1 ≤
      C_2 * (r * logQ2 Fq r / (logQ Fq r) ^ 2) :=
    abs_log_den_add_one_le hc₁ hc₂ hr_q2 hr_16 hL2_bd.1 hL2_bd.2
  have hlogP_bd : |Real.log (P τ) - (-(r / logQ Fq r) * C1 Fq (fracLogQ Fq r))| ≤
      C_3 * (r * logQ2 Fq r / (logQ Fq r) ^ 2) := by
    have htri1 := abs_sub_le (Real.log (P τ)) (Real.log M)
      (-(r / logQ Fq r) * C1 Fq (fracLogQ Fq r))
    have htri2 : |Real.log M - (-(r / logQ Fq r) * C1 Fq (fracLogQ Fq r))| ≤
        |L r - r * L1 r - (-(r / logQ Fq r) * C1 Fq (fracLogQ Fq r))| +
          |Real.log (r * Real.sqrt (2 * Real.pi * L2 r))| := by
      rw [hlogM, show L r - r * L1 r - Real.log (r * Real.sqrt (2 * Real.pi * L2 r)) -
          -(r / logQ Fq r) * C1 Fq (fracLogQ Fq r) =
        (L r - r * L1 r - -(r / logQ Fq r) * C1 Fq (fracLogQ Fq r)) -
          Real.log (r * Real.sqrt (2 * Real.pi * L2 r)) by ring]
      exact abs_sub _ _
    simp only [C_3]; linarith
  have hδ_bd : |logQ Fq r - (τ - C0 Fq (fracLogQ Fq r))| ≤ C_k * (logQ Fq τ / τ) := by
    simpa only [C0_def] using hlogk
      (((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hτ))
  have hδ_small : C_k * (logQ Fq τ / τ) * max 1 (Real.log q) ≤ 1 := by
    have hball := hτ_eps τ
      (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hτ))
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (by linarith) hτ_pos.le)] at hball
    have hpos : 0 < C_k * max 1 (Real.log q) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hball.le hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at h1
    linarith [show C_k * (logQ Fq τ / τ) * max 1 (Real.log q) =
      (logQ Fq τ / τ) * (C_k * max 1 (Real.log q)) by ring]
  have hC0_bd : |C0 Fq (fracLogQ Fq r)| ≤ M_G2 := by
    rw [C0_def]
    obtain ⟨h1, h2⟩ := fracLogQ_mem_Ico (Fq := Fq) r
    exact hG2_bd _ h1 h2.le
  obtain ⟨hrat_sub, hmain_err⟩ :=
    ratio_r_div_logQ_bounds hr_pos hτ_gtq hτ_geM hC_k hM_G2.le hδ_bd hδ_small hC0_bd
  set Q_main : ℝ := q ^ (τ - C0 Fq (fracLogQ Fq r)) / τ
  have hQ_main_pos : 0 < Q_main := div_pos (Real.rpow_pos_of_pos hq_pos _) hτ_pos
  have hC1_gt : c_min < C1 Fq (fracLogQ Fq r) := by
    have h := (C1_neg_bounds_of_pos (Fq := Fq) r).2
    simp only [c_min]; linarith
  have hC1_pos : 0 < C1 Fq (fracLogQ Fq r) := lt_trans hc_min_pos hC1_gt
  set target : ℝ := -C1 Fq (fracLogQ Fq r) * Q_main
  have htarget_neg : target < 0 := by simp only [target]; nlinarith
  have htarget_abs : |target| = C1 Fq (fracLogQ Fq r) * Q_main := by
    rw [abs_of_neg htarget_neg]; simp only [target]; ring
  refine ⟨Real.log (P τ) / target - 1, ?_, ?_⟩
  · have hrew_E : Real.log (P τ) / target - 1 = (Real.log (P τ) - target) / target := by
      field_simp [htarget_neg.ne]
    rw [hrew_E, abs_div, htarget_abs, div_le_iff₀ (by positivity)]
    have htri := abs_sub_le (Real.log (P τ)) (-(r / logQ Fq r) * C1 Fq (fracLogQ Fq r)) target
    have hstep1 : |Real.log (P τ) - (-(r / logQ Fq r) * C1 Fq (fracLogQ Fq r))| ≤
        (24 * C_3 / c_min) * (logQ Fq τ / τ) * (C1 Fq (fracLogQ Fq r) * Q_main) := by
      calc |Real.log (P τ) - (-(r / logQ Fq r) * C1 Fq (fracLogQ Fq r))|
          ≤ C_3 * (24 * Q_main * (logQ Fq τ / τ)) :=
            hlogP_bd.trans (mul_le_mul_of_nonneg_left hmain_err hC_3_pos.le)
        _ = (24 * C_3 / c_min) * (logQ Fq τ / τ) * (c_min * Q_main) := by
            field_simp [hc_min_pos.ne']
        _ ≤ (24 * C_3 / c_min) * (logQ Fq τ / τ) * (C1 Fq (fracLogQ Fq r) * Q_main) := by
            gcongr
    have hstep2 : |-(r / logQ Fq r) * C1 Fq (fracLogQ Fq r) - target| ≤
        C_4 * (logQ Fq τ / τ) * (C1 Fq (fracLogQ Fq r) * Q_main) := by
      have hrew2 : -(r / logQ Fq r) * C1 Fq (fracLogQ Fq r) - target =
          -((r / logQ Fq r) / Q_main - 1) * (C1 Fq (fracLogQ Fq r) * Q_main) := by
        simp only [target]; field_simp [hQ_main_pos.ne']; ring
      rw [hrew2, abs_mul, abs_neg, abs_of_pos (mul_pos hC1_pos hQ_main_pos)]
      exact mul_le_mul_of_nonneg_right hrat_sub (by positivity)
    calc |Real.log (P τ) - target|
        ≤ (24 * C_3 / c_min) * (logQ Fq τ / τ) * (C1 Fq (fracLogQ Fq r) * Q_main) +
          C_4 * (logQ Fq τ / τ) * (C1 Fq (fracLogQ Fq r) * Q_main) := by linarith
      _ = C_fin * (logQ Fq τ / τ) * (C1 Fq (fracLogQ Fq r) * Q_main) := by
          simp only [C_fin]; ring
  · have hmul : target * (1 + (Real.log (P τ) / target - 1)) = Real.log (P τ) := by
      field_simp [htarget_neg.ne]; ring
    simpa only [target, Q_main] using (Real.exp_log hP_pos).symm.trans (congrArg Real.exp hmul.symm)

private lemma logQ_kappaPsi_sub_kappa_le_logQ_div (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ τ₀ C : ℝ, (Nat.card Fq : ℝ) < τ₀ ∧ 0 < C ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      |Real.log (kappaPsi Fq τ) - Real.log (kappa Fq τ)| ≤ C * (logQ Fq τ / τ) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real (Fq := Fq)
  have hq_pos : 0 < q := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  obtain ⟨τ₁, C₁, hτ₁, hC₁, hdiff⟩ := abs_logQ_kappaPsi_sub_logQ_kappa Fq
  obtain ⟨τ₂, c₁, c₂, hτ₂, hc₁, hc₁₂, hka⟩ := kappa_asymp_q_rpow Fq
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  set τ₀ : ℝ := max (max τ₁ τ₂) (max (q + 1) (|Real.log c₂| / Real.log q + 1))
  set C_fin : ℝ := C₁ * Real.log q * (c₁ ^ (-(1 : ℝ) / 3)) *
    (2 * (6 / (Real.log q / 3) ^ 3) + 2 * (6 / (Real.log q / 3) ^ 3))
  have hC_fin_pos : 0 < C_fin := by positivity
  refine ⟨τ₀, C_fin, lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _)),
    hC_fin_pos, fun {τ} hτ => ?_⟩
  have hτ_gtq : q < τ := lt_of_lt_of_le (by linarith)
    (((le_max_left _ _).trans (le_max_right _ _)).trans hτ)
  have hτ_pos : 0 < τ := by linarith
  have hlogQτ_ge1 : 1 ≤ logQ Fq τ := by
    rw [logQ_def, one_le_div hlogq_pos]; exact Real.log_le_log hq_pos hτ_gtq.le
  obtain ⟨hk_lo, hk_hi⟩ := hka ((le_max_right _ _).trans ((le_max_left _ _).trans hτ))
  have hqτ_pos : 0 < q ^ τ := Real.rpow_pos_of_pos hq_pos τ
  have hk_pos : 0 < kappa Fq τ := lt_of_lt_of_le (by positivity) hk_lo
  have hlog_eq : |Real.log (kappaPsi Fq τ) - Real.log (kappa Fq τ)| =
      Real.log q * |logQ Fq (kappaPsi Fq τ) - logQ Fq (kappa Fq τ)| := by
    rw [logQ_def, logQ_def, ← sub_div, abs_div, abs_of_pos hlogq_pos,
      mul_div_cancel₀ _ hlogq_pos.ne']
  have hlogQk_hi : logQ Fq (kappa Fq τ) ≤ 2 * τ := by
    rw [logQ_def, div_le_iff₀ hlogq_pos]
    have h1 : Real.log (kappa Fq τ) ≤ Real.log (c₂ * q ^ τ) := Real.log_le_log hk_pos hk_hi
    rw [Real.log_mul hc₂.ne' hqτ_pos.ne', Real.log_rpow hq_pos] at h1
    have h2 : |Real.log c₂| / Real.log q ≤ τ :=
      le_trans (by linarith) (((le_max_right _ _).trans (le_max_right _ _)).trans hτ)
    have h3 : Real.log c₂ ≤ τ * Real.log q := by
      have := (div_le_iff₀ hlogq_pos).mp h2
      linarith [le_abs_self (Real.log c₂)]
    linarith
  have hk_rpow_le : (kappa Fq τ) ^ (-(1 : ℝ) / 3) ≤
      c₁ ^ (-(1 : ℝ) / 3) * Real.exp (-(Real.log q / 3) * τ) := by
    have h1 : (kappa Fq τ) ^ (-(1 : ℝ) / 3) ≤ (c₁ * q ^ τ) ^ (-(1 : ℝ) / 3) := by
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring,
        Real.rpow_neg hk_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hk_lo (by norm_num))
    have h2 : (c₁ * q ^ τ) ^ (-(1 : ℝ) / 3) =
        c₁ ^ (-(1 : ℝ) / 3) * (q ^ τ) ^ (-(1 : ℝ) / 3) :=
      Real.mul_rpow hc₁.le hqτ_pos.le
    have h3 : (q ^ τ) ^ (-(1 : ℝ) / 3) = Real.exp (-(Real.log q / 3) * τ) := by
      rw [← Real.rpow_mul hq_pos.le, Real.rpow_def_of_pos hq_pos]
      congr 1; ring
    exact h1.trans_eq (by rw [h2, h3])
  have hexp_le : Real.exp (-(Real.log q / 3) * τ) ≤ (6 / (Real.log q / 3) ^ 3) / τ ^ 3 := by
    set u : ℝ := (Real.log q / 3) * τ
    have hu : 0 < u := by positivity
    have h := exp_neg_mul_pow_le hu.le 3
    have hfact : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [hfact] at h
    have hrew : -(Real.log q / 3) * τ = -u := by simp only [u]; ring
    rw [hrew]
    calc Real.exp (-u) ≤ 6 / u ^ 3 := (le_div_iff₀' (by positivity)).mpr h
      _ = (6 / (Real.log q / 3) ^ 3) / τ ^ 3 := by
        simp only [u]; field_simp [hlogq_pos.ne', hτ_pos.ne']
  have h1 := hdiff ((le_max_left _ _).trans ((le_max_left _ _).trans hτ))
  have hlogQk_nn : 0 ≤ logQ Fq (kappa Fq τ) := by
    have h1_le : 0 ≤ (kappa Fq τ) ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hk_pos.le _
    by_contra hlt; push Not at hlt
    have hneg : C₁ * (kappa Fq τ) ^ (-(1 : ℝ) / 3) * logQ Fq (kappa Fq τ) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hC₁ (Real.rpow_pos_of_pos hk_pos _)) hlt
    linarith [abs_nonneg (logQ Fq (kappaPsi Fq τ) - logQ Fq (kappa Fq τ))]
  rw [hlog_eq]
  calc Real.log q * |logQ Fq (kappaPsi Fq τ) - logQ Fq (kappa Fq τ)|
      ≤ Real.log q * (C₁ * (kappa Fq τ) ^ (-(1 : ℝ) / 3) * logQ Fq (kappa Fq τ)) :=
        mul_le_mul_of_nonneg_left h1 hlogq_pos.le
    _ ≤ Real.log q * (C₁ * (c₁ ^ (-(1 : ℝ) / 3) * Real.exp (-(Real.log q / 3) * τ)) * (2 * τ)) := by
        gcongr
    _ ≤ Real.log q * (C₁ * (c₁ ^ (-(1 : ℝ) / 3) * ((6 / (Real.log q / 3) ^ 3) / τ ^ 3)) *
          (2 * τ)) := by gcongr
    _ = C₁ * Real.log q * c₁ ^ (-(1 : ℝ) / 3) * (2 * (6 / (Real.log q / 3) ^ 3)) * (1 / τ ^ 2) := by
        field_simp [hτ_pos.ne']
    _ ≤ C_fin * (logQ Fq τ / τ) := by
        have hinv2 : 1 / τ ^ 2 ≤ logQ Fq τ / τ := by
          rw [div_le_div_iff₀ (by positivity) hτ_pos]
          nlinarith
        have hC_le : C₁ * Real.log q * c₁ ^ (-(1 : ℝ) / 3) *
            (2 * (6 / (Real.log q / 3) ^ 3)) ≤ C_fin := by
          simp only [C_fin]
          have : 0 ≤ C₁ * Real.log q * c₁ ^ (-(1 : ℝ) / 3) *
              (2 * (6 / (Real.log q / 3) ^ 3)) := by positivity
          linarith
        exact mul_le_mul hC_le hinv2 (by positivity) hC_fin_pos.le

end DistFuncX

/-- `Theorem 1.3` (`Eq. (1.10)`), upper-tail doubly-exponential asymptotic:
for large `τ`, `Φ_X(τ) = exp(-C₁(q^{{log_q κ(τ)}}) · (q^{τ - C₀(q^{{log_q κ(τ)}})} / τ) ·
(1 + O(log_q τ / τ)))`. -/
theorem PhiX_asymp (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ τ₀ C : ℝ, (Nat.card Fq : ℝ) < τ₀ ∧ 0 < C ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      ∃ E : ℝ, |E| ≤ C * (logQ Fq τ / τ) ∧
        PhiX Fq τ = Real.exp (-C1 Fq (fracLogQ Fq (kappa Fq τ)) *
          ((Nat.card Fq : ℝ) ^ (τ - C0 Fq (fracLogQ Fq (kappa Fq τ))) / τ) * (1 + E)) := by
  refine tailProb_asymp_with_k (curlyLRealDeriv1_kappa Fq) tendsto_kappa_atTop
    (curlyLReal_asymp Fq) (curlyLRealDeriv1_asymp Fq) (curlyLRealDeriv2_asymp Fq)
    (logQ_kappa_asymp Fq) ?_
  obtain ⟨τ₀, C, hτ₀, hC, h⟩ := distnsig1X_PhiX Fq
  refine ⟨τ₀, C, hτ₀, hC, fun hτ => ?_⟩
  simpa only [exp_curlyLReal_eq_integral_real] using h hτ

/-- `Theorem 1.3` (`Eq. (1.10)`), lower-tail doubly-exponential asymptotic:
for large `τ`, `Ψ_X(τ)` satisfies the exact same doubly-exponential asymptotic as `Φ_X(τ)`
with the same saddle-point parameter `κ(τ)`. -/
theorem PsiX_asymp (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ τ₀ C : ℝ, (Nat.card Fq : ℝ) < τ₀ ∧ 0 < C ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      ∃ E : ℝ, |E| ≤ C * (logQ Fq τ / τ) ∧
        PsiX Fq τ = Real.exp (-C1 Fq (fracLogQ Fq (kappa Fq τ)) *
          ((Nat.card Fq : ℝ) ^ (τ - C0 Fq (fracLogQ Fq (kappa Fq τ))) / τ) * (1 + E)) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real (Fq := Fq)
  have hq_pos : 0 < q := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  obtain ⟨τ₁, C₁, hτ₁, hC₁, hasymp_psi⟩ := tailProb_asymp_with_k
    (P := PsiX Fq) (curlyLPsiRealDeriv1_kappaPsi Fq) tendsto_kappaPsi_atTop
    (curlyLPsiReal_asymp Fq) (curlyLPsiRealDeriv1_asymp Fq) (curlyLPsiRealDeriv2_asymp Fq)
    (logQ_kappaPsi_asymp Fq) (by
      obtain ⟨τ₀, C, hτ₀, hC, h⟩ := distnsig1X_PsiX Fq
      refine ⟨τ₀, C, hτ₀, hC, fun hτ => ?_⟩
      simpa only [exp_curlyLPsiReal_eq_integral_real] using h hτ)
  obtain ⟨τ₂, C₂, hτ₂, hC₂, hlog_diff⟩ := logQ_kappaPsi_sub_kappa_le_logQ_div Fq
  obtain ⟨K₁, hK₁, hG1_lip⟩ := abs_G1Periodic_sub_le (Fq := Fq)
  obtain ⟨K₂, hK₂, hG2_lip⟩ := abs_G2Periodic_sub_le (Fq := Fq)
  obtain ⟨τ_k, c_k1, _, _, hc_k1, _, hk_asymp⟩ := kappa_asymp_q_rpow Fq
  obtain ⟨τ_kp, c_kp1, _, _, hc_kp1, _, hkp_asymp⟩ := kappaPsi_asymp_q_rpow Fq
  set K_C0 : ℝ := K₂ * C₂ * Real.log q
  set c_min : ℝ := -modelG q
  have hc_min_pos : 0 < c_min := neg_pos.mpr (modelG_neg hq_pos)
  set K_C1 : ℝ := (K₁ + K₂) * C₂ / c_min
  set K_tot : ℝ := max K_C0 (max K_C1 C₁)
  have hK_tot_pos : 0 < K_tot := lt_of_lt_of_le hC₁ ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨τ_eps, hτ_eps⟩ := Filter.eventually_atTop.mp
    ((logQ_div_tendsto_zero Fq).eventually
      (Metric.ball_mem_nhds 0 (by positivity : 0 < K_tot⁻¹)))
  set τ₀ : ℝ := max (max (max τ₁ τ₂) (max τ_k τ_kp)) τ_eps
  set C_fin : ℝ := 2 * K_C0 + 3 * K_C1 + 9 * C₁
  have hC_fin_pos : 0 < C_fin := by positivity
  refine ⟨τ₀, C_fin, lt_of_lt_of_le hτ₁
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)), hC_fin_pos,
    fun {τ} hτ => ?_⟩
  have hτ_gtq : q < τ := lt_of_lt_of_le hτ₁
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hτ)
  have hτ_pos : 0 < τ := lt_trans hq_pos hτ_gtq
  obtain ⟨E₁, hE₁_bd, hPsi_eq⟩ := hasymp_psi
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hτ)
  have hk_pos : 0 < kappa Fq τ := by
    have h := (hk_asymp
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hτ)).1
    exact lt_of_lt_of_le (mul_pos hc_k1 (Real.rpow_pos_of_pos hq_pos τ)) h
  have hkp_pos : 0 < kappaPsi Fq τ := by
    have h := (hkp_asymp
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hτ)).1
    exact lt_of_lt_of_le (mul_pos hc_kp1 (Real.rpow_pos_of_pos hq_pos τ)) h
  have hld := hlog_diff
    ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hτ)
  have hlogQ_nn : 0 ≤ logQ Fq τ := by
    rw [logQ_def]
    exact div_nonneg (Real.log_nonneg (by linarith)) hlogq_pos.le
  have hlogQ_div_nn : 0 ≤ logQ Fq τ / τ := div_nonneg hlogQ_nn hτ_pos.le
  have hsmall : K_tot * (logQ Fq τ / τ) ≤ 1 := by
    have hball := hτ_eps τ ((le_max_right _ _).trans hτ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hlogQ_div_nn] at hball
    have h1 := mul_le_mul_of_nonneg_left hball.le hK_tot_pos.le
    rwa [mul_inv_cancel₀ hK_tot_pos.ne'] at h1
  set c0_psi := C0 Fq (fracLogQ Fq (kappaPsi Fq τ))
  set c0_k := C0 Fq (fracLogQ Fq (kappa Fq τ))
  set c1_psi := C1 Fq (fracLogQ Fq (kappaPsi Fq τ))
  set c1_k := C1 Fq (fracLogQ Fq (kappa Fq τ))
  have hG1P_eq : ∀ x : ℝ, G1Periodic Fq x = G1 Fq (fracLogQ Fq x) := fun _ => rfl
  have hG2P_eq : ∀ x : ℝ, G2Periodic Fq x = G2 Fq (fracLogQ Fq x) := fun _ => rfl
  have hc0_diff : |(c0_k - c0_psi) * Real.log q| ≤ K_C0 * (logQ Fq τ / τ) := by
    have h1 : |c0_k - c0_psi| ≤ K₂ * |Real.log (kappaPsi Fq τ) - Real.log (kappa Fq τ)| := by
      rw [abs_sub_comm]
      have hlip := hG2_lip _ _ hkp_pos hk_pos
      rw [hG2P_eq, hG2P_eq] at hlip
      simpa only [c0_psi, c0_k, C0_def] using hlip
    rw [abs_mul, abs_of_pos hlogq_pos]
    calc |c0_k - c0_psi| * Real.log q
        ≤ K₂ * (C₂ * (logQ Fq τ / τ)) * Real.log q := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left hld hK₂.le)
      _ = K_C0 * (logQ Fq τ / τ) := by simp only [K_C0]; ring
  have hc1_gt : c_min < c1_k := by
    have h := (C1_neg_bounds_of_pos (Fq := Fq) (kappa Fq τ)).2
    simp only [c_min, c1_k]; linarith
  have hc1_pos : 0 < c1_k := lt_trans hc_min_pos hc1_gt
  have hc1_rat : |c1_psi / c1_k - 1| ≤ K_C1 * (logQ Fq τ / τ) := by
    rw [show c1_psi / c1_k - 1 = (c1_psi - c1_k) / c1_k by field_simp [hc1_pos.ne'],
      abs_div, abs_of_pos hc1_pos]
    have hdiff_c1 : |c1_psi - c1_k| ≤
        (K₁ + K₂) * |Real.log (kappaPsi Fq τ) - Real.log (kappa Fq τ)| := by
      have h1 := hG1_lip _ _ hkp_pos hk_pos
      have h2 := hG2_lip _ _ hkp_pos hk_pos
      have hrew : c1_psi - c1_k =
          (G2Periodic Fq (kappaPsi Fq τ) - G2Periodic Fq (kappa Fq τ)) -
          (G1Periodic Fq (kappaPsi Fq τ) - G1Periodic Fq (kappa Fq τ)) := by
        rw [hG1P_eq, hG1P_eq, hG2P_eq, hG2P_eq]
        simp only [c1_psi, c1_k, C1_def]; ring
      rw [hrew]
      linarith [abs_sub (G2Periodic Fq (kappaPsi Fq τ) - G2Periodic Fq (kappa Fq τ))
        (G1Periodic Fq (kappaPsi Fq τ) - G1Periodic Fq (kappa Fq τ))]
    calc |c1_psi - c1_k| / c1_k
        ≤ (K₁ + K₂) * (C₂ * (logQ Fq τ / τ)) / c_min :=
          div_le_div₀ (by positivity)
            (hdiff_c1.trans (mul_le_mul_of_nonneg_left hld (by positivity))) hc_min_pos hc1_gt.le
      _ = K_C1 * (logQ Fq τ / τ) := by simp only [K_C1]; ring
  set u := (c0_k - c0_psi) * Real.log q
  have hu_le1 : |u| ≤ 1 := hc0_diff.trans
    ((mul_le_mul_of_nonneg_right (le_max_left K_C0 _) hlogQ_div_nn).trans hsmall)
  have hexp_u_sub : |Real.exp u - 1| ≤ 2 * K_C0 * (logQ Fq τ / τ) := by
    calc |Real.exp u - 1| ≤ 2 * |u| := Real.abs_exp_sub_one_le hu_le1
      _ ≤ 2 * (K_C0 * (logQ Fq τ / τ)) := mul_le_mul_of_nonneg_left hc0_diff (by norm_num)
      _ = 2 * K_C0 * (logQ Fq τ / τ) := by ring
  have hexp_u_le3 : |Real.exp u| ≤ 3 := by
    rw [abs_of_pos (Real.exp_pos u)]
    exact (Real.exp_le_exp.mpr (abs_le.mp hu_le1).2).trans (by linarith [Real.exp_one_lt_d9])
  have hc1_rat_le1 : |c1_psi / c1_k - 1| ≤ 1 := hc1_rat.trans
    ((mul_le_mul_of_nonneg_right ((le_max_left K_C1 C₁).trans (le_max_right _ _))
      hlogQ_div_nn).trans hsmall)
  have hc1_rat_le3 : |c1_psi / c1_k| ≤ 3 := by
    have h := (abs_le.mp hc1_rat_le1).1; have h' := (abs_le.mp hc1_rat_le1).2
    rw [abs_le]; constructor <;> linarith
  set f1 := Real.exp u
  set f2 := c1_psi / c1_k
  set f3 := 1 + E₁
  refine ⟨f1 * f2 * f3 - 1, ?_, ?_⟩
  · have hrew : f1 * f2 * f3 - 1 =
        (f1 - 1) + f1 * (f2 - 1) + f1 * f2 * E₁ := by simp only [f3]; ring
    rw [hrew]
    calc |(f1 - 1) + f1 * (f2 - 1) + f1 * f2 * E₁|
        ≤ |(f1 - 1) + f1 * (f2 - 1)| + |f1 * f2 * E₁| := abs_add_le _ _
      _ ≤ |f1 - 1| + |f1 * (f2 - 1)| + |f1 * f2 * E₁| := by
          linarith [abs_add_le (f1 - 1) (f1 * (f2 - 1))]
      _ = |f1 - 1| + |f1| * |f2 - 1| + |f1| * |f2| * |E₁| := by simp only [abs_mul]
      _ ≤ 2 * K_C0 * (logQ Fq τ / τ) + 3 * (K_C1 * (logQ Fq τ / τ)) +
          3 * 3 * (C₁ * (logQ Fq τ / τ)) := by
          gcongr
      _ = C_fin * (logQ Fq τ / τ) := by simp only [C_fin]; ring
  · rw [hPsi_eq]
    congr 1
    have hq_rel : q ^ (τ - c0_psi) = q ^ (τ - c0_k) * Real.exp u := by
      have h2 : q ^ (c0_k - c0_psi) = Real.exp u := by
        rw [Real.rpow_def_of_pos hq_pos, mul_comm]
      rw [show τ - c0_psi = (τ - c0_k) + (c0_k - c0_psi) by ring, Real.rpow_add hq_pos, h2]
    change -c1_psi * (q ^ (τ - c0_psi) / τ) * f3 =
      -c1_k * (q ^ (τ - c0_k) / τ) * (1 + (f1 * f2 * f3 - 1))
    rw [hq_rel]
    simp only [f1, f2, f3]
    field_simp [hc1_pos.ne']; ring

/-- `Theorem 1.3`, explicit bounds on `-C₁(q^{{log_q κ(τ)}})`:
`-1 / ln q + ln(cosh c) / c - tanh c < -C₁(q^{{log_q κ(τ)}}) < ln(cosh q) / q - tanh q`,
where `c = saddleCritC0 ∈ (1.283, 1.284)`. -/
theorem distfuncX_C1_bounds (Fq : Type*) [Field Fq] [Finite Fq] (τ : ℝ) :
    -(1 / Real.log (Nat.card Fq)) + modelG saddleCritC0 <
      -C1 Fq (fracLogQ Fq (kappa Fq τ)) ∧
    -C1 Fq (fracLogQ Fq (kappa Fq τ)) < modelG (Nat.card Fq : ℝ) :=
  C1_neg_bounds_of_pos (Fq := Fq) (kappa Fq τ)

end Papers.arxiv_1804_09847
