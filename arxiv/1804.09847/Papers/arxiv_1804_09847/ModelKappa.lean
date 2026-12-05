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

public import Papers.arxiv_1804_09847.ModelLogMGFExpansionCore
public import Papers.arxiv_1804_09847.ModelLogMGFAsymp
public import Papers.arxiv_1804_09847.ModelSaddleCrit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Saddle-Point Parameter `kappa` and Lower-Tail Log-MGF Comparison

This module builds the analytic bridge between the asymptotic expansion of `\mathcal{L}(r)`
(`ModelLogMGFExpansionCore.lean`, `ModelLogMGFAsymp.lean`) and the saddle-point distribution
theorems (`ModelDistribution.lean`) for Lumley (arXiv:1804.09847):

1. **Lower-tail log-MGF comparison**: explicit `O(r^(-1/3))` bounds on
   `curlyLPsiReal Fq r - curlyLReal Fq r` and `curlyLPsiRealDeriv1 Fq r - curlyLRealDeriv1 Fq r`,
   yielding `curlyLPsiReal_asymp` and `curlyLPsiRealDeriv1_asymp`.
2. **Saddle-point parameters `kappa` (`Eq. (4.2)`) and `kappaPsi`**: existence, uniqueness,
   monotonicity, divergence, `logQ_kappa_asymp`, `kappa_asymp_q_rpow`, and the comparison
   `abs_logQ_kappaPsi_sub_logQ_kappa`.

All proofs rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_1804_09847

open Filter Topology MeasureTheory Polynomial
open scoped Real

section

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-! ### Section 1: Lower-tail log-MGF comparison and asymptotics -/

private lemma card_fq_pos_real : (0 : ℝ) < (Nat.card Fq : ℝ) :=
  lt_of_lt_of_le (by norm_num) (two_le_card_fq_real (Fq := Fq))

private lemma log_card_fq_pos_kappa : (0 : ℝ) < Real.log (Nat.card Fq : ℝ) :=
  Real.log_pos (lt_of_lt_of_le (by norm_num) (two_le_card_fq_real (Fq := Fq)))

private lemma polyNorm_ge_two_real (P : MonicIrred Fq) : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := by
  have h := inv_polyNorm_pos_and_le_half P
  have hpos : (0 : ℝ) < (polyNorm P.1 : ℝ) := inv_pos.mp h.1
  have hmul := mul_le_mul_of_nonneg_left h.2 hpos.le
  rw [mul_inv_cancel₀ hpos.ne'] at hmul; linarith

private lemma exp_neg_le_27_div_cube {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 27 / u ^ 3 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos u) (by positivity), inv_div]
  exact cube_div_27_le_exp hu.le

private lemma summable_two_mul_epMu : Summable (fun P : MonicIrred Fq => 2 * epMu P) :=
  Summable.of_nonneg_of_le (fun P => by linarith [epMu_pos P]) (fun P => by linarith [epMu_le P])
    ((summable_polyNorm_inv_sq_monicIrred (Fq := Fq)).mul_left 2)

private lemma tsum_two_mul_epMu_eq_log_zetaPolyAtTwo :
    ∑' P : MonicIrred Fq, 2 * epMu P = Real.log (zetaPolyAtTwo Fq) := by
  have hprod : HasProd (fun P : MonicIrred Fq => (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹)
      (Real.exp (∑' P : MonicIrred Fq, 2 * epMu P)) := by
    convert (summable_two_mul_epMu (Fq := Fq)).hasSum.rexp using 1
    ext P; simp only [Function.comp_apply, epMu_def]
    rw [show 2 * (-(1 / 2) * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)) =
        -Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) by ring,
      Real.exp_neg, Real.exp_log (one_sub_inv_sq_polyNorm_pos P)]
  have hprod' : HasProd (fun P : MonicIrred Fq => (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹)
      (zetaPolyAtTwo Fq) := by
    rw [← tprod_one_sub_inv_sq_eq_zetaPolyAtTwo (Fq := Fq)]
    exact multipliable_inv_one_sub_inv_sq.hasProd
  rw [← hprod.unique hprod', Real.log_exp]

private lemma EPPsiReal_sub_EPReal (r : ℝ) (P : MonicIrred Fq) :
    EPPsiReal Fq r P - EPReal Fq r P =
      (Real.exp (2 * epMu P * r) - 1) / ((polyNorm P.1 : ℝ) + 1) := by
  rw [EPPsiReal_eq_mu_delta_cosh, EPReal_eq_mu_delta_cosh]; ring

private lemma log_EPPsiReal_eq (r : ℝ) (P : MonicIrred Fq) :
    Real.log (EPPsiReal Fq r P) = 2 * epMu P * r + Real.log (EPReal Fq (-r) P) := by
  rw [EPPsiReal_def, Real.log_mul (Real.rpow_pos_of_pos (one_sub_inv_sq_polyNorm_pos P) (-r)).ne'
    (EPReal_pos (-r) P).ne', Real.log_rpow (one_sub_inv_sq_polyNorm_pos P), epMu_def]
  ring

private lemma EPReal_ge_half_exp_sum {r : ℝ} (P : MonicIrred Fq) :
    ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
        Real.exp ((epMu P + epDelta P) * r) ≤ EPReal Fq r P := by
  rw [EPReal_eq_mu_delta_cosh]; have hp := polyNorm_ge_two_real P
  have hcosh : Real.exp (epDelta P * r) / 2 ≤ Real.cosh (epDelta P * r) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(epDelta P * r))]
  have hterm : ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
      Real.exp ((epMu P + epDelta P) * r) ≤ ((polyNorm P.1 : ℝ) / ((polyNorm P.1 : ℝ) + 1)) *
      Real.exp (epMu P * r) * Real.cosh (epDelta P * r) := by
    rw [add_mul, Real.exp_add, show ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
      (Real.exp (epMu P * r) * Real.exp (epDelta P * r)) = ((polyNorm P.1 : ℝ) /
      ((polyNorm P.1 : ℝ) + 1)) * Real.exp (epMu P * r) * (Real.exp (epDelta P * r) / 2) by
      field_simp]
    exact mul_le_mul_of_nonneg_left hcosh (by positivity)
  linarith [show (0 : ℝ) < 1 / ((polyNorm P.1 : ℝ) + 1) by positivity]

private lemma epMu_sub_epDelta_mul_le {r : ℝ} (hr : 8 ≤ r) {P : MonicIrred Fq}
    (hP : (polyNorm P.1 : ℝ) ≤ r ^ ((2 : ℝ) / 3)) :
    (epMu P - epDelta P) * r ≤ -r ^ ((1 : ℝ) / 3) / 2 := by
  have hr0 : 0 < r := by linarith
  have hp := polyNorm_ge_two_real P; have hinv := inv_polyNorm_pos_and_le_half P
  have hmu_sub : epMu P - epDelta P ≤ -(polyNorm P.1 : ℝ)⁻¹ / 2 := by
    have : epMu P ≤ (1 / 2) * (polyNorm P.1 : ℝ)⁻¹ :=
      (epMu_le P).trans (by nlinarith [hinv.1, hinv.2])
    linarith [inv_polyNorm_le_epDelta P]
  have hr_div : r ^ ((1 : ℝ) / 3) ≤ r / (polyNorm P.1 : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    exact (mul_le_mul_of_nonneg_left hP (by positivity)).trans_eq
      (by rw [← Real.rpow_add hr0]; norm_num)
  have h1 : (epMu P - epDelta P) * r ≤ -(r / (polyNorm P.1 : ℝ)) / 2 :=
    (mul_le_mul_of_nonneg_right hmu_sub hr0.le).trans_eq (by ring)
  linarith

private lemma two_mul_epMu_mul_le_one {r : ℝ} (hr : 8 ≤ r) {P : MonicIrred Fq}
    (hP : r ^ ((2 : ℝ) / 3) < (polyNorm P.1 : ℝ)) : 2 * epMu P * r ≤ 1 := by
  have hr0 : 0 < r := by linarith
  have hr13 : (2 : ℝ) ≤ r ^ ((1 : ℝ) / 3) := by
    rw [← show (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_le_rpow (by norm_num) hr (by norm_num)
  have hpsq : r ^ ((4 : ℝ) / 3) ≤ (polyNorm P.1 : ℝ) ^ 2 := by
    rw [show r ^ ((4 : ℝ) / 3) = (r ^ ((2 : ℝ) / 3)) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num, sq, sq]
    exact mul_self_le_mul_self (Real.rpow_nonneg hr0.le _) hP.le
  have hm := epMu_le P; rw [inv_pow] at hm
  have h43 : r ^ ((4 : ℝ) / 3) = r * r ^ ((1 : ℝ) / 3) := by
    rw [show ((4 : ℝ) / 3) = 1 + (1 : ℝ) / 3 by norm_num, Real.rpow_add hr0, Real.rpow_one]
  have h1a : 2 * epMu P * r ≤ 2 * r / (polyNorm P.1 : ℝ) ^ 2 := by
    have heq : 2 * ((polyNorm P.1 : ℝ) ^ 2)⁻¹ * r = 2 * r / (polyNorm P.1 : ℝ) ^ 2 := by ring
    nlinarith
  have h1 : 2 * epMu P * r ≤ 2 * r / r ^ ((4 : ℝ) / 3) :=
    h1a.trans (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hr0 _) hpsq)
  rw [h43, show 2 * r / (r * r ^ ((1 : ℝ) / 3)) = 2 / r ^ ((1 : ℝ) / 3) by
    field_simp [hr0.ne', (Real.rpow_pos_of_pos hr0 _).ne']] at h1
  exact h1.trans ((div_le_one (by linarith)).mpr hr13)

private lemma epPsi_sub_div_le {r : ℝ} (hr : 8 ≤ r) (P : MonicIrred Fq) :
    0 ≤ (EPPsiReal Fq r P - EPReal Fq r P) / EPReal Fq r P ∧
      (EPPsiReal Fq r P - EPReal Fq r P) / EPReal Fq r P ≤
        if P.1.natDegree ≤ degM0 Fq r then Real.exp (-r ^ ((1 : ℝ) / 3) / 2)
        else 4 * r / (polyNorm P.1 : ℝ) ^ 3 := by
  have hp := polyNorm_ge_two_real P; have hr0 : 0 < r := by linarith
  have hDnn : 0 ≤ EPPsiReal Fq r P - EPReal Fq r P := by
    rw [EPPsiReal_sub_EPReal]
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by nlinarith [epMu_pos P]))) (by linarith)
  refine ⟨div_nonneg hDnn (EPReal_pos r P).le, ?_⟩
  split_ifs with hP
  · have hle : (polyNorm P.1 : ℝ) ≤ r ^ ((2 : ℝ) / 3) := by
      rw [scale_degree_iff (by linarith), ← degM0_def]; exact hP
    have hnum : EPPsiReal Fq r P - EPReal Fq r P ≤
        Real.exp (2 * epMu P * r) / ((polyNorm P.1 : ℝ) + 1) := by
      rw [EPPsiReal_sub_EPReal]; gcongr; linarith
    have h1 := div_le_div₀ (by positivity) hnum
      (by positivity) (EPReal_ge_half_exp_sum (r := r) P)
    have h2 : (Real.exp (2 * epMu P * r) / ((polyNorm P.1 : ℝ) + 1)) /
        (((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
          Real.exp ((epMu P + epDelta P) * r)) =
        (2 / (polyNorm P.1 : ℝ)) * Real.exp ((epMu P - epDelta P) * r) := by
      rw [show Real.exp ((epMu P - epDelta P) * r) =
        Real.exp (2 * epMu P * r) / Real.exp ((epMu P + epDelta P) * r) by
        rw [← Real.exp_sub]; ring_nf]; field_simp
    rw [h2] at h1
    exact h1.trans ((mul_le_mul ((div_le_one (by linarith)).mpr hp)
      (Real.exp_le_exp.mpr (epMu_sub_epDelta_mul_le hr hle)) (Real.exp_pos _).le
      zero_le_one).trans_eq (one_mul _))
  · have hgt : r ^ ((2 : ℝ) / 3) < (polyNorm P.1 : ℝ) := by
      by_contra hle; push Not at hle
      rw [scale_degree_iff (by linarith), ← degM0_def] at hle; exact hP hle
    have hx0 : 0 ≤ 2 * epMu P * r := by nlinarith [epMu_pos P]
    have hexp : Real.exp (2 * epMu P * r) - 1 ≤ 4 * epMu P * r := by
      have h := Real.exp_bound (x := 2 * epMu P * r)
        (by rw [abs_of_nonneg hx0]; exact two_mul_epMu_mul_le_one hr hgt) (n := 1) (by decide)
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        pow_one, Nat.factorial_one, mul_one, abs_of_nonneg hx0,
        abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx0))] at h
      norm_num at h; linarith
    have hm := epMu_le P; rw [inv_pow] at hm
    refine (div_le_self hDnn (one_le_EPReal_of_nonneg hr0.le P)).trans ?_
    rw [EPPsiReal_sub_EPReal]
    have hnum : Real.exp (2 * epMu P * r) - 1 ≤ 4 * r / (polyNorm P.1 : ℝ) ^ 2 := by
      have heq : 4 * ((polyNorm P.1 : ℝ) ^ 2)⁻¹ * r = 4 * r / (polyNorm P.1 : ℝ) ^ 2 := by ring
      nlinarith
    exact (div_le_div₀ (by positivity) hnum (by linarith)
      (by linarith : (polyNorm P.1 : ℝ) ≤ (polyNorm P.1 : ℝ) + 1)).trans_eq (by ring)

private lemma tsum_ite_degM0_le {r : ℝ} (hr : 8 ≤ r) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Summable (fun P : MonicIrred Fq =>
      if P.1.natDegree ≤ degM0 Fq r then a * Real.exp (-r ^ ((1 : ℝ) / 3) / 2)
      else b * r / (polyNorm P.1 : ℝ) ^ 3) ∧
    (∑' P : MonicIrred Fq,
      if P.1.natDegree ≤ degM0 Fq r then a * Real.exp (-r ^ ((1 : ℝ) / 3) / 2)
      else b * r / (polyNorm P.1 : ℝ) ^ 3) ≤
        (432 * a + 2 * (Nat.card Fq : ℝ) * b) * r ^ (-(1 : ℝ) / 3) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hqpos := card_fq_pos_real (Fq := Fq); have hlq := log_card_fq_pos_kappa (Fq := Fq)
  have hq1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) := by linarith [two_le_card_fq_real (Fq := Fq)]
  have hr_eq : r ^ ((2 : ℝ) / 3) = (Nat.card Fq : ℝ) ^ ((2 / 3 : ℝ) * logQ Fq r) := by
    rw [Real.rpow_def_of_pos hr0, Real.rpow_def_of_pos hqpos, logQ_def]
    congr 1; field_simp [hlq.ne']
  have hs_sq := tsum_split_monicIrredUpTo (summable_polyNorm_inv_sq_monicIrred (Fq := Fq))
    (degM0 Fq r)
  have hbound : ∀ P : MonicIrred Fq,
      (if degM0 Fq r < P.1.natDegree then b * r / (polyNorm P.1 : ℝ) ^ 3 else 0) ≤
        (b * r * r ^ (-(2 : ℝ) / 3)) *
          (if degM0 Fq r < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0) := fun P => by
    split_ifs with hP
    · have hgt : r ^ ((2 : ℝ) / 3) < (polyNorm P.1 : ℝ) := by
        by_contra hle; push Not at hle
        have := (scale_degree_iff (Fq := Fq) hr1 P).mp hle; rw [← degM0_def] at this; omega
      have hinv : (polyNorm P.1 : ℝ)⁻¹ ≤ r ^ (-(2 : ℝ) / 3) := by
        rw [show (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) by ring, Real.rpow_neg hr0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hr0 _) hgt.le
      exact (show b * r / (polyNorm P.1 : ℝ) ^ 3 = (b * r * (polyNorm P.1 : ℝ)⁻¹) *
        (polyNorm P.1 : ℝ)⁻¹ ^ 2 by ring).le.trans (by gcongr)
    · simp
  have hs_tail : Summable (fun P : MonicIrred Fq =>
      if degM0 Fq r < P.1.natDegree then b * r / (polyNorm P.1 : ℝ) ^ 3 else 0) :=
    Summable.of_nonneg_of_le (fun P => by split_ifs <;> positivity) hbound (hs_sq.mul_left _)
  have hsplit := tsum_monicIrred_ite_split (Fq := Fq) (degM0 Fq r)
    (f := fun _ : MonicIrred Fq => a * Real.exp (-r ^ ((1 : ℝ) / 3) / 2))
    (g := fun P : MonicIrred Fq => b * r / (polyNorm P.1 : ℝ) ^ 3) hs_tail
  refine ⟨hsplit.1, ?_⟩; rw [hsplit.2]
  have hhead : ∑ _P ∈ monicIrredUpTo Fq (degM0 Fq r), a * Real.exp (-r ^ ((1 : ℝ) / 3) / 2) ≤
      432 * a * r ^ (-(1 : ℝ) / 3) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hqM0_le : (Nat.card Fq : ℝ) ^ degM0 Fq r ≤ r ^ ((2 : ℝ) / 3) := by
      rw [hr_eq, ← Real.rpow_natCast]; refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
      rw [degM0_def, logQ_def]
      exact Nat.floor_le (mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg hr1) hlq.le))
    have hcard : ((monicIrredUpTo Fq (degM0 Fq r)).card : ℝ) ≤ 2 * r ^ ((2 : ℝ) / 3) :=
      (card_monicIrredUpTo_le _).trans (by linarith)
    set u := r ^ ((1 : ℝ) / 3) / 2
    have hsq : r ^ ((2 : ℝ) / 3) = 4 * u ^ 2 := by
      have : (r ^ ((1 : ℝ) / 3)) ^ 2 = r ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
      dsimp only [u]; linarith
    have hr23_exp : r ^ ((2 : ℝ) / 3) * Real.exp (-r ^ ((1 : ℝ) / 3) / 2) ≤
        216 * r ^ (-(1 : ℝ) / 3) := by
      rw [hsq, neg_div]
      exact (mul_le_mul_of_nonneg_left (exp_neg_le_27_div_cube (by positivity))
        (by positivity)).trans_eq (by
          rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hr0.le]
          dsimp only [u]; field_simp [(Real.rpow_pos_of_pos hr0 _).ne']; ring)
    nlinarith [mul_le_mul_of_nonneg_right hcard
      (show 0 ≤ a * Real.exp (-r ^ ((1 : ℝ) / 3) / 2) by positivity)]
  have htail : ∑' P : MonicIrred Fq,
      (if degM0 Fq r < P.1.natDegree then b * r / (polyNorm P.1 : ℝ) ^ 3 else 0) ≤
        2 * (Nat.card Fq : ℝ) * b * r ^ (-(1 : ℝ) / 3) := by
    have hqM0 : ((Nat.card Fq : ℝ) ^ degM0 Fq r)⁻¹ ≤ (Nat.card Fq : ℝ) * r ^ (-(2 : ℝ) / 3) := by
      have hpow : r ^ ((2 : ℝ) / 3) ≤ (Nat.card Fq : ℝ) ^ (degM0 Fq r + 1) := by
        rw [hr_eq, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
        exact Real.rpow_le_rpow_of_exponent_le hq1
          (by rw [degM0_def]; exact (Nat.lt_floor_add_one _).le)
      rw [show (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) by ring, Real.rpow_neg hr0.le,
        inv_le_iff_one_le_mul₀ (pow_pos hqpos _)]; rw [pow_succ] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow
        (inv_nonneg.mpr (Real.rpow_pos_of_pos hr0 ((2 : ℝ) / 3)).le)
      rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hr0 ((2 : ℝ) / 3)).ne'] at hmul; linarith
    have hr_pow : r * r ^ (-(2 : ℝ) / 3) * r ^ (-(2 : ℝ) / 3) = r ^ (-(1 : ℝ) / 3) := by
      rw [mul_assoc, ← Real.rpow_add hr0, mul_comm, ← Real.rpow_add_one hr0.ne']; norm_num
    have htsum2 : ∑' P : MonicIrred Fq,
        (if degM0 Fq r < P.1.natDegree then (polyNorm P.1 : ℝ)⁻¹ ^ 2 else 0) ≤
        2 * ((Nat.card Fq : ℝ) * r ^ (-(2 : ℝ) / 3)) :=
      (tsum_monicIrred_tail_pow_inv_sq_le (Fq := Fq) (degM0 Fq r)).trans
        (mul_le_mul_of_nonneg_left hqM0 (by norm_num))
    exact (((hs_tail.tsum_le_tsum hbound (hs_sq.mul_left _)).trans_eq tsum_mul_left).trans
      (mul_le_mul_of_nonneg_left htsum2 (by positivity))).trans_eq (by rw [← hr_pow]; ring)
  linarith

end

/-- Explicit `O(r^(-1/3))` comparison between the lower-tail and upper-tail log-MGFs
`curlyLPsiReal Fq r` and `curlyLReal Fq r` for `r ≥ 8`. -/
theorem abs_curlyLPsiReal_sub_curlyLReal_le (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 8 ≤ r →
      0 ≤ curlyLPsiReal Fq r - curlyLReal Fq r ∧
        curlyLPsiReal Fq r - curlyLReal Fq r ≤ C * r ^ (-(1 : ℝ) / 3) := by
  refine ⟨432 + 8 * (Nat.card Fq : ℝ), by positivity, fun {r} hr => ?_⟩
  have hs1 := (summable_two_mul_epMu (Fq := Fq)).mul_left r
  have hs2 := summable_log_EPReal (Fq := Fq) (-r)
  have hsPsi : Summable (fun P : MonicIrred Fq => Real.log (EPPsiReal Fq r P)) :=
    (hs1.add hs2).congr fun P => by rw [log_EPPsiReal_eq]; ring
  have hs_diff : Summable (fun P : MonicIrred Fq =>
      Real.log (EPPsiReal Fq r P / EPReal Fq r P)) :=
    (hsPsi.sub (summable_log_EPReal (Fq := Fq) r)).congr fun P =>
      (Real.log_div (EPPsiReal_pos r P).ne' (EPReal_pos r P).ne').symm
  rw [show curlyLPsiReal Fq r - curlyLReal Fq r =
      ∑' P : MonicIrred Fq, Real.log (EPPsiReal Fq r P / EPReal Fq r P) by
    have hpsi : curlyLPsiReal Fq r = ∑' P : MonicIrred Fq, Real.log (EPPsiReal Fq r P) := by
      rw [curlyLPsiReal_def, ← tsum_two_mul_epMu_eq_log_zetaPolyAtTwo, ← tsum_mul_left,
        curlyLReal_def, ← hs1.tsum_add hs2]
      exact tsum_congr fun P => by rw [log_EPPsiReal_eq]; ring
    rw [hpsi, curlyLReal_def, ← hsPsi.tsum_sub (summable_log_EPReal (Fq := Fq) r)]
    exact tsum_congr fun P => (Real.log_div (EPPsiReal_pos r P).ne' (EPReal_pos r P).ne').symm]
  refine ⟨tsum_nonneg fun P => Real.log_nonneg ((one_le_div (EPReal_pos r P)).mpr (by
    have hmul := mul_nonneg (epPsi_sub_div_le (Fq := Fq) hr P).1 (EPReal_pos r P).le
    rw [div_mul_cancel₀ _ (EPReal_pos r P).ne'] at hmul; linarith)), ?_⟩
  have hbd := tsum_ite_degM0_le (Fq := Fq) hr (a := 1) (b := 4) zero_le_one (by norm_num)
  have hpt : ∀ P : MonicIrred Fq, Real.log (EPPsiReal Fq r P / EPReal Fq r P) ≤
      if P.1.natDegree ≤ degM0 Fq r then 1 * Real.exp (-r ^ ((1 : ℝ) / 3) / 2)
      else 4 * r / (polyNorm P.1 : ℝ) ^ 3 := fun P => by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (EPPsiReal_pos r P) (EPReal_pos r P))
    rw [show EPPsiReal Fq r P / EPReal Fq r P - 1 =
      (EPPsiReal Fq r P - EPReal Fq r P) / EPReal Fq r P by
      field_simp [(EPReal_pos r P).ne']] at h1
    simpa only [one_mul] using h1.trans (epPsi_sub_div_le (Fq := Fq) hr P).2
  exact (hs_diff.tsum_le_tsum hpt hbd.1).trans (by linarith [hbd.2])

section
variable {Fq : Type*} [Field Fq] [Finite Fq]

private lemma abs_logEPRealDeriv1_le_one (r : ℝ) (P : MonicIrred Fq) :
    |logEPRealDeriv1 Fq r P| ≤ 1 := by
  have hp := polyNorm_ge_two_real P; have hEPpos := EPReal_pos (Fq := Fq) r P
  have h1 := one_sub_inv_polyNorm_pos P; have h2 := one_add_inv_polyNorm_pos P
  have hinv := inv_polyNorm_pos_and_le_half P
  have hlog1 : |-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)| ≤ 1 := by
    have ha := abs_log_one_sub_inv_le P; rw [abs_of_nonneg (by linarith [ha.1, hinv.1])]; linarith
  have hlog2 : |-Real.log (1 + (polyNorm P.1 : ℝ)⁻¹)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith [hinv.1]))]
    linarith [Real.log_le_sub_one_of_pos h2, hinv.2]
  rw [logEPRealDeriv1_def, abs_div, abs_of_pos hEPpos, div_le_iff₀ hEPpos, one_mul,
    epRealDeriv1_def, EPReal_def, abs_mul, abs_of_pos (by positivity :
      0 < (polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1)))]
  have htri := abs_add_le
    ((-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) * (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r))
    ((-Real.log (1 + (polyNorm P.1 : ℝ)⁻¹)) * (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r))
  rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1 _),
    abs_of_pos (Real.rpow_pos_of_pos h2 _)] at htri
  have hr1 := (Real.rpow_pos_of_pos h1 (-r)).le; have hr2 := (Real.rpow_pos_of_pos h2 (-r)).le
  have hsum : |-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) * (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) +
      -Real.log (1 + (polyNorm P.1 : ℝ)⁻¹) * (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r)| ≤
      (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) + (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r) := by nlinarith
  nlinarith [show 0 < 1 / ((polyNorm P.1 : ℝ) + 1) by positivity,
    show 0 < (polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1)) by positivity]

private lemma deriv_diff_term_le {r : ℝ} (hr : 8 ≤ r) (P : MonicIrred Fq) :
    |2 * epMu P - logEPRealDeriv1 Fq (-r) P - logEPRealDeriv1 Fq r P| ≤
      if P.1.natDegree ≤ degM0 Fq r then 2 * Real.exp (-r ^ ((1 : ℝ) / 3) / 2)
      else 8 * r / (polyNorm P.1 : ℝ) ^ 3 := by
  have heq_deriv : 2 * epMu P - logEPRealDeriv1 Fq (-r) P - logEPRealDeriv1 Fq r P =
      (2 * epMu P * Real.exp (2 * epMu P * r) / ((polyNorm P.1 : ℝ) + 1)) / EPPsiReal Fq r P -
        logEPRealDeriv1 Fq r P * ((EPPsiReal Fq r P - EPReal Fq r P) / EPPsiReal Fq r P) := by
    have ha : HasDerivAt (fun x : ℝ => 2 * epMu P * x) (2 * epMu P) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * epMu P)
    have hd_psi : HasDerivAt (fun x : ℝ => EPPsiReal Fq x P)
        (2 * epMu P * Real.exp (2 * epMu P * r) / ((polyNorm P.1 : ℝ) + 1) +
          epRealDeriv1 Fq r P) r := by
      rw [show (fun x : ℝ => EPPsiReal Fq x P) = (fun x : ℝ =>
          (Real.exp (2 * epMu P * x) - 1) / ((polyNorm P.1 : ℝ) + 1) + EPReal Fq x P) from
        funext fun x => by linarith [EPPsiReal_sub_EPReal (Fq := Fq) x P]]
      exact ((((ha.exp).sub_const 1).div_const ((polyNorm P.1 : ℝ) + 1)).congr_deriv
        (by ring)).add (hasDerivAt_EPReal r P)
    have hd_log2 : HasDerivAt (fun x : ℝ => Real.log (EPPsiReal Fq x P))
        (2 * epMu P - logEPRealDeriv1 Fq (-r) P) r := by
      rw [show (fun x : ℝ => Real.log (EPPsiReal Fq x P)) =
          (fun x : ℝ => 2 * epMu P * x + Real.log (EPReal Fq (-x) P)) from
        funext fun x => log_EPPsiReal_eq x P]
      exact (ha.add (by simpa [Function.comp_def] using
        (hasDerivAt_log_EPReal (-r) P).comp r (hasDerivAt_neg r))).congr_deriv (by ring)
    rw [hd_log2.unique (hd_psi.log (EPPsiReal_pos r P).ne'), logEPRealDeriv1_def]
    field_simp [(EPPsiReal_pos r P).ne', (EPReal_pos r P).ne']; ring
  rw [heq_deriv]; have hp := polyNorm_ge_two_real P; have hr0 : 0 < r := by linarith
  have hDnn : 0 ≤ EPPsiReal Fq r P - EPReal Fq r P := by
    rw [EPPsiReal_sub_EPReal]
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by nlinarith [epMu_pos P]))) (by linarith)
  have hEPle : EPReal Fq r P ≤ EPPsiReal Fq r P := by linarith
  have hsecond : |logEPRealDeriv1 Fq r P *
      ((EPPsiReal Fq r P - EPReal Fq r P) / EPPsiReal Fq r P)| ≤
      (EPPsiReal Fq r P - EPReal Fq r P) / EPReal Fq r P := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hDnn (EPPsiReal_pos r P).le)]
    exact (mul_le_mul (abs_logEPRealDeriv1_le_one r P)
      (div_le_div_of_nonneg_left hDnn (EPReal_pos r P) hEPle)
      (div_nonneg hDnn (EPPsiReal_pos r P).le) zero_le_one).trans (one_mul _).le
  have hfirst_nn : 0 ≤ (2 * epMu P * Real.exp (2 * epMu P * r) / ((polyNorm P.1 : ℝ) + 1)) /
      EPPsiReal Fq r P := by have := epMu_pos P; have := EPPsiReal_pos r P; positivity
  have hsec_bd := (epPsi_sub_div_le (Fq := Fq) hr P).2
  have htri := abs_sub ((2 * epMu P * Real.exp (2 * epMu P * r) / ((polyNorm P.1 : ℝ) + 1)) /
      EPPsiReal Fq r P)
    (logEPRealDeriv1 Fq r P * ((EPPsiReal Fq r P - EPReal Fq r P) / EPPsiReal Fq r P))
  rw [abs_of_nonneg hfirst_nn] at htri
  refine (by linarith : _ ≤ _).trans ?_
  split_ifs with hP
  · simp only [hP, ↓reduceIte] at hsec_bd
    have hle : (polyNorm P.1 : ℝ) ≤ r ^ ((2 : ℝ) / 3) := by
      rw [scale_degree_iff (by linarith), ← degM0_def]; exact hP
    have hmu_le : 2 * epMu P * (2 / (polyNorm P.1 : ℝ)) ≤ 1 := by
      have hinv := inv_polyNorm_pos_and_le_half P
      exact (by rw [div_eq_mul_inv]; gcongr; exact epMu_le P :
        _ ≤ 2 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 * (2 * (polyNorm P.1 : ℝ)⁻¹)).trans
        (by nlinarith [hinv.1, hinv.2])
    have hfirst : (2 * epMu P * Real.exp (2 * epMu P * r) / ((polyNorm P.1 : ℝ) + 1)) /
        EPPsiReal Fq r P ≤ Real.exp (-r ^ ((1 : ℝ) / 3) / 2) := by
      have h1 := div_le_div_of_nonneg_left (a := 2 * epMu P * Real.exp (2 * epMu P * r) /
        ((polyNorm P.1 : ℝ) + 1)) (by have := epMu_pos P; positivity) (by positivity)
        ((EPReal_ge_half_exp_sum P).trans hEPle)
      have h2 : (2 * epMu P * Real.exp (2 * epMu P * r) / ((polyNorm P.1 : ℝ) + 1)) /
          (((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
            Real.exp ((epMu P + epDelta P) * r)) =
          (2 * epMu P * (2 / (polyNorm P.1 : ℝ))) * Real.exp ((epMu P - epDelta P) * r) := by
        rw [show Real.exp ((epMu P - epDelta P) * r) =
          Real.exp (2 * epMu P * r) / Real.exp ((epMu P + epDelta P) * r) by
          rw [← Real.exp_sub]; ring_nf]; field_simp
      rw [h2] at h1
      exact h1.trans ((mul_le_mul hmu_le (Real.exp_le_exp.mpr (epMu_sub_epDelta_mul_le hr hle))
        (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _))
    linarith
  · simp only [hP, ↓reduceIte] at hsec_bd
    have hgt : r ^ ((2 : ℝ) / 3) < (polyNorm P.1 : ℝ) := by
      by_contra hle; push Not at hle
      rw [scale_degree_iff (by linarith), ← degM0_def] at hle; exact hP hle
    have hexp3 : Real.exp (2 * epMu P * r) ≤ 3 :=
      (Real.exp_le_exp.mpr (two_mul_epMu_mul_le_one hr hgt)).trans
        (by linarith [Real.exp_one_lt_d9])
    have hm := epMu_le P; rw [inv_pow] at hm
    have hnum : 2 * epMu P * Real.exp (2 * epMu P * r) ≤ 6 / (polyNorm P.1 : ℝ) ^ 2 := by
      have := epMu_pos P; have := Real.exp_pos (2 * epMu P * r)
      nlinarith [show 2 * ((polyNorm P.1 : ℝ) ^ 2)⁻¹ * 3 = 6 / (polyNorm P.1 : ℝ) ^ 2 by ring]
    have hfirst : (2 * epMu P * Real.exp (2 * epMu P * r) / ((polyNorm P.1 : ℝ) + 1)) /
        EPPsiReal Fq r P ≤ 4 * r / (polyNorm P.1 : ℝ) ^ 3 := by
      have h1 : (2 * epMu P * Real.exp (2 * epMu P * r) / ((polyNorm P.1 : ℝ) + 1)) /
          EPPsiReal Fq r P ≤
          2 * epMu P * Real.exp (2 * epMu P * r) / ((polyNorm P.1 : ℝ) + 1) :=
        div_le_self (by have := epMu_pos P; positivity)
          (one_le_EPPsiReal_of_nonneg hr0.le P)
      have h2 : 2 * epMu P * Real.exp (2 * epMu P * r) / ((polyNorm P.1 : ℝ) + 1) ≤
          (6 / (polyNorm P.1 : ℝ) ^ 2) / (polyNorm P.1 : ℝ) :=
        div_le_div₀ (by positivity) hnum (by linarith) (by linarith)
      have h3 : (6 / (polyNorm P.1 : ℝ) ^ 2) / (polyNorm P.1 : ℝ) =
          6 / (polyNorm P.1 : ℝ) ^ 3 := by ring
      have h4 : 6 / (polyNorm P.1 : ℝ) ^ 3 ≤ 4 * r / (polyNorm P.1 : ℝ) ^ 3 := by
        gcongr; linarith
      linarith
    linarith [show 4 * r / (polyNorm P.1 : ℝ) ^ 3 + 4 * r / (polyNorm P.1 : ℝ) ^ 3 =
      8 * r / (polyNorm P.1 : ℝ) ^ 3 by ring]

end

/-- Explicit `O(r^(-1/3))` comparison between the derivatives `curlyLPsiRealDeriv1 Fq r` and
`curlyLRealDeriv1 Fq r` for `r ≥ 8`. -/
theorem abs_curlyLPsiRealDeriv1_sub_curlyLRealDeriv1_le (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 8 ≤ r →
      |curlyLPsiRealDeriv1 Fq r - curlyLRealDeriv1 Fq r| ≤ C * r ^ (-(1 : ℝ) / 3) := by
  refine ⟨864 + 16 * (Nat.card Fq : ℝ), by positivity, fun {r} hr => ?_⟩
  have hs_mu := summable_two_mul_epMu (Fq := Fq)
  have hs_d1 := summable_logEPRealDeriv1 (Fq := Fq) (-r)
  have hs_d2 := summable_logEPRealDeriv1 (Fq := Fq) r
  rw [show curlyLPsiRealDeriv1 Fq r - curlyLRealDeriv1 Fq r =
      ∑' P : MonicIrred Fq, (2 * epMu P - logEPRealDeriv1 Fq (-r) P - logEPRealDeriv1 Fq r P) by
    rw [curlyLPsiRealDeriv1_def, ← tsum_two_mul_epMu_eq_log_zetaPolyAtTwo, curlyLRealDeriv1_def,
      curlyLRealDeriv1_def, ← hs_mu.tsum_sub hs_d1, ← (hs_mu.sub hs_d1).tsum_sub hs_d2]]
  have hbd := tsum_ite_degM0_le (Fq := Fq) hr (a := 2) (b := 8) (by norm_num) (by norm_num)
  have hs_abs : Summable (fun P : MonicIrred Fq =>
      |2 * epMu P - logEPRealDeriv1 Fq (-r) P - logEPRealDeriv1 Fq r P|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (deriv_diff_term_le hr) hbd.1
  have hnorm_le : |∑' P : MonicIrred Fq,
      (2 * epMu P - logEPRealDeriv1 Fq (-r) P - logEPRealDeriv1 Fq r P)| ≤
      ∑' P : MonicIrred Fq, |2 * epMu P - logEPRealDeriv1 Fq (-r) P - logEPRealDeriv1 Fq r P| := by
    have hs_norm : Summable (fun P : MonicIrred Fq =>
        ‖2 * epMu P - logEPRealDeriv1 Fq (-r) P - logEPRealDeriv1 Fq r P‖) := by
      simpa only [Real.norm_eq_abs] using hs_abs
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_norm
  exact (hnorm_le.trans (hs_abs.tsum_le_tsum (deriv_diff_term_le hr) hbd.1)).trans
    (by linarith [hbd.2])

private lemma rpow_neg_third_le_logQ2_div_logQ_sq (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ r₀ K : ℝ, 8 ≤ r₀ ∧ 0 < K ∧ ∀ {r : ℝ}, r₀ ≤ r →
      r ^ (-(1 : ℝ) / 3) ≤ K * (logQ2 Fq r / (logQ Fq r) ^ 2) := by
  set q : ℝ := (Nat.card Fq : ℝ) with hq_def
  have hq2 : 2 ≤ q := two_le_card_fq_real (Fq := Fq)
  have hlq : 0 < Real.log q := log_card_fq_pos_kappa (Fq := Fq)
  refine ⟨max 8 (q ^ q), 729 / (Real.log q) ^ 2, le_max_left _ _, by positivity, fun {r} hr => ?_⟩
  have hr8 : 8 ≤ r := (le_max_left _ _).trans hr; have hr0 : 0 < r := by linarith
  have hL_ge : q ≤ logQ Fq r := by
    rw [logQ_def, ← hq_def, le_div_iff₀ hlq]
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) q)
      ((le_max_right _ _).trans hr)
    rwa [Real.log_rpow (by linarith)] at hlog
  have hl2_ge1 : 1 ≤ logQ2 Fq r := by
    rw [logQ2_def, logQ_def, ← hq_def, one_le_div hlq]; exact Real.log_le_log (by linarith) hL_ge
  have hlogr_ge1 : 1 ≤ Real.log r := by
    have h8 : Real.exp 2 < 8 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    linarith [(Real.lt_log_iff_exp_lt hr0).mpr (h8.trans_le hr8)]
  have hr_neg : r ^ (-(1 : ℝ) / 3) ≤ 729 / (Real.log r) ^ 3 := by
    rw [Real.rpow_def_of_pos hr0, show Real.log r * (-(1 : ℝ) / 3) = -(Real.log r / 3) by ring]
    exact (exp_neg_le_27_div_cube (by linarith)).trans_eq (by ring)
  calc r ^ (-(1 : ℝ) / 3) ≤ 729 / (Real.log r) ^ 3 := hr_neg
    _ ≤ 729 / (Real.log r) ^ 2 := by gcongr; nlinarith
    _ = (729 / (Real.log q) ^ 2) * (1 / (logQ Fq r) ^ 2) := by
        rw [logQ_def, ← hq_def]; field_simp [hlq.ne', (show Real.log r ≠ 0 by linarith)]
    _ ≤ (729 / (Real.log q) ^ 2) * (logQ2 Fq r / (logQ Fq r) ^ 2) := by gcongr

/-- Lower-tail analogue of `curlyLReal_asymp`: asymptotic expansion of `curlyLPsiReal Fq r` for
large `r > 0`. -/
theorem curlyLPsiReal_asymp (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ r₀ C : ℝ, (Nat.card Fq : ℝ) ≤ r₀ ∧ 0 < C ∧ ∀ {r : ℝ}, r₀ ≤ r →
      |curlyLPsiReal Fq r - (r * (Real.log (logQ Fq r) + Real.eulerMascheroniConstant) +
          (r / logQ Fq r) * G1 Fq (fracLogQ Fq r))| ≤
        C * (r * logQ2 Fq r / (logQ Fq r) ^ 2) := by
  obtain ⟨r₁, C₁, hr₁q, hC₁, hL⟩ := curlyLReal_asymp Fq
  obtain ⟨C₂, hC₂, hdiff⟩ := abs_curlyLPsiReal_sub_curlyLReal_le Fq
  obtain ⟨r₂, K, _, hK, hpow⟩ := rpow_neg_third_le_logQ2_div_logQ_sq Fq
  refine ⟨max (max r₁ r₂) 8, C₁ + C₂ * K,
    hr₁q.trans ((le_max_left _ _).trans (le_max_left _ _)), by positivity, fun {r} hr => ?_⟩
  have hr8 : 8 ≤ r := (le_max_right _ _).trans hr
  have hd := hdiff hr8; have hp := hpow (((le_max_right _ _).trans (le_max_left _ _)).trans hr)
  have h1 : |curlyLPsiReal Fq r - curlyLReal Fq r| ≤
      C₂ * K * (r * logQ2 Fq r / (logQ Fq r) ^ 2) := by
    rw [abs_of_nonneg hd.1]
    have hnn : 0 ≤ logQ2 Fq r / (logQ Fq r) ^ 2 := by
      have : 0 ≤ r ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _; nlinarith
    calc curlyLPsiReal Fq r - curlyLReal Fq r ≤ C₂ * (K * (logQ2 Fq r / (logQ Fq r) ^ 2)) :=
          hd.2.trans (by gcongr)
      _ ≤ C₂ * K * (r * (logQ2 Fq r / (logQ Fq r) ^ 2)) := by
          rw [← mul_assoc]; gcongr; exact le_mul_of_one_le_left hnn (by linarith)
      _ = C₂ * K * (r * logQ2 Fq r / (logQ Fq r) ^ 2) := by ring
  have h2 := hL (((le_max_left _ _).trans (le_max_left _ _)).trans hr)
  have htri := abs_sub_le (curlyLPsiReal Fq r) (curlyLReal Fq r)
    (r * (Real.log (logQ Fq r) + Real.eulerMascheroniConstant) +
      (r / logQ Fq r) * G1 Fq (fracLogQ Fq r))
  linarith

/-- Lower-tail analogue of `curlyLRealDeriv1_asymp`: asymptotic expansion of
`curlyLPsiRealDeriv1 Fq r` for large `r > 0`. -/
theorem curlyLPsiRealDeriv1_asymp (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ r₀ C : ℝ, (Nat.card Fq : ℝ) ≤ r₀ ∧ 0 < C ∧ ∀ {r : ℝ}, r₀ ≤ r →
      |curlyLPsiRealDeriv1 Fq r - (Real.log (logQ Fq r) + Real.eulerMascheroniConstant +
          (1 / logQ Fq r) * G2 Fq (fracLogQ Fq r))| ≤
        C * (logQ2 Fq r / (logQ Fq r) ^ 2) := by
  obtain ⟨r₁, C₁, hr₁q, hC₁, hL⟩ := curlyLRealDeriv1_asymp Fq
  obtain ⟨C₂, hC₂, hdiff⟩ := abs_curlyLPsiRealDeriv1_sub_curlyLRealDeriv1_le Fq
  obtain ⟨r₂, K, _, hK, hpow⟩ := rpow_neg_third_le_logQ2_div_logQ_sq Fq
  refine ⟨max (max r₁ r₂) 8, C₁ + C₂ * K,
    hr₁q.trans ((le_max_left _ _).trans (le_max_left _ _)), by positivity, fun {r} hr => ?_⟩
  have h1 : |curlyLPsiRealDeriv1 Fq r - curlyLRealDeriv1 Fq r| ≤
      C₂ * K * (logQ2 Fq r / (logQ Fq r) ^ 2) :=
    ((hdiff ((le_max_right _ _).trans hr)).trans (mul_le_mul_of_nonneg_left
      (hpow (((le_max_right _ _).trans (le_max_left _ _)).trans hr)) hC₂.le)).trans_eq (by ring)
  have h2 := hL (((le_max_left _ _).trans (le_max_left _ _)).trans hr)
  have htri := abs_sub_le (curlyLPsiRealDeriv1 Fq r) (curlyLRealDeriv1 Fq r)
    (Real.log (logQ Fq r) + Real.eulerMascheroniConstant +
      (1 / logQ Fq r) * G2 Fq (fracLogQ Fq r))
  linarith

/-! ### Section 2: Saddle-point solutions `kappa` and `kappaPsi` -/

section
variable {Fq : Type*} [Field Fq] [Finite Fq]

private lemma tendsto_deriv1_atTop_of_asymp {f : ℝ → ℝ}
    (hf : ∃ r₀ C : ℝ, (Nat.card Fq : ℝ) ≤ r₀ ∧ 0 < C ∧ ∀ {r : ℝ}, r₀ ≤ r →
      |f r - (Real.log (logQ Fq r) + Real.eulerMascheroniConstant +
          (1 / logQ Fq r) * G2 Fq (fracLogQ Fq r))| ≤
        C * (logQ2 Fq r / (logQ Fq r) ^ 2)) :
    Tendsto f atTop atTop := by
  obtain ⟨r₀, C, _, hC, hasymp⟩ := hf
  obtain ⟨M, hM, hG2⟩ := bounded_G2_on_Ico (Fq := Fq)
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : 2 ≤ q := two_le_card_fq_real (Fq := Fq)
  have hlq : 0 < Real.log q := log_card_fq_pos_kappa (Fq := Fq)
  rw [tendsto_atTop_atTop]
  intro B
  let L0 := max 2 (Real.exp (B - Real.eulerMascheroniConstant + M + C / Real.log q + 1))
  refine ⟨max r₀ (q ^ L0), fun r hr => ?_⟩
  have hL_ge : L0 ≤ logQ Fq r := by
    rw [logQ_def, le_div_iff₀ hlq]
    have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) L0) ((le_max_right _ _).trans hr)
    rwa [Real.log_rpow (by linarith)] at this
  have hL2 : 2 ≤ logQ Fq r := (le_max_left _ _).trans hL_ge
  have hLpos : 0 < logQ Fq r := by linarith
  have hfr := fracLogQ_mem_Ico (Fq := Fq) r
  have h1 : |(1 / logQ Fq r) * G2 Fq (fracLogQ Fq r)| ≤ M := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul (by rw [div_le_one hLpos]; linarith) (hG2 _ hfr.1 hfr.2.le)
      (abs_nonneg _) zero_le_one).trans (one_mul M).le
  have h2 : logQ2 Fq r / (logQ Fq r) ^ 2 ≤ 1 / Real.log q := by
    rw [logQ2_def, logQ_def]
    have hlogL := (Real.log_le_sub_one_of_pos hLpos).trans (by linarith : logQ Fq r - 1 ≤ logQ Fq r)
    calc Real.log (logQ Fq r) / Real.log q / (logQ Fq r) ^ 2
        = (Real.log (logQ Fq r) / (logQ Fq r) ^ 2) / Real.log q := by ring
      _ ≤ 1 / Real.log q := by gcongr; rw [div_le_one (sq_pos_of_pos hLpos)]; nlinarith
  have hlog_ge : B - Real.eulerMascheroniConstant + M + C / Real.log q + 1 ≤
      Real.log (logQ Fq r) := by
    rw [← Real.log_exp (B - Real.eulerMascheroniConstant + M + C / Real.log q + 1)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hL_ge)
  have herr := (abs_sub_le_iff.mp (hasymp ((le_max_left _ _).trans hr))).2
  have hg2_lo : -M ≤ (1 / logQ Fq r) * G2 Fq (fracLogQ Fq r) := (abs_le.mp h1).1
  have herr_le : C * (logQ2 Fq r / (logQ Fq r) ^ 2) ≤ C / Real.log q :=
    (mul_le_mul_of_nonneg_left h2 hC.le).trans_eq (by ring)
  linarith

/-- `\mathcal{L}'(r) → +∞` as `r → +∞`. -/
theorem tendsto_curlyLRealDeriv1_atTop : Tendsto (curlyLRealDeriv1 Fq) atTop atTop :=
  tendsto_deriv1_atTop_of_asymp (curlyLRealDeriv1_asymp Fq)

/-- `\mathcal{L}_{\Psi}'(r) → +∞` as `r → +∞`. -/
theorem tendsto_curlyLPsiRealDeriv1_atTop : Tendsto (curlyLPsiRealDeriv1 Fq) atTop atTop :=
  tendsto_deriv1_atTop_of_asymp (curlyLPsiRealDeriv1_asymp Fq)

/-- `\mathcal{L}'(r) → -∞` as `r → -∞`. -/
theorem tendsto_curlyLRealDeriv1_atBot : Tendsto (curlyLRealDeriv1 Fq) atBot atBot := by
  rw [show curlyLRealDeriv1 Fq = fun x =>
      Real.log (zetaPolyAtTwo Fq) - curlyLPsiRealDeriv1 Fq (-x) by
    ext x; have := curlyLPsiRealDeriv1_def (Fq := Fq) (-x); simp only [neg_neg] at this; linarith]
  simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp
    ((tendsto_curlyLPsiRealDeriv1_atTop (Fq := Fq)).comp tendsto_neg_atBot_atTop))

/-- `\mathcal{L}_{\Psi}'(r) → -∞` as `r → -∞`. -/
theorem tendsto_curlyLPsiRealDeriv1_atBot : Tendsto (curlyLPsiRealDeriv1 Fq) atBot atBot := by
  rw [show curlyLPsiRealDeriv1 Fq = fun x =>
      Real.log (zetaPolyAtTwo Fq) - curlyLRealDeriv1 Fq (-x) from
    funext fun x => curlyLPsiRealDeriv1_def x]
  simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp
    ((tendsto_curlyLRealDeriv1_atTop (Fq := Fq)).comp tendsto_neg_atBot_atTop))

private lemma existsUnique_of_strictMono_continuous {f : ℝ → ℝ} (hc : Continuous f)
    (hm : StrictMono f) (htop : Tendsto f atTop atTop) (hbot : Tendsto f atBot atBot) (y : ℝ) :
    ∃! r : ℝ, f r = y := by
  obtain ⟨b, hb⟩ := (tendsto_atTop_atTop.mp htop) y
  obtain ⟨a, ha⟩ := (tendsto_atBot_atBot.mp hbot) y
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc min_le_max hc.continuousOn
    ⟨(hm.monotone (min_le_left a b)).trans (ha a le_rfl),
      (hb b le_rfl).trans (hm.monotone (le_max_right a b))⟩
  exact ⟨r, hr, fun r' hr' => hm.injective (hr'.trans hr.symm)⟩

end

/-- Unique existence of the saddle-point parameter `\kappa(\tau)` solving `Eq. (4.2)`. -/
theorem existsUnique_kappa (Fq : Type*) [Field Fq] [Finite Fq] (τ : ℝ) :
    ∃! r : ℝ, curlyLRealDeriv1 Fq r = Real.log τ + Real.eulerMascheroniConstant :=
  existsUnique_of_strictMono_continuous
    (continuous_iff_continuousAt.mpr fun r => (hasDerivAt_curlyLRealDeriv1 r).continuousAt)
    strictMono_curlyLRealDeriv1 tendsto_curlyLRealDeriv1_atTop tendsto_curlyLRealDeriv1_atBot _

/-- Unique existence of the lower-tail saddle-point parameter `\kappa_{\Psi}(\tau)`. -/
theorem existsUnique_kappaPsi (Fq : Type*) [Field Fq] [Finite Fq] (τ : ℝ) :
    ∃! r : ℝ, curlyLPsiRealDeriv1 Fq r = Real.log τ + Real.eulerMascheroniConstant :=
  existsUnique_of_strictMono_continuous
    (continuous_iff_continuousAt.mpr fun r => (hasDerivAt_curlyLPsiRealDeriv1 r).continuousAt)
    strictMono_curlyLPsiRealDeriv1 tendsto_curlyLPsiRealDeriv1_atTop
    tendsto_curlyLPsiRealDeriv1_atBot _

/-- The saddle-point parameter `\kappa(\tau)` defined as the unique solution to
`\mathcal{L}'(r) = \ln \tau + \gamma` (`Eq. (4.2)`). -/
noncomputable def kappa (Fq : Type*) [Field Fq] [Finite Fq] (τ : ℝ) : ℝ :=
  Classical.choose (existsUnique_kappa Fq τ)

/-- The lower-tail saddle-point parameter `\kappa_{\Psi}(\tau)` solving
`\mathcal{L}_{\Psi}'(r) = \ln \tau + \gamma`. -/
noncomputable def kappaPsi (Fq : Type*) [Field Fq] [Finite Fq] (τ : ℝ) : ℝ :=
  Classical.choose (existsUnique_kappaPsi Fq τ)

/-- Defining saddle-point equation for `kappa`. -/
@[simp]
theorem curlyLRealDeriv1_kappa (Fq : Type*) [Field Fq] [Finite Fq] (τ : ℝ) :
    curlyLRealDeriv1 Fq (kappa Fq τ) = Real.log τ + Real.eulerMascheroniConstant :=
  (Classical.choose_spec (existsUnique_kappa Fq τ)).1

/-- Uniqueness characterization of `kappa`. -/
theorem eq_kappa_of_curlyLRealDeriv1_eq {Fq : Type*} [Field Fq] [Finite Fq] {τ r : ℝ}
    (hr : curlyLRealDeriv1 Fq r = Real.log τ + Real.eulerMascheroniConstant) :
    r = kappa Fq τ :=
  (Classical.choose_spec (existsUnique_kappa Fq τ)).2 r hr

/-- Defining saddle-point equation for `kappaPsi`. -/
@[simp]
theorem curlyLPsiRealDeriv1_kappaPsi (Fq : Type*) [Field Fq] [Finite Fq] (τ : ℝ) :
    curlyLPsiRealDeriv1 Fq (kappaPsi Fq τ) = Real.log τ + Real.eulerMascheroniConstant :=
  (Classical.choose_spec (existsUnique_kappaPsi Fq τ)).1

section
variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Uniqueness characterization of `kappaPsi`. -/
theorem eq_kappaPsi_of_curlyLPsiRealDeriv1_eq {τ r : ℝ}
    (hr : curlyLPsiRealDeriv1 Fq r = Real.log τ + Real.eulerMascheroniConstant) :
    r = kappaPsi Fq τ :=
  (Classical.choose_spec (existsUnique_kappaPsi Fq τ)).2 r hr

/-- `kappa Fq` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_kappa : StrictMonoOn (kappa Fq) (Set.Ioi 0) := fun _ h₁ _ h₂ hlt =>
  strictMono_curlyLRealDeriv1.lt_iff_lt.mp (by
    rw [curlyLRealDeriv1_kappa, curlyLRealDeriv1_kappa]; linarith [Real.log_lt_log h₁ hlt])

/-- `kappaPsi Fq` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_kappaPsi : StrictMonoOn (kappaPsi Fq) (Set.Ioi 0) := fun _ h₁ _ h₂ hlt =>
  strictMono_curlyLPsiRealDeriv1.lt_iff_lt.mp (by
    rw [curlyLPsiRealDeriv1_kappaPsi, curlyLPsiRealDeriv1_kappaPsi]
    linarith [Real.log_lt_log h₁ hlt])

/-- `kappa Fq τ → +∞` as `τ → +∞`. -/
theorem tendsto_kappa_atTop : Tendsto (kappa Fq) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  refine ⟨Real.exp (curlyLRealDeriv1 Fq M - Real.eulerMascheroniConstant), fun τ hτ => ?_⟩
  exact strictMono_curlyLRealDeriv1.le_iff_le.mp (by
    rw [curlyLRealDeriv1_kappa]
    have := Real.log_le_log (Real.exp_pos _) hτ; rw [Real.log_exp] at this; linarith)

/-- `kappaPsi Fq τ → +∞` as `τ → +∞`. -/
theorem tendsto_kappaPsi_atTop : Tendsto (kappaPsi Fq) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  refine ⟨Real.exp (curlyLPsiRealDeriv1 Fq M - Real.eulerMascheroniConstant), fun τ hτ => ?_⟩
  exact strictMono_curlyLPsiRealDeriv1.le_iff_le.mp (by
    rw [curlyLPsiRealDeriv1_kappaPsi]
    have := Real.log_le_log (Real.exp_pos _) hτ; rw [Real.log_exp] at this; linarith)

private lemma logQ_saddle_asymp_general {f kfun : ℝ → ℝ}
    (hf : ∃ r₀ C : ℝ, (Nat.card Fq : ℝ) ≤ r₀ ∧ 0 < C ∧ ∀ {r : ℝ}, r₀ ≤ r →
      |f r - (Real.log (logQ Fq r) + Real.eulerMascheroniConstant +
          (1 / logQ Fq r) * G2 Fq (fracLogQ Fq r))| ≤
        C * (logQ2 Fq r / (logQ Fq r) ^ 2))
    (hsol : ∀ τ : ℝ, f (kfun τ) = Real.log τ + Real.eulerMascheroniConstant)
    (htend : Tendsto kfun atTop atTop) :
    ∃ τ₀ C : ℝ, 1 < τ₀ ∧ 0 < C ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      |logQ Fq (kfun τ) - (τ - G2 Fq (fracLogQ Fq (kfun τ)))| ≤ C * (logQ Fq τ / τ) := by
  obtain ⟨r₀, C, _, hC, hasymp⟩ := hf
  obtain ⟨M, hM, hG2⟩ := bounded_G2_on_Ico (Fq := Fq)
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : 2 ≤ q := two_le_card_fq_real (Fq := Fq)
  have hlq : 0 < Real.log q := log_card_fq_pos_kappa (Fq := Fq)
  let Lmin := max (max (2 * q) (8 * M + 4)) (8 * C / Real.log q + 4)
  obtain ⟨τ₁, hτ₁⟩ := (tendsto_atTop_atTop.mp htend) (max r₀ (q ^ Lmin))
  refine ⟨max τ₁ (2 * q), 6 * (C + (M + C / Real.log q) ^ 2),
    lt_of_lt_of_le (by linarith) (le_max_right _ _), by positivity, fun {τ} hτ => ?_⟩
  have hτ_2q : 2 * q ≤ τ := (le_max_right _ _).trans hτ
  have hτ_pos : 0 < τ := by linarith
  have hk_ge : max r₀ (q ^ Lmin) ≤ kfun τ := hτ₁ τ ((le_max_left _ _).trans hτ)
  set L := logQ Fq (kfun τ); set g := G2 Fq (fracLogQ Fq (kfun τ))
  have hL_ge : Lmin ≤ L := by
    rw [show L = logQ Fq (kfun τ) from rfl, logQ_def, le_div_iff₀ hlq]
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) Lmin)
      ((le_max_right _ _).trans hk_ge)
    rwa [Real.log_rpow (by linarith)] at hlog
  have hL_2q : 2 * q ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge
  have hL_pos : 0 < L := by linarith
  have hfr := fracLogQ_mem_Ico (Fq := Fq) (kfun τ); have hg_bd : |g| ≤ M := hG2 _ hfr.1 hfr.2.le
  have hlogQL_ge1 : 1 ≤ logQ Fq L := by
    rw [logQ_def, one_le_div hlq]; exact Real.log_le_log (by linarith) (by linarith)
  have herr := hasymp ((le_max_left _ _).trans hk_ge); rw [hsol τ] at herr
  set e := (Real.log τ + Real.eulerMascheroniConstant) -
    (Real.log L + Real.eulerMascheroniConstant + (1 / L) * g)
  set u := g / L + e
  have hu_def : Real.log (τ / L) = u := by
    rw [Real.log_div hτ_pos.ne' hL_pos.ne']; dsimp [u, e]; ring
  have he_bd : |e| ≤ C * (logQ Fq L / L ^ 2) := by simpa [e, L, g, logQ2_def Fq (kfun τ)] using herr
  have hlogQL_le : logQ Fq L / L ≤ 1 / Real.log q := by
    rw [logQ_def, div_div, div_le_div_iff₀ (by positivity) hlq]
    have := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith : L - 1 ≤ L); nlinarith
  have he_le_div : |e| ≤ (C / Real.log q) / L := he_bd.trans (by
    calc C * (logQ Fq L / L ^ 2) = C * (logQ Fq L / L) / L := by ring
      _ ≤ C * (1 / Real.log q) / L := by gcongr
      _ = (C / Real.log q) / L := by ring)
  have hu_le_div : |u| ≤ (M + C / Real.log q) / L :=
    (abs_add_le _ _).trans (by
      rw [abs_div, abs_of_pos hL_pos]; linarith [div_le_div_of_nonneg_right hg_bd hL_pos.le,
        show (M + C / Real.log q) / L = M / L + (C / Real.log q) / L by ring])
  have hu_le_quarter : |u| ≤ 1 / 4 := by
    have hM_le : M / L ≤ 1 / 8 := by
      rw [div_le_iff₀ hL_pos]; linarith [((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge]
    have hC_le : (C / Real.log q) / L ≤ 1 / 8 := by
      rw [div_le_iff₀ hL_pos]
      linarith [(le_max_right _ _).trans hL_ge,
        show 8 * (C / Real.log q) = 8 * C / Real.log q by ring]
    linarith [hu_le_div, show (M + C / Real.log q) / L = M / L + (C / Real.log q) / L by ring]
  have hquad : |τ / L - (1 + u)| ≤ u ^ 2 := by
    have h := Real.exp_bound (x := u) (hu_le_quarter.trans (by norm_num)) (n := 2) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one] at h
    rw [show Real.exp u = τ / L by rw [← hu_def, Real.exp_log (div_pos hτ_pos hL_pos)], sq_abs] at h
    norm_num at h; nlinarith [sq_nonneg u]
  have hdiff_bd : |L - (τ - g)| ≤ (C + (M + C / Real.log q) ^ 2) * (logQ Fq L / L) := by
    rw [show L - (τ - g) = -(L * (e + (τ / L - (1 + u)))) by
        simp only [u]; field_simp [hL_pos.ne']; ring, abs_neg, abs_mul, abs_of_pos hL_pos]
    have hu_sq : u ^ 2 ≤ (M + C / Real.log q) ^ 2 * (logQ Fq L / L ^ 2) := by
      rw [← sq_abs u, sq]
      calc |u| * |u| ≤ ((M + C / Real.log q) / L) * ((M + C / Real.log q) / L) :=
            mul_self_le_mul_self (abs_nonneg u) hu_le_div
        _ = (M + C / Real.log q) ^ 2 * (1 / L ^ 2) := by ring
        _ ≤ (M + C / Real.log q) ^ 2 * (logQ Fq L / L ^ 2) := by gcongr
    calc L * |e + (τ / L - (1 + u))| ≤ L * (|e| + |τ / L - (1 + u)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hL_pos.le
      _ ≤ L * (C * (logQ Fq L / L ^ 2) + (M + C / Real.log q) ^ 2 * (logQ Fq L / L ^ 2)) := by
          gcongr; exact hquad.trans hu_sq
      _ = (C + (M + C / Real.log q) ^ 2) * (logQ Fq L / L) := by field_simp [hL_pos.ne']
  have hL_ratio : τ / 2 ≤ L ∧ L ≤ 2 * τ := by
    have h1 : |τ / L - 1| ≤ 1 / 2 := by
      have htri : |τ / L - 1| ≤ |τ / L - (1 + u)| + |u| := by
        simpa [sub_eq_add_neg, add_assoc] using abs_add_le (τ / L - (1 + u)) u
      have : u ^ 2 ≤ 1 / 16 := by rw [← sq_abs u]; nlinarith [abs_nonneg u, hu_le_quarter]
      linarith [hquad]
    have hle := (abs_le.mp h1).2; have hge := (abs_le.mp h1).1
    rw [sub_le_iff_le_add, div_le_iff₀ hL_pos] at hle
    rw [le_sub_iff_add_le, le_div_iff₀ hL_pos] at hge
    exact ⟨by linarith, by linarith⟩
  have hlog_ratio : logQ Fq L / L ≤ 6 * (logQ Fq τ / τ) := by
    have hlogQ_tau_ge1 : 1 ≤ logQ Fq τ := by
      rw [logQ_def, one_le_div hlq]; exact Real.log_le_log (by linarith) (by linarith)
    have hlogL_le : logQ Fq L ≤ 3 * logQ Fq τ := by
      have h1 : logQ Fq L ≤ logQ Fq (2 * τ) := by rw [logQ_def, logQ_def]; gcongr; exact hL_ratio.2
      have h2 : logQ Fq (2 * τ) = logQ Fq 2 + logQ Fq τ := by
        rw [logQ_def, logQ_def, logQ_def, Real.log_mul (by norm_num) hτ_pos.ne', add_div]
      have h3 : logQ Fq 2 ≤ 1 := by
        rw [logQ_def, div_le_one hlq]; exact Real.log_le_log (by norm_num) hq2
      linarith
    exact (div_le_div₀ (by positivity) hlogL_le (by linarith) hL_ratio.1).trans_eq (by ring)
  exact (hdiff_bd.trans (mul_le_mul_of_nonneg_left hlog_ratio (by positivity))).trans_eq (by ring)

end

/-- Asymptotic expansion of `\log_q \kappa(\tau)`:
`\log_q \kappa(\tau) = \tau - G_2(q^{\{\log_q \kappa(\tau)\}}) + O(\log_q \tau / \tau)`. -/
theorem logQ_kappa_asymp (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ τ₀ C : ℝ, 1 < τ₀ ∧ 0 < C ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      |logQ Fq (kappa Fq τ) - (τ - G2 Fq (fracLogQ Fq (kappa Fq τ)))| ≤ C * (logQ Fq τ / τ) :=
  logQ_saddle_asymp_general (curlyLRealDeriv1_asymp Fq) (curlyLRealDeriv1_kappa Fq)
    tendsto_kappa_atTop

/-- Lower-tail analogue of `logQ_kappa_asymp` for `kappaPsi Fq τ`. -/
theorem logQ_kappaPsi_asymp (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ τ₀ C : ℝ, 1 < τ₀ ∧ 0 < C ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      |logQ Fq (kappaPsi Fq τ) - (τ - G2 Fq (fracLogQ Fq (kappaPsi Fq τ)))| ≤
        C * (logQ Fq τ / τ) :=
  logQ_saddle_asymp_general (curlyLPsiRealDeriv1_asymp Fq) (curlyLPsiRealDeriv1_kappaPsi Fq)
    tendsto_kappaPsi_atTop

section
variable {Fq : Type*} [Field Fq] [Finite Fq]

private lemma kappa_asymp_q_rpow_general {kfun : ℝ → ℝ}
    (hasymp : ∃ τ₀ C : ℝ, 1 < τ₀ ∧ 0 < C ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      |logQ Fq (kfun τ) - (τ - G2 Fq (fracLogQ Fq (kfun τ)))| ≤ C * (logQ Fq τ / τ))
    (htend : Tendsto kfun atTop atTop) :
    ∃ τ₀ c₁ c₂ : ℝ, 1 < τ₀ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      c₁ * (Nat.card Fq : ℝ) ^ τ ≤ kfun τ ∧ kfun τ ≤ c₂ * (Nat.card Fq : ℝ) ^ τ := by
  obtain ⟨τ₁, C, _, hC, hL⟩ := hasymp
  obtain ⟨M, _, hG2⟩ := bounded_G2_on_Ico (Fq := Fq)
  obtain ⟨τ₂, hτ₂⟩ := (tendsto_atTop_atTop.mp htend) 1
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : 2 ≤ q := two_le_card_fq_real (Fq := Fq)
  have hqpos : 0 < q := by linarith
  have hlq : 0 < Real.log q := log_card_fq_pos_kappa (Fq := Fq)
  let B := M + C / Real.log q
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨max (max τ₁ τ₂) 2, q ^ (-B), q ^ B,
    lt_of_lt_of_le (by norm_num) (le_max_right _ _), Real.rpow_pos_of_pos hqpos _,
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : -B ≤ B), fun {τ} hτ => ?_⟩
  have hτ_ge2 : 2 ≤ τ := (le_max_right _ _).trans hτ
  have hk_pos : 0 < kfun τ :=
    lt_of_lt_of_le zero_lt_one (hτ₂ τ (((le_max_right _ _).trans (le_max_left _ _)).trans hτ))
  have hfr := fracLogQ_mem_Ico (Fq := Fq) (kfun τ); have hg2 := hG2 _ hfr.1 hfr.2.le
  have hlog_div : logQ Fq τ / τ ≤ 1 / Real.log q := by
    rw [logQ_def, div_div, div_le_div_iff₀ (by positivity) hlq]
    have := (Real.log_le_sub_one_of_pos (by linarith : 0 < τ)).trans (by linarith : τ - 1 ≤ τ)
    nlinarith
  have hdiff : |logQ Fq (kfun τ) - τ| ≤ B := by
    have h1 := hL (((le_max_left _ _).trans (le_max_left _ _)).trans hτ)
    have htri := abs_sub_le (logQ Fq (kfun τ)) (τ - G2 Fq (fracLogQ Fq (kfun τ))) τ
    rw [sub_sub_cancel_left, abs_neg] at htri
    have hCbd : C * (logQ Fq τ / τ) ≤ C / Real.log q :=
      (mul_le_mul_of_nonneg_left hlog_div hC.le).trans_eq (by ring)
    linarith
  have hk_eq : kfun τ = q ^ (logQ Fq (kfun τ)) := by
    rw [Real.rpow_def_of_pos hqpos, logQ_def, mul_div_cancel₀ _ hlq.ne', Real.exp_log hk_pos]
  rw [hk_eq, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
  have hbd := abs_le.mp hdiff
  exact ⟨Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith),
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)⟩

end

/-- Order-of-magnitude bounds `kappa Fq τ ≍ q ^ τ` for large `τ`. -/
theorem kappa_asymp_q_rpow (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ τ₀ c₁ c₂ : ℝ, 1 < τ₀ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      c₁ * (Nat.card Fq : ℝ) ^ τ ≤ kappa Fq τ ∧ kappa Fq τ ≤ c₂ * (Nat.card Fq : ℝ) ^ τ :=
  kappa_asymp_q_rpow_general (logQ_kappa_asymp Fq) tendsto_kappa_atTop

/-- Order-of-magnitude bounds `kappaPsi Fq τ ≍ q ^ τ` for large `τ`. -/
theorem kappaPsi_asymp_q_rpow (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ τ₀ c₁ c₂ : ℝ, 1 < τ₀ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      c₁ * (Nat.card Fq : ℝ) ^ τ ≤ kappaPsi Fq τ ∧ kappaPsi Fq τ ≤ c₂ * (Nat.card Fq : ℝ) ^ τ :=
  kappa_asymp_q_rpow_general (logQ_kappaPsi_asymp Fq) tendsto_kappaPsi_atTop

/-- Comparison of `\log_q \kappa_{\Psi}(\tau)` and `\log_q \kappa(\tau)`:
`|\log_q \kappa_{\Psi}(\tau) - \log_q \kappa(\tau)| \le C \kappa(\tau)^{-1/3} \log_q \kappa(\tau)`
for large `τ`. -/
theorem abs_logQ_kappaPsi_sub_logQ_kappa (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ τ₀ C : ℝ, 1 < τ₀ ∧ 0 < C ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      |logQ Fq (kappaPsi Fq τ) - logQ Fq (kappa Fq τ)| ≤
        C * (kappa Fq τ) ^ (-(1 : ℝ) / 3) * logQ Fq (kappa Fq τ) := by
  obtain ⟨Cdiff, hCdiff, hdiff⟩ := abs_curlyLPsiRealDeriv1_sub_curlyLRealDeriv1_le Fq
  obtain ⟨c₁, _, hc₁, _, hd2⟩ := curlyLRealDeriv2_asymp Fq
  obtain ⟨τ₁, a₁, a₂, _, ha₁, ha₁₂, hk_rpow⟩ := kappa_asymp_q_rpow Fq
  obtain ⟨τ₂, b₁, b₂, _, hb₁, hb₁₂, hkp_rpow⟩ := kappaPsi_asymp_q_rpow Fq
  let R := max (b₂ / a₁) (a₂ / b₁)
  have hR_ge1 : 1 ≤ R := by
    by_cases h1 : 1 ≤ b₂ / a₁
    · exact h1.trans (le_max_left _ _)
    · push Not at h1; have := (div_lt_one ha₁).mp h1
      exact ((one_le_div hb₁).mpr (by linarith)).trans (le_max_right _ _)
  obtain ⟨τ₃, hτ₃⟩ := (tendsto_atTop_atTop.mp (tendsto_kappa_atTop (Fq := Fq))) (max 8 R)
  obtain ⟨τ₄, hτ₄⟩ := (tendsto_atTop_atTop.mp (tendsto_kappaPsi_atTop (Fq := Fq))) 8
  refine ⟨max (max τ₁ τ₂) (max (max τ₃ τ₄) 2), 2 * R ^ ((4 : ℝ) / 3) * Cdiff / c₁,
    lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_right _ _)),
    by positivity, fun {τ} hτ => ?_⟩
  rcases max_le_iff.mp hτ with ⟨hτ12, hτ342⟩
  rcases max_le_iff.mp hτ12 with ⟨hτ1, hτ2⟩
  rcases max_le_iff.mp (max_le_iff.mp hτ342).1 with ⟨hτ3, hτ4⟩
  set κ := kappa Fq τ; set κp := kappaPsi Fq τ
  have hκ8 : 8 ≤ κ := (le_max_left _ _).trans (hτ₃ τ hτ3)
  have hκR : R ≤ κ := (le_max_right _ _).trans (hτ₃ τ hτ3)
  have hκp8 : 8 ≤ κp := hτ₄ τ hτ4
  have hκ_pos : 0 < κ := by linarith
  have hκp_pos : 0 < κp := by linarith
  have hk_bd := hk_rpow hτ1; have hkp_bd := hkp_rpow hτ2
  have hκp_le : κp ≤ R * κ :=
    (by have : b₂ * (Nat.card Fq : ℝ) ^ τ ≤ (b₂ / a₁) * κ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ ha₁]; nlinarith [hk_bd.1]
        linarith [hkp_bd.2] : κp ≤ (b₂ / a₁) * κ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hκ_pos.le)
  have hκ_le : κ ≤ R * κp :=
    (by have : a₂ * (Nat.card Fq : ℝ) ^ τ ≤ (a₂ / b₁) * κp := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hb₁]; nlinarith [hkp_bd.1]
        linarith [hk_bd.2] : κ ≤ (a₂ / b₁) * κp).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hκp_pos.le)
  by_cases heq : κp = κ
  · rw [heq, sub_self, abs_zero]
    have : 0 ≤ logQ Fq κ :=
      div_nonneg (Real.log_nonneg (by linarith)) (log_card_fq_pos_kappa (Fq := Fq)).le
    have : 0 ≤ κ ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hκ_pos.le _; positivity
  · set lo := min κ κp; set hi := max κ κp
    have hlo8 : 8 ≤ lo := le_min hκ8 hκp8
    have hlo_lt_hi : lo < hi := lt_of_le_of_ne min_le_max fun h => heq (by
      rcases le_total κ κp with hle | hle
      · simp only [lo, hi, min_eq_left hle, max_eq_right hle] at h; exact h.symm
      · simp only [lo, hi, min_eq_right hle, max_eq_left hle] at h; exact h)
    have hsym : hi - lo = |κp - κ| ∧ |Real.log κp - Real.log κ| = Real.log (hi / lo) ∧
        hi ≤ R * lo ∧ |curlyLRealDeriv1 Fq hi - curlyLRealDeriv1 Fq lo| ≤
          Cdiff * κp ^ (-(1 : ℝ) / 3) := by
      have heq_k : curlyLRealDeriv1 Fq κ = curlyLPsiRealDeriv1 Fq κp := by
        rw [curlyLRealDeriv1_kappa, curlyLPsiRealDeriv1_kappaPsi]
      rcases le_total κ κp with hle | hle
      · have hm : lo = κ ∧ hi = κp := ⟨min_eq_left hle, max_eq_right hle⟩
        refine ⟨by rw [hm.1, hm.2, abs_of_nonneg (sub_nonneg.mpr hle)],
          by rw [hm.1, hm.2, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hκ_pos hle)),
            ← Real.log_div hκp_pos.ne' hκ_pos.ne'],
          by rw [hm.1, hm.2]; exact hκp_le,
          by rw [hm.1, hm.2, heq_k, abs_sub_comm]; exact hdiff hκp8⟩
      · have hm : lo = κp ∧ hi = κ := ⟨min_eq_right hle, max_eq_left hle⟩
        refine ⟨by rw [hm.1, hm.2, abs_sub_comm κp κ, abs_of_nonneg (sub_nonneg.mpr hle)],
          by rw [hm.1, hm.2, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hκp_pos hle)),
            ← Real.log_div hκ_pos.ne' hκp_pos.ne'],
          by rw [hm.1, hm.2]; exact hκ_le, by rw [hm.1, hm.2, heq_k]; exact hdiff hκp8⟩
    have hlog_mvt : |Real.log κp - Real.log κ| ≤ |κp - κ| / lo := by
      rw [hsym.2.1, ← hsym.1, sub_div, div_self (by linarith)]
      exact Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    obtain ⟨ξ, hξ, hslopeL⟩ := exists_hasDerivAt_eq_slope (curlyLRealDeriv1 Fq)
      (curlyLRealDeriv2 Fq) hlo_lt_hi
      (continuous_iff_continuousAt.mpr fun x =>
        (hasDerivAt_curlyLRealDeriv1 x).continuousAt).continuousOn
      (fun x _ => hasDerivAt_curlyLRealDeriv1 x)
    have hξ_pos : 0 < ξ := by linarith [hξ.1]
    have hlogξ_pos : 0 < Real.log ξ := Real.log_pos (by linarith [hξ.1])
    have hd2_lo : c₁ / (ξ * Real.log ξ) ≤ curlyLRealDeriv2 Fq ξ := by
      have := (hd2 ξ (by rw [abs_of_pos hξ_pos]; linarith [hξ.1])).1
      rwa [abs_of_pos hξ_pos] at this
    have hκdiff_le : |κp - κ| ≤ (ξ * Real.log ξ / c₁) * (Cdiff * κp ^ (-(1 : ℝ) / 3)) := by
      have heq_mvt : curlyLRealDeriv2 Fq ξ * |κp - κ| =
          |curlyLRealDeriv1 Fq hi - curlyLRealDeriv1 Fq lo| := by
        rw [show curlyLRealDeriv1 Fq hi - curlyLRealDeriv1 Fq lo =
              curlyLRealDeriv2 Fq ξ * (hi - lo) by
            rw [hslopeL, div_mul_cancel₀ _ (sub_pos.mpr hlo_lt_hi).ne'],
          abs_mul, abs_of_pos (curlyLRealDeriv2_pos ξ), abs_of_pos (sub_pos.mpr hlo_lt_hi), hsym.1]
      have h1 : c₁ / (ξ * Real.log ξ) * |κp - κ| ≤ Cdiff * κp ^ (-(1 : ℝ) / 3) :=
        (mul_le_mul_of_nonneg_right hd2_lo (abs_nonneg _)).trans (heq_mvt.le.trans hsym.2.2.2)
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ξ * Real.log ξ / c₁)
      have hcancel : ξ * Real.log ξ / c₁ * (c₁ / (ξ * Real.log ξ) * |κp - κ|) = |κp - κ| := by
        field_simp [hc₁.ne', hξ_pos.ne', hlogξ_pos.ne']
      linarith
    have hξ_div_lo : ξ / lo ≤ R := by rw [div_le_iff₀ (by linarith)]; exact hξ.2.le.trans hsym.2.2.1
    have hlogξ_le : Real.log ξ ≤ 2 * Real.log κ := by
      have hξR : ξ ≤ R * κ := hξ.2.le.trans (max_le (le_mul_of_one_le_left hκ_pos.le hR_ge1) hκp_le)
      have h1 := Real.log_le_log hξ_pos hξR
      rw [Real.log_mul (by linarith) hκ_pos.ne'] at h1; linarith [Real.log_le_log (by linarith) hκR]
    have hκp_neg : κp ^ (-(1 : ℝ) / 3) ≤ R ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3) := by
      have h1 : κ / R ≤ κp := by rw [div_le_iff₀ (by linarith)]; linarith [hκ_le]
      rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hκp_pos.le,
        Real.rpow_neg hκ_pos.le]
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [Real.div_rpow hκ_pos.le (by linarith)] at h2
      have h3 := inv_anti₀ (by positivity) h2; rwa [inv_div, div_eq_mul_inv] at h3
    have hR_pow : R * R ^ ((1 : ℝ) / 3) = R ^ ((4 : ℝ) / 3) := by
      rw [mul_comm, ← Real.rpow_add_one (by linarith)]; norm_num
    have hlq := log_card_fq_pos_kappa (Fq := Fq)
    have hlogκ_nn : 0 ≤ Real.log κ := Real.log_nonneg (by linarith)
    simp only [logQ_def]; rw [← sub_div, abs_div, abs_of_pos hlq]
    have hmain : |Real.log κp - Real.log κ| ≤
        (2 * R ^ ((4 : ℝ) / 3) * Cdiff / c₁) * κ ^ (-(1 : ℝ) / 3) * Real.log κ :=
      calc |Real.log κp - Real.log κ| ≤ |κp - κ| / lo := hlog_mvt
        _ ≤ ((ξ * Real.log ξ / c₁) * (Cdiff * κp ^ (-(1 : ℝ) / 3))) / lo := by gcongr
        _ = (ξ / lo) * Real.log ξ * (Cdiff / c₁) * κp ^ (-(1 : ℝ) / 3) := by ring
        _ ≤ R * (2 * Real.log κ) * (Cdiff / c₁) * (R ^ ((1 : ℝ) / 3) * κ ^ (-(1 : ℝ) / 3)) := by
            gcongr
        _ = (2 * (R * R ^ ((1 : ℝ) / 3)) * Cdiff / c₁) * κ ^ (-(1 : ℝ) / 3) * Real.log κ := by ring
        _ = (2 * R ^ ((4 : ℝ) / 3) * Cdiff / c₁) * κ ^ (-(1 : ℝ) / 3) * Real.log κ := by rw [hR_pow]
    exact (div_le_div_of_nonneg_right hmain hlq.le).trans_eq (by ring)


end Papers.arxiv_1804_09847
