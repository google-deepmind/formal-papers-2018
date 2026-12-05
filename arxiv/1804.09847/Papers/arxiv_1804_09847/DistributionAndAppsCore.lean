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

public import Papers.arxiv_1804_09847.MomentsMain
public import Papers.arxiv_1804_09847.ModelDistribution

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Core Empirical Tail Definitions and Smooth-Perron Comparison Bridge

This module provides the empirical tail definitions (`probL1ChiDGt`, `probL1ChiDLt`) and the
finite-sum smooth-Perron comparison machinery needed to prove `Theorem 1.2` and
`Corollary 1.8` in `Papers/arxiv_1804_09847/DistributionAndApps.lean` for Allysa Lumley,
*Complex Moments and the distribution of Values of $L(1, \chi_D)$ over Function Fields with
Applications to Class Numbers* (`arXiv:1804.09847`, Section 5), together with shared asymptotic
scale helpers (`sqrt_le_self_of_one_le_dist`, `distfuncchi_combine_tail`).

All proofs rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_1804_09847

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped BigOperators Pointwise Real

/-! ### 1. Empirical Tail Probabilities -/

/-- Empirical upper-tail probability
`|\mathcal{H}_n|⁻¹ |{D ∈ \mathcal{H}_n : L(1, \chi_D) > e^γ τ}|`. -/
noncomputable def probL1ChiDGt (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ) (τ : ℝ) : ℝ :=
  (((Hn Fq n).filter (fun D =>
    Real.exp Real.eulerMascheroniConstant * τ < L1ChiDReal Fq D)).card : ℝ) /
    ((Hn Fq n).card : ℝ)

/-- Empirical lower-tail probability
`|\mathcal{H}_n|⁻¹ |{D ∈ \mathcal{H}_n : L(1, \chi_D) < ζ_A(2) / (e^γ τ)}|`. -/
noncomputable def probL1ChiDLt (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ) (τ : ℝ) : ℝ :=
  (((Hn Fq n).filter (fun D =>
    L1ChiDReal Fq D < zetaPolyAtTwo Fq /
      (Real.exp Real.eulerMascheroniConstant * τ))).card : ℝ) /
    ((Hn Fq n).card : ℝ)

/-- Defining equation of `probL1ChiDGt`. -/
theorem probL1ChiDGt_def (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ) (τ : ℝ) :
    probL1ChiDGt Fq n τ =
      (((Hn Fq n).filter (fun D =>
        Real.exp Real.eulerMascheroniConstant * τ < L1ChiDReal Fq D)).card : ℝ) /
        ((Hn Fq n).card : ℝ) := by
  rw [probL1ChiDGt]

/-- Defining equation of `probL1ChiDLt`. -/
theorem probL1ChiDLt_def (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ) (τ : ℝ) :
    probL1ChiDLt Fq n τ =
      (((Hn Fq n).filter (fun D =>
        L1ChiDReal Fq D < zetaPolyAtTwo Fq /
          (Real.exp Real.eulerMascheroniConstant * τ))).card : ℝ) /
        ((Hn Fq n).card : ℝ) := by
  rw [probL1ChiDLt]

/-- Generic empirical upper-tail probability over a finite set `S` of polynomials. -/
noncomputable def empTail {Fq : Type*} [Field Fq] (S : Finset Fq[X]) (f : Fq[X] → ℝ)
    (τ : ℝ) : ℝ :=
  ((S.filter (fun D => Real.exp Real.eulerMascheroniConstant * τ < f D)).card : ℝ) /
    (S.card : ℝ)

/-- Defining equation of `empTail`. -/
theorem empTail_def {Fq : Type*} [Field Fq] (S : Finset Fq[X]) (f : Fq[X] → ℝ) (τ : ℝ) :
    empTail S f τ =
      ((S.filter (fun D => Real.exp Real.eulerMascheroniConstant * τ < f D)).card : ℝ) /
        (S.card : ℝ) := by
  rw [empTail]

/-! ### 2. Elementary Analytic and Integrability Helpers -/

section CoreHelpers

variable {Fq : Type*} [Field Fq] [Finite Fq]

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, Integrable (g i) volume) :
    Integrable (fun t => ∑ i ∈ s, g i t) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (g a) volume := hg a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun t => ∑ i ∈ s, g i t) volume :=
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have heq : (fun t => ∑ i ∈ insert a s, g i t) = fun t => g a t + ∑ i ∈ s, g i t :=
      funext fun t => Finset.sum_insert ha
    rw [heq]
    exact ha_int.add hs_int

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, Integrable (g i) volume) :
    ∫ t : ℝ, (∑ i ∈ s, g i t) = ∑ i ∈ s, ∫ t : ℝ, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (g a) volume := hg a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun t => ∑ i ∈ s, g i t) volume :=
      integrable_finset_sum_real s fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have heq : (fun t => ∑ i ∈ insert a s, g i t) = fun t => g a t + ∑ i ∈ s, g i t :=
      funext fun t => Finset.sum_insert ha
    rw [heq, integral_add ha_int hs_int, Finset.sum_insert ha,
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

private lemma cpow_div_pos_eq_dist {x A : ℝ} (hx : 0 < x) (hA : 0 < A) (s : ℂ) :
    ((x / A : ℝ) : ℂ) ^ s = (x : ℂ) ^ s * (A : ℂ) ^ (-s) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hA0 : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hdiv0 : ((x / A : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hx hA).ne'
  rw [Complex.cpow_def_of_ne_zero hdiv0, Complex.cpow_def_of_ne_zero hx0,
    Complex.cpow_def_of_ne_zero hA0, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_log (div_pos hx hA).le, ← Complex.ofReal_log hx.le,
    ← Complex.ofReal_log hA.le, Real.log_div hx.ne' hA.ne']
  push_cast; ring

/-- Base-`q` power identity `q ^ (logQ Fq x) = x` for `x > 0`. -/
theorem rpow_logQ_eq_dist {x : ℝ} (hx : 0 < x) :
    (Nat.card Fq : ℝ) ^ (logQ Fq x) = x := by
  have hq : (0 : ℝ) < (Nat.card Fq : ℝ) :=
    lt_of_lt_of_le (by norm_num) (two_le_card_fq_real (Fq := Fq))
  have hlq : Real.log (Nat.card Fq : ℝ) ≠ 0 :=
    (Real.log_pos (lt_of_lt_of_le (by norm_num) (two_le_card_fq_real (Fq := Fq)))).ne'
  rw [logQ_def, Real.rpow_def_of_pos hq, mul_div_cancel₀ _ hlq, Real.exp_log hx]

private lemma exp_half_add_one_le_three : Real.exp (1 / 2 : ℝ) + 1 ≤ 3 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hlt : Real.exp (1 / 2 : ℝ) < 2 := by
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  linarith

/-- Elementary bound `4 ^ N ≤ x ^ 2` for `N ≤ log x` (`x > 0`). -/
theorem four_pow_le_sq_of_le_log {N : ℕ} {x : ℝ} (hx : 0 < x) (hN : (N : ℝ) ≤ Real.log x) :
    (4 : ℝ) ^ N ≤ x ^ 2 := by
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  calc (4 : ℝ) ^ N ≤ (Real.exp 2) ^ N := pow_le_pow_left₀ (by norm_num) h4 N
    _ = Real.exp (2 * (N : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (2 * Real.log x) := Real.exp_le_exp.mpr (by linarith)
    _ = x ^ (2 : ℝ) := by rw [Real.rpow_def_of_pos hx, mul_comm]
    _ = x ^ 2 := Real.rpow_two x

/-- Elementary linearization `(1 + x) ^ K ≤ 1 + K (1 + M) ^ K x` for `0 ≤ x ≤ M`. -/
theorem one_add_pow_le_one_add_mul {K : ℕ} {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    (1 + x) ^ K ≤ 1 + (K : ℝ) * (1 + M) ^ K * x := by
  have hM0 : 0 ≤ M := hx0.trans hxM
  induction K with
  | zero => simp
  | succ k ih =>
    have hpow : (1 + x) ^ k ≤ (1 + M) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    have hpow' : (1 + M) ^ k ≤ (1 + M) ^ (k + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (by linarith)
    calc (1 + x) ^ (k + 1)
        = (1 + x) ^ k + x * (1 + x) ^ k := by ring
      _ ≤ (1 + (k : ℝ) * (1 + M) ^ k * x) + x * (1 + M) ^ k := by gcongr
      _ = 1 + ((k : ℝ) + 1) * (1 + M) ^ k * x := by ring
      _ ≤ 1 + ((k : ℝ) + 1) * (1 + M) ^ (k + 1) * x := by gcongr
      _ = 1 + ((k + 1 : ℕ) : ℝ) * (1 + M) ^ (k + 1) * x := by push_cast; ring

/-- Elementary bounds `(log x)^2 / x ≤ 64 / √x`, `(log x)^3 / x ≤ 4096 / √x`, and
`(log x)^4 / x ≤ 4096 / √x` for `x ≥ exp 1`. -/
theorem log_pows_div_le_sqrt {x : ℝ} (hx1 : 1 ≤ x) (hlog1 : 1 ≤ Real.log x) :
    (Real.log x) ^ 2 / x ≤ 64 / Real.sqrt x ∧
      (Real.log x) ^ 3 / x ≤ 4096 / Real.sqrt x ∧
      (Real.log x) ^ 4 / x ≤ 4096 / Real.sqrt x := by
  have hx : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := by linarith
  have hlog8 : Real.log x ≤ 8 * x ^ ((1 : ℝ) / 8) := by
    simpa using real_log_le_mul_rpow hx (by norm_num : (0 : ℝ) < 1 / 8)
  have hsq_x : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx.le).symm
  have h2 : (Real.log x) ^ 2 / x ≤ 64 / Real.sqrt x := by
    have ha : (Real.log x) ^ 2 ≤ 64 * x ^ ((1 : ℝ) / 4) := by
      calc (Real.log x) ^ 2 ≤ (8 * x ^ ((1 : ℝ) / 8)) ^ 2 :=
            pow_le_pow_left₀ hlog_pos.le hlog8 2
        _ = 64 * (x ^ ((1 : ℝ) / 8)) ^ 2 := by ring
        _ = 64 * x ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
    have hb : x ^ ((1 : ℝ) / 4) ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [div_le_div_iff₀ hx (Real.sqrt_pos.mpr hx)]
    nlinarith [Real.sqrt_pos.mpr hx]
  have h4 : (Real.log x) ^ 4 / x ≤ 4096 / Real.sqrt x := by
    have ha : (Real.log x) ^ 4 ≤ 4096 * Real.sqrt x := by
      calc (Real.log x) ^ 4 ≤ (8 * x ^ ((1 : ℝ) / 8)) ^ 4 :=
            pow_le_pow_left₀ hlog_pos.le hlog8 4
        _ = 4096 * (x ^ ((1 : ℝ) / 8)) ^ 4 := by ring
        _ = 4096 * Real.sqrt x := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, Real.sqrt_eq_rpow]; norm_num
    rw [div_le_div_iff₀ hx (Real.sqrt_pos.mpr hx)]
    nlinarith [Real.sqrt_pos.mpr hx]
  have h3 : (Real.log x) ^ 3 / x ≤ 4096 / Real.sqrt x := by
    have hpow : (Real.log x) ^ 3 ≤ (Real.log x) ^ 4 := by
      rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hlog1
    exact (div_le_div_of_nonneg_right hpow hx.le).trans h4
  exact ⟨h2, h3, h4⟩

/-- Elementary bound `C * √(logQ Fq κ / κ) ≤ 1 / 2` for `κ ≥ max 3 ((8 C^2 / log q)^2)`. -/
theorem mul_sqrt_logQ_div_le_half_dist {C κ : ℝ} (hC : 0 < C)
    (hκ : max 3 ((8 * C ^ 2 / Real.log (Nat.card Fq : ℝ)) ^ 2) ≤ κ) :
    C * Real.sqrt (logQ Fq κ / κ) ≤ 1 / 2 := by
  have hlq : 0 < Real.log (Nat.card Fq : ℝ) :=
    Real.log_pos (lt_of_lt_of_le (by norm_num) (two_le_card_fq_real (Fq := Fq)))
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hκ)
  have hlog_le : Real.log κ ≤ 2 * Real.sqrt κ := by
    have := real_log_le_mul_rpow hκ_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at this; norm_num at this; exact this
  have hsq_ge : 8 * C ^ 2 / Real.log (Nat.card Fq : ℝ) ≤ Real.sqrt κ := by
    have h := (le_max_right 3 _).trans hκ
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * C ^ 2 / Real.log (Nat.card Fq : ℝ))]
    exact Real.sqrt_le_sqrt h
  have hrat : logQ Fq κ / κ ≤ 1 / (4 * C ^ 2) := by
    rw [logQ_def, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hsqrt_sq : κ = Real.sqrt κ * Real.sqrt κ := (Real.mul_self_sqrt hκ_pos.le).symm
    have h1 : 8 * C ^ 2 ≤ Real.log (Nat.card Fq : ℝ) * Real.sqrt κ := by
      linarith [(div_le_iff₀ hlq).mp hsq_ge]
    nlinarith [Real.sqrt_pos.mpr hκ_pos,
      mul_le_mul_of_nonneg_right h1 (Real.sqrt_pos.mpr hκ_pos).le]
  have hsqrt_le : Real.sqrt (logQ Fq κ / κ) ≤ 1 / (2 * C) := by
    rw [show 1 / (2 * C) = Real.sqrt (1 / (4 * C ^ 2)) by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
        show 4 * C ^ 2 = (2 * C) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hrat
  calc C * Real.sqrt (logQ Fq κ / κ)
      ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left hsqrt_le hC.le
    _ = 1 / 2 := by field_simp [hC.ne']

/-- Iterated multiplicative shift bound on `P (e^{-K v} u₀)` from single-step bounds. -/
theorem iterated_shift_le {P : ℝ → ℝ}
    {u₀ v δ_step : ℝ} {K : ℕ} (hδ : 0 ≤ δ_step)
    (hstep : ∀ j : ℕ, j < K →
      P (Real.exp (-v) * (Real.exp (-(j : ℝ) * v) * u₀)) ≤
        (1 + δ_step) * P (Real.exp (-(j : ℝ) * v) * u₀)) :
    P (Real.exp (-(K : ℝ) * v) * u₀) ≤ (1 + δ_step) ^ K * P u₀ := by
  have haux : ∀ m : ℕ, m ≤ K →
      P (Real.exp (-(m : ℝ) * v) * u₀) ≤ (1 + δ_step) ^ m * P u₀ := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      have hk : k < K := by omega
      have hrew : Real.exp (-((k + 1 : ℕ) : ℝ) * v) * u₀ =
          Real.exp (-v) * (Real.exp (-(k : ℝ) * v) * u₀) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      rw [hrew, pow_succ', mul_assoc]
      exact (hstep k hk).trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity : 0 ≤ 1 + δ_step))
  exact haux K le_rfl

private lemma abs_gt_eq_union (T : ℝ) : {t : ℝ | T < |t|} = Set.Iio (-T) ∪ Set.Ioi T := by
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl h

private lemma integrableOn_abs_rpow_neg_succ {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) :
    IntegrableOn (fun t : ℝ => |t| ^ (-((N : ℝ) + 1))) {t : ℝ | T < |t|} := by
  have ha : -((N : ℝ) + 1) < -1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hpos : IntegrableOn (fun t : ℝ => |t| ^ (-((N : ℝ) + 1))) (Set.Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt ha hT).congr_fun
      (fun t ht => by dsimp only; rw [abs_of_pos (hT.trans ht)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun t : ℝ => |t| ^ (-((N : ℝ) + 1))) (Set.Iio (-T)) := by
    have hcomp := hpos.comp_neg
    have hset : (-Set.Ioi T : Set ℝ) = Set.Iio (-T) := by
      ext t; simp only [Set.mem_neg, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
    rw [hset] at hcomp; simpa [abs_neg] using hcomp
  rw [abs_gt_eq_union]; exact hneg.union hpos

private lemma setIntegral_abs_rpow_neg_succ {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) :
    ∫ t in {t : ℝ | T < |t|}, |t| ^ (-((N : ℝ) + 1)) = (2 / (N : ℝ)) * (T ^ N)⁻¹ := by
  have ha : -((N : ℝ) + 1) < -1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hIoi : ∫ t in Set.Ioi T, |t| ^ (-((N : ℝ) + 1)) = (T ^ N)⁻¹ / (N : ℝ) := by
    have h1 := integral_Ioi_rpow_of_lt ha hT
    have h2 : Set.EqOn (fun t : ℝ => |t| ^ (-((N : ℝ) + 1)))
        (fun t : ℝ => t ^ (-((N : ℝ) + 1))) (Set.Ioi T) :=
      fun t ht => by dsimp only; rw [abs_of_pos (hT.trans ht)]
    rw [setIntegral_congr_fun measurableSet_Ioi h2, h1,
      show -((N : ℝ) + 1) + 1 = -(N : ℝ) by ring, Real.rpow_neg hT.le, Real.rpow_natCast,
      neg_div_neg_eq]
  have hpos : IntegrableOn (fun t : ℝ => |t| ^ (-((N : ℝ) + 1))) (Set.Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt ha hT).congr_fun
      (fun t ht => by dsimp only; rw [abs_of_pos (hT.trans ht)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun t : ℝ => |t| ^ (-((N : ℝ) + 1))) (Set.Iio (-T)) := by
    have hcomp := hpos.comp_neg
    have hset : (-Set.Ioi T : Set ℝ) = Set.Iio (-T) := by
      ext t; simp only [Set.mem_neg, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
    rw [hset] at hcomp; simpa [abs_neg] using hcomp
  have hneg_eq : ∫ t in Set.Iio (-T), |t| ^ (-((N : ℝ) + 1)) =
      ∫ t in Set.Ioi T, |t| ^ (-((N : ℝ) + 1)) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self]
    congr 1; ext t
    by_cases ht : t ∈ Set.Ioi T
    · have ht' : -t ∈ Set.Iio (-T) := by simp only [Set.mem_Iio, Set.mem_Ioi] at ht ⊢; linarith
      rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht, abs_neg]
    · have ht' : -t ∉ Set.Iio (-T) := by simp only [Set.mem_Iio, Set.mem_Ioi] at ht ⊢; linarith
      rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]
  have hdisj : Disjoint (Set.Iio (-T)) (Set.Ioi T) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => by simp at ht1 ht2; linarith
  rw [abs_gt_eq_union, setIntegral_union hdisj measurableSet_Ioi hneg hpos, hneg_eq, hIoi]; ring

end CoreHelpers

/-! ### 3. Finite-Sum Smooth Perron Bridge and Integral Comparison -/

section PerronBridge

variable {Fq : Type*} [Field Fq]

private lemma empTail_eq_avg_perronStep {S : Finset Fq[X]} {f : Fq[X] → ℝ} {τ : ℝ}
    (hτ : 0 < τ) :
    empTail S f τ =
      ((S.card : ℝ)⁻¹) * ∑ D ∈ S,
        perronStep (f D / (Real.exp Real.eulerMascheroniConstant * τ)) := by
  have hA : 0 < Real.exp Real.eulerMascheroniConstant * τ := mul_pos (Real.exp_pos _) hτ
  rw [empTail_def, div_eq_inv_mul]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [perronStep_def]
  by_cases h1 : Real.exp Real.eulerMascheroniConstant * τ < f D
  · simp [h1, (one_lt_div hA).mpr h1]
  · have h2 : ¬ (1 < f D / (Real.exp Real.eulerMascheroniConstant * τ)) :=
      fun h => h1 ((one_lt_div hA).mp h)
    simp [h1, h2]

/-- Two-sided smooth Perron sandwich for the empirical tail `empTail S f τ`. -/
theorem empTail_smoothPerron_bounds {S : Finset Fq[X]} (hS : S.Nonempty)
    {f : Fq[X] → ℝ} (hf : ∀ D ∈ S, 0 < f D)
    {c lam τ : ℝ} {N : ℕ} (hc : 0 < c) (hlam : 0 < lam) (hN : 1 ≤ N) (hτ : 0 < τ) :
    let A := Real.exp Real.eulerMascheroniConstant * τ
    let JM := (1 / (2 * Real.pi)) * ∫ t : ℝ,
      ((((S.card : ℂ)⁻¹ * ∑ D ∈ S, (f D : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) *
        ((A : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) *
        ((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
          ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) ^ N) /
        ((c : ℂ) + (t : ℂ) * Complex.I)).re
    empTail S f τ ≤ JM ∧ JM ≤ empTail S f (Real.exp (-lam * (N : ℝ)) * τ) := by
  intro A JM
  have hA : 0 < A := mul_pos (Real.exp_pos _) hτ
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hJM_eq : JM = ((S.card : ℝ)⁻¹) * ∑ D ∈ S, smoothPerronKernel (f D / A) c lam N := by
    have hint : ∀ D ∈ S, Integrable (fun t : ℝ =>
        (smoothPerronIntegrand (f D / A) c lam N t).re) volume := fun D hD =>
      integrable_smoothPerronIntegrand_re (div_pos (hf D hD) hA) hc.ne' hlam.ne' hN
    simp_rw [smoothPerronKernel_eq_integral_re]
    rw [← Finset.mul_sum, ← integral_finset_sum_real S hint, ← mul_assoc,
      mul_comm ((S.card : ℝ)⁻¹), mul_assoc,
      ← MeasureTheory.integral_const_mul ((S.card : ℝ)⁻¹)
        (fun t : ℝ => ∑ D ∈ S, (smoothPerronIntegrand (f D / A) c lam N t).re)]
    dsimp only [JM]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    set K : ℂ := (A : ℂ) ^ (-s) *
      ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) ^ N / s
    have hfac : ∀ D ∈ S, smoothPerronIntegrand (f D / A) c lam N t = (f D : ℂ) ^ s * K :=
      fun D hD => by
        rw [smoothPerronIntegrand_def, cpow_div_pos_eq_dist (hf D hD) hA s]
        dsimp only [K]; ring
    have hsum : (∑ D ∈ S, (smoothPerronIntegrand (f D / A) c lam N t).re) =
        ((∑ D ∈ S, (f D : ℂ) ^ s) * K).re := by
      rw [← Complex.re_sum, Finset.sum_congr rfl hfac, ← Finset.sum_mul]
    rw [hsum]
    have hmul_re : ((S.card : ℝ)⁻¹) * ((∑ D ∈ S, (f D : ℂ) ^ s) * K).re =
        (((S.card : ℂ)⁻¹ * (∑ D ∈ S, (f D : ℂ) ^ s)) * K).re := by
      have h1 := (Complex.re_ofReal_mul ((S.card : ℝ)⁻¹) ((∑ D ∈ S, (f D : ℂ) ^ s) * K)).symm
      rw [h1, ← mul_assoc]; congr 2; push_cast; rfl
    rw [hmul_re]; dsimp only [K]; congr 1; ring
  rw [hJM_eq]
  constructor
  · rw [empTail_eq_avg_perronStep hτ]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun D hD =>
        perronStep_le_smoothPerronKernel hlam hN hc (div_pos (hf D hD) hA))
      (inv_nonneg.mpr hSpos.le)
  · rw [empTail_eq_avg_perronStep (mul_pos (Real.exp_pos _) hτ)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D hD => ?_) (inv_nonneg.mpr hSpos.le)
    have hA' : 0 < Real.exp Real.eulerMascheroniConstant * (Real.exp (-lam * (N : ℝ)) * τ) :=
      mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) hτ)
    have hrew : f D / A =
        Real.exp (-lam * (N : ℝ)) *
          (f D / (Real.exp Real.eulerMascheroniConstant * (Real.exp (-lam * (N : ℝ)) * τ))) := by
      have hexp : Real.exp (-lam * (N : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      dsimp only [A]; field_simp [hexp, hA.ne']
    rw [hrew]
    exact smoothPerronKernel_exp_neg_le_perronStep hlam hN hc (div_pos (hf D hD) hA')

/-- Core analytic comparison between the empirical smooth Perron integral `JM` and the random
model smooth Perron integral `JX`. -/
theorem abs_smoothPerron_diff_le {S : Finset Fq[X]} (hS : S.Nonempty)
    {f : Fq[X] → ℝ} (hf : ∀ D ∈ S, 0 < f D)
    {Y : RandOmega Fq → ℝ} (hY_meas : Measurable Y) (hY_pos : ∀ ω, 0 < Y ω)
    {c lam A Y_cut δ : ℝ} {N : ℕ}
    (hc : 0 < c) (hlam : 0 < lam) (hlam_c : lam * c ≤ 1 / 2)
    (hN : 1 ≤ N) (hA : 0 < A) (hY_cut : 0 < Y_cut)
    (hδ_nn : 0 ≤ δ) (hδ_le1 : δ ≤ 1)
    (hY_int : Integrable (fun ω => Y ω ^ c) (randSpaceMeasure Fq))
    (hmom : ∀ t : ℝ, |t| ≤ Y_cut →
      ‖((S.card : ℂ)⁻¹ * ∑ D ∈ S, (f D : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) -
          ∫ ω, (Y ω : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ ≤
        δ * ∫ ω, Y ω ^ c ∂(randSpaceMeasure Fq)) :
    let JM := (1 / (2 * Real.pi)) * ∫ t : ℝ,
      ((((S.card : ℂ)⁻¹ * ∑ D ∈ S, (f D : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) *
        ((A : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) *
        ((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
          ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) ^ N) /
        ((c : ℂ) + (t : ℂ) * Complex.I)).re
    let JX := (1 / (2 * Real.pi)) * ∫ t : ℝ,
      (((∫ ω, (Y ω : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
        ((A : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) *
        ((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
          ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) ^ N) /
        ((c : ℂ) + (t : ℂ) * Complex.I)).re
    |JM - JX| ≤
      ((3 / (N : ℝ)) * (3 / (lam * Y_cut)) ^ N + (Y_cut / c) * 4 ^ N * δ) *
        (∫ ω, Y ω ^ c ∂(randSpaceMeasure Fq)) * A ^ (-c) := by
  intro JM JX
  set E_c : ℝ := ∫ ω, Y ω ^ c ∂(randSpaceMeasure Fq)
  have hE_c_nn : 0 ≤ E_c := integral_nonneg fun ω => Real.rpow_nonneg (hY_pos ω).le c
  set gM : ℝ → ℝ := fun t =>
    ((((S.card : ℂ)⁻¹ * ∑ D ∈ S, (f D : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) *
      ((A : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) *
      ((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
        ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) ^ N) /
      ((c : ℂ) + (t : ℂ) * Complex.I)).re
  set gX : ℝ → ℝ := fun t =>
    (((∫ ω, (Y ω : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
      ((A : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) *
      ((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
        ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) ^ N) /
      ((c : ℂ) + (t : ℂ) * Complex.I)).re
  have hint_gX : Integrable gX volume :=
    integrable_smoothPerron_moment_re hY_meas hY_pos hc hlam hN hA hY_int
  have hint_gM : Integrable gM volume := by
    have hsum_int : Integrable (fun t : ℝ =>
        ((S.card : ℝ)⁻¹) * ∑ D ∈ S, (smoothPerronIntegrand (f D / A) c lam N t).re) volume :=
      (integrable_finset_sum_real S fun D hD =>
        integrable_smoothPerronIntegrand_re (div_pos (hf D hD) hA) hc.ne' hlam.ne' hN).const_mul _
    refine hsum_int.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    set K : ℂ := (A : ℂ) ^ (-s) *
      ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) ^ N / s
    have hfac : ∀ D ∈ S, smoothPerronIntegrand (f D / A) c lam N t = (f D : ℂ) ^ s * K :=
      fun D hD => by
        rw [smoothPerronIntegrand_def, cpow_div_pos_eq_dist (hf D hD) hA s]; dsimp only [K]; ring
    have hsum : (∑ D ∈ S, (smoothPerronIntegrand (f D / A) c lam N t).re) =
        ((∑ D ∈ S, (f D : ℂ) ^ s) * K).re := by
      rw [← Complex.re_sum, Finset.sum_congr rfl hfac, ← Finset.sum_mul]
    rw [hsum]
    have hmul_re : ((S.card : ℝ)⁻¹) * ((∑ D ∈ S, (f D : ℂ) ^ s) * K).re =
        (((S.card : ℂ)⁻¹ * (∑ D ∈ S, (f D : ℂ) ^ s)) * K).re := by
      have h1 := (Complex.re_ofReal_mul ((S.card : ℝ)⁻¹) ((∑ D ∈ S, (f D : ℂ) ^ s) * K)).symm
      rw [h1, ← mul_assoc]; congr 2; push_cast; rfl
    rw [hmul_re]; dsimp only [gM, K]; congr 1; ring
  have hint_diff : Integrable (fun t => gM t - gX t) volume := hint_gM.sub hint_gX
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hMc_le : ((S.card : ℝ)⁻¹) * ∑ D ∈ S, f D ^ c ≤ 2 * E_c := by
    have h0 := hmom 0 (by simp [hY_cut.le])
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
    have hM0 : ((S.card : ℂ)⁻¹ * ∑ D ∈ S, (f D : ℂ) ^ (c : ℂ)) =
        ((((S.card : ℝ)⁻¹) * ∑ D ∈ S, f D ^ c : ℝ) : ℂ) := by
      push_cast
      congr 1; refine Finset.sum_congr rfl fun D hD => ?_
      exact (Complex.ofReal_cpow (hf D hD).le c).symm
    have hX0 : (∫ ω, (Y ω : ℂ) ^ (c : ℂ) ∂(randSpaceMeasure Fq)) = (E_c : ℂ) := by
      have hcongr : (fun ω => (Y ω : ℂ) ^ (c : ℂ)) = fun ω => ((Y ω ^ c : ℝ) : ℂ) :=
        funext fun ω => (Complex.ofReal_cpow (hY_pos ω).le c).symm
      rw [hcongr]
      exact Complex.ofRealCLM.integral_comp_comm hY_int
    rw [hM0, hX0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h0
    have h1 := (abs_le.mp h0).2
    nlinarith [mul_le_mul_of_nonneg_right hδ_le1 hE_c_nn]
  have hpt_main : ∀ t : ℝ, |t| ≤ Y_cut →
      |gM t - gX t| ≤ δ * E_c * A ^ (-c) * 4 ^ N / c := by
    intro t ht
    set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    set w : ℂ := (lam : ℂ) * s
    have hs_ne : s ≠ 0 := fun h => hc.ne' (by simpa [s] using congrArg Complex.re h)
    have hw_ne : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam.ne') hs_ne
    have hw_re : w.re ≤ 1 / 2 := by simpa [w, s] using hlam_c
    have hker : ‖(Complex.exp w - 1) / w‖ ≤ 4 :=
      (norm_exp_sub_one_div_le_of_re_le hw_ne hw_re).trans
        (max_le (by norm_num) (by linarith [exp_half_add_one_le_three]))
    have hs_ge_c : c ≤ ‖s‖ := by
      simpa [s, abs_of_pos hc] using Complex.abs_re_le_norm s
    have hAs : ‖(A : ℂ) ^ (-s)‖ = A ^ (-c) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hA]; simp [s]
    have hdiff_eq : gM t - gX t =
        ((((S.card : ℂ)⁻¹ * ∑ D ∈ S, (f D : ℂ) ^ s) -
            ∫ ω, (Y ω : ℂ) ^ s ∂(randSpaceMeasure Fq)) *
          (A : ℂ) ^ (-s) * ((Complex.exp w - 1) / w) ^ N / s).re := by
      dsimp only [gM, gX, s, w]
      rw [← Complex.sub_re]; congr 1; ring
    rw [hdiff_eq]
    calc |((((S.card : ℂ)⁻¹ * ∑ D ∈ S, (f D : ℂ) ^ s) -
            ∫ ω, (Y ω : ℂ) ^ s ∂(randSpaceMeasure Fq)) *
          (A : ℂ) ^ (-s) * ((Complex.exp w - 1) / w) ^ N / s).re|
        ≤ ‖(((S.card : ℂ)⁻¹ * ∑ D ∈ S, (f D : ℂ) ^ s) -
            ∫ ω, (Y ω : ℂ) ^ s ∂(randSpaceMeasure Fq)) *
          (A : ℂ) ^ (-s) * ((Complex.exp w - 1) / w) ^ N / s‖ := Complex.abs_re_le_norm _
      _ = ‖((S.card : ℂ)⁻¹ * ∑ D ∈ S, (f D : ℂ) ^ s) -
            ∫ ω, (Y ω : ℂ) ^ s ∂(randSpaceMeasure Fq)‖ *
          A ^ (-c) * ‖(Complex.exp w - 1) / w‖ ^ N / ‖s‖ := by
            simp only [norm_div, norm_mul, norm_pow, hAs]
      _ ≤ (δ * E_c) * A ^ (-c) * 4 ^ N / c := by
            gcongr
            exact hmom t ht
  have hpt_tail : ∀ t : ℝ, Y_cut < |t| →
      |gM t - gX t| ≤ 3 * E_c * A ^ (-c) * (3 / lam) ^ N * |t| ^ (-((N : ℝ) + 1)) := by
    intro t ht
    set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    set w : ℂ := (lam : ℂ) * s
    have ht_pos : 0 < |t| := lt_trans hY_cut ht
    have hs_ge_t : |t| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
    have hAs : ‖(A : ℂ) ^ (-s)‖ = A ^ (-c) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hA]; simp [s]
    have hMs : ‖(S.card : ℂ)⁻¹ * ∑ D ∈ S, (f D : ℂ) ^ s‖ ≤ 2 * E_c := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (S.card : ℝ)⁻¹ * ‖∑ D ∈ S, (f D : ℂ) ^ s‖
          ≤ (S.card : ℝ)⁻¹ * ∑ D ∈ S, ‖(f D : ℂ) ^ s‖ := by
            gcongr; exact norm_sum_le _ _
        _ = (S.card : ℝ)⁻¹ * ∑ D ∈ S, f D ^ c := by
            congr 1; refine Finset.sum_congr rfl fun D hD => ?_
            rw [Complex.norm_cpow_eq_rpow_re_of_pos (hf D hD)]; simp [s]
        _ ≤ 2 * E_c := hMc_le
    have hXs : ‖∫ ω, (Y ω : ℂ) ^ s ∂(randSpaceMeasure Fq)‖ ≤ E_c := by
      calc ‖∫ ω, (Y ω : ℂ) ^ s ∂(randSpaceMeasure Fq)‖
          ≤ ∫ ω, ‖(Y ω : ℂ) ^ s‖ ∂(randSpaceMeasure Fq) := norm_integral_le_integral_norm _
        _ = E_c := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
            dsimp only
            rw [Complex.norm_cpow_eq_rpow_re_of_pos (hY_pos ω)]; simp [s]
    have hdiff_s : ‖((S.card : ℂ)⁻¹ * ∑ D ∈ S, (f D : ℂ) ^ s) -
        ∫ ω, (Y ω : ℂ) ^ s ∂(randSpaceMeasure Fq)‖ ≤ 3 * E_c :=
      (norm_sub_le _ _).trans (by linarith)
    have hexp_sub : ‖Complex.exp w - 1‖ ≤ 3 :=
      (norm_sub_le _ _).trans (by
        rw [Complex.norm_exp, norm_one]
        have hw_re : w.re ≤ 1 / 2 := by simpa [w, s] using hlam_c
        linarith [Real.exp_le_exp.mpr hw_re, exp_half_add_one_le_three])
    have hker : ‖(Complex.exp w - 1) / w‖ ≤ 3 / (lam * |t|) := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
      exact div_le_div₀ (by norm_num) hexp_sub (mul_pos hlam ht_pos)
        (mul_le_mul_of_nonneg_left hs_ge_t hlam.le)
    have hdiff_eq : gM t - gX t =
        ((((S.card : ℂ)⁻¹ * ∑ D ∈ S, (f D : ℂ) ^ s) -
            ∫ ω, (Y ω : ℂ) ^ s ∂(randSpaceMeasure Fq)) *
          (A : ℂ) ^ (-s) * ((Complex.exp w - 1) / w) ^ N / s).re := by
      dsimp only [gM, gX, s, w]
      rw [← Complex.sub_re]; congr 1; ring
    rw [hdiff_eq]
    calc |((((S.card : ℂ)⁻¹ * ∑ D ∈ S, (f D : ℂ) ^ s) -
            ∫ ω, (Y ω : ℂ) ^ s ∂(randSpaceMeasure Fq)) *
          (A : ℂ) ^ (-s) * ((Complex.exp w - 1) / w) ^ N / s).re|
        ≤ ‖(((S.card : ℂ)⁻¹ * ∑ D ∈ S, (f D : ℂ) ^ s) -
            ∫ ω, (Y ω : ℂ) ^ s ∂(randSpaceMeasure Fq)) *
          (A : ℂ) ^ (-s) * ((Complex.exp w - 1) / w) ^ N / s‖ := Complex.abs_re_le_norm _
      _ = ‖((S.card : ℂ)⁻¹ * ∑ D ∈ S, (f D : ℂ) ^ s) -
            ∫ ω, (Y ω : ℂ) ^ s ∂(randSpaceMeasure Fq)‖ *
          A ^ (-c) * ‖(Complex.exp w - 1) / w‖ ^ N / ‖s‖ := by
            simp only [norm_div, norm_mul, norm_pow, hAs]
      _ ≤ (3 * E_c) * A ^ (-c) * (3 / (lam * |t|)) ^ N / |t| := by gcongr
      _ = 3 * E_c * A ^ (-c) * (3 / lam) ^ N * |t| ^ (-((N : ℝ) + 1)) := by
            rw [show (3 / (lam * |t|)) ^ N = (3 / lam) ^ N / |t| ^ N by
              rw [← div_div, div_pow], Real.rpow_neg ht_pos.le,
              Real.rpow_add ht_pos, Real.rpow_natCast, Real.rpow_one]
            field_simp [ht_pos.ne']
  set I_main : Set ℝ := {t : ℝ | |t| ≤ Y_cut}
  have hI_meas : MeasurableSet I_main := measurableSet_le continuous_abs.measurable measurable_const
  have hcompl : I_mainᶜ = {t : ℝ | Y_cut < |t|} := by
    ext t; simp only [I_main, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hI_eq_Icc : I_main = Set.Icc (-Y_cut) Y_cut := by
    ext t; simp [I_main, abs_le]
  have hmain_int : ∫ t in I_main, |gM t - gX t| ≤
      2 * Y_cut * (δ * E_c * A ^ (-c) * 4 ^ N / c) := by
    have hconst : IntegrableOn (fun _ : ℝ => δ * E_c * A ^ (-c) * 4 ^ N / c) I_main := by
      rw [hI_eq_Icc]; exact integrableOn_const (by simp)
    calc ∫ t in I_main, |gM t - gX t|
        ≤ ∫ _ in I_main, (δ * E_c * A ^ (-c) * 4 ^ N / c) :=
          setIntegral_mono_on hint_diff.abs.integrableOn hconst hI_meas hpt_main
      _ = 2 * Y_cut * (δ * E_c * A ^ (-c) * 4 ^ N / c) := by
          rw [hI_eq_Icc, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
          ring
  have htail_int : ∫ t in I_mainᶜ, |gM t - gX t| ≤
      3 * E_c * A ^ (-c) * ((2 / (N : ℝ)) * (3 / (lam * Y_cut)) ^ N) := by
    rw [hcompl]
    have hdom := (integrableOn_abs_rpow_neg_succ hY_cut hN).const_mul
      (3 * E_c * A ^ (-c) * (3 / lam) ^ N)
    calc ∫ t in {t : ℝ | Y_cut < |t|}, |gM t - gX t|
        ≤ ∫ t in {t : ℝ | Y_cut < |t|},
            (3 * E_c * A ^ (-c) * (3 / lam) ^ N) * |t| ^ (-((N : ℝ) + 1)) :=
          setIntegral_mono_on hint_diff.abs.integrableOn hdom
            (measurableSet_lt measurable_const continuous_abs.measurable) hpt_tail
      _ = (3 * E_c * A ^ (-c) * (3 / lam) ^ N) * ((2 / (N : ℝ)) * (Y_cut ^ N)⁻¹) := by
          rw [integral_const_mul, setIntegral_abs_rpow_neg_succ hY_cut hN]
      _ = 3 * E_c * A ^ (-c) * ((2 / (N : ℝ)) * (3 / (lam * Y_cut)) ^ N) := by
          rw [show (3 / (lam * Y_cut)) ^ N = (3 / lam) ^ N * (Y_cut ^ N)⁻¹ by
            rw [← div_div, div_pow, div_eq_mul_inv]]; ring
  have hdiff_sub : JM - JX = (1 / (2 * Real.pi)) * ∫ t : ℝ, (gM t - gX t) := by
    dsimp only [JM, JX, gM, gX]
    rw [← mul_sub, ← integral_sub hint_gM hint_gX]
  rw [hdiff_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  have habs_le : |∫ t : ℝ, (gM t - gX t)| ≤ ∫ t : ℝ, |gM t - gX t| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t => gM t - gX t)
  have hsplit : ∫ t : ℝ, |gM t - gX t| =
      (∫ t in I_main, |gM t - gX t|) + ∫ t in I_mainᶜ, |gM t - gX t| :=
    (integral_add_compl hI_meas hint_diff.abs).symm
  have hpi : (1 / (2 * Real.pi)) ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have htot : ∫ t : ℝ, |gM t - gX t| ≤
      2 * ((3 / (N : ℝ)) * (3 / (lam * Y_cut)) ^ N + (Y_cut / c) * 4 ^ N * δ) * E_c * A ^ (-c) := by
    rw [hsplit]
    linarith [hmain_int, htail_int,
      show 2 * Y_cut * (δ * E_c * A ^ (-c) * 4 ^ N / c) +
          3 * E_c * A ^ (-c) * ((2 / (N : ℝ)) * (3 / (lam * Y_cut)) ^ N) =
        2 * ((3 / (N : ℝ)) * (3 / (lam * Y_cut)) ^ N + (Y_cut / c) * 4 ^ N * δ) * E_c * A ^ (-c)
        by ring]
  calc (1 / (2 * Real.pi)) * |∫ t : ℝ, (gM t - gX t)|
      ≤ (1 / 2) * (2 * ((3 / (N : ℝ)) * (3 / (lam * Y_cut)) ^ N +
          (Y_cut / c) * 4 ^ N * δ) * E_c * A ^ (-c)) :=
        mul_le_mul hpi (habs_le.trans htot) (abs_nonneg _) (by norm_num)
    _ = ((3 / (N : ℝ)) * (3 / (lam * Y_cut)) ^ N + (Y_cut / c) * 4 ^ N * δ) * E_c * A ^ (-c) := by
        ring

end PerronBridge

section InvMoment

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Complex moment approximation for `ζ_A(2) / L(1, χ_D)` derived from `relatechitoX` at `-z`. -/
theorem relatechitoX_inv (hq : Nat.card Fq % 4 = 1) :
    ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {z : ℂ}, ‖z‖ ≤ (n : ℝ) / (260 * logQ Fq n * Real.log (logQ Fq n)) →
        ‖((Hn Fq n).card : ℂ)⁻¹ *
            (∑ D ∈ Hn Fq n, ((zetaPolyAtTwo Fq / L1ChiDReal Fq D : ℝ) : ℂ) ^ z) -
            ∫ ω, ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^ z
              ∂(randSpaceMeasure Fq)‖ ≤
          (C / (n : ℝ) ^ 11) *
            ∫ ω, (zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω) ^ z.re ∂(randSpaceMeasure Fq) := by
  obtain ⟨n₀, hn₀, C, hC, hrel⟩ := relatechitoX Fq hq
  have hodd : ¬ 2 ∣ Nat.card Fq := by omega
  have hζ : 0 < zetaPolyAtTwo Fq := zetaPolyAtTwo_pos (Fq := Fq)
  refine ⟨n₀, hn₀, C, hC, fun {n} hn {z} hz => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hrel_neg := hrel hn (z := -z) (by simpa using hz)
  have hsum_eq : ((Hn Fq n).card : ℂ)⁻¹ *
      (∑ D ∈ Hn Fq n, ((zetaPolyAtTwo Fq / L1ChiDReal Fq D : ℝ) : ℂ) ^ z) =
      (zetaPolyAtTwo Fq : ℂ) ^ z *
        (((Hn Fq n).card : ℂ)⁻¹ * (∑ D ∈ Hn Fq n, (L1ChiD Fq D) ^ (-z))) := by
    have hinner : (∑ D ∈ Hn Fq n, ((zetaPolyAtTwo Fq / L1ChiDReal Fq D : ℝ) : ℂ) ^ z) =
        (zetaPolyAtTwo Fq : ℂ) ^ z * ∑ D ∈ Hn Fq n, (L1ChiD Fq D) ^ (-z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D hD => ?_
      rw [cpow_div_pos_eq_dist hζ (L1ChiDReal_pos hodd hn1 hD) z, L1ChiD_eq_ofReal hodd hn1 hD]
    rw [hinner]; ring
  have hint_eq : (∫ ω, ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^ z
        ∂(randSpaceMeasure Fq)) =
      (zetaPolyAtTwo Fq : ℂ) ^ z *
        ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ (-z) ∂(randSpaceMeasure Fq) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    exact cpow_div_pos_eq_dist hζ (L1Model_pos ω) z
  have hreal_eq : (∫ ω, (zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω) ^ z.re
        ∂(randSpaceMeasure Fq)) =
      zetaPolyAtTwo Fq ^ z.re *
        ∫ ω, L1Model (Fq := Fq) ω ^ (-z).re ∂(randSpaceMeasure Fq) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [Real.div_rpow hζ.le (L1Model_pos ω).le, Complex.neg_re, Real.rpow_neg (L1Model_pos ω).le,
      div_eq_mul_inv]
  rw [hsum_eq, hint_eq, ← mul_sub, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hζ, hreal_eq]
  calc zetaPolyAtTwo Fq ^ z.re *
        ‖((Hn Fq n).card : ℂ)⁻¹ * (∑ D ∈ Hn Fq n, (L1ChiD Fq D) ^ (-z)) -
          ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ (-z) ∂(randSpaceMeasure Fq)‖
      ≤ zetaPolyAtTwo Fq ^ z.re *
          ((C / (n : ℝ) ^ 11) * ∫ ω, L1Model (Fq := Fq) ω ^ (-z).re ∂(randSpaceMeasure Fq)) :=
        mul_le_mul_of_nonneg_left hrel_neg (Real.rpow_nonneg hζ.le _)
    _ = (C / (n : ℝ) ^ 11) *
          (zetaPolyAtTwo Fq ^ z.re *
            ∫ ω, L1Model (Fq := Fq) ω ^ (-z).re ∂(randSpaceMeasure Fq)) := by ring

end InvMoment

section DistGenericHelpers

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- For `x ≥ 1`, `√x ≤ x`. -/
lemma sqrt_le_self_of_one_le_dist {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

/-- Combine upper and lower smooth-Perron integral sandwich bounds, moment-comparison errors, and
model tail shift bounds into a bilateral asymptotic bound and uniform positive ratio bounds. -/
lemma distfuncchi_combine_tail
    {emp P_τ P_lo P_hi J_Mτ J_Xτ J_Mτ' J_Xτ' ε_d C_sh_eff C_d_eff C_tot E_nt r_lo c_lo c_hi : ℝ}
    (hP_τ : 0 < P_τ) (hP_hi : 0 < P_hi) (hP_hi_le : P_hi ≤ P_τ)
    (hE_nn : 0 ≤ E_nt) (hE_le1 : E_nt ≤ 1)
    (hC_tot : 0 < C_tot) (hC_sh_nn : 0 ≤ C_sh_eff)
    (hC_sum : C_sh_eff + C_d_eff ≤ C_tot) (hε_le_E : ε_d ≤ C_d_eff * E_nt) (hε_half : ε_d ≤ 1 / 2)
    (hJM_up : emp ≤ J_Mτ) (hJM_lo : J_Mτ' ≤ emp)
    (hJX_up : J_Xτ ≤ P_lo) (hJX_lo : P_hi ≤ J_Xτ')
    (hd_τ : |J_Mτ - J_Xτ| ≤ ε_d * P_τ) (hd_τ' : |J_Mτ' - J_Xτ'| ≤ ε_d * P_hi)
    (hsh_up : P_lo - P_τ ≤ C_sh_eff * E_nt * P_τ)
    (hsh_lo : P_τ - P_hi ≤ C_sh_eff * E_nt * P_hi)
    (hr_lo : r_lo * P_τ ≤ P_hi) (hclo_le : c_lo ≤ (1 / 2) * r_lo) (hchi_ge : 1 + C_tot ≤ c_hi) :
    |emp - P_τ| ≤ C_tot * E_nt * P_τ ∧ c_lo * P_τ ≤ emp ∧ emp ≤ c_hi * P_τ := by
  have hup : emp - P_τ ≤ C_tot * E_nt * P_τ := by
    have hd := (abs_le.mp hd_τ).2
    have h2 := mul_le_mul_of_nonneg_right hε_le_E hP_τ.le
    have h3 := mul_le_mul_of_nonneg_right hC_sum (mul_nonneg hE_nn hP_τ.le)
    linarith only [hJM_up, hJX_up, hd, hsh_up, h2, h3]
  have hlo : P_τ - emp ≤ C_tot * E_nt * P_τ := by
    have hd := (abs_le.mp hd_τ').1
    have h2 : P_τ - P_hi ≤ C_sh_eff * E_nt * P_τ :=
      hsh_lo.trans (mul_le_mul_of_nonneg_left hP_hi_le (mul_nonneg hC_sh_nn hE_nn))
    have h3 : ε_d * P_hi ≤ (C_d_eff * E_nt) * P_τ :=
      mul_le_mul hε_le_E hP_hi_le hP_hi.le (by
        have : 0 ≤ ε_d * P_τ := (abs_nonneg _).trans hd_τ
        have : 0 ≤ ε_d := nonneg_of_mul_nonneg_left this hP_τ
        linarith only [this, hε_le_E])
    have h4 := mul_le_mul_of_nonneg_right hC_sum (mul_nonneg hE_nn hP_τ.le)
    linarith only [hJM_lo, hJX_lo, hd, h2, h3, h4]
  have hratio_lo : c_lo * P_τ ≤ emp := by
    have hd := (abs_le.mp hd_τ').1
    have hhalf := mul_le_mul_of_nonneg_right hε_half hP_hi.le
    have h1 : (1 / 2) * P_hi ≤ emp := by linarith only [hJM_lo, hJX_lo, hd, hhalf]
    have h2 := mul_le_mul_of_nonneg_left hr_lo (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h3 := mul_le_mul_of_nonneg_right hclo_le hP_τ.le
    linarith only [h1, h2, h3]
  have hratio_hi : emp ≤ c_hi * P_τ := by
    have h1 : C_tot * E_nt ≤ C_tot := mul_le_of_le_one_right hC_tot.le hE_le1
    have h2 := mul_le_mul_of_nonneg_right h1 hP_τ.le
    have h3 := mul_le_mul_of_nonneg_right hchi_ge hP_τ.le
    linarith only [hup, h2, h3]
  exact ⟨abs_le.mpr ⟨by linarith only [hlo], by linarith only [hup]⟩, hratio_lo, hratio_hi⟩

/-- Saddle-point moment-to-tail control at a single parameter `u ∈ [τ, τ']` for the large-`τ`
regime of `Theorem 1.2`. -/
lemma distfuncchi_saddle_step
    {Y : RandOmega Fq → ℝ} (hY_pos : ∀ ω, 0 < Y ω)
    {P k L2 : ℝ → ℝ} (hP_pos : ∀ {τ : ℝ}, 0 < τ → 0 < P τ)
    {n : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ))
    {c_k1 c_k2 c_L1 c_L2 C_s C_mom τ Y_cut lam u : ℝ}
    (hc_k1 : 0 < c_k1) (hc_k2 : 0 < c_k2) (hc_L1 : 0 < c_L1) (hc_L2 : 0 < c_L2)
    (hC_s : 0 < C_s) (hC_mom : 0 < C_mom)
    (hu_pos : 0 < u) (hY_cut_pos : 0 < Y_cut) (hY_cut_le_n : Y_cut ≤ (n : ℝ))
    (hY_cut_eq : Y_cut = (n : ℝ) / (520 * Real.log (Nat.card Fq : ℝ) * logQ Fq n * logQ2 Fq n))
    (hlam_eq : lam = 3 * Real.exp 10 / Y_cut)
    (hlogQ_pos : 0 < logQ Fq n) (hlogQ2_pos : 0 < logQ2 Fq n)
    (hku_lo : c_k1 * (Nat.card Fq : ℝ) ^ u ≤ k u)
    (hku_hi : k u ≤ c_k2 * (Nat.card Fq : ℝ) ^ u)
    (hu_ge_logR : logQ Fq (max 3 ((8 * C_s ^ 2 / Real.log (Nat.card Fq : ℝ)) ^ 2) / c_k1) ≤ u)
    (hq_u_le : (Nat.card Fq : ℝ) ^ u ≤ 2 * (Nat.card Fq : ℝ) ^ τ)
    (hE_nt_le1 : (Nat.card Fq : ℝ) ^ τ * (logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ) ≤ 1)
    (hlogQ_big : 2 * c_k2 * 520 * Real.log (Nat.card Fq : ℝ) * max 1 (6 * Real.exp 10) ≤
      logQ Fq n)
    (hL2_bd : ∀ y : ℝ, 3 ≤ |y| →
      c_L1 / (|y| * Real.log |y|) ≤ L2 y ∧ L2 y ≤ c_L2 / (|y| * Real.log |y|))
    (hsad_u :
      let κ := k u
      let M := (∫ ω, Y ω ^ κ ∂(randSpaceMeasure Fq)) *
        (Real.exp Real.eulerMascheroniConstant * u) ^ (-κ) /
        (κ * Real.sqrt (2 * Real.pi * L2 κ))
      |P u - M| ≤ C_s * Real.sqrt (logQ Fq κ / κ) * M) :
    3 ≤ k u ∧ k u ≤ Y_cut ∧ lam * k u ≤ 1 / 2 ∧
    ((3 * Real.exp 10 + C_mom) / (n : ℝ) ^ 8) *
      (∫ ω, Y ω ^ k u ∂(randSpaceMeasure Fq)) *
      (Real.exp Real.eulerMascheroniConstant * u) ^ (-k u) ≤
      (((3 * Real.exp 10 + C_mom) * (2 * Real.sqrt (2 * Real.pi * c_L2))) / (n : ℝ) ^ 7) *
        P u := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real (Fq := Fq)
  have hlq_pos : 0 < Real.log q := Real.log_pos (by linarith only [hq2])
  set R_k : ℝ := max 3 ((8 * C_s ^ 2 / Real.log q) ^ 2)
  have hR_k_pos : 0 < R_k := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hku_geR : R_k ≤ k u := by
    have h2 : R_k / c_k1 ≤ q ^ u := by
      rw [← rpow_logQ_eq_dist (Fq := Fq) (div_pos hR_k_pos hc_k1)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hq2]) hu_ge_logR
    have h3 : R_k ≤ q ^ u * c_k1 := (div_le_iff₀ hc_k1).mp h2
    rw [mul_comm] at h3
    linarith only [h3, hku_lo]
  have hku_ge3 : 3 ≤ k u := (le_max_left _ _).trans hku_geR
  have hku_pos : 0 < k u := by linarith only [hku_ge3]
  have hku_le_Y_ratio : k u / Y_cut ≤ (2 * c_k2 * 520 * Real.log q) / logQ Fq n := by
    have hku_le_n : k u ≤ 2 * c_k2 * ((n : ℝ) / ((logQ Fq n) ^ 2 * logQ2 Fq n)) := by
      have hqτ_le_n : q ^ τ ≤ (n : ℝ) / ((logQ Fq n) ^ 2 * logQ2 Fq n) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 := (div_le_one hn_pos).mp hE_nt_le1
        linarith only [h1]
      calc k u ≤ c_k2 * q ^ u := hku_hi
        _ ≤ c_k2 * (2 * q ^ τ) := by gcongr
        _ ≤ c_k2 * (2 * ((n : ℝ) / ((logQ Fq n) ^ 2 * logQ2 Fq n))) := by gcongr
        _ = 2 * c_k2 * ((n : ℝ) / ((logQ Fq n) ^ 2 * logQ2 Fq n)) := by ring
    calc k u / Y_cut
        ≤ (2 * c_k2 * ((n : ℝ) / ((logQ Fq n) ^ 2 * logQ2 Fq n))) / Y_cut := by gcongr
      _ = (2 * c_k2 * 520 * Real.log q) / logQ Fq n := by
          rw [hY_cut_eq]
          field_simp [hn_pos.ne', hlq_pos.ne', hlogQ_pos.ne', hlogQ2_pos.ne']
  have hku_le_Y : k u ≤ Y_cut := by
    rw [← div_le_one hY_cut_pos]
    refine hku_le_Y_ratio.trans ?_
    rw [div_le_one hlogQ_pos]
    exact le_trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _)) hlogQ_big
  have hlam_ku : lam * k u ≤ 1 / 2 := by
    have h1 : lam * k u = 3 * Real.exp 10 * (k u / Y_cut) := by rw [hlam_eq]; ring
    rw [h1]
    have h2 : (2 * c_k2 * 520 * Real.log q) / logQ Fq n ≤ 1 / (6 * Real.exp 10) := by
      rw [div_le_div_iff₀ hlogQ_pos (by positivity), one_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hlogQ_big
    calc 3 * Real.exp 10 * (k u / Y_cut)
        ≤ 3 * Real.exp 10 * (1 / (6 * Real.exp 10)) :=
          mul_le_mul_of_nonneg_left (hku_le_Y_ratio.trans h2) (by positivity)
      _ = 1 / 2 := by field_simp [(Real.exp_pos 10).ne']; norm_num
  have hCs_half : C_s * Real.sqrt (logQ Fq (k u) / k u) ≤ 1 / 2 :=
    mul_sqrt_logQ_div_le_half_dist (Fq := Fq) hC_s hku_geR
  have hL2_u := hL2_bd (k u) (by rw [abs_of_pos hku_pos]; exact hku_ge3)
  rw [abs_of_pos hku_pos] at hL2_u
  have hlog_ku_ge1 : 1 ≤ Real.log (k u) := by
    have h3 : Real.exp 1 ≤ k u := by linarith only [hku_ge3, Real.exp_one_lt_d9]
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) h3)
  have hL2_pos : 0 < L2 (k u) := lt_of_lt_of_le (by positivity) hL2_u.1
  have hM_nn : 0 ≤ (∫ ω, Y ω ^ k u ∂(randSpaceMeasure Fq)) *
      (Real.exp Real.eulerMascheroniConstant * u) ^ (-k u) /
      (k u * Real.sqrt (2 * Real.pi * L2 (k u))) := by
    have hE_nn : 0 ≤ ∫ ω, Y ω ^ k u ∂(randSpaceMeasure Fq) :=
      integral_nonneg fun ω => Real.rpow_nonneg (hY_pos ω).le _
    positivity
  have hM_le_2P : (∫ ω, Y ω ^ k u ∂(randSpaceMeasure Fq)) *
      (Real.exp Real.eulerMascheroniConstant * u) ^ (-k u) /
      (k u * Real.sqrt (2 * Real.pi * L2 (k u))) ≤ 2 * P u := by
    have h := (abs_le.mp hsad_u).1
    have hhalf := mul_le_mul_of_nonneg_right hCs_half hM_nn
    linarith only [h, hhalf]
  have hden_le : k u * Real.sqrt (2 * Real.pi * L2 (k u)) ≤
      Real.sqrt (2 * Real.pi * c_L2) * (n : ℝ) := by
    have h1 : L2 (k u) ≤ c_L2 / k u :=
      hL2_u.2.trans (div_le_div_of_nonneg_left hc_L2.le hku_pos
        (le_mul_of_one_le_right hku_pos.le hlog_ku_ge1))
    have h2 : k u * Real.sqrt (2 * Real.pi * L2 (k u)) ≤
        Real.sqrt (2 * Real.pi * c_L2) * Real.sqrt (k u) := by
      calc k u * Real.sqrt (2 * Real.pi * L2 (k u))
          ≤ k u * Real.sqrt (2 * Real.pi * (c_L2 / k u)) := by gcongr
        _ = k u * (Real.sqrt (2 * Real.pi * c_L2) / Real.sqrt (k u)) := by
            rw [← mul_div_assoc, Real.sqrt_div (by positivity)]
        _ = Real.sqrt (2 * Real.pi * c_L2) * Real.sqrt (k u) := by
            have hsq : k u = Real.sqrt (k u) * Real.sqrt (k u) :=
              (Real.mul_self_sqrt hku_pos.le).symm
            field_simp [(Real.sqrt_pos.mpr hku_pos).ne']
            nlinarith only [hsq]
    have hsqrt_le_n : Real.sqrt (k u) ≤ (n : ℝ) :=
      (sqrt_le_self_of_one_le_dist (by linarith only [hku_ge3])).trans (hku_le_Y.trans hY_cut_le_n)
    exact h2.trans (mul_le_mul_of_nonneg_left hsqrt_le_n (by positivity))
  have hmom_le : (∫ ω, Y ω ^ k u ∂(randSpaceMeasure Fq)) *
      (Real.exp Real.eulerMascheroniConstant * u) ^ (-k u) ≤
      (2 * Real.sqrt (2 * Real.pi * c_L2)) * (n : ℝ) * P u := by
    have hden_pos : 0 < k u * Real.sqrt (2 * Real.pi * L2 (k u)) := by positivity
    have h1 := (div_le_iff₀ hden_pos).mp hM_le_2P
    calc (∫ ω, Y ω ^ k u ∂(randSpaceMeasure Fq)) *
          (Real.exp Real.eulerMascheroniConstant * u) ^ (-k u)
        ≤ 2 * P u * (k u * Real.sqrt (2 * Real.pi * L2 (k u))) := h1
      _ ≤ 2 * P u * (Real.sqrt (2 * Real.pi * c_L2) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hden_le (by linarith only [hP_pos hu_pos])
      _ = (2 * Real.sqrt (2 * Real.pi * c_L2)) * (n : ℝ) * P u := by ring
  refine ⟨hku_ge3, hku_le_Y, hlam_ku, ?_⟩
  calc ((3 * Real.exp 10 + C_mom) / (n : ℝ) ^ 8) *
        (∫ ω, Y ω ^ k u ∂(randSpaceMeasure Fq)) *
        (Real.exp Real.eulerMascheroniConstant * u) ^ (-k u)
      = ((3 * Real.exp 10 + C_mom) / (n : ℝ) ^ 8) *
          ((∫ ω, Y ω ^ k u ∂(randSpaceMeasure Fq)) *
            (Real.exp Real.eulerMascheroniConstant * u) ^ (-k u)) := by ring
    _ ≤ ((3 * Real.exp 10 + C_mom) / (n : ℝ) ^ 8) *
          ((2 * Real.sqrt (2 * Real.pi * c_L2)) * (n : ℝ) * P u) := by gcongr
    _ = (((3 * Real.exp 10 + C_mom) * (2 * Real.sqrt (2 * Real.pi * c_L2))) / (n : ℝ) ^ 7) *
          P u := by field_simp [hn_pos.ne']

/-- Iterated `K`-step shift bounds for the large-`τ` regime of `Theorem 1.2`. -/
lemma distfuncchi_iterated_shifts
    {P k : ℝ → ℝ} (hP_pos : ∀ {τ : ℝ}, 0 < τ → 0 < P τ)
    {n K : ℕ} {c_k2 C_sh B_q τ₁ τ τ' lamN E_nt : ℝ}
    (hK_pos : 0 < (K : ℝ)) (hc_k2 : 0 < c_k2) (hC_sh : 0 < C_sh)
    (hτ₁_ge2 : 2 ≤ τ₁) (hτ1 : 1 ≤ τ) (hτ_gt : τ₁ < τ)
    (hτ'_eq : τ' = Real.exp lamN * τ)
    (hlamN_nn : 0 ≤ lamN) (hlamN_le_log2 : lamN ≤ Real.log 2)
    (hlamN_le : lamN ≤ B_q * ((logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ)))
    (hE_nt_eq : E_nt = (Nat.card Fq : ℝ) ^ τ * (logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ))
    (hE_nt_nn : 0 ≤ E_nt) (hE_nt_le1 : E_nt ≤ 1) (hK_ge : 2 * c_k2 * B_q ≤ (K : ℝ))
    (hqτ'_le : (Nat.card Fq : ℝ) ^ τ' ≤ 2 * (Nat.card Fq : ℝ) ^ τ)
    (hk_pos_hi : ∀ {w : ℝ}, τ₁ / 2 ≤ w → 0 < k w ∧ k w ≤ c_k2 * (Nat.card Fq : ℝ) ^ w)
    (hsh_lg : ∀ {w v : ℝ}, τ₁ / 2 ≤ w → 0 ≤ v → v ≤ (k w)⁻¹ →
      |P (Real.exp (-v) * w) - P w| ≤ C_sh * (v * k w) * P w) :
    P (Real.exp (-lamN) * τ) ≤ (1 + ((K : ℝ) * (1 + C_sh) ^ K * C_sh) * E_nt) * P τ ∧
    P τ ≤ (1 + ((K : ℝ) * (1 + C_sh) ^ K * C_sh) * E_nt) * P τ' := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real (Fq := Fq)
  have hτ'_ge : τ ≤ τ' := by
    rw [hτ'_eq]; exact le_mul_of_one_le_left (by linarith only [hτ1]) (Real.one_le_exp hlamN_nn)
  have hτ'_pos : 0 < τ' := by linarith only [hτ1, hτ'_ge]
  have hP_τ_pos : 0 < P τ := hP_pos (by linarith only [hτ1])
  have hP_τ'_pos : 0 < P τ' := hP_pos hτ'_pos
  set v : ℝ := lamN / (K : ℝ)
  set δ_step : ℝ := C_sh * E_nt
  have hv_nn : 0 ≤ v := div_nonneg hlamN_nn hK_pos.le
  have hδ_step_nn : 0 ≤ δ_step := mul_nonneg hC_sh.le hE_nt_nn
  have hδ_step_le : δ_step ≤ C_sh := mul_le_of_le_one_right hC_sh.le hE_nt_le1
  have hstep_gen : ∀ {w : ℝ}, τ₁ / 2 ≤ w → w ≤ τ' →
      P (Real.exp (-v) * w) ≤ (1 + δ_step) * P w := by
    intro w hw_lo hw_hi
    obtain ⟨hkw_pos, hkw_hi⟩ := hk_pos_hi hw_lo
    have hvw_le : v * k w ≤ E_nt := by
      have hqw : q ^ w ≤ 2 * q ^ τ :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hq2]) hw_hi).trans hqτ'_le
      calc v * k w
          ≤ (lamN / (K : ℝ)) * (c_k2 * (2 * q ^ τ)) := by
            gcongr; exact hkw_hi.trans (mul_le_mul_of_nonneg_left hqw hc_k2.le)
        _ ≤ (B_q * ((logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ)) / (K : ℝ)) *
              (c_k2 * (2 * q ^ τ)) := by gcongr
        _ = (2 * c_k2 * B_q / (K : ℝ)) * E_nt := by rw [hE_nt_eq]; ring
        _ ≤ 1 * E_nt := by gcongr; exact (div_le_one hK_pos).mpr hK_ge
        _ = E_nt := one_mul _
    have hv_le_inv : v ≤ (k w)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hkw_pos]; exact hvw_le.trans hE_nt_le1
    have hsh := (abs_le.mp (hsh_lg hw_lo hv_nn hv_le_inv)).2
    have hPw_pos : 0 < P w := hP_pos (by linarith only [hτ₁_ge2, hw_lo])
    have h1 : C_sh * (v * k w) * P w ≤ δ_step * P w := by
      dsimp only [δ_step]; gcongr
    linarith only [hsh, h1]
  have hpow_le : (1 + δ_step) ^ K ≤ 1 + ((K : ℝ) * (1 + C_sh) ^ K * C_sh) * E_nt := by
    calc (1 + δ_step) ^ K
        ≤ 1 + (K : ℝ) * (1 + C_sh) ^ K * δ_step :=
          one_add_pow_le_one_add_mul hδ_step_nn hδ_step_le
      _ = 1 + ((K : ℝ) * (1 + C_sh) ^ K * C_sh) * E_nt := by dsimp only [δ_step]; ring
  constructor
  · have hK_eq : Real.exp (-(K : ℝ) * v) * τ = Real.exp (-lamN) * τ := by
      dsimp only [v]; congr 2; field_simp [hK_pos.ne']
    rw [← hK_eq]
    refine (iterated_shift_le hδ_step_nn fun j hj => hstep_gen ?_ ?_).trans
      (mul_le_mul_of_nonneg_right hpow_le hP_τ_pos.le)
    · have hjv : (j : ℝ) * v ≤ Real.log 2 := by
        have hjK : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj.le
        calc (j : ℝ) * v ≤ (K : ℝ) * v := by gcongr
          _ = lamN := by dsimp only [v]; field_simp [hK_pos.ne']
          _ ≤ Real.log 2 := hlamN_le_log2
      have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(j : ℝ) * v) := by
        rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
        exact Real.exp_le_exp.mpr (by linarith only [hjv])
      calc τ₁ / 2 = (1 / 2 : ℝ) * τ₁ := by ring
        _ ≤ Real.exp (-(j : ℝ) * v) * τ :=
          mul_le_mul hexp_ge hτ_gt.le (by linarith only [hτ₁_ge2]) (Real.exp_pos _).le
    · have hexp_le1 : Real.exp (-(j : ℝ) * v) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have : 0 ≤ (j : ℝ) * v := mul_nonneg (Nat.cast_nonneg j) hv_nn
          linarith only [this])
      exact (mul_le_of_le_one_left (by linarith only [hτ1]) hexp_le1).trans hτ'_ge
  · have hK_eq : Real.exp (-(K : ℝ) * v) * τ' = τ := by
      rw [hτ'_eq]; dsimp only [v]; rw [← mul_assoc, ← Real.exp_add]
      have : -(K : ℝ) * (lamN / (K : ℝ)) + lamN = 0 := by
        field_simp [hK_pos.ne']; ring
      rw [this, Real.exp_zero, one_mul]
    rw [← hK_eq]
    refine (iterated_shift_le hδ_step_nn fun j hj => hstep_gen ?_ ?_).trans
      (mul_le_mul_of_nonneg_right hpow_le hP_τ'_pos.le)
    · have hjv : (j : ℝ) * v ≤ lamN := by
        have hjK : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj.le
        calc (j : ℝ) * v ≤ (K : ℝ) * v := by gcongr
          _ = lamN := by dsimp only [v]; field_simp [hK_pos.ne']
      have hge_τ : τ ≤ Real.exp (-(j : ℝ) * v) * τ' := by
        rw [hτ'_eq, ← mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_left (by linarith only [hτ1])
          (Real.one_le_exp (by linarith only [hjv]))
      linarith only [hτ_gt, hτ₁_ge2, hge_τ]
    · have hexp_le1 : Real.exp (-(j : ℝ) * v) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have : 0 ≤ (j : ℝ) * v := mul_nonneg (Nat.cast_nonneg j) hv_nn
          linarith only [this])
      exact mul_le_of_le_one_left hτ'_pos.le hexp_le1

end DistGenericHelpers

end Papers.arxiv_1804_09847
