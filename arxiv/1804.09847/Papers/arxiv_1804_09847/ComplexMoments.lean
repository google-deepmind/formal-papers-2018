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

public import Papers.arxiv_1804_09847.ComplexMomentsTrunc

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Complex Moments of $L(1, \chi_D)$: Truncation and Non-Square Bounds

Formalizes the truncation key lemma and non-square sum estimate from Section 3 of Lumley
(arXiv:1804.09847); the square-sum bridge (`Lemma 3.4`) and main moment theorems
(`Theorem 1.1`, `Corollaries 1.7, 1.9`) follow in `MomentsMain`.

1. **Key truncation approximation (`Lemma 3.1`)**: `keylemma` and `keylemma_nine`.
2. **Non-square sum estimate (`Section 3.1`)**: `S1Sum`, `S2Sum`,
   `smoothMonicsLe_sum_split_isSquare`, and `s2Sum_bound`.

## Source correspondence

* Section 3 (`Lemma 3.1`, `Eq. (3.8)`, `Eq. (3.9)`):
  `keylemma`, `keylemma_nine`, `S1Sum`, `S2Sum`, `smoothMonicsLe_sum_split_isSquare`, `s2Sum_bound`.

## Implementation notes

* Section 3.1 (`Lemma 2.4(1)`): the non-square error sum in $S_2$ uses the exact
  fixed-$f$ orthogonality bound from `PrelimAndGRH` rather than the unscaled uniform statement.
* Sections 3.1 truncation and non-square bounds are formalized unconditionally under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1804_09847

open Filter MeasureTheory Polynomial Complex
open scoped BigOperators Topology

/-! ### 1. Basic Helpers and `Lemma 3.1` -/

section KeyLemmaSection

private lemma card_fq_ge_five {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) : (5 : ℝ) ≤ (Nat.card Fq : ℝ) := by
  have h1 : 1 < Nat.card Fq := Finite.one_lt_card
  exact_mod_cast (by omega : 5 ≤ Nat.card Fq)

private lemma odd_card_fq {Fq : Type*} (hq : Nat.card Fq % 4 = 1) : ¬ 2 ∣ Nat.card Fq := by
  omega

private lemma three_halves_lt_log_card {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) : (3 / 2 : ℝ) < Real.log (Nat.card Fq : ℝ) := by
  have hq5 := card_fq_ge_five hq
  have hexp3 : Real.exp 3 < (Nat.card Fq : ℝ) ^ 2 := by
    have he := Real.exp_one_lt_d9
    calc Real.exp 3 = Real.exp ((3 : ℕ) * 1) := by norm_num
      _ = Real.exp 1 ^ 3 := Real.exp_nat_mul 1 3
      _ < (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ ≤ (Nat.card Fq : ℝ) ^ 2 := by nlinarith
  have hlog : 3 < Real.log ((Nat.card Fq : ℝ) ^ 2) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp3
  rw [Real.log_pow] at hlog; push_cast at hlog; linarith

private lemma exp_im_eq_zero_of_pos_of_norm_lt_pi {w : ℂ} {y : ℝ}
    (hexp : Complex.exp w = (y : ℂ)) (hw : ‖w‖ < Real.pi) : w.im = 0 := by
  have him : Real.exp w.re * Real.sin w.im = 0 := by
    have h := congrArg Complex.im hexp
    rwa [Complex.exp_im, Complex.ofReal_im] at h
  have hsin := (mul_eq_zero.mp him).resolve_left (Real.exp_pos w.re).ne'
  have habs := abs_lt.mp ((Complex.abs_im_le_norm w).trans_lt hw)
  exact (Real.sin_eq_zero_iff_of_lt_of_lt habs.1 habs.2).mp hsin

private lemma chiD_eval_isReal_and_norm_le {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]} (hDm : D.Monic) (P : Fq[X]) :
    dirichletEval (chiD Fq D) P = ((dirichletEval (chiD Fq D) P).re : ℂ) ∧
      |(dirichletEval (chiD Fq D) P).re| ≤ 1 := by
  classical
  have hval : dirichletEval (chiD Fq D) P = _ := quadDirichletChar_eval_of_monic hq hDm P
  rw [hval]; split_ifs <;> simp

private lemma dirichletL_cpow_eq_trunc_mul_exp {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : ¬ 2 ∣ Nat.card Fq) {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) {D : Fq[X]} (hD : D ∈ Hn Fq n)
    (hbd_pi : 16 * (n : ℝ) * ((Nat.card Fq : ℝ) ^ (-((M : ℝ) / 2)) / (M : ℝ)) < Real.pi)
    (z : ℂ) :
    ∃ u : ℂ,
      ‖u‖ ≤ 16 * (n : ℝ) * ((Nat.card Fq : ℝ) ^ (-((M : ℝ) / 2)) / (M : ℝ)) ∧
      (L1ChiD Fq D) ^ z = Complex.exp (z * u) * ∑' f : {f : Fq[X] // IsSmoothMonic M f},
        dirichletEval (chiD Fq D) f.1 * divPowPoly z f.1 / (polyNorm f.1 : ℂ) := by
  classical
  obtain ⟨hDm, hDs, hDdeg⟩ := (mem_Hn (Fq := Fq)).mp hD
  have hchi_ne : chiD Fq D ≠ 1 := quadDirichletChar_ne_one_of_squarefree hq hDs (by omega)
  obtain ⟨w, hw_exp, hw_bd⟩ := dirichletL_truncation_edge (Fq := Fq) (F := D) (by omega) hchi_ne
    (s := 1) rfl hM
  let truncSet := (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree Fq)
  have hLpos := L1ChiD_real_and_pos hq hn hD
  have hPfac : ∀ P ∈ truncSet, 0 < 1 - (dirichletEval (chiD Fq D) P).re / (polyNorm P : ℝ) := by
    intro P hP
    obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp hP
    have hdegP := ((mem_monicIrredPolysOfNatDegree d).mp hPd).2.2
    have hd1 := (Finset.mem_Icc.mp hd).1
    have hP2 : (2 : ℝ) ≤ (polyNorm P : ℝ) := by
      exact_mod_cast two_le_polyNorm_of_natDegree_pos (by omega)
    have hdiv : |(dirichletEval (chiD Fq D) P).re / (polyNorm P : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < (polyNorm P : ℝ))]
      exact div_le_div₀ zero_le_one (chiD_eval_isReal_and_norm_le hq hDm P).2 (by norm_num) hP2
    linarith [(abs_le.mp hdiv).2]
  let PprodR : ℝ :=
    ∏ P ∈ truncSet, (1 - (dirichletEval (chiD Fq D) P).re / (polyNorm P : ℝ))
  have hPprodR_pos : 0 < PprodR := Finset.prod_pos hPfac
  have hPprod_eq :
      ∏ P ∈ truncSet, (1 - dirichletEval (chiD Fq D) P / (polyNorm P : ℂ) ^ (1 : ℂ)) =
        (PprodR : ℂ) := by
    dsimp only [PprodR]; rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [Complex.cpow_one]; nth_rw 1 [(chiD_eval_isReal_and_norm_le hq hDm P).1]; push_cast; rfl
  rw [show dirichletL (chiD Fq D) 1 = L1ChiD Fq D from rfl, hLpos.1, hPprod_eq,
    ← Complex.ofReal_mul] at hw_exp
  have hw_im : w.im = 0 := exp_im_eq_zero_of_pos_of_norm_lt_pi hw_exp
    (hw_bd.trans_lt (by rw [hDdeg]; exact hbd_pi))
  have hw_real : w = (w.re : ℂ) := Complex.ext rfl hw_im
  have hexp_re : Real.exp w.re = L1ChiDReal Fq D * PprodR :=
    Complex.ofReal_injective (by rw [Complex.ofReal_exp, ← hw_real, hw_exp])
  have hlog_eq : Real.log (L1ChiDReal Fq D) = w.re - ∑ P ∈ truncSet,
      Real.log (1 - (dirichletEval (chiD Fq D) P).re / (polyNorm P : ℝ)) := by
    have h1 : w.re = Real.log (L1ChiDReal Fq D * PprodR) := by rw [← hexp_re, Real.log_exp]
    rw [Real.log_mul hLpos.2.ne' hPprodR_pos.ne',
      Real.log_prod (fun P hP => (hPfac P hP).ne')] at h1
    linarith
  have hLcpow : (L1ChiD Fq D) ^ z = Complex.exp (z * w) *
      ∏ P ∈ truncSet, (1 - dirichletEval (chiD Fq D) P / (polyNorm P : ℂ)) ^ (-z) := by
    rw [hLpos.1, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hLpos.2.ne'),
      ← Complex.ofReal_log hLpos.2.le, hlog_eq]
    have hmul : ((w.re - ∑ P ∈ truncSet,
          Real.log (1 - (dirichletEval (chiD Fq D) P).re / (polyNorm P : ℝ)) : ℝ) : ℂ) * z =
        z * w + ∑ P ∈ truncSet, -z *
          (Real.log (1 - (dirichletEval (chiD Fq D) P).re / (polyNorm P : ℝ)) : ℂ) := by
      nth_rw 2 [hw_real]; push_cast
      rw [sub_mul, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; · ring
      · exact Finset.sum_congr rfl fun P _ => by ring
    rw [hmul, Complex.exp_add, Complex.exp_sum]
    refine congrArg (Complex.exp (z * w) * ·) (Finset.prod_congr rfl fun P hP => ?_)
    have hpos := hPfac P hP
    have hPeq : 1 - dirichletEval (chiD Fq D) P / (polyNorm P : ℂ) =
        ((1 - (dirichletEval (chiD Fq D) P).re / (polyNorm P : ℝ) : ℝ) : ℂ) := by
      nth_rw 1 [(chiD_eval_isReal_and_norm_le hq hDm P).1]; push_cast; rfl
    rw [hPeq, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.ofReal_log hpos.le]
    congr 1; ring
  rw [hLcpow, prod_trunc_dirichlet_cpow_eq_tsum hDm.ne_zero (chiD Fq D) M z]
  exact ⟨w, hw_bd.trans_eq (by rw [hDdeg]), rfl⟩

private lemma rpow_sq_log_le_mul_pow {q : ℝ} (hq : 2 ≤ q) {δ c : ℝ} (hδ : 0 < δ) (_hc : 0 ≤ c) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → c * L ^ 2 ≤ δ * q ^ L := by
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  refine ⟨max 1 (6 * c / (δ * Real.log q ^ 3)), le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hpow := Real.pow_div_factorial_le_exp (L * Real.log q)
    (mul_nonneg (by linarith : 0 ≤ L) hlq.le) 3
  have hpow' : (L * Real.log q) ^ 3 / 6 ≤ q ^ L := by
    have hfac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
    rw [← hfac, Real.rpow_def_of_pos (by linarith), mul_comm (Real.log q) L]; exact hpow
  have hmul : 6 * c ≤ δ * Real.log q ^ 3 * L :=
    (div_le_iff₀' (by positivity)).mp ((le_max_right _ _).trans hL)
  have h1 : 6 * (c * L ^ 2) ≤ δ * (L * Real.log q) ^ 3 := by
    calc 6 * (c * L ^ 2) = (6 * c) * L ^ 2 := by ring
      _ ≤ (δ * Real.log q ^ 3 * L) * L ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
      _ = δ * (L * Real.log q) ^ 3 := by ring
  linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num)).mp hpow') hδ.le]

private lemma threshold_of_logQ_ge (Fq : Type*) [Field Fq] [Finite Fq] (L₀ : ℝ) :
    ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → L₀ ≤ logQ Fq n := by
  have hq2 := two_le_card_fq_real (Fq := Fq)
  have hlq : 0 < Real.log (Nat.card Fq : ℝ) := Real.log_pos (by linarith)
  refine ⟨max (Nat.card Fq + 2) (Nat.ceil (Real.exp (L₀ * Real.log (Nat.card Fq : ℝ)))),
    le_max_left _ _, fun n hn => ?_⟩
  have hn_exp : Real.exp (L₀ * Real.log (Nat.card Fq : ℝ)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  rw [logQ_def, le_div_iff₀ hlq, ← Real.log_exp (L₀ * Real.log (Nat.card Fq : ℝ))]
  exact Real.log_le_log (Real.exp_pos _) hn_exp

private lemma logQ_exp_neg_tail_mul_pow_le {Fq : Type*} [Field Fq] [Finite Fq]
    {δ b : ℝ} (hδ : 0 < δ) (hb : 0 ≤ b) :
    ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (n : ℝ) ^ b * Real.exp (-δ * ((n : ℝ) / logQ Fq n)) ≤ 1 := by
  have hq2 := two_le_card_fq_real (Fq := Fq)
  have hlq : 0 < Real.log (Nat.card Fq : ℝ) := Real.log_pos (by linarith)
  obtain ⟨L₀, _, hL⟩ := rpow_sq_log_le_mul_pow hq2 hδ (mul_nonneg hb hlq.le)
  obtain ⟨n₀, hn₀_card, hn₀⟩ := threshold_of_logQ_ge Fq L₀
  refine ⟨n₀, hn₀_card, fun n hn => ?_⟩
  have hL_pos : 0 < logQ Fq n := by
    have := (one_lt_logQ_of_card_lt (Fq := Fq) (n := n) (by omega)).1; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hqL : (Nat.card Fq : ℝ) ^ logQ Fq n = (n : ℝ) := by
    rw [Real.rpow_def_of_pos (by linarith), logQ_def, mul_div_cancel₀ _ hlq.ne',
      Real.exp_log hn_pos]
  have hquad := hL (logQ Fq n) (hn₀ n hn)
  rw [hqL] at hquad
  have hexp_le : b * Real.log (n : ℝ) ≤ δ * ((n : ℝ) / logQ Fq n) := by
    have h1 := (div_le_div_iff_of_pos_right hL_pos).mpr hquad
    have hlhs : b * Real.log (Nat.card Fq : ℝ) * logQ Fq n ^ 2 / logQ Fq n =
        b * Real.log (n : ℝ) := by
      rw [logQ_def]; field_simp [hL_pos.ne', hlq.ne']
    rwa [hlhs, mul_div_assoc] at h1
  rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add, Real.exp_le_one_iff]
  linarith

private lemma keylemma_exp_error_bound {Fq : Type*} [Field Fq] [Finite Fq] {A : ℝ} (hA : 4 < A) :
    ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∀ {n : ℕ}, n₀ ≤ n →
      let M : ℕ := Nat.floor (A * logQ Fq n)
      ∀ {z : ℂ}, ‖z‖ ≤ (n : ℝ) / (9 * A * logQ Fq n * Real.log (logQ Fq n)) →
        1 ≤ M ∧ 16 * (n : ℝ) * ((Nat.card Fq : ℝ) ^ (-((M : ℝ) / 2)) / (M : ℝ)) < Real.pi ∧
        ‖z‖ * (16 * (n : ℝ) * ((Nat.card Fq : ℝ) ^ (-((M : ℝ) / 2)) / (M : ℝ))) ≤
          min (1 / 2) ((n : ℝ) ^ (-(A / 2 - 2))) := by
  have hA0 : 0 < A := by linarith
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 := two_le_card_fq_real (Fq := Fq)
  have hq_pos : 0 < q := by linarith
  let L_thr : ℝ := max ((16 * Real.sqrt q + 2) / A) (Real.exp 1)
  obtain ⟨n₁, hn₁_card, hn₁⟩ := threshold_of_logQ_ge Fq L_thr
  refine ⟨max n₁ (Nat.ceil ((2 : ℝ) ^ (1 / (A / 2 - 2))) + 1), by omega, fun {n} hn {z} hz => ?_⟩
  set M : ℕ := Nat.floor (A * logQ Fq n)
  have hL_ge : L_thr ≤ logQ Fq n := hn₁ n ((le_max_left _ _).trans hn)
  have hAM_ge : 16 * Real.sqrt q + 2 ≤ A * logQ Fq n :=
    ((div_le_iff₀ hA0).mp ((le_max_left _ _).trans hL_ge)).trans_eq (mul_comm _ _)
  have hM_ge_sq : 16 * Real.sqrt q + 1 < (M : ℝ) := by
    linarith [Nat.lt_floor_add_one (A * logQ Fq n)]
  have hM1 : 1 ≤ M := by exact_mod_cast (by linarith [Real.sqrt_nonneg q] : (1 : ℝ) < (M : ℝ)).le
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hllog_ge : 1 ≤ Real.log (logQ Fq n) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hL_ge)
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hqL : q ^ logQ Fq n = (n : ℝ) := by
    rw [Real.rpow_def_of_pos hq_pos, logQ_def, mul_div_cancel₀ _ hlq.ne', Real.exp_log hn_pos]
  have hqM : q ^ (-((M : ℝ) / 2)) ≤ Real.sqrt q * (n : ℝ) ^ (-(A / 2)) := by
    calc q ^ (-((M : ℝ) / 2))
        ≤ q ^ (1 / 2 - (A / 2) * logQ Fq n) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by linarith [Nat.lt_floor_add_one (A * logQ Fq n)])
      _ = Real.sqrt q * (q ^ logQ Fq n) ^ (-(A / 2)) := by
          rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.sqrt_eq_rpow,
            show -(A / 2 * logQ Fq n) = logQ Fq n * (-(A / 2)) by ring, Real.rpow_mul hq_pos.le]
      _ = Real.sqrt q * (n : ℝ) ^ (-(A / 2)) := by rw [hqL]
  have hpow1 : (n : ℝ) * (n : ℝ) ^ (-(A / 2)) = (n : ℝ) ^ (-(A / 2 - 1)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hu_le : 16 * (n : ℝ) * (q ^ (-((M : ℝ) / 2)) / (M : ℝ)) ≤
      16 * Real.sqrt q / (M : ℝ) * (n : ℝ) ^ (-(A / 2 - 1)) := by
    calc 16 * (n : ℝ) * (q ^ (-((M : ℝ) / 2)) / (M : ℝ))
        ≤ 16 * (n : ℝ) * (Real.sqrt q * (n : ℝ) ^ (-(A / 2)) / (M : ℝ)) := by gcongr
      _ = 16 * Real.sqrt q / (M : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-(A / 2))) := by ring
      _ = 16 * Real.sqrt q / (M : ℝ) * (n : ℝ) ^ (-(A / 2 - 1)) := by rw [hpow1]
  have hcoeff_M : 16 * Real.sqrt q / (M : ℝ) ≤ 1 := by rw [div_le_one hM_pos]; linarith
  have hprod_le : ‖z‖ * (16 * (n : ℝ) * (q ^ (-((M : ℝ) / 2)) / (M : ℝ))) ≤
      (n : ℝ) ^ (-(A / 2 - 2)) := by
    have hL_pos : 0 < logQ Fq n := by linarith [Real.exp_pos 1, (le_max_right _ _).trans hL_ge]
    have hcoeff : 16 * Real.sqrt q / (9 * A * logQ Fq n * Real.log (logQ Fq n)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h16 : 16 * Real.sqrt q ≤ 9 * A * logQ Fq n := by
        have hM_leA : (M : ℝ) ≤ A * logQ Fq n := Nat.floor_le (by positivity)
        linarith
      exact h16.trans (le_mul_of_one_le_right (by positivity) hllog_ge)
    have hpow2 : (n : ℝ) * (n : ℝ) ^ (-(A / 2 - 1)) = (n : ℝ) ^ (-(A / 2 - 2)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hhu : 16 * Real.sqrt q / (M : ℝ) * (n : ℝ) ^ (-(A / 2 - 1)) ≤
        16 * Real.sqrt q * (n : ℝ) ^ (-(A / 2 - 1)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact div_le_self (by positivity) hM1r
    calc ‖z‖ * (16 * (n : ℝ) * (q ^ (-((M : ℝ) / 2)) / (M : ℝ)))
        ≤ ((n : ℝ) / (9 * A * logQ Fq n * Real.log (logQ Fq n))) *
            (16 * Real.sqrt q * (n : ℝ) ^ (-(A / 2 - 1))) :=
          mul_le_mul hz (hu_le.trans hhu) (by positivity) (by positivity)
      _ = (16 * Real.sqrt q / (9 * A * logQ Fq n * Real.log (logQ Fq n))) *
            ((n : ℝ) * (n : ℝ) ^ (-(A / 2 - 1))) := by ring
      _ ≤ 1 * (n : ℝ) ^ (-(A / 2 - 2)) := by rw [hpow2]; gcongr
      _ = _ := one_mul _
  have hnB_le : (n : ℝ) ^ (-(A / 2 - 2)) ≤ 1 / 2 := by
    have hn_ge2 : (2 : ℝ) ^ (1 / (A / 2 - 2)) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans <| by
        exact_mod_cast le_trans (Nat.le_succ _) ((le_max_right _ _).trans hn)
    have hpow_ge : (2 : ℝ) ≤ (n : ℝ) ^ (A / 2 - 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hn_ge2 (show 0 ≤ A / 2 - 2 by linarith)
      rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one] at h1
    rw [Real.rpow_neg hn_pos.le, inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  have hpi : 16 * (n : ℝ) * (q ^ (-((M : ℝ) / 2)) / (M : ℝ)) < Real.pi := by
    have hn1_le : (n : ℝ) ^ (-(A / 2 - 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    calc 16 * (n : ℝ) * (q ^ (-((M : ℝ) / 2)) / (M : ℝ))
        ≤ (16 * Real.sqrt q / (M : ℝ)) * (n : ℝ) ^ (-(A / 2 - 1)) := hu_le
      _ ≤ 1 * 1 := mul_le_mul hcoeff_M hn1_le (by positivity) zero_le_one
      _ < Real.pi := by linarith [Real.pi_gt_three]
  exact ⟨hM1, hpi, le_min (hprod_le.trans hnB_le) hprod_le⟩

private lemma keylemma_grh_lower_bound (Fq : Type*) [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) {A : ℝ} (hA : 4 < A) :
    ∃ n_L : ℕ, Nat.card Fq + 2 ≤ n_L ∧ ∀ {n : ℕ}, n_L ≤ n →
      ∀ {D : Fq[X]}, D ∈ Hn Fq n → ∀ {z : ℂ},
        ‖z‖ ≤ (n : ℝ) / (9 * A * logQ Fq n * Real.log (logQ Fq n)) →
        Real.exp (-(5 / (36 * A)) * ((n : ℝ) / logQ Fq n)) ≤ ‖(L1ChiD Fq D) ^ z‖ := by
  have hodd := odd_card_fq hq
  have hA0 : 0 < A := by linarith
  obtain ⟨C_grh, hC_grh, h_grh⟩ := dirichletL_re_one_bounds Fq
  have hζ_pos : 0 < zetaPolyAtTwo Fq := zero_lt_one.trans (one_lt_zetaPolyAtTwo Fq)
  let c_lo : ℝ := zetaPolyAtTwo Fq / (2 * Real.exp Real.eulerMascheroniConstant)
  have hc_lo_pos : 0 < c_lo := by positivity
  let A_grh : ℝ := max (1 + 2 * Real.exp Real.eulerMascheroniConstant + C_grh) ((1 + C_grh) / c_lo)
  have hA_grh1 : 1 ≤ A_grh := le_trans (by
    have := Real.exp_pos Real.eulerMascheroniConstant; linarith) (le_max_left _ _)
  let K_L : ℝ := Real.log A_grh
  obtain ⟨n_L₁, _, hn_L₁⟩ := threshold_of_logQ_ge Fq (Real.exp (4 * K_L))
  refine ⟨max n_L₁ (Nat.card Fq + 2), by omega, fun {n} hn {D} hD {z} hz => ?_⟩
  obtain ⟨hlogQ_gt1, hllogQ_pos⟩ := one_lt_logQ_of_card_lt (Fq := Fq) (by omega : Nat.card Fq < n)
  obtain ⟨_, hDs, hDdeg⟩ := (mem_Hn (Fq := Fq)).mp hD
  have hgrh := h_grh (F := D) (by omega)
    (quadDirichletChar_ne_one_of_squarefree hodd hDs (by omega)) (s := 1) rfl
  have hL_real := L1ChiD_real_and_pos hodd (by omega : 1 ≤ n) hD
  have hnorm_L1 : ‖dirichletL (chiD Fq D) 1‖ = L1ChiDReal Fq D := by
    change ‖L1ChiD Fq D‖ = _; rw [hL_real.1, Complex.norm_real, Real.norm_of_nonneg hL_real.2.le]
  rw [hDdeg, hnorm_L1] at hgrh
  have hL_lo : (A_grh * logQ Fq n)⁻¹ ≤ L1ChiDReal Fq D := by
    have hden : logQ Fq n + C_grh ≤ (1 + C_grh) * logQ Fq n := by nlinarith
    have hc_le : (1 + C_grh) / c_lo ≤ A_grh := le_max_right _ _
    have h1 : (A_grh * logQ Fq n)⁻¹ ≤ c_lo / ((1 + C_grh) * logQ Fq n) := by
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1 * ((1 + C_grh) * logQ Fq n) = ((1 + C_grh) / c_lo) * (c_lo * logQ Fq n) := by
            field_simp [hc_lo_pos.ne']
        _ ≤ A_grh * (c_lo * logQ Fq n) := by gcongr
        _ = c_lo * (A_grh * logQ Fq n) := by ring
    exact h1.trans ((div_le_div_of_nonneg_left hc_lo_pos.le (by positivity) hden).trans hgrh.1)
  have hL_up : L1ChiDReal Fq D ≤ A_grh * logQ Fq n := by
    have h1 : 2 * Real.exp Real.eulerMascheroniConstant * logQ Fq n + C_grh ≤
        (1 + 2 * Real.exp Real.eulerMascheroniConstant + C_grh) * logQ Fq n := by nlinarith
    exact hgrh.2.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
  have hlogL_abs : |Real.log (L1ChiDReal Fq D)| ≤ K_L + Real.log (logQ Fq n) := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · rw [← Real.log_mul (by positivity) (by linarith), ← Real.log_inv]
      exact Real.log_le_log (inv_pos.mpr (by positivity)) hL_lo
    · rw [← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log hL_real.2 hL_up
  have h4KL : 4 * K_L ≤ Real.log (logQ Fq n) := by
    simpa [Real.log_exp] using
      Real.log_le_log (Real.exp_pos _) (hn_L₁ n ((le_max_left _ _).trans hn))
  have hz_logL : ‖z‖ * |Real.log (L1ChiDReal Fq D)| ≤ (5 / (36 * A)) * ((n : ℝ) / logQ Fq n) := by
    calc ‖z‖ * |Real.log (L1ChiDReal Fq D)|
        ≤ ((n : ℝ) / (9 * A * logQ Fq n * Real.log (logQ Fq n))) *
            ((5 / 4 : ℝ) * Real.log (logQ Fq n)) :=
          mul_le_mul hz (by linarith) (abs_nonneg _) (by positivity)
      _ = (5 / (36 * A)) * ((n : ℝ) / logQ Fq n) := by
          field_simp [hllogQ_pos.ne', hA0.ne', (show logQ Fq n ≠ 0 by linarith)]; ring
  rw [hL_real.1, Complex.norm_cpow_eq_rpow_re_of_pos hL_real.2, Real.rpow_def_of_pos hL_real.2]
  refine Real.exp_le_exp.mpr ?_
  have h1 : |z.re * Real.log (L1ChiDReal Fq D)| ≤ ‖z‖ * |Real.log (L1ChiDReal Fq D)| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (abs_nonneg _)
  linarith [neg_abs_le (z.re * Real.log (L1ChiDReal Fq D))]

/-- Strengthened `Lemma 3.1` with denominator constant `9 * A` (giving slack for
`Corollary 1.7` and `Corollary 1.9` at `n = 2 * g + 1` and `n = 2 * g + 2`). -/
theorem keylemma_nine (Fq : Type*) [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) {A : ℝ} (hA : 4 < A) :
    ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      let M : ℕ := Nat.floor (A * logQ Fq n)
      ∀ {D : Fq[X]}, D ∈ Hn Fq n → ∀ {z : ℂ},
        ‖z‖ ≤ (n : ℝ) / (9 * A * logQ Fq n * Real.log (logQ Fq n)) →
        ∃ E : ℂ, ‖E‖ ≤ C / (n : ℝ) ^ (A / 2 - 2) ∧
          (L1ChiD Fq D) ^ z = (1 + E) *
            ∑ f ∈ smoothMonicsLe Fq M (n / 3),
              dirichletEval (chiD Fq D) f * divPowPoly z f / (polyNorm f : ℂ) := by
  classical
  have hodd := odd_card_fq hq
  have hA0 : 0 < A := by linarith
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 := two_le_card_fq_real (Fq := Fq)
  have hlq_32 := three_halves_lt_log_card hq
  obtain ⟨n_exp, _, h_exp⟩ := keylemma_exp_error_bound (Fq := Fq) hA
  obtain ⟨C_tail, hC_tail, h_tail⟩ := smooth_tail_norm_le Fq hA
  obtain ⟨n_L, _, hn_L⟩ := keylemma_grh_lower_bound Fq hq hA
  let δ_gap : ℝ := 1 / (36 * A)
  obtain ⟨n_B, _, hn_B⟩ := logQ_exp_neg_tail_mul_pow_le (Fq := Fq)
    (δ := δ_gap) (b := A / 2 - 2) (by positivity) (by linarith)
  obtain ⟨n_q, _, hn_q⟩ := logQ_exp_neg_tail_mul_pow_le (Fq := Fq)
    (δ := δ_gap) (b := 1) (by positivity) zero_le_one
  let n₀ : ℕ := max (max n_exp n_L) (max (max n_B n_q) (Nat.ceil (4 * C_tail) + 1))
  let C : ℝ := 2 + 8 * C_tail
  refine ⟨n₀, by omega, C, by positivity, fun {n} hn {D} hD {z} hz => ?_⟩
  set M : ℕ := Nat.floor (A * logQ Fq n)
  have hn_gt : Nat.card Fq < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hM1, hpi, hzu⟩ := h_exp ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) hz
  obtain ⟨u, hu_bd, hL_eq⟩ := dirichletL_cpow_eq_trunc_mul_exp hodd (by omega) hM1 hD hpi z
  let S_trunc : ℂ := ∑ f ∈ smoothMonicsLe Fq M (n / 3),
    dirichletEval (chiD Fq D) f * divPowPoly z f / (polyNorm f : ℂ)
  let S_all : ℂ := ∑' f : {f : Fq[X] // IsSmoothMonic M f},
    dirichletEval (chiD Fq D) f.1 * divPowPoly z f.1 / (polyNorm f.1 : ℂ)
  let T_tail : ℂ := S_all - S_trunc
  have hS_split : S_all = S_trunc + T_tail := by simp [T_tail]
  obtain ⟨hDm, _, _⟩ := (mem_Hn (Fq := Fq)).mp hD
  have hT_bd : ‖T_tail‖ ≤ C_tail * Real.exp (-(Real.log q / (9 * A)) * ((n : ℝ) / logQ Fq n)) := by
    have hstep := norm_tsum_smooth_sub_sum_le_of_norm_le M (n / 3) z
      (fun f => dirichletEval (chiD Fq D) f * divPowPoly z f / (polyNorm f : ℂ)) fun {f} _ => by
        rw [norm_div, norm_mul, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_left (norm_nonneg _) (norm_dirichletEval_le_one hDm.ne_zero _ f))
          (Nat.cast_nonneg _)
    have hqpow : (q ^ n) ^ (-1 / (9 * A * logQ Fq n)) =
        Real.exp (-(Real.log q / (9 * A)) * ((n : ℝ) / logQ Fq n)) := by
      rw [← Real.rpow_natCast q n, ← Real.rpow_mul (by linarith),
        Real.rpow_def_of_pos (by linarith)]
      congr 1; ring
    exact hstep.trans ((h_tail hn_gt hz).trans_eq (by rw [hqpow]))
  have hL_cpow_lo := hn_L ((le_max_right _ _).trans ((le_max_left _ _).trans hn)) hD hz
  have hT_div_L : ‖T_tail‖ / ‖(L1ChiD Fq D) ^ z‖ ≤
      C_tail * Real.exp (-δ_gap * ((n : ℝ) / logQ Fq n)) := by
    have hexp_gap : -(Real.log q / (9 * A)) + 5 / (36 * A) ≤ -δ_gap := by
      dsimp only [δ_gap]
      rw [show -(Real.log q / (9 * A)) + 5 / (36 * A) = (-4 * Real.log q + 5) / (36 * A) by
            field_simp [hA0.ne']; ring, show -(1 / (36 * A)) = (-1) / (36 * A) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc ‖T_tail‖ / ‖(L1ChiD Fq D) ^ z‖
        ≤ (C_tail * Real.exp (-(Real.log q / (9 * A)) * ((n : ℝ) / logQ Fq n))) /
            Real.exp (-(5 / (36 * A)) * ((n : ℝ) / logQ Fq n)) :=
          div_le_div₀ (by positivity) hT_bd (Real.exp_pos _) hL_cpow_lo
      _ = C_tail * Real.exp ((-(Real.log q / (9 * A)) + 5 / (36 * A)) * ((n : ℝ) / logQ Fq n)) := by
          rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
      _ ≤ C_tail * Real.exp (-δ_gap * ((n : ℝ) / logQ Fq n)) := by
          have hL_pos : 0 < logQ Fq n := by linarith [(one_lt_logQ_of_card_lt hn_gt).1]
          have hnn : 0 ≤ (n : ℝ) / logQ Fq n := div_nonneg (Nat.cast_nonneg _) hL_pos.le
          gcongr
  have hnB_step := hn_B n ((le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans hn)))
  have hnq_step := hn_q n ((le_max_right _ _).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans hn)))
  have hexp_B : Real.exp (-δ_gap * ((n : ℝ) / logQ Fq n)) ≤ (n : ℝ) ^ (-(A / 2 - 2)) := by
    rw [Real.rpow_neg hn_pos.le, ← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact hnB_step
  have hL_pos_n : 0 < ‖(L1ChiD Fq D) ^ z‖ := (Real.exp_pos _).trans_le hL_cpow_lo
  have hT_quarter : ‖T_tail‖ ≤ (1 / 4 : ℝ) * ‖(L1ChiD Fq D) ^ z‖ := by
    have hn_ge_C : 4 * C_tail ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega : Nat.ceil (4 * C_tail) ≤ n))
    have h1 : (n : ℝ) * Real.exp (-δ_gap * ((n : ℝ) / logQ Fq n)) ≤ 1 := by
      simpa [Real.rpow_one] using hnq_step
    have hexp_14 : C_tail * Real.exp (-δ_gap * ((n : ℝ) / logQ Fq n)) ≤ 1 / 4 :=
      calc C_tail * Real.exp (-δ_gap * ((n : ℝ) / logQ Fq n))
          ≤ ((n : ℝ) / 4) * Real.exp (-δ_gap * ((n : ℝ) / logQ Fq n)) := by gcongr; linarith
        _ = ((n : ℝ) * Real.exp (-δ_gap * ((n : ℝ) / logQ Fq n))) / 4 := by ring
        _ ≤ 1 / 4 := by gcongr
    exact (div_le_iff₀ hL_pos_n).mp (hT_div_L.trans hexp_14)
  have hzu_bd : ‖z * u‖ ≤ min (1 / 2) ((n : ℝ) ^ (-(A / 2 - 2))) :=
    (norm_mul z u).le.trans ((mul_le_mul_of_nonneg_left hu_bd (norm_nonneg z)).trans hzu)
  have hzu_half : ‖z * u‖ ≤ 1 / 2 := hzu_bd.trans (min_le_left _ _)
  have hexp_inv_ge : (1 / 2 : ℝ) ≤ ‖Complex.exp (-(z * u))‖ := by
    rw [Complex.norm_exp]
    have hre_ge : -(1 / 2 : ℝ) ≤ (-(z * u)).re := by
      have h1 : |(-(z * u)).re| ≤ 1 / 2 :=
        (Complex.abs_re_le_norm _).trans (by rwa [norm_neg])
      linarith [neg_abs_le (-(z * u)).re]
    have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
        rw [show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num, ← Real.exp_nat_mul]
        norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
      have hlt2 : Real.exp (1 / 2 : ℝ) < 2 := by
        by_contra! hge
        linarith [pow_le_pow_left₀ zero_le_two hge 2]
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
    exact hexp_half.trans (Real.exp_le_exp.mpr hre_ge)
  have hS_norm_ge : (1 / 4 : ℝ) * ‖(L1ChiD Fq D) ^ z‖ ≤ ‖S_trunc‖ := by
    have hS_eq : S_trunc = Complex.exp (-(z * u)) * (L1ChiD Fq D) ^ z - T_tail := by
      rw [hL_eq, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
      change S_trunc = S_all - T_tail; rw [hS_split, add_sub_cancel_right]
    have htri := norm_sub_norm_le (Complex.exp (-(z * u)) * (L1ChiD Fq D) ^ z) T_tail
    rw [← hS_eq, norm_mul] at htri
    linarith [mul_le_mul_of_nonneg_right hexp_inv_ge (norm_nonneg ((L1ChiD Fq D) ^ z))]
  have hS_ne : S_trunc ≠ 0 := norm_pos_iff.mp (by linarith)
  let E : ℂ := (L1ChiD Fq D) ^ z / S_trunc - 1
  refine ⟨E, ?_, by dsimp only [E]; field_simp [hS_ne]; ring⟩
  have hE_eq : E = (Complex.exp (z * u) - 1) + Complex.exp (z * u) * (T_tail / S_trunc) := by
    dsimp only [E]; rw [hL_eq]; change Complex.exp (z * u) * S_all / S_trunc - 1 = _
    rw [hS_split]; field_simp [hS_ne]; ring
  have he1 : ‖Complex.exp (z * u) - 1‖ ≤ 2 * (n : ℝ) ^ (-(A / 2 - 2)) :=
    (Complex.norm_exp_sub_one_le (hzu_half.trans (by norm_num))).trans
      (mul_le_mul_of_nonneg_left (hzu_bd.trans (min_le_right _ _)) (by norm_num))
  have hexp_zu : ‖Complex.exp (z * u)‖ ≤ 2 := by
    rw [Complex.norm_exp]
    have hre_le : (z * u).re ≤ 1 / 2 := by
      have h1 := (Complex.abs_re_le_norm (z * u)).trans hzu_half
      linarith [(abs_le.mp h1).2]
    have hexp_half2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
        rw [show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num, ← Real.exp_nat_mul]
        norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
      by_contra! hgt
      linarith [pow_le_pow_left₀ zero_le_two hgt.le 2]
    exact (Real.exp_le_exp.mpr hre_le).trans hexp_half2
  have hT_div_S : ‖T_tail / S_trunc‖ ≤ 4 * C_tail * (n : ℝ) ^ (-(A / 2 - 2)) := by
    rw [norm_div]
    calc ‖T_tail‖ / ‖S_trunc‖
        ≤ ‖T_tail‖ / ((1 / 4 : ℝ) * ‖(L1ChiD Fq D) ^ z‖) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hS_norm_ge
      _ = 4 * (‖T_tail‖ / ‖(L1ChiD Fq D) ^ z‖) := by ring
      _ ≤ 4 * (C_tail * Real.exp (-δ_gap * ((n : ℝ) / logQ Fq n))) := by gcongr
      _ ≤ 4 * (C_tail * (n : ℝ) ^ (-(A / 2 - 2))) := by gcongr
      _ = 4 * C_tail * (n : ℝ) ^ (-(A / 2 - 2)) := by ring
  calc ‖E‖ ≤ ‖Complex.exp (z * u) - 1‖ + ‖Complex.exp (z * u)‖ * ‖T_tail / S_trunc‖ := by
        rw [hE_eq, ← norm_mul]; exact norm_add_le _ _
    _ ≤ 2 * (n : ℝ) ^ (-(A / 2 - 2)) + 2 * (4 * C_tail * (n : ℝ) ^ (-(A / 2 - 2))) := by gcongr
    _ = C / (n : ℝ) ^ (A / 2 - 2) := by
        dsimp only [C]; rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]; ring

/-- **`Lemma 3.1`**: for `|Fq| % 4 = 1` and `A > 4`, for sufficiently large `n`,
every `D ∈ Hn Fq n`, and `‖z‖ ≤ n / (10 * A * log_q n * ln log_q n)`,
`L(1, χ_D)^z = (1 + E) * ∑_{|f| ≤ |D|^{1/3}, P|f ⇒ deg P ≤ M} χ_D(f) d_z(f) / |f|`
with `‖E‖ ≤ C / n^{A/2 - 2}`. -/
theorem keylemma (Fq : Type*) [Field Fq] [Finite Fq] (hq : Nat.card Fq % 4 = 1)
    {A : ℝ} (hA : 4 < A) :
    ∃ n₀ : ℕ, Nat.card Fq < n₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {D : Fq[X]}, D ∈ Hn Fq n →
      let M : ℕ := Nat.floor (A * logQ2 Fq (polyNorm D : ℝ))
      ∀ {z : ℂ}, ‖z‖ ≤ (n : ℝ) /
          (10 * A * logQ2 Fq (polyNorm D : ℝ) * Real.log (logQ2 Fq (polyNorm D : ℝ))) →
        ∃ E : ℂ, ‖E‖ ≤ C / (n : ℝ) ^ (A / 2 - 2) ∧
          (L1ChiD Fq D) ^ z = (1 + E) *
            ∑ f ∈ smoothMonicsLe Fq M (n / 3),
              dirichletEval (chiD Fq D) f * divPowPoly z f / (polyNorm f : ℂ) := by
  obtain ⟨n₀, hn₀, C, hC, hmain⟩ := keylemma_nine Fq hq hA
  refine ⟨n₀, by omega, C, hC, fun {n} hn {D} hD {z} hz => ?_⟩
  obtain ⟨hlogQ_gt1, hllogQ_pos⟩ := one_lt_logQ_of_card_lt (Fq := Fq) (by omega : Nat.card Fq < n)
  have hlog2 := logQ2_polyNorm_of_mem_Hn hD
  have hA0 : 0 < A := by linarith
  have hz9 : ‖z‖ ≤ (n : ℝ) / (9 * A * logQ Fq n * Real.log (logQ Fq n)) := by
    rw [hlog2] at hz
    exact hz.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
      (by linarith [show 0 < A * logQ Fq n * Real.log (logQ Fq n) by positivity]))
  simpa only [hlog2] using hmain hn hD hz9

end KeyLemmaSection

/-! ### 2. `S1Sum`, `S2Sum`, and the Non-Square Sum Estimate (Section 3.1) -/

section NonSquareSection

/-- Square-polynomial contribution `S_1` (`Eq. (3.8)`):
`∑_{f smooth, |f| ≤ q^{n/3}, IsSquare f} (d_z(f)/|f|) ∑_{D ∈ H_n} χ_D(f)`. -/
@[expose] noncomputable def S1Sum (Fq : Type*) [Field Fq] [Finite Fq] (n M : ℕ) (z : ℂ) : ℂ :=
  let _ := Classical.propDecidable
  ∑ f ∈ (smoothMonicsLe Fq M (n / 3)).filter (fun f => IsSquare f),
    divPowPoly z f / (polyNorm f : ℂ) * ∑ D ∈ Hn Fq n, dirichletEval (chiD Fq D) f

/-- Non-square-polynomial contribution `S_2` (`Eq. (3.9)`):
`∑_{f smooth, |f| ≤ q^{n/3}, ¬ IsSquare f} (d_z(f)/|f|) ∑_{D ∈ H_n} χ_D(f)`. -/
@[expose] noncomputable def S2Sum (Fq : Type*) [Field Fq] [Finite Fq] (n M : ℕ) (z : ℂ) : ℂ :=
  let _ := Classical.propDecidable
  ∑ f ∈ (smoothMonicsLe Fq M (n / 3)).filter (fun f => ¬ IsSquare f),
    divPowPoly z f / (polyNorm f : ℂ) * ∑ D ∈ Hn Fq n, dirichletEval (chiD Fq D) f

lemma smoothMonicsLe_sum_split_isSquare (Fq : Type*) [Field Fq] [Finite Fq] (n M : ℕ) (z : ℂ) :
    ∑ D ∈ Hn Fq n, ∑ f ∈ smoothMonicsLe Fq M (n / 3),
        dirichletEval (chiD Fq D) f * divPowPoly z f / (polyNorm f : ℂ) =
      S1Sum Fq n M z + S2Sum Fq n M z := by
  let _ := Classical.propDecidable
  rw [Finset.sum_comm]
  have hterm : ∀ f ∈ smoothMonicsLe Fq M (n / 3),
      ∑ D ∈ Hn Fq n, dirichletEval (chiD Fq D) f * divPowPoly z f / (polyNorm f : ℂ) =
        divPowPoly z f / (polyNorm f : ℂ) * ∑ D ∈ Hn Fq n, dirichletEval (chiD Fq D) f := by
    intro f _; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun D _ => by ring
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_filter_add_sum_filter_not (smoothMonicsLe Fq M (n / 3)) (fun f => IsSquare f)]
  dsimp only [S1Sum, S2Sum]

private lemma sum_monicIrredUpTo_rpow_neg_le (Fq : Type*) [Field Fq] [Finite Fq]
    {σ : ℝ} (hσ : 1 < σ) (M : ℕ) :
    ∑ P ∈ monicIrredUpTo Fq M, (polyNorm P.1 : ℝ) ^ (-σ) ≤
      (1 - (Nat.card Fq : ℝ) ^ (-(σ - 1)))⁻¹ := by
  classical
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 := two_le_card_fq_real (Fq := Fq)
  have hq0 : 0 < q := by linarith
  let r : ℝ := q ^ (-(σ - 1))
  have hr_lt : r < 1 := by
    dsimp only [r]; rw [Real.rpow_neg hq0.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
  rw [monicIrredUpTo_def, Finset.sum_biUnion
    (pairwiseDisjoint_monicIrredOfNatDegree.subset (Set.subset_univ _))]
  have hd_le : ∀ d ∈ Finset.Icc 1 M,
      ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ) ^ (-σ) ≤ r ^ d := fun d hd => by
    have hd1 := (Finset.mem_Icc.mp hd).1
    have hterm : ∀ P ∈ monicIrredOfNatDegree Fq d,
        (polyNorm P.1 : ℝ) ^ (-σ) = (q ^ d) ^ (-σ) := fun P hP => by
      rw [P.2.1.polyNorm, (mem_monicIrredOfNatDegree d).mp hP, Nat.cast_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_monicIrredOfNatDegree, nsmul_eq_mul]
    have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hpi : (piPoly Fq d : ℝ) ≤ q ^ d :=
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hd1r).trans
        (by simpa [q] using Nat.cast_le (α := ℝ).mpr (nat_mul_piPoly_le (F := Fq) hd1))
    calc (piPoly Fq d : ℝ) * (q ^ d) ^ (-σ)
        ≤ q ^ d * (q ^ d) ^ (-σ) := by gcongr
      _ = q ^ (d : ℝ) * q ^ ((d : ℝ) * (-σ)) := by
          rw [← Real.rpow_natCast q d, ← Real.rpow_mul hq0.le]
      _ = r ^ d := by
          dsimp only [r]
          rw [← Real.rpow_add hq0, ← Real.rpow_natCast (q ^ (-(σ - 1))) d, ← Real.rpow_mul hq0.le]
          congr 1; ring
  calc ∑ d ∈ Finset.Icc 1 M, ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ) ^ (-σ)
      ≤ ∑ d ∈ Finset.Icc 1 M, r ^ d := Finset.sum_le_sum hd_le
    _ ≤ ∑ d ∈ Finset.range (M + 1), r ^ d :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun d hd =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2))
          (fun _ _ _ => by positivity)
    _ ≤ ∑' d : ℕ, r ^ d := (summable_geometric_of_lt_one (by positivity) hr_lt).sum_le_tsum _
        (fun _ _ => by positivity)
    _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one (by positivity) hr_lt

private noncomputable def smoothDivConst (Fq : Type*) (σ : ℝ) : ℝ :=
  Real.exp ((1 - (Nat.card Fq : ℝ) ^ (-(σ - 1)))⁻¹ +
    4 * (1 - (Nat.card Fq : ℝ) ^ (-(2 * σ - 1)))⁻¹)

private lemma one_lt_smoothDivConst (Fq : Type*) [Field Fq] [Finite Fq]
    {σ : ℝ} (hσ : 1 < σ) : 1 < smoothDivConst Fq σ := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 := two_le_card_fq_real (Fq := Fq)
  have hq0 : 0 < q := by linarith
  have h1 : q ^ (-(σ - 1)) < 1 := by
    rw [Real.rpow_neg hq0.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
  have h2 : q ^ (-(2 * σ - 1)) < 1 := by
    rw [Real.rpow_neg hq0.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
  have h1p : 0 < (1 - q ^ (-(σ - 1)))⁻¹ := inv_pos.mpr (by linarith)
  have h2p : 0 < (1 - q ^ (-(2 * σ - 1)))⁻¹ := inv_pos.mpr (by linarith)
  exact Real.one_lt_exp_iff.mpr (add_pos h1p (mul_pos (by norm_num) h2p))

private lemma sum_smoothMonicsLe_div_rpow_le (Fq : Type*) [Field Fq] [Finite Fq]
    (M K : ℕ) {z : ℂ} {σ : ℝ} (hσ : 11 / 10 ≤ σ) :
    (∑ f ∈ smoothMonicsLe Fq M K, ‖divPowPoly z f‖ / (polyNorm f : ℝ) ^ σ) ≤
      (smoothDivConst Fq σ) ^ ‖z‖ := by
  classical
  have hσ1 : 1 < σ := by linarith
  have hσ2 : 1 / 2 ≤ σ := by linarith
  have h2σ : 1 < 2 * σ := by linarith
  set q : ℝ := (Nat.card Fq : ℝ); set κ : ℝ := ‖z‖
  let B : ℝ := (1 - q ^ (-(σ - 1)))⁻¹ + 4 * (1 - q ^ (-(2 * σ - 1)))⁻¹
  have hκ : 0 ≤ κ := norm_nonneg z
  obtain ⟨hmaj_sum, hmaj_eq⟩ := summable_and_tsum_smooth_real_majorant (Fq := Fq) M hκ hσ2
  let emb : {f : Fq[X] // f ∈ smoothMonicsLe Fq M K} → {f : Fq[X] // IsSmoothMonic M f} :=
    fun f => ⟨f.1, (mem_smoothMonicsLe.mp f.2).1⟩
  have hemb : Function.Injective emb := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : {f : Fq[X] // IsSmoothMonic M f} → Fq[X]) h)
  have hfin_le : (∑ f ∈ smoothMonicsLe Fq M K, ‖divPowPoly z f‖ / (polyNorm f : ℝ) ^ σ) ≤
      ∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℝ) ^ (-σ)) ^ (-κ) := by
    rw [← hmaj_eq]
    calc (∑ f ∈ smoothMonicsLe Fq M K, ‖divPowPoly z f‖ / (polyNorm f : ℝ) ^ σ)
        ≤ ∑ f ∈ smoothMonicsLe Fq M K, (divPowPoly (κ : ℂ) f).re / (polyNorm f : ℝ) ^ σ :=
          Finset.sum_le_sum fun f _ =>
            div_le_div_of_nonneg_right (norm_divPowPoly_le_re le_rfl f) (by positivity)
      _ = ∑ f ∈ (smoothMonicsLe Fq M K).attach.image emb,
            (divPowPoly (κ : ℂ) f.1).re / (polyNorm f.1 : ℝ) ^ σ := by
          rw [Finset.sum_image (fun a _ b _ h => hemb h)]
          exact (Finset.sum_attach (smoothMonicsLe Fq M K)
            (fun f => (divPowPoly (κ : ℂ) f).re / (polyNorm f : ℝ) ^ σ)).symm
      _ ≤ _ := hmaj_sum.sum_le_tsum _ fun f _ =>
          div_nonneg (divPowPoly_ofReal_eq_re_and_nonneg hκ f.1).2 (by positivity)
  have hnn : ∀ P ∈ monicIrredUpTo Fq M, 0 ≤ (1 - (polyNorm P.1 : ℝ) ^ (-σ)) ^ (-κ) :=
    fun P _ => Real.rpow_nonneg
      (by linarith [rpow_neg_lt_three_quarters (two_le_polyNorm_monicIrred_real P) hσ2]) _
  have hP_le : ∀ P ∈ monicIrredUpTo Fq M,
      (1 - (polyNorm P.1 : ℝ) ^ (-σ)) ^ (-κ) ≤
        Real.exp (κ * ((polyNorm P.1 : ℝ) ^ (-σ) + 4 * (polyNorm P.1 : ℝ) ^ (-(2 * σ)))) :=
    fun P _ => by
      have h1 := one_sub_rpow_neg_le_exp
        (rpow_neg_lt_three_quarters (two_le_polyNorm_monicIrred_real P) hσ2).le hκ
      have hPpos : 0 < (polyNorm P.1 : ℝ) := by linarith [two_le_polyNorm_monicIrred_real P]
      have hsq : ((polyNorm P.1 : ℝ) ^ (-σ)) ^ 2 = (polyNorm P.1 : ℝ) ^ (-(2 * σ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hPpos.le]; congr 1; ring
      rwa [hsq] at h1
  refine hfin_le.trans ((Finset.prod_le_prod₀ hnn hP_le).trans ?_)
  rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    smoothDivConst, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm B κ]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hκ)
  exact add_le_add (sum_monicIrredUpTo_rpow_neg_le Fq hσ1 M)
    (mul_le_mul_of_nonneg_left (sum_monicIrredUpTo_rpow_neg_le Fq h2σ M) (by norm_num))

private lemma two_pow_deg_le_rpow_11_25 {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) (f : Fq[X]) (hf : f ≠ 0) :
    (2 : ℝ) ^ f.natDegree ≤ (polyNorm f : ℝ) ^ (11 / 25 : ℝ) := by
  have hq5 := card_fq_ge_five hq
  have h2_le : (2 : ℝ) ≤ (Nat.card Fq : ℝ) ^ (11 / 25 : ℝ) := by
    have hpow : (2 : ℝ) ^ 25 ≤ ((Nat.card Fq : ℝ) ^ (11 / 25 : ℝ)) ^ (25 : ℕ) := by
      rw [← Real.rpow_natCast ((Nat.card Fq : ℝ) ^ (11 / 25 : ℝ)), ← Real.rpow_mul (by linarith),
        show (11 / 25 : ℝ) * (25 : ℕ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hq5' : (2 : ℝ) ^ 25 ≤ (Nat.card Fq : ℝ) ^ 11 :=
        (by norm_num : (2 : ℝ) ^ 25 ≤ (5 : ℝ) ^ 11).trans (pow_le_pow_left₀ (by norm_num) hq5 11)
      exact hq5'
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
  rw [polyNorm_of_ne_zero hf, Nat.cast_pow, ← Real.rpow_natCast (Nat.card Fq : ℝ),
    ← Real.rpow_mul (by linarith), mul_comm (f.natDegree : ℝ) (11 / 25 : ℝ),
    Real.rpow_mul (by linarith), Real.rpow_natCast]
  exact pow_le_pow_left₀ zero_le_two h2_le _

/-- **Section 3.1 `S₂` bound**: for `|Fq| % 4 = 1`, `A > 4`, and
`‖z‖ ≤ n / (log_q n * ln log_q n)`,
`(1 + n^{-(A/2 - 2)}) * ‖S2Sum Fq n ⌊A log_q n⌋ z‖ ≤ C * (q ^ n) ^ (6 / 7)`. -/
theorem s2Sum_bound (Fq : Type*) [Field Fq] [Finite Fq] (hq : Nat.card Fq % 4 = 1)
    {A : ℝ} (hA : 4 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, Nat.card Fq < n →
      let M : ℕ := Nat.floor (A * logQ Fq n)
      ∀ {z : ℂ}, ‖z‖ ≤ (n : ℝ) / (logQ Fq n * Real.log (logQ Fq n)) →
        (1 + (n : ℝ) ^ (-(A / 2 - 2))) * ‖S2Sum Fq n M z‖ ≤
          C * ((Nat.card Fq : ℝ) ^ n) ^ (6 / 7 : ℝ) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq5 := card_fq_ge_five hq
  have hq0 : 0 < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  let c_ζ : ℝ := smoothDivConst Fq (39 / 25)
  have hc_ζ_gt1 : 1 < c_ζ := one_lt_smoothDivConst Fq (by norm_num)
  have hlogc_pos : 0 < Real.log c_ζ := Real.log_pos hc_ζ_gt1
  obtain ⟨n₀_L, _, hn₀_L⟩ := threshold_of_logQ_ge Fq (Real.exp (42 * Real.log c_ζ))
  let n₁ : ℕ := Nat.card Fq + 1
  obtain ⟨hlog1, hllog1⟩ := one_lt_logQ_of_card_lt (Fq := Fq) (n := n₁) (by omega)
  let C₁ : ℝ := c_ζ ^ ((n₀_L : ℝ) / (logQ Fq n₁ * Real.log (logQ Fq n₁))) + 1
  have hC₁ : ∀ {n : ℕ}, Nat.card Fq < n → n < n₀_L →
      c_ζ ^ ((n : ℝ) / (logQ Fq n * Real.log (logQ Fq n))) ≤ C₁ := fun {n} hn hn_lt => by
    have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hlog_mono : logQ Fq n₁ ≤ logQ Fq n :=
      div_le_div_of_nonneg_right (Real.log_le_log hn₁_pos (Nat.cast_le.mpr hn)) hlq.le
    have hllog_mono : Real.log (logQ Fq n₁) ≤ Real.log (logQ Fq n) :=
      Real.log_le_log (by linarith) hlog_mono
    have hden1 : 0 < logQ Fq n₁ * Real.log (logQ Fq n₁) := mul_pos (by linarith) hllog1
    have hZ : (n : ℝ) / (logQ Fq n * Real.log (logQ Fq n)) ≤
        (n₀_L : ℝ) / (logQ Fq n₁ * Real.log (logQ Fq n₁)) :=
      div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn_lt.le) hden1
        (mul_le_mul hlog_mono hllog_mono hllog1.le (by linarith))
    exact (Real.rpow_le_rpow_of_exponent_le hc_ζ_gt1.le hZ).trans (by dsimp only [C₁]; linarith)
  refine ⟨2 * max 1 C₁, by dsimp only [C₁]; positivity, fun {n} hn {z} hz => ?_⟩
  set M : ℕ := Nat.floor (A * logQ Fq n)
  obtain ⟨hlogQ_gt1, hllogQ_pos⟩ := one_lt_logQ_of_card_lt hn
  have h1_le_n : 1 ≤ n := lt_trans (Nat.card_pos (α := Fq)) hn
  have h1nB : 1 + (n : ℝ) ^ (-(A / 2 - 2)) ≤ 2 := by
    have h1 : (n : ℝ) ^ (-(A / 2 - 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h1_le_n) (by linarith)
    linarith
  have hHn_le : ((Hn Fq n).card : ℝ) ≤ q ^ n := by
    have h5 : 5 ≤ Nat.card Fq := by have := Finite.one_lt_card (α := Fq); omega
    have hn2 : 2 ≤ n := lt_trans h5 hn |>.le.trans' (by omega)
    have h1card : 1 ≤ Nat.card Fq := by omega
    rw [card_Hn_of_two_le hn2, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1card, Nat.cast_one]
    have hpow : q ^ (n - 1) * q = q ^ n := by rw [← pow_succ]; congr 1; omega
    nlinarith [pow_nonneg hq0.le (n - 1)]
  let _ := Classical.propDecidable
  have hS2_ortho : ‖S2Sum Fq n M z‖ ≤ (q ^ n) ^ (1 / 2 : ℝ) *
      ∑ f ∈ (smoothMonicsLe Fq M (n / 3)).filter (fun f => ¬ IsSquare f),
        ‖divPowPoly z f‖ / (polyNorm f : ℝ) ^ (14 / 25 : ℝ) := by
    dsimp only [S2Sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun f hf => ?_).trans_eq
      (Finset.mul_sum _ _ _).symm)
    have hmem := Finset.mem_filter.mp hf
    obtain ⟨hf_mon, _⟩ := (isSmoothMonic_def M f).mp (mem_smoothMonicsLe.mp hmem.1).1
    have hortho := orthogonality_not_isSquare hq n hf_mon hmem.2
    have hsqrt_le : Real.sqrt ((Hn Fq n).card : ℝ) ≤ (q ^ n) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hHn_le
    have h2f := two_pow_deg_le_rpow_11_25 hq f hf_mon.ne_zero
    have hPpos : 0 < (polyNorm f : ℝ) := by rw [hf_mon.polyNorm, Nat.cast_pow]; positivity
    have hsplit_p : (polyNorm f : ℝ) ^ (11 / 25 : ℝ) / (polyNorm f : ℝ) =
        ((polyNorm f : ℝ) ^ (14 / 25 : ℝ))⁻¹ := by
      rw [div_eq_iff hPpos.ne', ← Real.rpow_neg hPpos.le]
      conv_rhs => arg 2; rw [← Real.rpow_one (polyNorm f : ℝ)]
      rw [← Real.rpow_add hPpos]; norm_num
    have halg : ∀ a b c d : ℝ, a / b * (c * d) = c * (a * (d / b)) := fun a b c d => by ring
    rw [norm_mul, norm_div, Complex.norm_natCast]
    calc ‖divPowPoly z f‖ / (polyNorm f : ℝ) * ‖∑ D ∈ Hn Fq n, dirichletEval (chiD Fq D) f‖
        ≤ ‖divPowPoly z f‖ / (polyNorm f : ℝ) *
            (Real.sqrt ((Hn Fq n).card : ℝ) * (2 : ℝ) ^ f.natDegree) := by gcongr
      _ ≤ ‖divPowPoly z f‖ / (polyNorm f : ℝ) *
            ((q ^ n) ^ (1 / 2 : ℝ) * (polyNorm f : ℝ) ^ (11 / 25 : ℝ)) := by gcongr
      _ = (q ^ n) ^ (1 / 2 : ℝ) *
            (‖divPowPoly z f‖ * ((polyNorm f : ℝ) ^ (11 / 25 : ℝ) / (polyNorm f : ℝ))) :=
          halg _ _ _ _
      _ = (q ^ n) ^ (1 / 2 : ℝ) * (‖divPowPoly z f‖ / (polyNorm f : ℝ) ^ (14 / 25 : ℝ)) := by
          rw [hsplit_p, ← div_eq_mul_inv]
  have hS2_shift :
      ∑ f ∈ (smoothMonicsLe Fq M (n / 3)).filter (fun f => ¬ IsSquare f),
          ‖divPowPoly z f‖ / (polyNorm f : ℝ) ^ (14 / 25 : ℝ) ≤
        (q ^ n) ^ (1 / 3 : ℝ) * ∑ f ∈ smoothMonicsLe Fq M (n / 3),
          ‖divPowPoly z f‖ / (polyNorm f : ℝ) ^ (39 / 25 : ℝ) := by
    have hterm_le : ∀ f ∈ (smoothMonicsLe Fq M (n / 3)).filter (fun f => ¬ IsSquare f),
        ‖divPowPoly z f‖ / (polyNorm f : ℝ) ^ (14 / 25 : ℝ) ≤
          (q ^ n) ^ (1 / 3 : ℝ) * (‖divPowPoly z f‖ / (polyNorm f : ℝ) ^ (39 / 25 : ℝ)) := by
      intro f hf
      have hf_mem := mem_smoothMonicsLe.mp (Finset.mem_filter.mp hf).1
      have hf_mon : f.Monic := ((isSmoothMonic_def M f).mp hf_mem.1).1
      have hdeg_le : f.natDegree ≤ n / 3 := hf_mem.2
      have hPpos : 0 < (polyNorm f : ℝ) := by rw [hf_mon.polyNorm, Nat.cast_pow]; positivity
      have hnorm_le : (polyNorm f : ℝ) ≤ (q ^ n) ^ (1 / 3 : ℝ) := by
        rw [hf_mon.polyNorm, Nat.cast_pow, ← Real.rpow_natCast q, ← Real.rpow_natCast q,
          ← Real.rpow_mul hq0.le]
        have h3 : (3 : ℝ) * (f.natDegree : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Nat.mul_le_mul_left 3 hdeg_le).trans (Nat.mul_div_le n 3)
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hpow_eq : (polyNorm f : ℝ) / (polyNorm f : ℝ) ^ (39 / 25 : ℝ) =
          ((polyNorm f : ℝ) ^ (14 / 25 : ℝ))⁻¹ := by
        rw [div_eq_iff (Real.rpow_pos_of_pos hPpos _).ne']; conv_lhs =>
          rw [← Real.rpow_one (polyNorm f : ℝ)]
        rw [← Real.rpow_neg hPpos.le, ← Real.rpow_add hPpos]; norm_num
      calc ‖divPowPoly z f‖ / (polyNorm f : ℝ) ^ (14 / 25 : ℝ)
          = (polyNorm f : ℝ) * (‖divPowPoly z f‖ / (polyNorm f : ℝ) ^ (39 / 25 : ℝ)) := by
            nth_rw 1 [div_eq_mul_inv]; nth_rw 2 [div_eq_mul_inv]; rw [← hpow_eq]; ring
        _ ≤ (q ^ n) ^ (1 / 3 : ℝ) * (‖divPowPoly z f‖ / (polyNorm f : ℝ) ^ (39 / 25 : ℝ)) := by
            gcongr
    refine ((Finset.sum_le_sum hterm_le).trans_eq (Finset.mul_sum _ _ _).symm).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity)) (by positivity)
  have hsum_39 := sum_smoothMonicsLe_div_rpow_le Fq M (n / 3) (z := z) (σ := 39 / 25) (by norm_num)
  have hc_pow : c_ζ ^ ‖z‖ ≤ (max 1 C₁) * (q ^ n) ^ (1 / 42 : ℝ) := by
    have hpow_mono := Real.rpow_le_rpow_of_exponent_le hc_ζ_gt1.le hz
    by_cases hn_big : n₀_L ≤ n
    · have h42 : 42 * Real.log c_ζ ≤ Real.log (logQ Fq n) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hn₀_L n hn_big)
      have hqn_ge : c_ζ ^ ((n : ℝ) / (logQ Fq n * Real.log (logQ Fq n))) ≤
          (q ^ n) ^ (1 / 42 : ℝ) := by
        rw [Real.rpow_def_of_pos (by positivity : 0 < c_ζ),
          Real.rpow_def_of_pos (by positivity : 0 < q ^ n), Real.log_pow, Real.exp_le_exp]
        have hl_pos : 0 < logQ Fq n := by linarith
        have h1 : Real.log c_ζ * ((n : ℝ) / (logQ Fq n * Real.log (logQ Fq n))) ≤
            (1 / 42 : ℝ) * ((n : ℝ) / logQ Fq n) := by
          have hmul42' : 42 * Real.log c_ζ * ((n : ℝ) * logQ Fq n) ≤
              Real.log (logQ Fq n) * ((n : ℝ) * logQ Fq n) :=
            mul_le_mul_of_nonneg_right h42 (by positivity)
          rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hlogq_gt1 : 1 < Real.log q := by
          rw [← Real.log_exp 1]
          exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by linarith))
        have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
          have : Real.log q < Real.log (n : ℝ) := by
            rw [logQ_def] at hlogQ_gt1; exact (one_lt_div hlq).mp hlogQ_gt1
          linarith
        have h2 : (1 / 42 : ℝ) * ((n : ℝ) / logQ Fq n) ≤ (n : ℝ) * Real.log q * (1 / 42) := by
          have heq : (1 / 42 : ℝ) * ((n : ℝ) / logQ Fq n) =
              ((n : ℝ) * Real.log q * (1 / 42)) / Real.log (n : ℝ) := by
            rw [logQ_def]; dsimp only [q]
            have hln0 : Real.log (n : ℝ) ≠ 0 := by linarith
            field_simp [hlq.ne', hln0]
          rw [heq]
          exact div_le_self (by positivity) hlogn_gt1.le
        linarith
      exact hpow_mono.trans (hqn_ge.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _)))
    · have h1_le := Real.one_le_rpow (one_le_pow₀ (n := n) (by linarith : 1 ≤ q))
        (by norm_num : (0 : ℝ) ≤ 1 / 42)
      exact (hpow_mono.trans (hC₁ hn (lt_of_not_ge hn_big))).trans <|
        by simpa using mul_le_mul (le_max_right 1 C₁) h1_le zero_le_one (by positivity)
  have h56 : (q ^ n) ^ (1 / 2 : ℝ) * ((q ^ n) ^ (1 / 3 : ℝ) * (q ^ n) ^ (1 / 42 : ℝ)) =
      (q ^ n) ^ (6 / 7 : ℝ) := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; congr 1; norm_num
  have hS2_final : ‖S2Sum Fq n M z‖ ≤ (max 1 C₁) * (q ^ n) ^ (6 / 7 : ℝ) := by
    calc ‖S2Sum Fq n M z‖
        ≤ (q ^ n) ^ (1 / 2 : ℝ) * ((q ^ n) ^ (1 / 3 : ℝ) *
            ∑ f ∈ smoothMonicsLe Fq M (n / 3),
              ‖divPowPoly z f‖ / (polyNorm f : ℝ) ^ (39 / 25 : ℝ)) :=
          hS2_ortho.trans (mul_le_mul_of_nonneg_left hS2_shift (by positivity))
      _ ≤ (q ^ n) ^ (1 / 2 : ℝ) * ((q ^ n) ^ (1 / 3 : ℝ) * c_ζ ^ ‖z‖) := by gcongr
      _ ≤ (q ^ n) ^ (1 / 2 : ℝ) *
            ((q ^ n) ^ (1 / 3 : ℝ) * ((max 1 C₁) * (q ^ n) ^ (1 / 42 : ℝ))) := by gcongr
      _ = (max 1 C₁) * (q ^ n) ^ (6 / 7 : ℝ) := by rw [← h56]; ring
  calc (1 + (n : ℝ) ^ (-(A / 2 - 2))) * ‖S2Sum Fq n M z‖
      ≤ 2 * ((max 1 C₁) * (q ^ n) ^ (6 / 7 : ℝ)) :=
        mul_le_mul h1nB hS2_final (norm_nonneg _) zero_le_two
    _ = (2 * max 1 C₁) * (q ^ n) ^ (6 / 7 : ℝ) := by ring

end NonSquareSection

end Papers.arxiv_1804_09847
