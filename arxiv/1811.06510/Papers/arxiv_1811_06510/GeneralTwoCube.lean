module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Rao, Amir Yehudayoff,
   "Anti-concentration in most directions", arXiv:1811.06510v2 (v2, 2019-03-04),
   https://arxiv.org/abs/1811.06510. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1811_06510.TwoCubeRates

import PaperLib.Combinatorics.Additive.Sidon
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.arxiv_1811_06510.GeneralTwoCubeFourier

/-!
# Three-Regime Anti-Concentration Theorem on Integer Two-Cubes (Theorem 2)

This module formalizes Theorem 2 (Sections 1 and 4, lines 320–340 and 1045–1069) from
Rao and Yehudayoff, *"Anti-concentration in most directions"* (`arXiv:1811.06510v2`, `CC BY 4.0`):

1. **Rate-to-threshold bound (`twoCubeMu_le_of_rate_bound`)**: shows that whenever
   `R_C(A) ≤ A₀ n^{-p} + exp(-n / C)` with `0 ≤ p ≤ 5 / 2` and `2 ≤ n`, setting
   `ν = 1 / ln n` yields `μ_C(A) ≤ C₁ √(ln n) n^{-p}`.
2. **Three-regime two-cube anti-concentration (`thm_main1`)**: deduces from `thm_mainTechU` and
   harmonic analysis (`prob_dotProduct_eq_le_integral`) all three items of Theorem 2
   (`O(√(ln n) n^{-0.5})` for general two-cubes, `O(√(ln n) n^{-1.5})` for distinct differences,
   `O(√(ln n) n^{-2.5})` for weak Sidon difference sets) for all `n ≥ 2`.
3. **Intended-domain non-vacuity (`thm_main1_nonvacuous_witness`)**: instantiates all three regimes
   simultaneously on a concrete 5-dimensional two-cube constructed from
   `Finset.erdosParabolaSidon 5`.

## Main declarations

* `Papers.arxiv_1811_06510.thm_main1`:
  three-regime anti-concentration theorem on integer two-cubes (Theorem 2, guarded by `2 ≤ n`,
  generalizing `β > 0` to `β : ℝ`).
* `Papers.arxiv_1811_06510.thm_main1_nonvacuous_witness`:
  concrete non-vacuous witness instantiating `thm_main1` via `Finset.erdosParabolaSidon 5`.

## Source correspondence

* `main.tex` (`arXiv:1811.06510v2`):
  * Theorem 2 (lines 320–340, derivation lines 1045–1069): `thm_main1`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_1811_06510

section ThreeRegimeMainTheorem

private lemma twoCubeMu_le_of_rate_bound {n : ℕ} (hn : 2 ≤ n) {u v : Fin n → ℤ}
    {C₀ A₀ p : ℝ} (hC₀ : 0 < C₀) (hA₀ : 0 ≤ A₀) (hp5 : p ≤ 5 / 2)
    (hrate : twoCubeRate u v C₀ ≤ A₀ * (n : ℝ) ^ (-p) + Real.exp (-(n : ℝ) / C₀)) :
    let C₀_hi : ℝ := max C₀ 1
    let T₀ : ℝ := max 3 (20736 * (4 * C₀_hi) ^ 8)
    let C₁ : ℝ := max (T₀ ^ 3 / Real.sqrt (Real.log 2))
      (Real.exp (15 / 2) * (1 + (A₀ + 1) / 50))
    twoCubeMu u v C₀ ≤ C₁ * Real.sqrt (Real.log n) * (n : ℝ) ^ (-p) := by
  intro C₀_hi T₀ C₁
  have hC₀_hi_ge1 : 1 ≤ C₀_hi := le_max_right _ _
  have hC₀_le : C₀ ≤ C₀_hi := le_max_left _ _
  have hT₀_ge3 : 3 ≤ T₀ := le_max_left _ _
  have hT₀_ge_bd : 20736 * (4 * C₀_hi) ^ 8 ≤ T₀ := le_max_right _ _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt_log2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_posR : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2R
  have hsqrt_logn_ge : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log n) :=
    Real.sqrt_le_sqrt hlogn_ge
  let μ : ℝ := C₁ * Real.sqrt (Real.log n) * (n : ℝ) ^ (-p)
  have hC₁_ge_T : T₀ ^ 3 / Real.sqrt (Real.log 2) ≤ C₁ := le_max_left _ _
  have hC₁_ge_exp : Real.exp (15 / 2) * (1 + (A₀ + 1) / 50) ≤ C₁ := le_max_right _ _
  by_cases hsmall : (n : ℝ) ≤ T₀
  · have hnp_ge : T₀ ^ (-(5 / 2 : ℝ)) ≤ (n : ℝ) ^ (-p) := by
      have h1 : (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤ (n : ℝ) ^ (-p) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : T₀ ^ (-(5 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg hn_posR.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hn_posR _)
          (Real.rpow_le_rpow hn_posR.le hsmall (by norm_num))
      exact h2.trans h1
    have hμ_ge1 : 1 ≤ μ := by
      calc
        (1 : ℝ) ≤ T₀ ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        _ = T₀ ^ (3 : ℕ) * T₀ ^ (-(5 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast T₀ 3, ← Real.rpow_add (by linarith)]
            congr 1; norm_num
        _ = (T₀ ^ 3 / Real.sqrt (Real.log 2)) * Real.sqrt (Real.log 2) * T₀ ^ (-(5 / 2 : ℝ)) := by
            field_simp
        _ ≤ C₁ * Real.sqrt (Real.log n) * (n : ℝ) ^ (-p) := by
            have hT3 : 0 ≤ T₀ ^ 3 / Real.sqrt (Real.log 2) := by positivity
            exact mul_le_mul (mul_le_mul hC₁_ge_T hsqrt_logn_ge hsqrt_log2_pos.le
              (by positivity)) hnp_ge (by positivity) (by positivity)
    exact (twoCubeMu_le_one u v C₀).trans hμ_ge1
  · have hn_gt : T₀ < (n : ℝ) := lt_of_not_ge hsmall
    by_cases hμ1 : 1 ≤ μ
    · exact (twoCubeMu_le_one u v C₀).trans hμ1
    · have hμ_lt1 : μ < 1 := lt_of_not_ge hμ1
      have hμ0 : 0 ≤ μ := by dsimp [μ]; positivity
      have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := hT₀_ge3.trans hn_gt.le
      have hlogn_ge1 : 1 ≤ Real.log n := by
        have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        calc
          (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) he1.le
          _ ≤ Real.log n := Real.log_le_log (by norm_num) hn_ge3
      have hsqrt_logn_ge1 : 1 ≤ Real.sqrt (Real.log n) :=
        Real.one_le_sqrt.mpr hlogn_ge1
      let ν : ℝ := 1 / Real.log n
      have hν0 : 0 < ν := div_pos one_pos (by linarith)
      have hν1 : ν ≤ 1 := (div_le_one (by linarith)).mpr hlogn_ge1
      have hC₁_sqrt_ge1 : 1 ≤ C₁ * Real.sqrt (Real.log n) := by
        have hT1 : 1 ≤ T₀ ^ 3 / Real.sqrt (Real.log 2) := by
          have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
          have hsqrt_lt1 : Real.sqrt (Real.log 2) ≤ 1 :=
            Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
          rw [one_le_div hsqrt_log2_pos]
          have : (1 : ℝ) ≤ T₀ ^ 3 := one_le_pow₀ (by linarith)
          linarith
        nlinarith [hC₁_ge_T, hsqrt_logn_ge1]
      have hnp_le_μ : (n : ℝ) ^ (-p) ≤ μ := by
        dsimp [μ]
        calc
          (n : ℝ) ^ (-p) = 1 * (n : ℝ) ^ (-p) := (one_mul _).symm
          _ ≤ (C₁ * Real.sqrt (Real.log n)) * (n : ℝ) ^ (-p) :=
              mul_le_mul_of_nonneg_right hC₁_sqrt_ge1 (Real.rpow_nonneg hn_posR.le _)
      have hpow_lower : Real.exp (-15 / 2) * μ ≤ μ ^ ((1 + ν) ^ 2) := by
        have hμ_pos : 0 < μ := by
          have : 0 < (n : ℝ) ^ (-p) := Real.rpow_pos_of_pos hn_posR _
          linarith
        have h_exp_le : 2 * ν + ν ^ 2 ≤ 3 * ν := by nlinarith [hν0, hν1]
        have hpow_ge1 : μ ^ (3 * ν) ≤ μ ^ (2 * ν + ν ^ 2) :=
          Real.rpow_le_rpow_of_exponent_ge hμ_pos hμ_lt1.le h_exp_le
        have hpow_ge2 : ((n : ℝ) ^ (-p)) ^ (3 * ν) ≤ μ ^ (3 * ν) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hn_posR.le _) hnp_le_μ (by positivity)
        have hnp_3ν : ((n : ℝ) ^ (-p)) ^ (3 * ν) = Real.exp (-3 * p) := by
          rw [← Real.rpow_mul hn_posR.le, Real.rpow_def_of_pos hn_posR]
          congr 1
          dsimp [ν]
          have hne : Real.log n ≠ 0 := by linarith
          field_simp
        have hexp_15 : Real.exp (-15 / 2) ≤ Real.exp (-3 * p) :=
          Real.exp_le_exp.mpr (by linarith)
        calc
          Real.exp (-15 / 2) * μ ≤ Real.exp (-3 * p) * μ :=
              mul_le_mul_of_nonneg_right hexp_15 hμ0
          _ = ((n : ℝ) ^ (-p)) ^ (3 * ν) * μ := by rw [hnp_3ν]
          _ ≤ μ ^ (3 * ν) * μ := mul_le_mul_of_nonneg_right hpow_ge2 hμ0
          _ ≤ μ ^ (2 * ν + ν ^ 2) * μ := mul_le_mul_of_nonneg_right hpow_ge1 hμ0
          _ = μ ^ (2 * ν + ν ^ 2) * μ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = μ ^ ((1 + ν) ^ 2) := by
              rw [← Real.rpow_add hμ_pos]
              congr 1; ring
      have hlog_quarter : Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have hpos4 : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_posR _
        have hlog_eq : Real.log n = 4 * Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [Real.log_rpow hn_posR]
          ring
        have hle1 : Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos hpos4
        linarith
      let y : ℝ := ν * (n : ℝ) / C₀
      have hy_lower : (n : ℝ) ^ (3 / 4 : ℝ) / (4 * C₀_hi) ≤ y := by
        have h1 : (n : ℝ) / (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) / Real.log n :=
          div_le_div_of_nonneg_left hn_posR.le (by linarith) hlog_quarter
        have h2 : (n : ℝ) / (4 * (n : ℝ) ^ (1 / 4 : ℝ)) = (n : ℝ) ^ (3 / 4 : ℝ) / 4 := by
          have hsplit : (n : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add hn_posR]
            norm_num
          conv_lhs => arg 1; rw [hsplit]
          have hne : (n : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_posR _).ne'
          field_simp
        have h3 : (n : ℝ) ^ (3 / 4 : ℝ) / 4 ≤ (n : ℝ) / Real.log n := h2 ▸ h1
        calc
          (n : ℝ) ^ (3 / 4 : ℝ) / (4 * C₀_hi)
            = ((n : ℝ) ^ (3 / 4 : ℝ) / 4) / C₀_hi := by ring
          _ ≤ ((n : ℝ) / Real.log n) / C₀_hi := div_le_div_of_nonneg_right h3 (by positivity)
          _ ≤ ((n : ℝ) / Real.log n) / C₀ := div_le_div_of_nonneg_left (by positivity) hC₀ hC₀_le
          _ = ν * (n : ℝ) / C₀ := by dsimp [ν]; ring
      have hexp_y_bd : Real.exp (-y) ≤ 24 * (4 * C₀_hi) ^ 4 / (n : ℝ) ^ 3 := by
        have hy0 : 0 ≤ y := by dsimp [y]; positivity
        have hpow_fac := Real.pow_div_factorial_le_exp y hy0 4
        have hfac4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
        rw [hfac4] at hpow_fac
        have hy_pos : 0 < (n : ℝ) ^ (3 / 4 : ℝ) / (4 * C₀_hi) := by positivity
        have hy4 : ((n : ℝ) ^ (3 / 4 : ℝ) / (4 * C₀_hi)) ^ 4 ≤ y ^ 4 :=
          pow_le_pow_left₀ hy_pos.le hy_lower 4
        have hn3 : ((n : ℝ) ^ (3 / 4 : ℝ) / (4 * C₀_hi)) ^ 4 =
            (n : ℝ) ^ 3 / (4 * C₀_hi) ^ 4 := by
          rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hn_posR.le]
          norm_num
        rw [hn3] at hy4
        have hexp_inv : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
        have h24 : (n : ℝ) ^ 3 / (24 * (4 * C₀_hi) ^ 4) ≤ Real.exp y := by
          calc
            (n : ℝ) ^ 3 / (24 * (4 * C₀_hi) ^ 4) = ((n : ℝ) ^ 3 / (4 * C₀_hi) ^ 4) / 24 := by
                ring
            _ ≤ y ^ 4 / 24 := div_le_div_of_nonneg_right hy4 (by norm_num)
            _ ≤ Real.exp y := hpow_fac
        rw [hexp_inv]
        have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 3 / (24 * (4 * C₀_hi) ^ 4)) h24
        simpa [inv_div] using hinv
      have hn_half_ge : 144 * (4 * C₀_hi) ^ 4 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hsq : (144 * (4 * C₀_hi) ^ 4) ^ 2 ≤ (n : ℝ) := by
          have heq : (144 * (4 * C₀_hi) ^ 4) ^ 2 = 20736 * (4 * C₀_hi) ^ 8 := by ring
          rw [heq]
          exact hT₀_ge_bd.trans hn_gt.le
        have h1 : 144 * (4 * C₀_hi) ^ 4 = ((144 * (4 * C₀_hi) ^ 4) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [h1]
        exact Real.rpow_le_rpow (by positivity) hsq (by norm_num)
      have hexp_y_small : 3 * Real.exp (-y) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
        have h1 : 3 * Real.exp (-y) ≤ 72 * (4 * C₀_hi) ^ 4 / (n : ℝ) ^ 3 :=
          (mul_le_mul_of_nonneg_left hexp_y_bd (by norm_num)).trans_eq (by ring)
        have h2 : 72 * (4 * C₀_hi) ^ 4 / (n : ℝ) ^ 3 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
          have hn52 : (n : ℝ) ^ 3 = (n : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hn_posR]
            congr 1; norm_num
          rw [Real.rpow_neg hn_posR.le]
          have hpos52 : 0 < (n : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hn_posR _
          rw [div_le_iff₀ (by positivity), hn52]
          have hrhs_eq :
              (1 / 2 : ℝ) * ((n : ℝ) ^ (5 / 2 : ℝ))⁻¹ *
                ((n : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) =
              (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
            field_simp [hpos52.ne']
          rw [hrhs_eq]
          calc
            72 * (4 * C₀_hi) ^ 4 = (1 / 2 : ℝ) * (144 * (4 * C₀_hi) ^ 4) := by ring
            _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by gcongr
        exact h1.trans h2
      have hexp_n_small : Real.exp (-(n : ℝ) / C₀) ≤ (n : ℝ) ^ (-p) := by
        have hy_le_n : y ≤ (n : ℝ) / C₀ := by
          dsimp [y]
          have : ν * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hν1 hn_posR.le
          exact (div_le_div_of_nonneg_right this hC₀.le).trans_eq (by ring)
        have h1 : Real.exp (-(n : ℝ) / C₀) ≤ Real.exp (-y) := by
          refine Real.exp_le_exp.mpr ?_
          rw [neg_div]
          linarith
        have h2 : Real.exp (-y) ≤ (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
          have hexp_nn : 0 ≤ Real.exp (-y) := (Real.exp_pos _).le
          linarith
        have h3 : (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤ (n : ℝ) ^ (-p) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        exact h1.trans (h2.trans h3)
      have hterm1_fin : 3 * Real.exp (-ν * (n : ℝ) / C₀) ≤
          Real.sqrt (Real.log n) * (n : ℝ) ^ (-p) := by
        have hy_eq : -ν * (n : ℝ) / C₀ = -y := by dsimp [y]; ring
        have hnp_ge : (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤ (n : ℝ) ^ (-p) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        rw [hy_eq]
        calc
          3 * Real.exp (-y) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(5 / 2 : ℝ)) := hexp_y_small
          _ ≤ 1 * (n : ℝ) ^ (-p) := by nlinarith [Real.rpow_pos_of_pos hn_posR (-p)]
          _ ≤ Real.sqrt (Real.log n) * (n : ℝ) ^ (-p) :=
              mul_le_mul_of_nonneg_right hsqrt_logn_ge1 (Real.rpow_nonneg hn_posR.le _)
      have hterm2_fin : twoCubeRate u v C₀ / (50 * Real.sqrt ν) ≤
          ((A₀ + 1) / 50) * Real.sqrt (Real.log n) * (n : ℝ) ^ (-p) := by
        have hsqrt_nu : (Real.sqrt ν)⁻¹ = Real.sqrt (Real.log n) := by
          dsimp [ν]
          rw [Real.sqrt_div one_pos.le, Real.sqrt_one, one_div, inv_inv]
        have hdiv_eq : twoCubeRate u v C₀ / (50 * Real.sqrt ν) =
            (Real.sqrt (Real.log n) / 50) * twoCubeRate u v C₀ := by
          rw [div_eq_mul_inv, mul_inv, hsqrt_nu]
          ring
        rw [hdiv_eq]
        have hrate_bd : twoCubeRate u v C₀ ≤ (A₀ + 1) * (n : ℝ) ^ (-p) := by
          linarith [hrate, hexp_n_small]
        calc
          (Real.sqrt (Real.log n) / 50) * twoCubeRate u v C₀
            ≤ (Real.sqrt (Real.log n) / 50) * ((A₀ + 1) * (n : ℝ) ^ (-p)) :=
                mul_le_mul_of_nonneg_left hrate_bd (by positivity)
          _ = ((A₀ + 1) / 50) * Real.sqrt (Real.log n) * (n : ℝ) ^ (-p) := by ring
      have hcond_full : twoCubeMuCond u v C₀ μ ν := by
        rw [twoCubeMuCond_def]
        calc
          3 * Real.exp (-ν * (n : ℝ) / C₀) + twoCubeRate u v C₀ / (50 * Real.sqrt ν)
            ≤ (1 + (A₀ + 1) / 50) * (Real.sqrt (Real.log n) * (n : ℝ) ^ (-p)) := by
                linarith [hterm1_fin, hterm2_fin]
          _ = Real.exp (-15 / 2) *
                ((Real.exp (15 / 2) * (1 + (A₀ + 1) / 50)) *
                  (Real.sqrt (Real.log n) * (n : ℝ) ^ (-p))) := by
                have hexp15 : Real.exp (15 / 2) ≠ 0 := (Real.exp_pos _).ne'
                rw [show (-15 / 2 : ℝ) = -(15 / 2) by norm_num, Real.exp_neg]
                field_simp [hexp15]
          _ ≤ Real.exp (-15 / 2) * μ := by
                dsimp [μ]
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                calc
                  (Real.exp (15 / 2) * (1 + (A₀ + 1) / 50)) *
                      (Real.sqrt (Real.log n) * (n : ℝ) ^ (-p))
                    ≤ C₁ * (Real.sqrt (Real.log n) * (n : ℝ) ^ (-p)) :=
                        mul_le_mul_of_nonneg_right hC₁_ge_exp (by positivity)
                  _ = C₁ * Real.sqrt (Real.log n) * (n : ℝ) ^ (-p) := by ring
          _ ≤ μ ^ ((1 + ν) ^ 2) := hpow_lower
      exact twoCubeMu_le_of_cond u v C₀ hμ0 hμ_lt1.le hν0 hν1 hcond_full

/-- **Main three-regime anti-concentration theorem on integer two-cubes (Theorem 2)**:
for every `β : ℝ` and `δ > 0`, there exists `C > 0` such that for all `n ≥ 2`, every
non-degenerate two-cube `A = twoCube u v ⊆ ℤ^n` with differences `d_j = u_j - v_j`, and every
`B ⊆ pmOneFinset n` with `2^{β n} ≤ |B|`:
1. In general, for all but `2^{n(1 - β + δ)}` directions `x ∈ A`,
   `max_{k ∈ ℤ} Pr_Y[⟨x, Y⟩ = k] ≤ C * √(ln n) * n^{-0.5}`.
2. If `d_1, ..., d_n` are pairwise distinct, for all but `2^{n(1 - β + δ)}` directions `x ∈ A`,
   `max_{k ∈ ℤ} Pr_Y[⟨x, Y⟩ = k] ≤ C * √(ln n) * n^{-1.5}`.
3. If `{d_1, ..., d_n}` is a weak Sidon set of size `n`, for all but `2^{n(1 - β + δ)}`
   directions `x ∈ A`, `max_{k ∈ ℤ} Pr_Y[⟨x, Y⟩ = k] ≤ C * √(ln n) * n^{-2.5}`. -/
theorem thm_main1 (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (u v : Fin n → ℤ), (∀ j : Fin n, u j ≠ v j) →
      ∀ (B : Finset (Fin n → ℤ)),
        B ⊆ pmOneFinset n → (2 : ℝ) ^ (β * (n : ℝ)) ≤ (B.card : ℝ) →
        (((({x ∈ twoCube u v | ∃ k : ℤ,
              C * Real.sqrt (Real.log n) * (n : ℝ) ^ (-(1 / 2 : ℝ)) <
                ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ)}).ncard :
              ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ))) ∧
        (Function.Injective (twoCubeDiff u v) →
          (((({x ∈ twoCube u v | ∃ k : ℤ,
              C * Real.sqrt (Real.log n) * (n : ℝ) ^ (-(3 / 2 : ℝ)) <
                ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ)}).ncard :
              ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ)))) ∧
        ((Finset.univ.image (twoCubeDiff u v)).card = n →
          IsWeakSidon (Finset.univ.image (twoCubeDiff u v)) →
          (((({x ∈ twoCube u v | ∃ k : ℤ,
              C * Real.sqrt (Real.log n) * (n : ℝ) ^ (-(5 / 2 : ℝ)) <
                ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ)}).ncard :
              ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ)))) := by
  obtain ⟨C₀, hC₀_pos, htechU⟩ := thm_mainTechU β hδ
  let C₀_hi : ℝ := max C₀ 1
  let A₀ : ℝ := max (4 * C₀ + 1) (100 * C₀ ^ 2 + 1)
  let T₀ : ℝ := max 3 (20736 * (4 * C₀_hi) ^ 8)
  let C : ℝ := max (T₀ ^ 3 / Real.sqrt (Real.log 2))
    (Real.exp (15 / 2) * (1 + (A₀ + 1) / 50))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun n hn u v huv B hBsub hBcard ↦ ?_⟩
  have hmainU := htechU n u v huv B hBsub hBcard
  have hn_posR : (0 : ℝ) < (n : ℝ) := by positivity
  have hA₀_nn : 0 ≤ A₀ := by positivity
  have hbridge : ∀ {p : ℝ}, twoCubeMu u v C₀ ≤ C * Real.sqrt (Real.log n) * (n : ℝ) ^ (-p) →
      ((({x ∈ twoCube u v | ∃ k : ℤ,
          C * Real.sqrt (Real.log n) * (n : ℝ) ^ (-p) <
            ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ)}).ncard :
          ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ)) := by
    intro p hmu_le
    have hsub : {x ∈ twoCube u v | ∃ k : ℤ,
          C * Real.sqrt (Real.log n) * (n : ℝ) ^ (-p) <
            ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ)} ⊆
        {x ∈ twoCube u v | twoCubeMu u v C₀ <
          ∫ θ in (0 : ℝ)..1, ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
            ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖} := by
      rintro x ⟨hx, k, hk⟩
      refine ⟨hx, lt_of_le_of_lt hmu_le (lt_of_lt_of_le hk ?_)⟩
      exact prob_dotProduct_eq_le_integral B x k
    have hfin : ({x ∈ twoCube u v | twoCubeMu u v C₀ <
        ∫ θ in (0 : ℝ)..1, ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
          ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖}).Finite := by
      refine Set.Finite.subset ?_ (fun _ h ↦ h.1)
      rw [← coe_twoCubeFinset u v]
      exact Finset.finite_toSet _
    have hnc : ({x ∈ twoCube u v | ∃ k : ℤ,
          C * Real.sqrt (Real.log n) * (n : ℝ) ^ (-p) <
            ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ)}).ncard ≤
        ({x ∈ twoCube u v | twoCubeMu u v C₀ <
          ∫ θ in (0 : ℝ)..1, ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
            ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖}).ncard :=
      Set.ncard_le_ncard hsub hfin
    exact (Nat.cast_le.mpr hnc).trans hmainU
  have h1 : twoCubeMu u v C₀ ≤ C * Real.sqrt (Real.log n) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    refine twoCubeMu_le_of_rate_bound hn hC₀_pos hA₀_nn (by norm_num) ?_
    have hr := twoCubeRate_le u v hC₀_pos 1
    have h1 := twoCubeCollisionCount_one_le u v
    have hterm_le : twoCubeTerm u v C₀ 1 ≤
        A₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) + Real.exp (-(n : ℝ) / C₀) := by
      rw [twoCubeTerm_def]
      simp only [PNat.val_ofNat]
      have hcnt : (twoCubeCollisionCount u v 1 : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by exact_mod_cast h1
      have hpow_eq : (n : ℝ) ^ ((2 * (1 : ℕ) : ℝ) + 1 / 2) =
          (n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_posR]
        congr 1; norm_num
      have hdiv_le : C₀ ^ (1 : ℕ) * (twoCubeCollisionCount u v 1 : ℝ) /
            (n : ℝ) ^ ((2 * (1 : ℕ) : ℝ) + 1 / 2) ≤
          (4 * C₀ + 1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hpow_eq, Real.rpow_neg hn_posR.le]
        have hnum : C₀ ^ 1 * (twoCubeCollisionCount u v 1 : ℝ) ≤ C₀ * (4 * (n : ℝ) ^ 2) := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_left hcnt hC₀_pos.le
        have hstep : C₀ ^ 1 * (twoCubeCollisionCount u v 1 : ℝ) /
              ((n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ)) ≤
            4 * C₀ * ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
          have hnn2 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_posR.ne'
          calc
            C₀ ^ 1 * (twoCubeCollisionCount u v 1 : ℝ) / ((n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ))
              ≤ (C₀ * (4 * (n : ℝ) ^ 2)) / ((n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ)) :=
                  div_le_div_of_nonneg_right hnum (by positivity)
            _ = 4 * C₀ * ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by field_simp
        exact hstep.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have hA_le : 4 * C₀ + 1 ≤ A₀ := le_max_left _ _
      have hA_mul : (4 * C₀ + 1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ A₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hn_posR.le _)
      linarith
    exact hr.trans hterm_le
  refine ⟨hbridge (by simpa [neg_div] using h1), fun hdiff ↦ ?_, fun hcard hweak ↦ ?_⟩
  · refine hbridge ?_
    refine twoCubeMu_le_of_rate_bound hn hC₀_pos hA₀_nn (by norm_num) ?_
    have hr := twoCubeRate_le u v hC₀_pos 1
    have h1 := twoCubeCollisionCount_one_le_of_injective hdiff
    have hterm_le : twoCubeTerm u v C₀ 1 ≤
        A₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) + Real.exp (-(n : ℝ) / C₀) := by
      rw [twoCubeTerm_def]
      simp only [PNat.val_ofNat]
      have hcnt : (twoCubeCollisionCount u v 1 : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast h1
      have hpow_eq : (n : ℝ) ^ ((2 * (1 : ℕ) : ℝ) + 1 / 2) =
          (n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
        calc
          (n : ℝ) ^ ((2 * (1 : ℕ) : ℝ) + 1 / 2) = (n : ℝ) ^ ((1 : ℝ) + 3 / 2) := by norm_num
          _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_add hn_posR 1 (3 / 2)
          _ = (n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [Real.rpow_one]
      have hdiv_le : C₀ ^ (1 : ℕ) * (twoCubeCollisionCount u v 1 : ℝ) /
            (n : ℝ) ^ ((2 * (1 : ℕ) : ℝ) + 1 / 2) ≤
          (4 * C₀ + 1) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [hpow_eq, Real.rpow_neg hn_posR.le]
        have hnum : C₀ ^ 1 * (twoCubeCollisionCount u v 1 : ℝ) ≤ C₀ * (4 * (n : ℝ)) := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_left hcnt hC₀_pos.le
        have hstep : C₀ ^ 1 * (twoCubeCollisionCount u v 1 : ℝ) /
              ((n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) ≤
            4 * C₀ * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          calc
            C₀ ^ 1 * (twoCubeCollisionCount u v 1 : ℝ) / ((n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ))
              ≤ (C₀ * (4 * (n : ℝ))) / ((n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) :=
                  div_le_div_of_nonneg_right hnum (by positivity)
            _ = 4 * C₀ * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by field_simp
        exact hstep.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have hA_le : 4 * C₀ + 1 ≤ A₀ := le_max_left _ _
      have hA_mul : (4 * C₀ + 1) * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ A₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hn_posR.le _)
      linarith
    exact hr.trans hterm_le
  · refine hbridge ?_
    have hdiff : Function.Injective (twoCubeDiff u v) := by
      have hcard_eq : (Finset.univ.image (twoCubeDiff u v)).card =
          (Finset.univ : Finset (Fin n)).card := by
        simpa [Fintype.card_fin] using hcard
      have hinj := Finset.card_image_iff.mp hcard_eq
      intro a b hab
      exact hinj (Finset.mem_univ a) (Finset.mem_univ b) hab
    refine twoCubeMu_le_of_rate_bound hn hC₀_pos hA₀_nn (by norm_num) ?_
    have hr := twoCubeRate_le u v hC₀_pos 2
    have h2 := twoCubeCollisionCount_two_le_of_isWeakSidon hdiff hweak
    have hterm_le : twoCubeTerm u v C₀ 2 ≤
        A₀ * (n : ℝ) ^ (-(5 / 2 : ℝ)) + Real.exp (-(n : ℝ) / C₀) := by
      rw [twoCubeTerm_def]
      simp only [PNat.val_ofNat]
      have hcnt : (twoCubeCollisionCount u v 2 : ℝ) ≤ 100 * (n : ℝ) ^ 2 := by exact_mod_cast h2
      have hpow_eq : (n : ℝ) ^ ((2 * (2 : ℕ) : ℝ) + 1 / 2) =
          (n : ℝ) ^ 2 * (n : ℝ) ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_posR]
        congr 1; norm_num
      have hdiv_le : C₀ ^ (2 : ℕ) * (twoCubeCollisionCount u v 2 : ℝ) /
            (n : ℝ) ^ ((2 * (2 : ℕ) : ℝ) + 1 / 2) ≤
          (100 * C₀ ^ 2 + 1) * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
        rw [hpow_eq, Real.rpow_neg hn_posR.le]
        have hnum : C₀ ^ 2 * (twoCubeCollisionCount u v 2 : ℝ) ≤
            C₀ ^ 2 * (100 * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hcnt (by positivity)
        have hstep : C₀ ^ 2 * (twoCubeCollisionCount u v 2 : ℝ) /
              ((n : ℝ) ^ 2 * (n : ℝ) ^ (5 / 2 : ℝ)) ≤
            100 * C₀ ^ 2 * ((n : ℝ) ^ (5 / 2 : ℝ))⁻¹ := by
          have hnn2 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_posR.ne'
          calc
            C₀ ^ 2 * (twoCubeCollisionCount u v 2 : ℝ) / ((n : ℝ) ^ 2 * (n : ℝ) ^ (5 / 2 : ℝ))
              ≤ (C₀ ^ 2 * (100 * (n : ℝ) ^ 2)) / ((n : ℝ) ^ 2 * (n : ℝ) ^ (5 / 2 : ℝ)) :=
                  div_le_div_of_nonneg_right hnum (by positivity)
            _ = 100 * C₀ ^ 2 * ((n : ℝ) ^ (5 / 2 : ℝ))⁻¹ := by field_simp
        exact hstep.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have hA_le : 100 * C₀ ^ 2 + 1 ≤ A₀ := le_max_right _ _
      have hA_mul : (100 * C₀ ^ 2 + 1) * (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤
          A₀ * (n : ℝ) ^ (-(5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hn_posR.le _)
      linarith
    exact hr.trans hterm_le

end ThreeRegimeMainTheorem

section NonVacuityWitness

/-- **Joint intended-domain non-vacuity witness for `thm_main1`**: constructs a concrete
5-dimensional two-cube (`n = 5 ≥ 2`) whose coordinate differences are the shifted Erdős parabola
Sidon set `{s + 1 | s ∈ Finset.erdosParabolaSidon 5}` (`Set.IsAddSidon` hence `IsWeakSidon` of
size `5`), together with a half-cube `B ⊆ pmOneFinset 5` of size `16 ≥ 2^{5/2}`, showing all
three regimes of `thm_main1` are jointly inhabited and yield an explicit good direction
`x ∈ twoCube u v`. -/
theorem thm_main1_nonvacuous_witness :
    ∃ C : ℝ, 0 < C ∧ ∃ (u v : Fin 5 → ℤ), (∀ j : Fin 5, u j ≠ v j) ∧
      (Finset.univ.image (twoCubeDiff u v)).card = 5 ∧
      IsWeakSidon (Finset.univ.image (twoCubeDiff u v)) ∧
      ∃ B : Finset (Fin 5 → ℤ), B ⊆ pmOneFinset 5 ∧ B.card = 16 ∧
        (2 : ℝ) ^ ((1 / 2 : ℝ) * 5) ≤ (B.card : ℝ) ∧
        ∃ x ∈ twoCube u v, ∀ k : ℤ,
          ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ) ≤
            C * Real.sqrt (Real.log 5) * (5 : ℝ) ^ (-(5 / 2 : ℝ)) := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let S_nat : Finset ℕ := Finset.erdosParabolaSidon 5
  have hS_card : S_nat.card = 5 := Finset.card_erdosParabolaSidon 5
  let e : Fin 5 ≃ S_nat := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let u : Fin 5 → ℤ := fun j ↦ ((e j).1 : ℤ)
  let v : Fin 5 → ℤ := fun _ ↦ (-1 : ℤ)
  have huv : ∀ j : Fin 5, u j ≠ v j := fun j ↦ by
    dsimp [u, v]
    omega
  have hdiff_eq : ∀ j : Fin 5, twoCubeDiff u v j = ((e j).1 : ℤ) + 1 := fun j ↦ by
    rw [twoCubeDiff_apply]
    dsimp [u, v]
    ring
  have hdiff_inj : Function.Injective (twoCubeDiff u v) := by
    intro j₁ j₂ h
    rw [hdiff_eq j₁, hdiff_eq j₂] at h
    have hnat : (e j₁).1 = (e j₂).1 := by omega
    exact e.injective (Subtype.ext hnat)
  have hcard5 : (Finset.univ.image (twoCubeDiff u v)).card = 5 := by
    rw [Finset.card_image_of_injective Finset.univ hdiff_inj, Finset.card_univ, Fintype.card_fin]
  have hSidon : Set.IsAddSidon ((Finset.univ.image (twoCubeDiff u v) : Finset ℤ) : Set ℤ) := by
    rw [Set.isAddSidon_iff]
    rintro a ha b hb c hc d hd habcd
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb hc hd
    rcases ha with ⟨ja, rfl⟩
    rcases hb with ⟨jb, rfl⟩
    rcases hc with ⟨jc, rfl⟩
    rcases hd with ⟨jd, rfl⟩
    rw [hdiff_eq ja, hdiff_eq jb, hdiff_eq jc, hdiff_eq jd] at habcd ⊢
    have hnat : (e ja).1 + (e jb).1 = (e jc).1 + (e jd).1 := by omega
    have hS_sidon := Set.isAddSidon_iff.mp
      (Finset.isAddSidon_erdosParabolaSidon (p := 5) (by decide))
    have hmem : ∀ j : Fin 5, (e j).1 ∈ (S_nat : Set ℕ) := fun j ↦ Finset.mem_coe.mpr (e j).2
    rcases hS_sidon (hmem ja) (hmem jb) (hmem jc) (hmem jd) hnat with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  have hweak : IsWeakSidon (Finset.univ.image (twoCubeDiff u v)) :=
    isWeakSidon_of_isAddSidon hSidon
  let B : Finset (Fin 5 → ℤ) := (pmOneFinset 5).filter fun y ↦ y 0 = 1
  have hBsub : B ⊆ pmOneFinset 5 := Finset.filter_subset _ _
  have hBcard : B.card = 16 := by
    have hbij : B.card = (pmOneFinset 4).card := by
      refine (Finset.card_bij (fun z _ ↦ Fin.cons (1 : ℤ) z) ?_ ?_ ?_).symm
      · intro z hz
        rw [mem_pmOneFinset_iff] at hz
        rw [Finset.mem_filter, mem_pmOneFinset_iff]
        exact ⟨fun i ↦ Fin.cases (Or.inl rfl) hz i, rfl⟩
      · intro z₁ _ z₂ _ hz
        ext i
        simpa using congrFun hz i.succ
      · intro y hy
        rw [Finset.mem_filter, mem_pmOneFinset_iff] at hy
        refine ⟨Fin.tail y, mem_pmOneFinset_iff.mpr fun j ↦ hy.1 j.succ, ?_⟩
        ext i
        exact Fin.cases hy.2.symm (fun _ ↦ rfl) i
    rw [hbij, card_pmOneFinset]
    norm_num
  have hBge : (2 : ℝ) ^ ((1 / 2 : ℝ) * 5) ≤ (B.card : ℝ) := by
    rw [hBcard]
    have hpow : (2 : ℝ) ^ ((1 / 2 : ℝ) * 5) ≤ (2 : ℝ) ^ (4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h16 : (2 : ℝ) ^ (4 : ℝ) = (16 : ℕ) := by norm_num
    exact hpow.trans_eq h16
  obtain ⟨C, hC_pos, hmain1⟩ := thm_main1 (1 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)
  have hbad := (hmain1 5 (by decide) u v huv B hBsub hBge).2.2 hcard5 hweak
  let BadSet : Set (Fin 5 → ℤ) := {x ∈ twoCube u v | ∃ k : ℤ,
    C * Real.sqrt (Real.log 5) * (5 : ℝ) ^ (-(5 / 2 : ℝ)) <
      ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ)}
  let Bad : Finset (Fin 5 → ℤ) := (twoCubeFinset u v).filter fun x ↦
    ∃ k : ℤ, C * Real.sqrt (Real.log 5) * (5 : ℝ) ^ (-(5 / 2 : ℝ)) <
      ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ)
  have hBad_eq : BadSet = (Bad : Set (Fin 5 → ℤ)) := by
    ext x
    simp [BadSet, Bad]
  have hBad_lt : Bad.card < (twoCubeFinset u v).card := by
    have hnc : (BadSet.ncard : ℝ) ≤ (2 : ℝ) ^ ((5 : ℕ) * (1 - 1 / 2 + 1 / 4 : ℝ)) := by
      simpa [BadSet] using hbad
    rw [hBad_eq, Set.ncard_coe_finset] at hnc
    have hpow : (2 : ℝ) ^ ((5 : ℕ) * (1 - 1 / 2 + 1 / 4 : ℝ)) < (2 : ℝ) ^ (4 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have h16 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
    have hcard_lt : Bad.card < 32 := by
      have hreal : (Bad.card : ℝ) < 32 := by linarith
      exact_mod_cast hreal
    rw [card_twoCubeFinset_of_ne huv]
    omega
  have hdiff : ((twoCubeFinset u v) \ Bad).Nonempty :=
    Finset.nonempty_of_ne_empty fun hemp ↦ by
      have hsub : twoCubeFinset u v ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      omega
  obtain ⟨x, hx⟩ := hdiff
  rw [Finset.mem_sdiff, Finset.mem_filter] at hx
  refine ⟨C, hC_pos, u, v, huv, hcard5, hweak, B, hBsub, hBcard, hBge, x, ?_, fun k ↦ ?_⟩
  · exact (coe_twoCubeFinset u v) ▸ Finset.mem_coe.mpr hx.1
  · by_contra hlt
    push Not at hlt
    exact hx.2 ⟨hx.1, k, hlt⟩

end NonVacuityWitness

end Papers.arxiv_1811_06510
