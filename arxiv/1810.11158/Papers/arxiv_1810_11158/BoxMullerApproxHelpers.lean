/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Papers.arxiv_1810_11158.InverseApprox

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Box–Muller Transform Approximation (Section 3.2.1, Theorem 3.6)

This module formalizes the Box–Muller approximation theorem (Section 3.2.1 of
`arXiv:1810.11158v1`):

- **Theorem 3.6 (`box_muller_approx`)**: For any accuracy `ε > 0` and mistake measure `ζ > 0`,
  there exists a pure ReLU neural network `Φ : ℝ² → ℝ²` of size `poly(ln(1/ε), ln(1/ζ))` and a
  measurable set `A ⊆ [0, 1]²` with `volume A < ζ` such that on `[0, 1]² \ A`, `Φ(x₁, x₂)`
  approximates the Box–Muller transform
  `(√(-2 ln x₁) cos(2π x₂), √(-2 ln x₁) sin(2π x₂))`
  to within `ε` in every coordinate.

We construct the radial factor `x₁ ↦ √(-2 ln x₁)` by inverting `r ↦ -exp(-r² / 2)` via
`powerseries` and Lemma 3.2 (`inverseapprox_of_deriv`), approximate `cos(2π x₂)` and `sin(2π x₂)`
via their Maclaurin polynomials and `powerseries`, and combine them with `ANN.mulRelu`.
-/

public section

noncomputable section

open MeasureTheory Set Finset Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1810_11158

/-! ### 1. Simultaneous Maclaurin Remainder Bounds for `cos` and `sin` -/

/-- Maclaurin coefficient of `x^j / j!` in `cos x`. -/
private def cosCoeff (j : ℕ) : ℝ :=
  if j % 2 = 0 then (-1 : ℝ) ^ (j / 2) else 0

/-- Maclaurin coefficient of `x^j / j!` in `sin x`. -/
private def sinCoeff (j : ℕ) : ℝ :=
  if j % 2 = 1 then (-1 : ℝ) ^ (j / 2) else 0

private lemma abs_cosCoeff_le_one (j : ℕ) : |cosCoeff j| ≤ 1 := by
  unfold cosCoeff; split_ifs <;> simp

private lemma abs_sinCoeff_le_one (j : ℕ) : |sinCoeff j| ≤ 1 := by
  unfold sinCoeff; split_ifs <;> simp

private lemma cosCoeff_succ (j : ℕ) : cosCoeff (j + 1) = -sinCoeff j := by
  unfold cosCoeff sinCoeff
  by_cases h : j % 2 = 0
  · have h1 : (j + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have hj : j % 2 = 1 := by omega
    have h1 : (j + 1) % 2 = 0 := by omega
    have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
    simp only [h1, hj, ↓reduceIte, hdiv, pow_succ]
    ring

private lemma sinCoeff_succ (j : ℕ) : sinCoeff (j + 1) = cosCoeff j := by
  unfold cosCoeff sinCoeff
  by_cases h : j % 2 = 0
  · have h1 : (j + 1) % 2 = 1 := by omega
    have hdiv : (j + 1) / 2 = j / 2 := by omega
    simp [h, h1, hdiv]
  · have hj : j % 2 = 1 := by omega
    have h1 : (j + 1) % 2 = 0 := by omega
    simp [h, h1]

/-- Simultaneous Taylor remainder bound for `cos` and `sin`: for all `n : ℕ` and `x : ℝ`,
`|cos x - ∑_{j < n} cosCoeff j * x^j / j!| ≤ |x|^n / n!` and
`|sin x - ∑_{j < n} sinCoeff j * x^j / j!| ≤ |x|^n / n!`. -/
private theorem abs_cos_sin_sub_taylor_le :
    ∀ (n : ℕ) (x : ℝ),
      |Real.cos x - ∑ j ∈ Finset.range n, cosCoeff j * x ^ j / (j.factorial : ℝ)| ≤
        |x| ^ n / (n.factorial : ℝ) ∧
      |Real.sin x - ∑ j ∈ Finset.range n, sinCoeff j * x ^ j / (j.factorial : ℝ)| ≤
        |x| ^ n / (n.factorial : ℝ)
  | 0, x => by
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one]
      exact ⟨Real.abs_cos_le_one x, Real.abs_sin_le_one x⟩
  | n + 1, x => by
      let Rc : ℝ → ℝ := fun t ↦
        Real.cos t - ∑ j ∈ Finset.range (n + 1), cosCoeff j * t ^ j / (j.factorial : ℝ)
      let Rs : ℝ → ℝ := fun t ↦
        Real.sin t - ∑ j ∈ Finset.range (n + 1), sinCoeff j * t ^ j / (j.factorial : ℝ)
      let RcPrev : ℝ → ℝ := fun t ↦
        Real.cos t - ∑ j ∈ Finset.range n, cosCoeff j * t ^ j / (j.factorial : ℝ)
      let RsPrev : ℝ → ℝ := fun t ↦
        Real.sin t - ∑ j ∈ Finset.range n, sinCoeff j * t ^ j / (j.factorial : ℝ)
      have hderiv_poly : ∀ (a : ℕ → ℝ) (t : ℝ),
          HasDerivAt (fun u : ℝ ↦ ∑ j ∈ Finset.range (n + 1), a j * u ^ j / (j.factorial : ℝ))
            (∑ j ∈ Finset.range n, a (j + 1) * t ^ j / (j.factorial : ℝ)) t := fun a t ↦ by
        have hterm : ∀ j ∈ Finset.range (n + 1),
            HasDerivAt (fun u : ℝ ↦ a j * u ^ j / (j.factorial : ℝ))
              (if j = 0 then 0 else a j * t ^ (j - 1) / ((j - 1).factorial : ℝ)) t := by
          intro j _
          cases j with
          | zero => simp [hasDerivAt_const]
          | succ j' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            have h1 := ((hasDerivAt_pow (j' + 1) t).const_mul (a (j' + 1))).div_const
              ((j' + 1).factorial : ℝ)
            convert h1 using 1
            rw [Nat.factorial_succ]; push_cast
            have hfac_ne : (j'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hj1_ne : (j' : ℝ) + 1 ≠ 0 := by positivity
            field_simp
        have htot := HasDerivAt.fun_sum hterm
        convert htot using 1
        rw [Finset.sum_range_succ' (fun j ↦ if j = 0 then (0 : ℝ)
          else a j * t ^ (j - 1) / ((j - 1).factorial : ℝ)) n]
        simp
      have hRc_deriv : ∀ t : ℝ, HasDerivAt Rc (-RsPrev t) t := fun t ↦ by
        have hsub := (Real.hasDerivAt_cos t).sub (hderiv_poly cosCoeff t)
        convert hsub using 1
        dsimp only [RsPrev]
        simp_rw [cosCoeff_succ, neg_mul, neg_div, Finset.sum_neg_distrib]
        ring
      have hRs_deriv : ∀ t : ℝ, HasDerivAt Rs (RcPrev t) t := fun t ↦ by
        have hsub := (Real.hasDerivAt_sin t).sub (hderiv_poly sinCoeff t)
        convert hsub using 1
        dsimp only [RcPrev]
        simp_rw [sinCoeff_succ]
      have hRc0 : Rc 0 = 0 := by
        dsimp only [Rc]; rw [Real.cos_zero, Finset.sum_range_succ']; simp [cosCoeff]
      have hRs0 : Rs 0 = 0 := by
        dsimp only [Rs]; rw [Real.sin_zero, Finset.sum_range_succ']; simp [sinCoeff]
      have hint_bound : ∀ g : ℝ → ℝ, Continuous g →
          (∀ t, |g t| ≤ |t| ^ n / (n.factorial : ℝ)) →
          |∫ t in (0 : ℝ)..x, g t| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        intro g hg hgb
        rcases le_total 0 x with hx | hx
        · calc |∫ t in (0 : ℝ)..x, g t|
              ≤ ∫ t in (0 : ℝ)..x, |g t| := intervalIntegral.abs_integral_le_integral_abs hx
            _ ≤ ∫ t in (0 : ℝ)..x, t ^ n / (n.factorial : ℝ) := by
                refine intervalIntegral.integral_mono_on hx (hg.abs.intervalIntegrable 0 x)
                  (((continuous_pow n).div_const _).intervalIntegrable 0 x) fun t ht ↦ ?_
                simpa [abs_of_nonneg ht.1] using hgb t
            _ = x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
                rw [intervalIntegral.integral_div, integral_pow, zero_pow (by omega), sub_zero,
                  Nat.factorial_succ]
                push_cast; field_simp
            _ = |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by rw [abs_of_nonneg hx]
        · rw [intervalIntegral.integral_symm, abs_neg]
          calc |∫ t in x..(0 : ℝ), g t|
              ≤ ∫ t in x..(0 : ℝ), |g t| := intervalIntegral.abs_integral_le_integral_abs hx
            _ ≤ ∫ t in x..(0 : ℝ), (-t) ^ n / (n.factorial : ℝ) := by
                refine intervalIntegral.integral_mono_on hx (hg.abs.intervalIntegrable x 0)
                  (((continuous_neg.pow n).div_const _).intervalIntegrable x 0) fun t ht ↦ ?_
                simpa [abs_of_nonpos ht.2] using hgb t
            _ = (-x) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
                have hsub : ∫ t in x..(0 : ℝ), (-t) ^ n = (-x) ^ (n + 1) / ((n : ℝ) + 1) := by
                  have hderiv : ∀ t : ℝ,
                      HasDerivAt (fun u : ℝ ↦ -((-u) ^ (n + 1) / ((n : ℝ) + 1))) ((-t) ^ n) t := by
                    intro t
                    have h1 := ((HasDerivAt.fun_pow (hasDerivAt_neg t) (n + 1)).div_const
                      ((n : ℝ) + 1)).neg
                    convert h1 using 1
                    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
                    push_cast; field_simp
                  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
                    ((continuous_neg.pow n).intervalIntegrable x 0)]
                  simp [zero_pow (by omega : n + 1 ≠ 0)]
                rw [intervalIntegral.integral_div, hsub, Nat.factorial_succ]
                push_cast; field_simp
            _ = |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by rw [abs_of_nonpos hx]
      have hRc_ftc : ∫ t in (0 : ℝ)..x, -RsPrev t = Rc x := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hRc_deriv t)
          ((by fun_prop : Continuous fun t ↦ -RsPrev t).intervalIntegrable 0 x)
        rw [hRc0, sub_zero] at h; exact h
      have hRs_ftc : ∫ t in (0 : ℝ)..x, RcPrev t = Rs x := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hRs_deriv t)
          ((by fun_prop : Continuous RcPrev).intervalIntegrable 0 x)
        rw [hRs0, sub_zero] at h; exact h
      constructor
      · change |Rc x| ≤ _
        rw [← hRc_ftc]
        exact hint_bound (fun t ↦ -RsPrev t) (by fun_prop) fun t ↦ by
          rw [abs_neg]; exact (abs_cos_sin_sub_taylor_le n t).2
      · change |Rs x| ≤ _
        rw [← hRs_ftc]
        exact hint_bound RcPrev (by fun_prop) fun t ↦ (abs_cos_sin_sub_taylor_le n t).1

/-! ### 2. Polylog-Size ReLU Approximations for `cos(2πx)`, `sin(2πx)`, and `-exp(-r²/2)` -/

/-- Uniform approximation of any bounded-coefficient Taylor series on `[-M, M]` (`M ≥ 1`) by a
ReLU network of size `poly(d, ln M, ln(1/ε))`. -/
private lemma poly_linear_readout_approx (d : ℕ) (coeff : Fin (d + 1) → ℝ)
    (hcoeff : ∀ j, |coeff j| ≤ 1) {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) :
    ∃ Φ : NeuralNetwork.ANN,
      Φ.inDim = 1 ∧ Φ.outDim = 1 ∧
      (totalNodes Φ : ℝ) ≤
        64 * ((d : ℝ) + 1) ^ 4 *
          (Real.log (max M 2) + Real.log (max (1 / (ε / ((d : ℝ) + 1))) 2) + 4) + 2 ∧
      ∀ (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (x : ℝ), |x| ≤ M →
        |realizeScalar Φ hin hout x - ∑ j : Fin (d + 1), coeff j * x ^ j.val| ≤ ε := by
  set ε' : ℝ := ε / ((d : ℝ) + 1)
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨Φ_pow, hin_pow, hout_pow, hnodes_pow, herr_pow⟩ := powerseries d hM hε'_pos
  let readout : NeuralNetwork.ANN :=
    NeuralNetwork.ANN.affineANN (Matrix.of fun (_ : Fin 1) (j : Fin (d + 1)) ↦ coeff j) 0
  let Φ : NeuralNetwork.ANN :=
    readout.comp Φ_pow (by rw [NeuralNetwork.ANN.inDim_affineANN, hout_pow])
  have hin_Φ : Φ.inDim = 1 := hin_pow
  have hout_Φ : Φ.outDim = 1 := rfl
  have htot_le : totalNodes Φ ≤ totalNodes Φ_pow := by
    have hlen : Φ.length = Φ_pow.length := by
      dsimp only [Φ]; rw [NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_affineANN]
      have := Φ_pow.one_le_length; omega
    have hhid : hiddenNodes Φ = hiddenNodes Φ_pow := by
      rw [hiddenNodes_def, hiddenNodes_def, hlen]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact NeuralNetwork.ANN.dimAt_comp_of_lt _ _ _ (Finset.mem_Ico.mp hj).2
    rw [totalNodes_eq_inDim_add_hiddenNodes_add_outDim,
      totalNodes_eq_inDim_add_hiddenNodes_add_outDim,
      hin_Φ, hout_Φ, hin_pow, hout_pow, hhid]
    omega
  refine ⟨Φ, hin_Φ, hout_Φ, by
    have htot_r : (totalNodes Φ : ℝ) ≤ (totalNodes Φ_pow : ℝ) := by exact_mod_cast htot_le
    linarith, ?_⟩
  intro hin hout x hx
  have heval : realizeScalar Φ hin hout x =
      ∑ j : Fin (d + 1), coeff j * Φ_pow.realizeAt NeuralNetwork.relu hin_pow hout_pow ![x] j := by
    rw [realizeScalar_def]
    have hc := congrFun (NeuralNetwork.ANN.realizeAt_comp readout Φ_pow
      (by rw [NeuralNetwork.ANN.inDim_affineANN, hout_pow]) NeuralNetwork.relu
      hin_pow hout_pow (NeuralNetwork.ANN.inDim_affineANN _ _)
      (NeuralNetwork.ANN.outDim_affineANN _ _) ![x]) 0
    rw [hc]
    change ((Matrix.of fun (_ : Fin 1) (j : Fin (d + 1)) ↦ coeff j).mulVec
      (Φ_pow.realizeAt NeuralNetwork.relu hin_pow hout_pow ![x]) + (0 : Fin 1 → ℝ)) 0 = _
    simp [Matrix.mulVec, dotProduct]
  rw [heval, ← Finset.sum_sub_distrib]
  have hrew : ∑ j : Fin (d + 1),
      (coeff j * Φ_pow.realizeAt NeuralNetwork.relu hin_pow hout_pow ![x] j -
        coeff j * x ^ j.val) =
      ∑ j : Fin (d + 1),
        coeff j * (Φ_pow.realizeAt NeuralNetwork.relu hin_pow hout_pow ![x] j - x ^ j.val) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew]
  calc |∑ j : Fin (d + 1),
          coeff j * (Φ_pow.realizeAt NeuralNetwork.relu hin_pow hout_pow ![x] j - x ^ j.val)|
      ≤ ∑ j : Fin (d + 1),
          |coeff j * (Φ_pow.realizeAt NeuralNetwork.relu hin_pow hout_pow ![x] j - x ^ j.val)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (d + 1),
          |coeff j| * |Φ_pow.realizeAt NeuralNetwork.relu hin_pow hout_pow ![x] j - x ^ j.val| :=
        Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ _j : Fin (d + 1), 1 * ε' := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul (hcoeff j) (herr_pow hin_pow hout_pow x hx j) (abs_nonneg _) zero_le_one
    _ = ((d : ℝ) + 1) * ε' := by simp
    _ = ε := by dsimp only [ε']; exact mul_div_cancel₀ ε (by positivity)

/-- Helper: factorial upper bound `M^n / n! ≤ ε / 2` when `n ≥ 2 e M + 2 log(max(1/ε) 2) + 4`. -/
private lemma pow_div_factorial_le_half {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε)
    {n : ℕ} (hn : 2 * Real.exp 1 * M + 2 * Real.log (max (1 / ε) 2) + 4 ≤ (n : ℝ)) :
    M ^ n / (n.factorial : ℝ) ≤ ε / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 ≤ Real.log (max (1 / ε) 2) := Real.log_nonneg (by linarith [le_max_right (1 / ε) 2])
    nlinarith [Real.exp_pos 1]
  have hfac : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ (Real.exp 1) ^ n := by
    have h1 := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
    have h2 : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
      rw [← Real.exp_nat_mul, mul_one]
    exact h2 ▸ h1
  have hinv_fac : 1 / (n.factorial : ℝ) ≤ (Real.exp 1 / (n : ℝ)) ^ n := by
    rw [div_pow, le_div_iff₀ (pow_pos hn_pos n)]
    calc 1 / (n.factorial : ℝ) * (n : ℝ) ^ n = (n : ℝ) ^ n / (n.factorial : ℝ) := by ring
      _ ≤ (Real.exp 1) ^ n := hfac
  have hratio : Real.exp 1 * M / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos]
    have : 0 ≤ Real.log (max (1 / ε) 2) := Real.log_nonneg (by linarith [le_max_right (1 / ε) 2])
    linarith [Real.exp_pos 1]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h
  have h2pow : (1 / 2 : ℝ) ^ n ≤ ε / 2 := by
    set L := Real.log (max (1 / ε) 2)
    have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith [le_max_right (1 / ε) 2])
    have hexp_le : L + 2 ≤ (n : ℝ) * Real.log 2 := by nlinarith [Real.exp_pos 1]
    have h2ge : Real.exp (L + 2) ≤ (2 : ℝ) ^ n := by
      calc Real.exp (L + 2) ≤ Real.exp ((n : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hexp_le
        _ = (2 : ℝ) ^ n := by rw [mul_comm, ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast]
    have h2e : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hεe : 1 / ε ≤ Real.exp L := by
      rw [show Real.exp L = max (1 / ε) 2 from
        Real.exp_log (lt_of_lt_of_le two_pos (le_max_right _ _))]
      exact le_max_left _ _
    have hprod : 2 / ε ≤ (2 : ℝ) ^ n := by
      calc 2 / ε = 2 * (1 / ε) := by ring
        _ ≤ Real.exp 2 * Real.exp L := by gcongr
        _ = Real.exp (L + 2) := by rw [← Real.exp_add]; ring_nf
        _ ≤ (2 : ℝ) ^ n := h2ge
    rw [one_div, inv_pow, ← one_div, div_le_iff₀ (pow_pos two_pos n)]
    have : 2 ≤ (2 : ℝ) ^ n * ε := (div_le_iff₀ hε).mp hprod
    linarith
  calc M ^ n / (n.factorial : ℝ) = M ^ n * (1 / (n.factorial : ℝ)) := by ring
    _ ≤ M ^ n * (Real.exp 1 / (n : ℝ)) ^ n := by gcongr
    _ = (Real.exp 1 * M / (n : ℝ)) ^ n := by rw [← mul_pow]; congr 1; ring
    _ ≤ (1 / 2 : ℝ) ^ n := by gcongr
    _ ≤ ε / 2 := h2pow

/-- Polylog-size ReLU approximation of `x ↦ cos (2π x)` and `x ↦ sin (2π x)` on `[0, 1]`. -/
lemma trigTwoPi_approx (isSin : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : NeuralNetwork.ANN,
      Φ.inDim = 1 ∧ Φ.outDim = 1 ∧
      (totalNodes Φ : ℝ) ≤ 10 ^ 8 * (Real.log (max (1 / ε) 2) + 4) ^ 5 ∧
      ∀ (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
        |realizeScalar Φ hin hout x -
          (if isSin then Real.sin (2 * Real.pi * x) else Real.cos (2 * Real.pi * x))| ≤ ε := by
  set L : ℝ := Real.log (max (1 / ε) 2)
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith [le_max_right (1 / ε) 2])
  set d : ℕ := Nat.ceil (2 * Real.exp 1 * 7 + 2 * L + 4)
  have hd_ge : 2 * Real.exp 1 * 7 + 2 * L + 4 ≤ (d : ℝ) := Nat.le_ceil _
  let coeff : Fin (d + 1) → ℝ := fun j ↦
    (if isSin then sinCoeff j.val else cosCoeff j.val) / (j.val.factorial : ℝ)
  have hcoeff : ∀ j : Fin (d + 1), |coeff j| ≤ 1 := fun j ↦ by
    dsimp only [coeff]
    rw [abs_div, abs_of_pos (a := (j.val.factorial : ℝ))
      (Nat.cast_pos.mpr (Nat.factorial_pos j.val))]
    have hnum : |if isSin then sinCoeff j.val else cosCoeff j.val| ≤ 1 := by
      cases isSin
      · simpa using abs_cosCoeff_le_one j.val
      · simpa using abs_sinCoeff_le_one j.val
    have hden : (1 : ℝ) ≤ (j.val.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j.val
    exact (div_le_one (by positivity)).mpr (hnum.trans hden)
  obtain ⟨Φ_p, hin_p, hout_p, hnodes_p, herr_p⟩ :=
    poly_linear_readout_approx d coeff hcoeff (M := 7) (by norm_num) (ε := ε / 2) (by positivity)
  -- Prepend linear scaling `x ↦ 2π x`
  let scale : NeuralNetwork.ANN :=
    NeuralNetwork.ANN.matrixANN (Matrix.of fun (_ _ : Fin 1) ↦ 2 * Real.pi)
  let Φ : NeuralNetwork.ANN :=
    Φ_p.comp scale (by rw [hin_p, NeuralNetwork.ANN.outDim_matrixANN])
  have hin_Φ : Φ.inDim = 1 := rfl
  have hout_Φ : Φ.outDim = 1 := hout_p
  have htot_eq : totalNodes Φ = totalNodes Φ_p := by
    have hlen : Φ.length = Φ_p.length := by
      dsimp only [Φ]; rw [NeuralNetwork.ANN.length_comp, NeuralNetwork.ANN.length_matrixANN]
      have := Φ_p.one_le_length; omega
    have hhid : hiddenNodes Φ = hiddenNodes Φ_p := by
      rw [hiddenNodes_def, hiddenNodes_def, hlen]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      dsimp only [Φ]
      rw [NeuralNetwork.ANN.dimAt_comp_of_le _ _ _
          (by rw [NeuralNetwork.ANN.length_matrixANN]; exact hj1),
        NeuralNetwork.ANN.length_matrixANN]
      simp
    rw [totalNodes_eq_inDim_add_hiddenNodes_add_outDim,
      totalNodes_eq_inDim_add_hiddenNodes_add_outDim,
      hin_Φ, hout_Φ, hin_p, hout_p, hhid]
  refine ⟨Φ, hin_Φ, hout_Φ, ?_, ?_⟩
  · -- Polylog node bound
    have hd_le : (d : ℝ) + 1 ≤ 12 * (L + 4) := by
      have h1 : (d : ℝ) < 2 * Real.exp 1 * 7 + 2 * L + 4 + 1 := Nat.ceil_lt_add_one (by positivity)
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith
    have hlog7 : Real.log (max (7 : ℝ) 2) ≤ 2 := by
      rw [max_eq_left (by norm_num : (2 : ℝ) ≤ 7)]
      have h7e : (7 : ℝ) ≤ Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
        simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
      calc Real.log 7 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h7e
        _ = 2 := Real.log_exp 2
    have hlog_eps : Real.log (max (1 / (ε / 2 / ((d : ℝ) + 1))) 2) ≤ 2 * (L + 4) := by
      have hrew : 1 / (ε / 2 / ((d : ℝ) + 1)) = 2 * ((d : ℝ) + 1) * (1 / ε) := by field_simp
      have hmax : max (1 / (ε / 2 / ((d : ℝ) + 1))) 2 ≤
          2 * ((d : ℝ) + 1) * max (1 / ε) 2 := by
        apply max_le
        · rw [hrew]; gcongr; exact le_max_left _ _
        · have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
          have : (2 : ℝ) ≤ max (1 / ε) 2 := le_max_right _ _
          nlinarith
      have h2d : 2 * ((d : ℝ) + 1) ≤ Real.exp (L + 8) := by
        have h1 : 2 * ((d : ℝ) + 1) ≤ 24 * (L + 4) := by linarith
        have h4 : (L + 8) ^ 4 / 24 ≤ Real.exp (L + 8) := by
          have := Real.pow_div_factorial_le_exp (L + 8) (by linarith) 4
          simpa [Nat.factorial] using this
        have hpoly4 : (L + 8) ^ 4 / 24 - 24 * (L + 4) =
            L ^ 4 / 24 + 4 / 3 * L ^ 3 + 16 * L ^ 2 + 184 / 3 * L + 224 / 3 := by ring
        have hge : 24 * (L + 4) ≤ (L + 8) ^ 4 / 24 := by
          nlinarith [pow_nonneg hL_nn 4, pow_nonneg hL_nn 3, sq_nonneg L]
        exact h1.trans (hge.trans h4)
      calc Real.log (max (1 / (ε / 2 / ((d : ℝ) + 1))) 2)
          ≤ Real.log (2 * ((d : ℝ) + 1) * max (1 / ε) 2) := Real.log_le_log (by positivity) hmax
        _ = Real.log (2 * ((d : ℝ) + 1)) + L := Real.log_mul (by positivity) (by positivity)
        _ ≤ (L + 8) + L := by
            have := Real.log_le_log (by positivity) h2d
            rw [Real.log_exp] at this; linarith
        _ = 2 * (L + 4) := by ring
    have hlog_sum_nn : 0 ≤ Real.log (max (7 : ℝ) 2) +
        Real.log (max (1 / (ε / 2 / ((d : ℝ) + 1))) 2) + 4 := by
      have h1 : 0 ≤ Real.log (max (7 : ℝ) 2) := Real.log_nonneg (by norm_num)
      have h2 : 0 ≤ Real.log (max (1 / (ε / 2 / ((d : ℝ) + 1))) 2) :=
        Real.log_nonneg (by linarith [le_max_right (1 / (ε / 2 / ((d : ℝ) + 1))) 2])
      linarith
    have hlog_sum : Real.log (max (7 : ℝ) 2) +
        Real.log (max (1 / (ε / 2 / ((d : ℝ) + 1))) 2) + 4 ≤ 4 * (L + 4) := by linarith
    have hpow4 : ((d : ℝ) + 1) ^ 4 ≤ (12 * (L + 4)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hd_le 4
    have htot_r : (totalNodes Φ : ℝ) = (totalNodes Φ_p : ℝ) := by exact_mod_cast htot_eq
    have hbd : (totalNodes Φ : ℝ) ≤ 64 * (12 * (L + 4)) ^ 4 * (4 * (L + 4)) + 2 := by
      rw [htot_r]
      have hmul : 64 * ((d : ℝ) + 1) ^ 4 * (Real.log (max (7 : ℝ) 2) +
            Real.log (max (1 / (ε / 2 / ((d : ℝ) + 1))) 2) + 4) ≤
          64 * (12 * (L + 4)) ^ 4 * (4 * (L + 4)) := by gcongr
      linarith
    have h1_le : (1 : ℝ) ≤ (L + 4) ^ 5 := one_le_pow₀ (by linarith)
    have hcoeff_eq : 64 * (12 * (L + 4)) ^ 4 * (4 * (L + 4)) = 5308416 * (L + 4) ^ 5 := by ring
    linarith
  · -- Uniform accuracy on `[0, 1]`
    intro hin hout x hx
    have hreal : realizeScalar Φ hin hout x =
        realizeScalar Φ_p hin_p hout_p (2 * Real.pi * x) := by
      rw [realizeScalar_def, realizeScalar_def]
      have hc := congrFun (NeuralNetwork.ANN.realizeAt_comp Φ_p scale
        (by rw [hin_p, NeuralNetwork.ANN.outDim_matrixANN]) NeuralNetwork.relu
        (NeuralNetwork.ANN.inDim_matrixANN _) (NeuralNetwork.ANN.outDim_matrixANN _)
        hin_p hout_p ![x]) 0
      have hs : scale.realizeAt NeuralNetwork.relu (NeuralNetwork.ANN.inDim_matrixANN _)
          (NeuralNetwork.ANN.outDim_matrixANN _) ![x] = ![2 * Real.pi * x] := by
        funext i; fin_cases i; simp [scale, NeuralNetwork.ANN.realizeAt]; ring
      rw [hs] at hc
      exact hc
    rw [hreal]
    set θ := 2 * Real.pi * x
    have hθ_abs : |θ| ≤ 7 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) hx.1)]
      have hpi : Real.pi < 3.5 := by linarith [Real.pi_lt_d2]
      nlinarith [hx.1, hx.2, Real.pi_pos]
    have h1 := herr_p hin_p hout_p θ hθ_abs
    have hsum_eq : ∑ j : Fin (d + 1), coeff j * θ ^ j.val =
        ∑ j ∈ Finset.range (d + 1),
          (if isSin then sinCoeff j else cosCoeff j) * θ ^ j / (j.factorial : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦
        (if isSin then sinCoeff j else cosCoeff j) / (j.factorial : ℝ) * θ ^ j) (d + 1)]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq] at h1
    have htrunc : |(if isSin then Real.sin θ else Real.cos θ) -
        ∑ j ∈ Finset.range (d + 1),
          (if isSin then sinCoeff j else cosCoeff j) * θ ^ j / (j.factorial : ℝ)| ≤
        |θ| ^ (d + 1) / ((d + 1).factorial : ℝ) := by
      cases isSin
      · simpa using (abs_cos_sin_sub_taylor_le (d + 1) θ).1
      · simpa using (abs_cos_sin_sub_taylor_le (d + 1) θ).2
    have htail : |θ| ^ (d + 1) / ((d + 1).factorial : ℝ) ≤ ε / 2 := by
      calc |θ| ^ (d + 1) / ((d + 1).factorial : ℝ)
          ≤ (7 : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ) := by gcongr
        _ ≤ ε / 2 := pow_div_factorial_le_half (by norm_num) hε (by push_cast; linarith)
    have htri := abs_add_le
      (realizeScalar Φ_p hin_p hout_p θ -
        ∑ j ∈ Finset.range (d + 1),
          (if isSin then sinCoeff j else cosCoeff j) * θ ^ j / (j.factorial : ℝ))
      ((∑ j ∈ Finset.range (d + 1),
          (if isSin then sinCoeff j else cosCoeff j) * θ ^ j / (j.factorial : ℝ)) -
        (if isSin then Real.sin θ else Real.cos θ))
    rw [sub_add_sub_cancel, abs_sub_comm (∑ j ∈ Finset.range (d + 1), _)] at htri
    linarith

/-- Polylog-size ReLU approximation of `r ↦ -exp (-r^2 / 2)` on `[-R, R]` (`R ≥ 1`). -/
lemma negExpHalfSq_approx {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ Φ : NeuralNetwork.ANN,
      Φ.inDim = 1 ∧ Φ.outDim = 1 ∧
      (totalNodes Φ : ℝ) ≤ 10 ^ 8 * (R ^ 2 + Real.log (max (1 / ε) 2) + 4) ^ 6 ∧
      ∀ (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (r : ℝ), |r| ≤ R →
        |realizeScalar Φ hin hout r - (-Real.exp (-(r ^ 2 / 2)))| ≤ ε := by
  set L : ℝ := Real.log (max (1 / ε) 2)
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith [le_max_right (1 / ε) 2])
  set N : ℕ := Nat.ceil (2 * Real.exp 1 * (R ^ 2 / 2) + 2 * L + 4)
  have hN_ge : 2 * Real.exp 1 * (R ^ 2 / 2) + 2 * L + 4 ≤ (N : ℝ) := Nat.le_ceil _
  let coeff : Fin (2 * N + 1) → ℝ := fun j ↦
    if j.val % 2 = 0 then
      let k := j.val / 2;
      -((-1 : ℝ) ^ k / ((k.factorial : ℝ) * 2 ^ k))
    else 0
  have hcoeff : ∀ j : Fin (2 * N + 1), |coeff j| ≤ 1 := fun j ↦ by
    dsimp only [coeff]
    split_ifs with h
    · set k := j.val / 2
      rw [abs_neg, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ) * 2 ^ k)]
      have h1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      exact (div_le_one (by positivity)).mpr (by nlinarith)
    · simp
  obtain ⟨Φ, hin, hout, hnodes, herr⟩ :=
    poly_linear_readout_approx (2 * N) coeff hcoeff hR (ε := ε / 2) (by positivity)
  refine ⟨Φ, hin, hout, ?_, ?_⟩
  · -- Poly bound in `R^2 + L + 4`
    set S : ℝ := R ^ 2 + L + 4
    have hS_ge4 : 4 ≤ S := by dsimp [S]; nlinarith
    have h2N1 : ((2 * N : ℕ) : ℝ) + 1 ≤ 8 * S := by
      have h1 : (N : ℝ) < 2 * Real.exp 1 * (R ^ 2 / 2) + 2 * L + 4 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      push_cast; nlinarith
    have hlogR : Real.log (max R 2) ≤ S := by
      have hR2 : max R 2 ≤ R ^ 2 + 2 := max_le (by nlinarith) (by nlinarith)
      have hlog_le : Real.log (max R 2) ≤ max R 2 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < max R 2)]
      linarith
    have hlog_eps : Real.log (max (1 / (ε / 2 / (((2 * N : ℕ) : ℝ) + 1))) 2) ≤ 3 * S := by
      have hrew : 1 / (ε / 2 / (((2 * N : ℕ) : ℝ) + 1)) =
          2 * (((2 * N : ℕ) : ℝ) + 1) * (1 / ε) := by field_simp
      have hmax : max (1 / (ε / 2 / (((2 * N : ℕ) : ℝ) + 1))) 2 ≤
          2 * (((2 * N : ℕ) : ℝ) + 1) * max (1 / ε) 2 := by
        apply max_le
        · rw [hrew]; gcongr; exact le_max_left _ _
        · have : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (2 * N)]
          have : (2 : ℝ) ≤ max (1 / ε) 2 := le_max_right _ _
          nlinarith
      have h2N_exp : 2 * (((2 * N : ℕ) : ℝ) + 1) ≤ Real.exp (2 * S) := by
        have h1 : 2 * (((2 * N : ℕ) : ℝ) + 1) ≤ 16 * S := by linarith
        have h4 : (2 * S) ^ 4 / 24 ≤ Real.exp (2 * S) := by
          have := Real.pow_div_factorial_le_exp (2 * S) (by linarith) 4
          simpa [Nat.factorial] using this
        have hS3 : (64 : ℝ) ≤ S ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hS_ge4 3
          norm_num at this; exact this
        have hpoly : 16 * S ≤ (2 * S) ^ 4 / 24 := by
          have h4eq : (2 * S) ^ 4 / 24 = (2 / 3 : ℝ) * S * S ^ 3 := by ring
          rw [h4eq]; nlinarith
        exact h1.trans (hpoly.trans h4)
      calc Real.log (max (1 / (ε / 2 / (((2 * N : ℕ) : ℝ) + 1))) 2)
          ≤ Real.log (2 * (((2 * N : ℕ) : ℝ) + 1) * max (1 / ε) 2) :=
            Real.log_le_log (by positivity) hmax
        _ = Real.log (2 * (((2 * N : ℕ) : ℝ) + 1)) + L :=
            Real.log_mul (by positivity) (by positivity)
        _ ≤ 2 * S + L := by
            have := Real.log_le_log (by positivity) h2N_exp
            rw [Real.log_exp] at this; linarith
        _ ≤ 3 * S := by dsimp [S]; nlinarith
    have hlog_sum_nn : 0 ≤ Real.log (max R 2) +
        Real.log (max (1 / (ε / 2 / (((2 * N : ℕ) : ℝ) + 1))) 2) + 4 := by
      have h1 : 0 ≤ Real.log (max R 2) := Real.log_nonneg (by linarith [le_max_right R 2])
      have h2 : 0 ≤ Real.log (max (1 / (ε / 2 / (((2 * N : ℕ) : ℝ) + 1))) 2) :=
        Real.log_nonneg (by linarith [le_max_right (1 / (ε / 2 / (((2 * N : ℕ) : ℝ) + 1))) 2])
      linarith
    have hlog_sum : Real.log (max R 2) +
        Real.log (max (1 / (ε / 2 / (((2 * N : ℕ) : ℝ) + 1))) 2) + 4 ≤ 5 * S := by linarith
    have hpow4 : (((2 * N : ℕ) : ℝ) + 1) ^ 4 ≤ (8 * S) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h2N1 4
    have hmul : 64 * (((2 * N : ℕ) : ℝ) + 1) ^ 4 * (Real.log (max R 2) +
          Real.log (max (1 / (ε / 2 / (((2 * N : ℕ) : ℝ) + 1))) 2) + 4) ≤
        64 * (8 * S) ^ 4 * (5 * S) := by gcongr
    have hcoeff : 64 * (8 * S) ^ 4 * (5 * S) = 1310720 * S ^ 5 := by ring
    have hS5_le : S ^ 5 ≤ S ^ 6 := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ S) 5]
    have h1_le : (1 : ℝ) ≤ S ^ 6 := one_le_pow₀ (by linarith)
    linarith
  · -- Accuracy on `[-R, R]`
    intro hin hout r hr
    have h1 := herr hin hout r hr
    have hsum_eq : ∑ j : Fin (2 * N + 1), coeff j * r ^ j.val =
        -(∑ k ∈ Finset.range (N + 1), (-(r ^ 2 / 2)) ^ k / (k.factorial : ℝ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦
        (if j % 2 = 0 then -((-1 : ℝ) ^ (j / 2) / (((j / 2).factorial : ℝ) * 2 ^ (j / 2)))
         else 0) * r ^ j) (2 * N + 1), ← Finset.sum_neg_distrib]
      have hgen : ∀ M : ℕ,
          ∑ j ∈ Finset.range (2 * M + 1),
            (if j % 2 = 0 then -((-1 : ℝ) ^ (j / 2) / (((j / 2).factorial : ℝ) * 2 ^ (j / 2)))
             else 0) * r ^ j =
          ∑ k ∈ Finset.range (M + 1), -((-(r ^ 2 / 2)) ^ k / (k.factorial : ℝ)) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ih]
          conv_rhs => rw [Finset.sum_range_succ]
          have hodd : (2 * M + 1) % 2 = 1 := by omega
          have heven : (2 * M + 1 + 1) % 2 = 0 := by omega
          have hdiv : (2 * M + 1 + 1) / 2 = M + 1 := by omega
          simp only [hodd, heven, hdiv, one_ne_zero, ↓reduceIte, zero_mul, add_zero]
          congr 1
          conv_rhs =>
            rw [neg_eq_neg_one_mul (r ^ 2 / 2), mul_pow, div_pow, ← pow_mul]
          rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega]
          ring
      exact hgen N
    rw [hsum_eq] at h1
    have hr2_le : r ^ 2 / 2 ≤ R ^ 2 / 2 := by
      have : r ^ 2 ≤ R ^ 2 := by rw [← sq_abs r]; nlinarith [abs_nonneg r]
      linarith
    have htrunc : |(-Real.exp (-(r ^ 2 / 2))) -
        (-(∑ k ∈ Finset.range (N + 1), (-(r ^ 2 / 2)) ^ k / (k.factorial : ℝ)))| ≤ ε / 2 := by
      have hneg : (-Real.exp (-(r ^ 2 / 2))) -
          (-(∑ k ∈ Finset.range (N + 1), (-(r ^ 2 / 2)) ^ k / (k.factorial : ℝ))) =
          -(Real.exp (-(r ^ 2 / 2)) -
            ∑ k ∈ Finset.range (N + 1), (-(r ^ 2 / 2)) ^ k / (k.factorial : ℝ)) := by ring
      rw [hneg, abs_neg]
      calc |Real.exp (-(r ^ 2 / 2)) -
              ∑ k ∈ Finset.range (N + 1), (-(r ^ 2 / 2)) ^ k / (k.factorial : ℝ)|
          ≤ (r ^ 2 / 2) ^ (N + 1) / ((N + 1).factorial : ℝ) :=
            abs_exp_neg_sub_taylor_le N (by positivity)
        _ ≤ (R ^ 2 / 2) ^ (N + 1) / ((N + 1).factorial : ℝ) := by gcongr
        _ ≤ ε / 2 := pow_div_factorial_le_half (by positivity) hε (by push_cast; linarith)
    have htri := abs_add_le
      (realizeScalar Φ hin hout r -
        (-(∑ k ∈ Finset.range (N + 1), (-(r ^ 2 / 2)) ^ k / (k.factorial : ℝ))))
      ((-(∑ k ∈ Finset.range (N + 1), (-(r ^ 2 / 2)) ^ k / (k.factorial : ℝ))) -
        (-Real.exp (-(r ^ 2 / 2))))
    rw [sub_add_sub_cancel, abs_sub_comm (-(∑ k ∈ Finset.range (N + 1), _))] at htri
    linarith


end Papers.arxiv_1810_11158
