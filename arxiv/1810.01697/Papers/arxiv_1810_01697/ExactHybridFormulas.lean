module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Moser, "Jacob's ladders and new
   synergetic formula generating infinite set of $\zeta$-cooperative three-parametric
   invariants", arXiv:1810.01697 (v1), https://arxiv.org/abs/1810.01697. Original paper copyright
   (c) 2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_01697.ExactFactorization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# First and Second Exact Complete Hybrid Formulas (Sections 2–3)

This module proves Moser's Lemmas 1–3 and the First and Second Exact Complete Hybrid Formulas
from Sections 2–3 of `arXiv:1810.01697v1`:

- Lemma 1 (`lemma1_sinSq`, eqs. `(2.1)`–`(2.4)`) for $f_1(t) = \sin^2 t$ on $[\pi L, \pi L + U]$.
- Lemma 2 (`lemma2_cosSq`, eqs. `(2.5)`–`(2.8)`) for $f_2(t) = \cos^2 t$ on $[\pi L, \pi L + U]$.
- Exact Complete Hybrid Formula 1 (`exactCompleteHybridFormula1`, eq. `(2.9)`).
- Lemma 3 (`lemma3_shiftedPow`, eqs. `(3.1)`–`(3.4)`) for $\bar{f}_\Delta(t) = (t - \pi L)^\Delta$.
- Exact Complete Hybrid Formula 2 (`exactCompleteHybridFormula2`, eqs. `(3.5)`, `(3.7)`).

## Main declarations

- `Papers.arxiv_1810_01697.isZetaAdmissibleOn_sinSqWeight`,
  `Papers.arxiv_1810_01697.intervalMean_sinSqWeight`, `Papers.arxiv_1810_01697.lemma1_sinSq`
- `Papers.arxiv_1810_01697.isZetaAdmissibleOn_cosSqWeight`,
  `Papers.arxiv_1810_01697.intervalMean_cosSqWeight`, `Papers.arxiv_1810_01697.lemma2_cosSq`
- `Papers.arxiv_1810_01697.exactCompleteHybridFormula1`
- `Papers.arxiv_1810_01697.isZetaAdmissibleOn_shiftedPowWeight`,
  `Papers.arxiv_1810_01697.intervalMean_shiftedPowWeight`,
  `Papers.arxiv_1810_01697.lemma3_shiftedPow`
- `Papers.arxiv_1810_01697.shiftedPow_factorization_eq`,
  `Papers.arxiv_1810_01697.exactCompleteHybridFormula2_eq_U`,
  `Papers.arxiv_1810_01697.exactCompleteHybridFormula2`

## Source correspondence

- `main.tex` (`arXiv:1810.01697v1`, Sections 2–3, eqs. `(2.1)`–`(2.9)`, `(3.1)`–`(3.5)`, `(3.7)`).

## Formalization notes

- Eq. `(2.6)` (`main.tex:434`) omits the superscript `2` on $\alpha_0^{2, k_2}$ (printing
  $\alpha_0^{k_2}$); `lemma2_cosSq` uses the full notation $\alpha_0^{2, k_2}$ of `(2.7)`–`(2.8)`.
- Eq. `(3.7)` (`main.tex:533`) states $\Delta_3 \ne \Delta_4$; `exactCompleteHybridFormula2`
  generalizes eq. `(3.7)` to all $\Delta_3, \Delta_4 > 0$ since both sides equal $U$.
-/

public section

open Filter MeasureTheory Real RiemannZeta Set

namespace Papers.arxiv_1810_01697

/-! ### 1. Admissibility and Interval Means for Trigonometric Weights -/

private lemma exists_sin_ne_zero_in_Ioo {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Set.Icc a b, 0 < (Real.sin t) ^ 2 := by
  let m := (a + b) / 2
  by_cases hm : Real.sin m = 0
  · let δ := min ((b - a) / 4) (Real.pi / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) Real.pi_div_two_pos
    have hδ_lt_pi : δ < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
    have hmδ_mem : m + δ ∈ Set.Icc a b := by
      have hδ_le : δ ≤ (b - a) / 4 := min_le_left _ _
      dsimp only [m]
      exact ⟨by linarith, by linarith⟩
    have hcos_sq : (Real.cos m) ^ 2 = 1 := by
      have h := Real.sin_sq_add_cos_sq m
      rw [hm, zero_pow two_ne_zero, zero_add] at h
      exact h
    have hsin_add : Real.sin (m + δ) = Real.cos m * Real.sin δ := by
      rw [Real.sin_add, hm, zero_mul, zero_add, mul_comm]
    have hsin_δ_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
    refine ⟨m + δ, hmδ_mem, ?_⟩
    rw [hsin_add, mul_pow, hcos_sq, one_mul]
    exact sq_pos_of_pos hsin_δ_pos
  · refine ⟨m, ⟨?_, ?_⟩, sq_pos_iff.mpr hm⟩ <;> dsimp only [m] <;> linarith

private lemma exists_cos_ne_zero_in_Ioo {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Set.Icc a b, 0 < (Real.cos t) ^ 2 := by
  let m := (a + b) / 2
  by_cases hm : Real.cos m = 0
  · let δ := min ((b - a) / 4) (Real.pi / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) Real.pi_div_two_pos
    have hδ_lt_pi : δ < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
    have hmδ_mem : m + δ ∈ Set.Icc a b := by
      have hδ_le : δ ≤ (b - a) / 4 := min_le_left _ _
      dsimp only [m]
      exact ⟨by linarith, by linarith⟩
    have hsin_sq : (Real.sin m) ^ 2 = 1 := by
      have h := Real.sin_sq_add_cos_sq m
      rw [hm, zero_pow two_ne_zero, add_zero] at h
      exact h
    have hcos_add : Real.cos (m + δ) = -(Real.sin m * Real.sin δ) := by
      rw [Real.cos_add, hm, zero_mul, zero_sub]
    have hsin_δ_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
    refine ⟨m + δ, hmδ_mem, ?_⟩
    rw [hcos_add, neg_sq, mul_pow, hsin_sq, one_mul]
    exact sq_pos_of_pos hsin_δ_pos
  · refine ⟨m, ⟨?_, ?_⟩, sq_pos_iff.mpr hm⟩ <;> dsimp only [m] <;> linarith

/-- The weight $f_1(t) = \sin^2 t$ belongs to $\tilde{C}_0[a, b]$ on every non-degenerate
interval $[a, b]$ (`(2.1)`). -/
theorem isZetaAdmissibleOn_sinSqWeight {a b : ℝ} (hab : a < b) :
    IsZetaAdmissibleOn sinSqWeight a b := by
  rw [isZetaAdmissibleOn_iff]
  refine ⟨hab, ?_, fun t _ ↦ ?_, ?_⟩
  · have hcont : Continuous fun t : ℝ ↦ (Real.sin t) ^ 2 := by fun_prop
    simpa only [sinSqWeight_def] using hcont.continuousOn
  · rw [sinSqWeight_apply]
    exact sq_nonneg _
  · obtain ⟨t, ht, hpos⟩ := exists_sin_ne_zero_in_Ioo hab
    exact ⟨t, ht, by simpa only [sinSqWeight_apply] using hpos⟩

/-- The weight $f_2(t) = \cos^2 t$ belongs to $\tilde{C}_0[a, b]$ on every non-degenerate
interval $[a, b]$ (`(2.5)`). -/
theorem isZetaAdmissibleOn_cosSqWeight {a b : ℝ} (hab : a < b) :
    IsZetaAdmissibleOn cosSqWeight a b := by
  rw [isZetaAdmissibleOn_iff]
  refine ⟨hab, ?_, fun t _ ↦ ?_, ?_⟩
  · have hcont : Continuous fun t : ℝ ↦ (Real.cos t) ^ 2 := by fun_prop
    simpa only [cosSqWeight_def] using hcont.continuousOn
  · rw [cosSqWeight_apply]
    exact sq_nonneg _
  · obtain ⟨t, ht, hpos⟩ := exists_cos_ne_zero_in_Ioo hab
    exact ⟨t, ht, by simpa only [cosSqWeight_apply] using hpos⟩

/-- Exact mean value of $f_1(t) = \sin^2 t$ over $[\pi L, \pi L + U]$ (`(2.3)`). -/
theorem intervalMean_sinSqWeight (L : ℕ) {U : ℝ} (hU : U ≠ 0) :
    intervalMean (Real.pi * L) (Real.pi * L + U) sinSqWeight =
      (1 / 2 : ℝ) * (1 - Real.sin (2 * U) / (2 * U)) := by
  rw [intervalMean_add, sinSqWeight_def, _root_.integral_sin_sq]
  have hpiL : Real.sin (Real.pi * L) = 0 := by
    rw [mul_comm]
    exact Real.sin_nat_mul_pi L
  have hsin_add : Real.sin (Real.pi * L + U) = (-1 : ℝ) ^ L * Real.sin U := by
    rw [add_comm, mul_comm Real.pi (L : ℝ), Real.sin_add_nat_mul_pi]
  have hcos_add : Real.cos (Real.pi * L + U) = (-1 : ℝ) ^ L * Real.cos U := by
    rw [add_comm, mul_comm Real.pi (L : ℝ), Real.cos_add_nat_mul_pi]
  have hprod : Real.sin (Real.pi * L + U) * Real.cos (Real.pi * L + U) =
      Real.sin U * Real.cos U := by
    rw [hsin_add, hcos_add]
    have hsq : ((-1 : ℝ) ^ L) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc
      ((-1 : ℝ) ^ L * Real.sin U) * ((-1 : ℝ) ^ L * Real.cos U)
          = ((-1 : ℝ) ^ L) ^ 2 * (Real.sin U * Real.cos U) := by ring
      _ = Real.sin U * Real.cos U := by rw [hsq, one_mul]
  rw [hpiL, zero_mul, zero_sub, hprod, Real.sin_two_mul]
  field_simp [hU]
  ring

/-- Exact mean value of $f_2(t) = \cos^2 t$ over $[\pi L, \pi L + U]$ (`(2.7)`). -/
theorem intervalMean_cosSqWeight (L : ℕ) {U : ℝ} (hU : U ≠ 0) :
    intervalMean (Real.pi * L) (Real.pi * L + U) cosSqWeight =
      (1 / 2 : ℝ) * (1 + Real.sin (2 * U) / (2 * U)) := by
  rw [intervalMean_add, cosSqWeight_def, _root_.integral_cos_sq]
  have hpiL : Real.sin (Real.pi * L) = 0 := by
    rw [mul_comm]
    exact Real.sin_nat_mul_pi L
  have hsin_add : Real.sin (Real.pi * L + U) = (-1 : ℝ) ^ L * Real.sin U := by
    rw [add_comm, mul_comm Real.pi (L : ℝ), Real.sin_add_nat_mul_pi]
  have hcos_add : Real.cos (Real.pi * L + U) = (-1 : ℝ) ^ L * Real.cos U := by
    rw [add_comm, mul_comm Real.pi (L : ℝ), Real.cos_add_nat_mul_pi]
  have hprod : Real.cos (Real.pi * L + U) * Real.sin (Real.pi * L + U) =
      Real.sin U * Real.cos U := by
    rw [hsin_add, hcos_add]
    have hsq : ((-1 : ℝ) ^ L) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc
      ((-1 : ℝ) ^ L * Real.cos U) * ((-1 : ℝ) ^ L * Real.sin U)
          = ((-1 : ℝ) ^ L) ^ 2 * (Real.sin U * Real.cos U) := by ring
      _ = Real.sin U * Real.cos U := by rw [hsq, one_mul]
  rw [hpiL, mul_zero, sub_zero, hprod, Real.sin_two_mul]
  field_simp [hU]
  ring

/-! ### 2. Lemmas 1–2 and First Exact Complete Hybrid Formula (Section 2) -/

/-- Lemma 1 (eqs. `(2.1)`–`(2.4)`): exact $\zeta$-factorization formula for
$f_1(t) = \sin^2 t$ on $[\pi L, \pi L + U]$ with $U \in (0, \pi / 2)$ and $1 \le k_1 \le k_0$. -/
theorem lemma1_sinSq {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        ∀ k₁ : ℕ, 1 ≤ k₁ → k₁ ≤ k₀ →
          alpha1 μ U L k₁ 0 ∈ Set.Ioo (Real.pi * L) (Real.pi * L + U) ∧
          0 < (Real.sin (alpha1 μ U L k₁ 0)) ^ 2 ∧
          (∀ r : ℕ, 1 ≤ r → r ≤ k₁ →
            alpha1 μ U L k₁ r ∈
              Set.Ioo (jacobsLadderRevIter μ r (Real.pi * L))
                (jacobsLadderRevIter μ r (Real.pi * L + U)) ∧
            betaPt μ U L k₁ r ∈
              Set.Ioo (jacobsLadderRevIter μ r (Real.pi * L))
                (jacobsLadderRevIter μ r (Real.pi * L + U)) ∧
            0 < tildeZSq μ (alpha1 μ U L k₁ r) ∧
            0 < tildeZSq μ (betaPt μ U L k₁ r)) ∧
          (∏ r ∈ Finset.Icc 1 k₁,
            tildeZSq μ (alpha1 μ U L k₁ r) / tildeZSq μ (betaPt μ U L k₁ r)) =
            (1 / 2 : ℝ) * (1 - Real.sin (2 * U) / (2 * U)) *
              (1 / (Real.sin (alpha1 μ U L k₁ 0)) ^ 2) := by
  obtain ⟨L₀, hL₀, hsetup⟩ := exists_L0_exact_setup hμ k₀
  refine ⟨L₀, hL₀, fun L hL U hU k₁ hk₁1 hk₁0 ↦ ?_⟩
  have hf := isZetaAdmissibleOn_sinSqWeight (by linarith [hU.1] : Real.pi * L < Real.pi * L + U)
  obtain ⟨ha0_mem, ha0_pos, hpts, hprod⟩ := (hsetup L hL U hU).2.2 k₁ hk₁1 hk₁0 sinSqWeight hf
  refine ⟨by simpa only [alpha1_apply] using ha0_mem,
    by simpa only [alpha1_apply, sinSqWeight_apply] using ha0_pos, fun r hr1 hrk ↦ ?_, ?_⟩
  · obtain ⟨ha, hb, _, _, hZa, hZb, _⟩ := hpts r hr1 hrk
    exact ⟨by simpa only [alpha1_apply] using ha, hb,
      by simpa only [alpha1_apply] using hZa, hZb⟩
  · simp only [← alpha1_apply] at hprod
    rw [hprod, intervalMean_sinSqWeight L hU.1.ne', sinSqWeight_apply]
    ring

/-- Lemma 2 (eqs. `(2.5)`–`(2.8)`): exact $\zeta$-factorization formula for
$f_2(t) = \cos^2 t$ on $[\pi L, \pi L + U]$ with $U \in (0, \pi / 2)$ and $1 \le k_2 \le k_0$. -/
theorem lemma2_cosSq {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        ∀ k₂ : ℕ, 1 ≤ k₂ → k₂ ≤ k₀ →
          alpha2 μ U L k₂ 0 ∈ Set.Ioo (Real.pi * L) (Real.pi * L + U) ∧
          0 < (Real.cos (alpha2 μ U L k₂ 0)) ^ 2 ∧
          (∀ r : ℕ, 1 ≤ r → r ≤ k₂ →
            alpha2 μ U L k₂ r ∈
              Set.Ioo (jacobsLadderRevIter μ r (Real.pi * L))
                (jacobsLadderRevIter μ r (Real.pi * L + U)) ∧
            betaPt μ U L k₂ r ∈
              Set.Ioo (jacobsLadderRevIter μ r (Real.pi * L))
                (jacobsLadderRevIter μ r (Real.pi * L + U)) ∧
            0 < tildeZSq μ (alpha2 μ U L k₂ r) ∧
            0 < tildeZSq μ (betaPt μ U L k₂ r)) ∧
          (∏ r ∈ Finset.Icc 1 k₂,
            tildeZSq μ (alpha2 μ U L k₂ r) / tildeZSq μ (betaPt μ U L k₂ r)) =
            (1 / 2 : ℝ) * (1 + Real.sin (2 * U) / (2 * U)) *
              (1 / (Real.cos (alpha2 μ U L k₂ 0)) ^ 2) := by
  obtain ⟨L₀, hL₀, hsetup⟩ := exists_L0_exact_setup hμ k₀
  refine ⟨L₀, hL₀, fun L hL U hU k₂ hk₂1 hk₂0 ↦ ?_⟩
  have hf := isZetaAdmissibleOn_cosSqWeight (by linarith [hU.1] : Real.pi * L < Real.pi * L + U)
  obtain ⟨ha0_mem, ha0_pos, hpts, hprod⟩ := (hsetup L hL U hU).2.2 k₂ hk₂1 hk₂0 cosSqWeight hf
  refine ⟨by simpa only [alpha2_apply] using ha0_mem,
    by simpa only [alpha2_apply, cosSqWeight_apply] using ha0_pos, fun r hr1 hrk ↦ ?_, ?_⟩
  · obtain ⟨ha, hb, _, _, hZa, hZb, _⟩ := hpts r hr1 hrk
    exact ⟨by simpa only [alpha2_apply] using ha, hb,
      by simpa only [alpha2_apply] using hZa, hZb⟩
  · simp only [← alpha2_apply] at hprod
    rw [hprod, intervalMean_cosSqWeight L hU.1.ne', cosSqWeight_apply]
    ring

/-- First Exact Complete Hybrid Formula (eq. `(2.9)`): crossbreeding between Lemmas 1 and 2
yields
$$\left\{\prod_{r=1}^{k_2}\frac{\tilde{Z}_\mu^2(\alpha_r^{2,k_2})}{\tilde{Z}_\mu^2(\beta_r^{k_2})}
  \right\}\cos^2(\alpha_0^{2,k_2}) +
\left\{\prod_{r=1}^{k_1}\frac{\tilde{Z}_\mu^2(\alpha_r^{1,k_1})}{\tilde{Z}_\mu^2(\beta_r^{k_1})}
  \right\}\sin^2(\alpha_0^{1,k_1}) = 1$$
for all $L \ge L_0$, $U \in (0, \pi / 2)$, and $1 \le k_1, k_2 \le k_0$. -/
theorem exactCompleteHybridFormula1 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → k₁ ≤ k₀ → 1 ≤ k₂ → k₂ ≤ k₀ →
          (∏ r ∈ Finset.Icc 1 k₂,
              tildeZSq μ (alpha2 μ U L k₂ r) / tildeZSq μ (betaPt μ U L k₂ r)) *
              (Real.cos (alpha2 μ U L k₂ 0)) ^ 2 +
            (∏ r ∈ Finset.Icc 1 k₁,
              tildeZSq μ (alpha1 μ U L k₁ r) / tildeZSq μ (betaPt μ U L k₁ r)) *
              (Real.sin (alpha1 μ U L k₁ 0)) ^ 2 = 1 := by
  obtain ⟨L₁, hL₁, h1⟩ := lemma1_sinSq hμ k₀
  obtain ⟨L₂, hL₂, h2⟩ := lemma2_cosSq hμ k₀
  refine ⟨max L₁ L₂, lt_max_of_lt_left hL₁, fun L hL U hU k₁ k₂ hk₁1 hk₁0 hk₂1 hk₂0 ↦ ?_⟩
  obtain ⟨_, hsin_pos, _, hprod1⟩ := h1 L ((le_max_left L₁ L₂).trans hL) U hU k₁ hk₁1 hk₁0
  obtain ⟨_, hcos_pos, _, hprod2⟩ := h2 L ((le_max_right L₁ L₂).trans hL) U hU k₂ hk₂1 hk₂0
  rw [hprod1, hprod2, mul_assoc, one_div_mul_cancel hcos_pos.ne', mul_one,
    mul_assoc, one_div_mul_cancel hsin_pos.ne', mul_one]
  ring

/-! ### 3. Admissibility, Mean Value, and Lemma 3 for Shifted Power Weights (Section 3) -/

/-- The shifted power weight $\bar{f}_\Delta(t) = (t - T)^\Delta$ belongs to $\tilde{C}_0[T, b]$
whenever $T < b$ and $\Delta > 0$ (`(3.1)`). -/
theorem isZetaAdmissibleOn_shiftedPowWeight (T : ℝ) {b Δ : ℝ} (hTb : T < b) (hΔ : 0 < Δ) :
    IsZetaAdmissibleOn (shiftedPowWeight T Δ) T b := by
  rw [isZetaAdmissibleOn_iff]
  refine ⟨hTb, ?_, fun t ht ↦ ?_, ⟨b, ⟨hTb.le, le_rfl⟩, ?_⟩⟩
  · have hcont : Continuous fun t : ℝ ↦ (t - T) ^ Δ :=
      (continuous_sub_right T).rpow_const fun _ ↦ Or.inr hΔ.le
    simpa only [shiftedPowWeight_def] using hcont.continuousOn
  · rw [shiftedPowWeight_apply]
    exact Real.rpow_nonneg (sub_nonneg.mpr ht.1) _
  · rw [shiftedPowWeight_apply]
    exact Real.rpow_pos_of_pos (sub_pos.mpr hTb) _

/-- Exact mean value of $\bar{f}_\Delta(t) = (t - T)^\Delta$ over $[T, T + U]$ (`(3.3)`). -/
theorem intervalMean_shiftedPowWeight (T : ℝ) {U Δ : ℝ} (hU : 0 < U) (hΔ : 0 < Δ) :
    intervalMean T (T + U) (shiftedPowWeight T Δ) = U ^ Δ / (1 + Δ) := by
  rw [intervalMean_add, shiftedPowWeight_def]
  have hshift : (∫ t in T..(T + U), (t - T) ^ Δ) = ∫ u in (0 : ℝ)..U, u ^ Δ := by
    have h := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ Δ) T (a := T) (b := T + U)
    simpa only [sub_self, add_sub_cancel_left] using h
  rw [hshift, _root_.integral_rpow (Or.inl (by linarith : (-1 : ℝ) < Δ)),
    Real.zero_rpow (by linarith : Δ + 1 ≠ 0), sub_zero, Real.rpow_add hU Δ 1, Real.rpow_one]
  field_simp [hU.ne']
  ring

/-- Lemma 3 (eqs. `(3.1)`–`(3.4)`): exact $\zeta$-factorization formula for
$\bar{f}_\Delta(t) = (t - \pi L)^\Delta$ on $[\pi L, \pi L + U]$ with $U \in (0, \pi / 2)$,
$\Delta > 0$, and $1 \le \bar{k}_\Delta \le k_0$. -/
theorem lemma3_shiftedPow {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        ∀ kBar : ℕ, 1 ≤ kBar → kBar ≤ k₀ → ∀ Δ : ℝ, 0 < Δ →
          alphaPow μ U L kBar 0 Δ ∈ Set.Ioo (Real.pi * L) (Real.pi * L + U) ∧
          0 < alphaPow μ U L kBar 0 Δ - Real.pi * L ∧
          (∀ r : ℕ, 1 ≤ r → r ≤ kBar →
            alphaPow μ U L kBar r Δ ∈
              Set.Ioo (jacobsLadderRevIter μ r (Real.pi * L))
                (jacobsLadderRevIter μ r (Real.pi * L + U)) ∧
            betaPt μ U L kBar r ∈
              Set.Ioo (jacobsLadderRevIter μ r (Real.pi * L))
                (jacobsLadderRevIter μ r (Real.pi * L + U)) ∧
            0 < tildeZSq μ (alphaPow μ U L kBar r Δ) ∧
            0 < tildeZSq μ (betaPt μ U L kBar r)) ∧
          (∏ r ∈ Finset.Icc 1 kBar,
            tildeZSq μ (alphaPow μ U L kBar r Δ) / tildeZSq μ (betaPt μ U L kBar r)) =
            (1 / (1 + Δ)) * (U / (alphaPow μ U L kBar 0 Δ - Real.pi * L)) ^ Δ := by
  obtain ⟨L₀, hL₀, hsetup⟩ := exists_L0_exact_setup hμ k₀
  refine ⟨L₀, hL₀, fun L hL U hU kBar hk1 hk0 Δ hΔ ↦ ?_⟩
  have hf := isZetaAdmissibleOn_shiftedPowWeight (Real.pi * L)
    (by linarith [hU.1] : Real.pi * L < Real.pi * L + U) hΔ
  obtain ⟨ha0_mem, _, hpts, hprod⟩ :=
    (hsetup L hL U hU).2.2 kBar hk1 hk0 (shiftedPowWeight (Real.pi * L) Δ) hf
  have ha0_mem' : alphaPow μ U L kBar 0 Δ ∈ Set.Ioo (Real.pi * L) (Real.pi * L + U) := by
    simpa only [alphaPow_apply] using ha0_mem
  have hdiff_pos : 0 < alphaPow μ U L kBar 0 Δ - Real.pi * L := sub_pos.mpr ha0_mem'.1
  refine ⟨ha0_mem', hdiff_pos, fun r hr1 hrk ↦ ?_, ?_⟩
  · obtain ⟨ha, hb, _, _, hZa, hZb, _⟩ := hpts r hr1 hrk
    exact ⟨by simpa only [alphaPow_apply] using ha, hb,
      by simpa only [alphaPow_apply] using hZa, hZb⟩
  · simp only [← alphaPow_apply] at hprod
    rw [hprod, intervalMean_shiftedPowWeight (Real.pi * L) hU.1 hΔ, shiftedPowWeight_apply,
      Real.div_rpow hU.1.le hdiff_pos.le]
    ring

/-- Product-of-factors form (eq. `(3.5)`) of Lemma 3:
$$(1 + \Delta)(\alpha_0^{\Delta, k} - \pi L)^\Delta
  \prod_{r=1}^k \frac{\tilde{Z}_\mu^2(\alpha_r^{\Delta, k})}{\tilde{Z}_\mu^2(\beta_r^k)}
  = U^\Delta.$$ -/
theorem shiftedPow_factorization_eq {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        ∀ k : ℕ, 1 ≤ k → k ≤ k₀ → ∀ Δ : ℝ, 0 < Δ →
          (1 + Δ) * (alphaPow μ U L k 0 Δ - Real.pi * L) ^ Δ *
            (∏ r ∈ Finset.Icc 1 k,
              tildeZSq μ (alphaPow μ U L k r Δ) / tildeZSq μ (betaPt μ U L k r)) =
            U ^ Δ := by
  obtain ⟨L₀, hL₀, h3⟩ := lemma3_shiftedPow hμ k₀
  refine ⟨L₀, hL₀, fun L hL U hU k hk1 hk0 Δ hΔ ↦ ?_⟩
  obtain ⟨_, hdiff_pos, _, hprod⟩ := h3 L hL U hU k hk1 hk0 Δ hΔ
  rw [hprod, Real.div_rpow hU.1.le hdiff_pos.le]
  have hpow_ne : (alphaPow μ U L k 0 Δ - Real.pi * L) ^ Δ ≠ 0 :=
    (Real.rpow_pos_of_pos hdiff_pos Δ).ne'
  have h1Δ_ne : 1 + Δ ≠ 0 := by linarith
  field_simp [hpow_ne, h1Δ_ne]

/-- Elimination form of eq. `(3.5)` expressing the right-hand side directly as $U$:
$$(1 + \Delta)^{1 / \Delta} (\alpha_0^{\Delta, k} - \pi L)
  \left\{\prod_{r=1}^k \frac{\tilde{Z}_\mu^2(\alpha_r^{\Delta, k})}{\tilde{Z}_\mu^2(\beta_r^k)}
  \right\}^{1 / \Delta} = U.$$ -/
theorem exactCompleteHybridFormula2_eq_U {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        ∀ k : ℕ, 1 ≤ k → k ≤ k₀ → ∀ Δ : ℝ, 0 < Δ →
          (1 + Δ) ^ (1 / Δ) * (alphaPow μ U L k 0 Δ - Real.pi * L) *
            (∏ r ∈ Finset.Icc 1 k,
              tildeZSq μ (alphaPow μ U L k r Δ) / tildeZSq μ (betaPt μ U L k r)) ^ (1 / Δ) =
            U := by
  obtain ⟨L₀, hL₀, h3⟩ := lemma3_shiftedPow hμ k₀
  refine ⟨L₀, hL₀, fun L hL U hU k hk1 hk0 Δ hΔ ↦ ?_⟩
  obtain ⟨_, hdiff_pos, hpts, hprod⟩ := h3 L hL U hU k hk1 hk0 Δ hΔ
  have hP_pos : 0 < ∏ r ∈ Finset.Icc 1 k,
      tildeZSq μ (alphaPow μ U L k r Δ) / tildeZSq μ (betaPt μ U L k r) :=
    Finset.prod_pos fun r hr ↦ by
      rw [Finset.mem_Icc] at hr
      obtain ⟨_, _, hZa, hZb⟩ := hpts r hr.1 hr.2
      exact div_pos hZa hZb
  have h_eq : (1 + Δ) * (alphaPow μ U L k 0 Δ - Real.pi * L) ^ Δ *
      (∏ r ∈ Finset.Icc 1 k,
        tildeZSq μ (alphaPow μ U L k r Δ) / tildeZSq μ (betaPt μ U L k r)) = U ^ Δ := by
    rw [hprod, Real.div_rpow hU.1.le hdiff_pos.le]
    have hpow_ne : (alphaPow μ U L k 0 Δ - Real.pi * L) ^ Δ ≠ 0 :=
      (Real.rpow_pos_of_pos hdiff_pos Δ).ne'
    have h1Δ_ne : 1 + Δ ≠ 0 := by linarith
    field_simp [hpow_ne, h1Δ_ne]
  have hpow := congrArg (fun x : ℝ ↦ x ^ (1 / Δ)) h_eq
  have h1Δ_pos : 0 < 1 + Δ := by linarith
  have ha_pow_nn : 0 ≤ (alphaPow μ U L k 0 Δ - Real.pi * L) ^ Δ :=
    (Real.rpow_pos_of_pos hdiff_pos Δ).le
  rw [Real.mul_rpow (mul_nonneg h1Δ_pos.le ha_pow_nn) hP_pos.le,
    Real.mul_rpow h1Δ_pos.le ha_pow_nn,
    ← Real.rpow_mul hdiff_pos.le, ← Real.rpow_mul hU.1.le,
    mul_one_div_cancel hΔ.ne', Real.rpow_one, Real.rpow_one] at hpow
  exact hpow

/-- Second Exact Complete Hybrid Formula (eq. `(3.7)`, generalized to arbitrary
$\Delta_3, \Delta_4 > 0$):
$$(1+\Delta_3)^{1/\Delta_3}(\alpha_0^{3,k_3}-\pi L)
  \left\{\prod_{r=1}^{k_3}\frac{\tilde{Z}_\mu^2(\alpha_r^{3,k_3})}{\tilde{Z}_\mu^2(\beta_r^{k_3})}
  \right\}^{1/\Delta_3} =
(1+\Delta_4)^{1/\Delta_4}(\alpha_0^{4,k_4}-\pi L)
  \left\{\prod_{r=1}^{k_4}\frac{\tilde{Z}_\mu^2(\alpha_r^{4,k_4})}{\tilde{Z}_\mu^2(\beta_r^{k_4})}
  \right\}^{1/\Delta_4}.$$ -/
theorem exactCompleteHybridFormula2 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k₀ : ℕ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U : ℝ, U ∈ Set.Ioo 0 (Real.pi / 2) →
        ∀ k₃ k₄ : ℕ, 1 ≤ k₃ → k₃ ≤ k₀ → 1 ≤ k₄ → k₄ ≤ k₀ →
          ∀ Δ₃ Δ₄ : ℝ, 0 < Δ₃ → 0 < Δ₄ →
            (1 + Δ₃) ^ (1 / Δ₃) * (alphaPow μ U L k₃ 0 Δ₃ - Real.pi * L) *
              (∏ r ∈ Finset.Icc 1 k₃,
                tildeZSq μ (alphaPow μ U L k₃ r Δ₃) / tildeZSq μ (betaPt μ U L k₃ r)) ^
                (1 / Δ₃) =
              (1 + Δ₄) ^ (1 / Δ₄) * (alphaPow μ U L k₄ 0 Δ₄ - Real.pi * L) *
                (∏ r ∈ Finset.Icc 1 k₄,
                  tildeZSq μ (alphaPow μ U L k₄ r Δ₄) / tildeZSq μ (betaPt μ U L k₄ r)) ^
                  (1 / Δ₄) := by
  obtain ⟨L₀, hL₀, hU_eq⟩ := exactCompleteHybridFormula2_eq_U hμ k₀
  refine ⟨L₀, hL₀, fun L hL U hU k₃ k₄ hk₃1 hk₃0 hk₄1 hk₄0 Δ₃ Δ₄ hΔ₃ hΔ₄ ↦ ?_⟩
  rw [hU_eq L hL U hU k₃ hk₃1 hk₃0 Δ₃ hΔ₃, hU_eq L hL U hU k₄ hk₄1 hk₄0 Δ₄ hΔ₄]

end Papers.arxiv_1810_01697
