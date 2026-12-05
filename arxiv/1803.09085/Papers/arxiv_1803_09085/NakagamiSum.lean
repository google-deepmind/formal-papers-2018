module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros-Apostolos A. Boulogeorgos,
   Nestor D. Chatzidiamantis, George K. Karagiannidis, "Spectrum Sensing with Multiple Primary
   Users over Fading Channels", arXiv:1803.09085 (v1), https://arxiv.org/abs/1803.09085, DOI:
   https://doi.org/10.1109/LCOMM.2016.2554545. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import PaperLib.Probability.Distributions.GammaConvolution
public import Papers.arxiv_1803_09085.SignalModel
public import TauCeti.Probability.Distributions.Hypoexponential.PDF
public import TauCeti.Probability.Distributions.Nakagami.Basic

import PaperLib.Analysis.SpecialFunctions.ArctanDeriv
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Shifted Sum-of-Squared-Nakagami Fading Distributions and Partial-Fraction Weights

Formalizes the Nakagami-$m$ channel power law, the Karagiannidis--Sagias--Tsiftsis
partial-fraction weights $\Xi(i, k)$, their bridge to `TauCeti.Probability.hypoexponentialCoeff`,
and the shifted sum-of-squared-Nakagami law `nakagamiSumShiftedMeasure` and density
$f_{\sigma^2}(y)$ (`nakagamiSumShiftedPDF`) on $[c, \infty)$ for `arXiv:1803.09085v1`.
All results are proved under standard Lean axioms.

## Main declarations

* `activePUScale`, `puChannelScale`, `noiseHalfVariance`, `map_receivedPower_nakagamiMeasure`:
  active-PU Gamma scale $b_i$, per-PU scale vector, noise half-variance $c = \sigma_w^2 / 2$, and
  `nakagamiMeasure` to `gammaScaleMeasure`.
* `nakagamiHypoRate`, `nakagamiSumWeight`, `nakagamiSumWeight_eq_hypoexponentialCoeff_div_pow`,
  `sum_nakagamiSumWeight_laplace`, `sum_nakagamiSumWeight_eq_one`: Footnote 1 partial-fraction
  weights $\Xi(i, k)$, identification with `hypoexponentialCoeff`, Laplace identity, and unit sum.
* `nakagamiSumShiftedMeasure`, `hasLaw_sum_add_const_nakagamiSumShiftedMeasure`,
  `hasLaw_condComponentVariance_nakagamiSumShiftedMeasure`,
  `nakagamiSumShiftedPDF`, `nakagamiSumShiftedMeasure_eq_withDensity`,
  `integral_Ioi_nakagamiSumShiftedPDF`: shifted hypoexponential law of $c + \sum_{i=1}^L P_i$ and
  of `condComponentVariance` under independent Nakagami-$m$ fading, Lebesgue `withDensity`
  presentation, nonnegativity on $[c, \infty)$, and normalization.
-/

public section
noncomputable section
namespace Papers.arxiv_1803_09085

open MeasureTheory ProbabilityTheory Real Set Filter Polynomial
open scoped Topology ENNReal BigOperators Matrix Nat

/-! ### Section 1: Active PU Fading Parameters and Nakagami-to-Gamma Squaring Bridge -/

/-- Effective Gamma scale parameter `b_i = d_i ^ (-ξ_i) * σ_h_sq * σ_s_sq / (2 * m_i)`. -/
def activePUScale (m_i d_i ξ_i σ_h_sq σ_s_sq : ℝ) : ℝ :=
  d_i ^ (-ξ_i) * σ_h_sq * σ_s_sq / (2 * m_i)
/-- Unfolding lemma for `activePUScale`. -/
theorem activePUScale_def (m_i d_i ξ_i σ_h_sq σ_s_sq : ℝ) :
    activePUScale m_i d_i ξ_i σ_h_sq σ_s_sq = d_i ^ (-ξ_i) * σ_h_sq * σ_s_sq / (2 * m_i) := by
  unfold activePUScale; rfl
/-- Strict positivity of `activePUScale` for positive channel and signal parameters. -/
theorem activePUScale_pos {m_i d_i : ℝ} (ξ_i : ℝ) {σ_h_sq σ_s_sq : ℝ}
    (hm : 0 < m_i) (hd : 0 < d_i) (hσh : 0 < σ_h_sq) (hσs : 0 < σ_s_sq) :
    0 < activePUScale m_i d_i ξ_i σ_h_sq σ_s_sq := by
  rw [activePUScale_def]; have := Real.rpow_pos_of_pos hd (-ξ_i); positivity
/-- Nonvanishing of `activePUScale` for positive channel and signal parameters. -/
theorem activePUScale_ne_zero {m_i d_i : ℝ} (ξ_i : ℝ) {σ_h_sq σ_s_sq : ℝ}
    (hm : 0 < m_i) (hd : 0 < d_i) (hσh : 0 < σ_h_sq) (hσs : 0 < σ_s_sq) :
    activePUScale m_i d_i ξ_i σ_h_sq σ_s_sq ≠ 0 := (activePUScale_pos ξ_i hm hd hσh hσs).ne'

/-- Per-primary-user Gamma scale vector
$b_i = \frac{d_i^{-\xi_i} \sigma_{h_i}^2 \sigma_{s_i}^2}{2 m_i}$ for $M$ primary users, whose
active-PU restriction `activePUParam Θ (puChannelScale m d ξ σ_h_sq σ_s_sq)` gives the vector $b$
in Theorem 1. -/
def puChannelScale {M : ℕ} (m : Fin M → ℕ) (d ξ σ_h_sq σ_s_sq : Fin M → ℝ) (i : Fin M) : ℝ :=
  activePUScale (m i : ℝ) (d i) (ξ i) (σ_h_sq i) (σ_s_sq i)
/-- Unfolding lemma for `puChannelScale`. -/
theorem puChannelScale_def {M : ℕ} (m : Fin M → ℕ) (d ξ σ_h_sq σ_s_sq : Fin M → ℝ) (i : Fin M) :
    puChannelScale m d ξ σ_h_sq σ_s_sq i =
      activePUScale (m i : ℝ) (d i) (ξ i) (σ_h_sq i) (σ_s_sq i) := by
  unfold puChannelScale; rfl
/-- Strict positivity of every entry of `puChannelScale` for `1 ≤ m i` and positive link/signal
parameters. -/
theorem puChannelScale_pos {M : ℕ} {m : Fin M → ℕ} (hm : ∀ i, 1 ≤ m i)
    {d : Fin M → ℝ} (ξ : Fin M → ℝ) {σ_h_sq σ_s_sq : Fin M → ℝ} (hd : ∀ i, 0 < d i)
    (hσh : ∀ i, 0 < σ_h_sq i) (hσs : ∀ i, 0 < σ_s_sq i) (i : Fin M) :
    0 < puChannelScale m d ξ σ_h_sq σ_s_sq i :=
  activePUScale_pos (ξ i) (Nat.cast_pos.mpr (hm i)) (hd i) (hσh i) (hσs i)

/-- Per-real-dimension additive white Gaussian noise variance `c = σ_w_sq / 2`. -/
def noiseHalfVariance (σ_w_sq : ℝ) : ℝ := σ_w_sq / 2
/-- Unfolding lemma for `noiseHalfVariance`. -/
theorem noiseHalfVariance_def (σ_w_sq : ℝ) : noiseHalfVariance σ_w_sq = σ_w_sq / 2 := by
  unfold noiseHalfVariance; rfl
/-- Strict positivity of `noiseHalfVariance` when `0 < σ_w_sq`. -/
theorem noiseHalfVariance_pos {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq) : 0 < noiseHalfVariance σ_w_sq := by
  rw [noiseHalfVariance_def]; exact half_pos hσw
/-- Nonnegativity of `noiseHalfVariance` when `0 ≤ σ_w_sq`. -/
theorem noiseHalfVariance_nonneg {σ_w_sq : ℝ} (hσw : 0 ≤ σ_w_sq) :
    0 ≤ noiseHalfVariance σ_w_sq := by rw [noiseHalfVariance_def]; linarith

/-- Squaring a Nakagami-`m_i` envelope yields `gammaScaleMeasure m_i (σ_h_sq / m_i)`. -/
theorem map_sq_nakagamiMeasure_eq_gammaScaleMeasure {m_i σ_h_sq : ℝ}
    (hm : 0 < m_i) (hσh : 0 < σ_h_sq) :
    (TauCeti.Probability.nakagamiMeasure m_i σ_h_sq).map (fun x : ℝ ↦ x ^ 2) =
      ProbabilityTheory.gammaScaleMeasure m_i (σ_h_sq / m_i) := by
  rw [TauCeti.Probability.nakagamiMeasure_map_sq hm hσh,
    ProbabilityTheory.gammaScaleMeasure_def, inv_div]
/-- Squaring and scaling a Nakagami-`m_i` envelope yields `gammaScaleMeasure m_i b_i`. -/
theorem map_scaled_sq_nakagamiMeasure {m_i d_i : ℝ} (ξ_i : ℝ) {σ_h_sq σ_s_sq : ℝ}
    (hm : 0 < m_i) (hd : 0 < d_i) (hσh : 0 < σ_h_sq) (hσs : 0 < σ_s_sq) :
    ((TauCeti.Probability.nakagamiMeasure m_i σ_h_sq).map (fun x : ℝ ↦ x ^ 2)).map
        (fun u : ℝ ↦ (d_i ^ (-ξ_i) * (σ_s_sq / 2)) * u) =
      ProbabilityTheory.gammaScaleMeasure m_i (activePUScale m_i d_i ξ_i σ_h_sq σ_s_sq) := by
  have hscale : 0 < d_i ^ (-ξ_i) * (σ_s_sq / 2) :=
    mul_pos (Real.rpow_pos_of_pos hd (-ξ_i)) (half_pos hσs)
  rw [map_sq_nakagamiMeasure_eq_gammaScaleMeasure hm hσh]
  refine (ProbabilityTheory.gammaScaleMeasure_map_const_mul
    (b := m_i) (c := σ_h_sq / m_i) hscale).trans ?_
  congr 1; rw [activePUScale_def]; ring
/-- Single-map form of `map_scaled_sq_nakagamiMeasure` for per-branch received signal power. -/
theorem map_receivedPower_nakagamiMeasure {m_i d_i : ℝ} (ξ_i : ℝ) {σ_h_sq σ_s_sq : ℝ}
    (hm : 0 < m_i) (hd : 0 < d_i) (hσh : 0 < σ_h_sq) (hσs : 0 < σ_s_sq) :
    (TauCeti.Probability.nakagamiMeasure m_i σ_h_sq).map
        (fun x : ℝ ↦ (d_i ^ (-ξ_i) * (σ_s_sq / 2)) * x ^ 2) =
      ProbabilityTheory.gammaScaleMeasure m_i (activePUScale m_i d_i ξ_i σ_h_sq σ_s_sq) := by
  have hcomp : (fun x : ℝ ↦ (d_i ^ (-ξ_i) * (σ_s_sq / 2)) * x ^ 2) =
      (fun u : ℝ ↦ (d_i ^ (-ξ_i) * (σ_s_sq / 2)) * u) ∘ (fun x : ℝ ↦ x ^ 2) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  exact map_scaled_sq_nakagamiMeasure ξ_i hm hd hσh hσs
/-- The active-PU Gamma power law is a probability measure. -/
theorem isProbabilityMeasure_activePU_gammaScaleMeasure {m_i d_i : ℝ} (ξ_i : ℝ) {σ_h_sq σ_s_sq : ℝ}
    (hm : 0 < m_i) (hd : 0 < d_i) (hσh : 0 < σ_h_sq) (hσs : 0 < σ_s_sq) :
    IsProbabilityMeasure
      (ProbabilityTheory.gammaScaleMeasure m_i (activePUScale m_i d_i ξ_i σ_h_sq σ_s_sq)) :=
  ProbabilityTheory.isProbabilityMeasure_gammaScaleMeasure hm
    (activePUScale_pos ξ_i hm hd hσh hσs)
/-- Mean received power `m_i * b_i = d_i ^ (-ξ_i) * σ_h_sq * σ_s_sq / 2` of the `i`-th active PU.
-/
theorem integral_id_activePU_gammaScaleMeasure {m_i d_i : ℝ} (ξ_i : ℝ) {σ_h_sq σ_s_sq : ℝ}
    (hm : 0 < m_i) (hd : 0 < d_i) (hσh : 0 < σ_h_sq) (hσs : 0 < σ_s_sq) :
    (∫ x, x ∂ProbabilityTheory.gammaScaleMeasure m_i
      (activePUScale m_i d_i ξ_i σ_h_sq σ_s_sq)) = d_i ^ (-ξ_i) * σ_h_sq * σ_s_sq / 2 := by
  rw [ProbabilityTheory.integral_id_gammaScaleMeasure hm (activePUScale_pos ξ_i hm hd hσh hσs),
    activePUScale_def]
  have hm_ne := hm.ne'; field_simp [hm_ne]

/-! ### Section 2: Karagiannidis--Sagias--Tsiftsis Partial-Fraction Weights $\Xi(i, k)$ -/

/-- Auxiliary descending-offset recursion `c_d = Ξ(i, a_i - d)` (`0 ≤ d < a_i`). -/
def nakagamiSumWeightAux {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (i : Fin L) : ℕ → ℝ
  | 0 => ∏ q ∈ Finset.univ.erase i, (1 - b q / b i) ^ (-(a q : ℤ))
  | d + 1 => ((d + 1 : ℝ)⁻¹) * ∑ q ∈ Finset.univ.erase i, ∑ j ∈ (Finset.Icc 1 (d + 1)).attach,
      ((a q : ℝ) / b i ^ j.1) * (1 / b i - 1 / b q) ^ (-(j.1 : ℤ)) *
        nakagamiSumWeightAux a b i (d + 1 - j.1)
termination_by d => d
decreasing_by have := Finset.mem_Icc.mp j.2; omega
/-- Base step `d = 0` of `nakagamiSumWeightAux`. -/
@[simp] theorem nakagamiSumWeightAux_zero {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (i : Fin L) :
    nakagamiSumWeightAux a b i 0 =
      ∏ q ∈ Finset.univ.erase i, (1 - b q / b i) ^ (-(a q : ℤ)) := by rw [nakagamiSumWeightAux]
/-- Recursive step `d + 1` of `nakagamiSumWeightAux`. -/
theorem nakagamiSumWeightAux_succ {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (i : Fin L) (d : ℕ) :
    nakagamiSumWeightAux a b i (d + 1) =
      ((d + 1 : ℝ)⁻¹) * ∑ q ∈ Finset.univ.erase i, ∑ j ∈ Finset.Icc 1 (d + 1),
        ((a q : ℝ) / b i ^ j) * (1 / b i - 1 / b q) ^ (-(j : ℤ)) *
          nakagamiSumWeightAux a b i (d + 1 - j) := by
  rw [nakagamiSumWeightAux]; congr 1
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_attach (Finset.Icc 1 (d + 1)) fun j ↦
    ((a q : ℝ) / b i ^ j) * (1 / b i - 1 / b q) ^ (-(j : ℤ)) *
      nakagamiSumWeightAux a b i (d + 1 - j)

/-- Karagiannidis--Sagias--Tsiftsis partial-fraction coefficient `Ξ(i, k)` (`1 ≤ k ≤ a_i`). -/
def nakagamiSumWeight {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (i : Fin L) (k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ a i then nakagamiSumWeightAux a b i (a i - k) else 0
/-- Unfolding lemma for `nakagamiSumWeight`. -/
theorem nakagamiSumWeight_def {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (i : Fin L) (k : ℕ) :
    nakagamiSumWeight a b i k =
      if 1 ≤ k ∧ k ≤ a i then nakagamiSumWeightAux a b i (a i - k) else 0 := by
  unfold nakagamiSumWeight; rfl
/-- Evaluation of `nakagamiSumWeight` inside `1 ≤ k ≤ a i`. -/
theorem nakagamiSumWeight_of_le {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (i : Fin L) {k : ℕ}
    (hk1 : 1 ≤ k) (hka : k ≤ a i) :
    nakagamiSumWeight a b i k = nakagamiSumWeightAux a b i (a i - k) := by
  simp [nakagamiSumWeight, hk1, hka]
/-- `nakagamiSumWeight` vanishes at `k = 0`. -/
@[simp] theorem nakagamiSumWeight_zero_right {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (i : Fin L) :
    nakagamiSumWeight a b i 0 = 0 := by simp [nakagamiSumWeight]
/-- `nakagamiSumWeight` vanishes above the fading shape `a i < k`. -/
theorem nakagamiSumWeight_of_gt {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (i : Fin L) {k : ℕ}
    (hka : a i < k) : nakagamiSumWeight a b i k = 0 := by
  rw [nakagamiSumWeight, ite_eq_right]; omega
/-- Top-order partial-fraction coefficient `Ξ(i, a_i) = ∏_{q ≠ i} (1 - b_q / b_i) ^ (-a_q)`. -/
theorem nakagamiSumWeight_top {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (i : Fin L)
    (ha : 1 ≤ a i) :
    nakagamiSumWeight a b i (a i) =
      ∏ q ∈ Finset.univ.erase i, (1 - b q / b i) ^ (-(a q : ℤ)) := by
  rw [nakagamiSumWeight_of_le a b i ha le_rfl, Nat.sub_self, nakagamiSumWeightAux_zero]
/-- Factored reciprocal-difference form of `nakagamiSumWeight_top` when `∀ q, b q ≠ 0`. -/
theorem nakagamiSumWeight_top_eq_prod_inv_sub {L : ℕ} (a : Fin L → ℕ) {b : Fin L → ℝ}
    (hb : ∀ q, b q ≠ 0) (i : Fin L) (ha : 1 ≤ a i) :
    nakagamiSumWeight a b i (a i) =
      ∏ q ∈ Finset.univ.erase i, (b q * (1 / b q - 1 / b i)) ^ (-(a q : ℤ)) := by
  rw [nakagamiSumWeight_top a b i ha]; refine Finset.prod_congr rfl fun q _ ↦ ?_
  congr 1; have hq := hb q; field_simp [hq]
/-- Recursive formula for `Ξ(i, a_i - d)` (`1 ≤ d < a_i`), matching Footnote 1 verbatim. -/
theorem nakagamiSumWeight_sub {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (i : Fin L) {d : ℕ}
    (hd1 : 1 ≤ d) (hda : d < a i) :
    nakagamiSumWeight a b i (a i - d) =
      (d : ℝ)⁻¹ * ∑ q ∈ Finset.univ.erase i, ∑ j ∈ Finset.Icc 1 d,
        ((a q : ℝ) / b i ^ j) * (1 / b i - 1 / b q) ^ (-(j : ℤ)) *
          nakagamiSumWeight a b i (a i - d + j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd1
  rw [nakagamiSumWeight_of_le a b i (by omega) (by omega),
    show a i - (a i - (m + 1)) = m + 1 by omega, nakagamiSumWeightAux_succ, Nat.cast_add,
    Nat.cast_one]
  congr 1; refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have := Finset.mem_Icc.mp hj
  rw [nakagamiSumWeight_of_le a b i (by omega) (by omega),
    show a i - (a i - (m + 1) + j) = m + 1 - j by omega]

/-- Hypoexponential rate family `(b p.1)⁻¹` on `Σ i : Fin L, Fin (a i)`. -/
def nakagamiHypoRate {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (p : Σ i : Fin L, Fin (a i)) : ℝ :=
  (b p.1)⁻¹
/-- Unfolding lemma for `nakagamiHypoRate`. -/
theorem nakagamiHypoRate_def {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ)
    (p : Σ i : Fin L, Fin (a i)) : nakagamiHypoRate a b p = (b p.1)⁻¹ := by
  unfold nakagamiHypoRate; rfl

private lemma inv_scale_injective {L : ℕ} {b : Fin L → ℝ}
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) :
    Function.Injective (fun i : Fin L ↦ (b i)⁻¹) := fun _ _ hij ↦ by
  by_contra hne; exact hdist hne (inv_injective hij)
private lemma card_filter_nakagamiHypoRate_eq {L : ℕ} (a : Fin L → ℕ) {b : Fin L → ℝ}
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) (i : Fin L) :
    (Finset.univ.filter fun p : Σ q : Fin L, Fin (a q) ↦
      nakagamiHypoRate a b p = (b i)⁻¹).card = a i := by
  have hinj := inv_scale_injective hdist
  have hset : (Finset.univ.filter fun p : Σ q : Fin L, Fin (a q) ↦
      nakagamiHypoRate a b p = (b i)⁻¹) = Finset.univ.map ⟨Sigma.mk i, sigma_mk_injective⟩ := by
    ext ⟨q, m⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, nakagamiHypoRate,
      hinj.eq_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun h ↦ h ▸ ⟨m, rfl⟩, fun ⟨_, hm⟩ ↦ (Sigma.mk.inj_iff.mp hm).1.symm⟩
  rw [hset, Finset.card_map, Finset.card_fin]
private lemma image_nakagamiHypoRate_eq {L : ℕ} {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i)
    (b : Fin L → ℝ) :
    Finset.univ.image (nakagamiHypoRate a b) = Finset.univ.image (fun i : Fin L ↦ (b i)⁻¹) := by
  ext ρ; simp only [Finset.mem_image, Finset.mem_univ, true_and, nakagamiHypoRate]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, hp⟩, fun ⟨i, hi⟩ ↦ ⟨⟨i, ⟨0, ha i⟩⟩, hi⟩⟩
private lemma prod_sigma_fin {L : ℕ} {M : Type*} [CommMonoid M] (a : Fin L → ℕ)
    (f : Fin L → M) : (∏ p : Σ q : Fin L, Fin (a q), f p.1) = ∏ q : Fin L, f q ^ a q := by
  rw [Fintype.prod_sigma]; simp [Finset.prod_const]
private lemma prod_filter_nakagamiHypoRate_ne {L : ℕ} (a : Fin L → ℕ) {b : Fin L → ℝ}
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) (i : Fin L) (f : Fin L → ℝ) :
    (∏ p : Σ q : Fin L, Fin (a q) with nakagamiHypoRate a b p ≠ (b i)⁻¹, f p.1) =
      ∏ q ∈ Finset.univ.erase i, f q ^ a q := by
  have hset : (Finset.univ.filter fun p : Σ q : Fin L, Fin (a q) ↦
      nakagamiHypoRate a b p ≠ (b i)⁻¹) = (Finset.univ.erase i).sigma fun _ ↦ Finset.univ := by
    ext ⟨q, m⟩; simp [nakagamiHypoRate, (inv_scale_injective hdist).eq_iff]
  rw [hset, Finset.prod_sigma]; simp [Finset.prod_const]
private def hypoAuxQuotient {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (i : Fin L) (z : ℝ) : ℝ :=
  (∏ p : Σ q : Fin L, Fin (a q), nakagamiHypoRate a b p) /
    ∏ p : Σ q : Fin L, Fin (a q) with nakagamiHypoRate a b p ≠ (b i)⁻¹,
      (z + nakagamiHypoRate a b p)
private lemma hypoAuxQuotient_eq {L : ℕ} (a : Fin L → ℕ) {b : Fin L → ℝ}
    (hdist : Pairwise (fun q r ↦ b q ≠ b r)) (i : Fin L) :
    hypoAuxQuotient a b i = fun z ↦ (∏ p : Σ q : Fin L, Fin (a q), nakagamiHypoRate a b p) /
      ∏ q ∈ Finset.univ.erase i, (z + (b q)⁻¹) ^ a q :=
  funext fun z ↦ congrArg (_ / ·)
    (prod_filter_nakagamiHypoRate_ne a hdist i fun q ↦ z + (b q)⁻¹)
private lemma deriv_hypoAuxQuotient {L : ℕ} (a : Fin L → ℕ) {b : Fin L → ℝ}
    (hb : ∀ q, b q ≠ 0) (hdist : Pairwise (fun q r ↦ b q ≠ b r)) (i : Fin L) {u : ℝ}
    (hu : ∀ q ∈ Finset.univ.erase i, u + (b q)⁻¹ ≠ 0) :
    deriv (hypoAuxQuotient a b i) u =
      hypoAuxQuotient a b i u * ∑ q ∈ Finset.univ.erase i, (a q : ℝ) * (-(b q)⁻¹ - u)⁻¹ := by
  set N : ℝ := ∏ p : Σ q : Fin L, Fin (a q), nakagamiHypoRate a b p
  set D : ℝ → ℝ := fun z ↦ ∏ q ∈ Finset.univ.erase i, (z + (b q)⁻¹) ^ a q
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦ inv_ne_zero (hb p.1)
  have hg_eq : hypoAuxQuotient a b i = fun z ↦ N / D z := hypoAuxQuotient_eq a hdist i
  have hDu : D u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (hu q hq)
  have hgu : hypoAuxQuotient a b i u ≠ 0 := by rw [hg_eq]; exact div_ne_zero hN hDu
  have hDiffD : DifferentiableAt ℝ D u := (by fun_prop : Differentiable ℝ D).differentiableAt
  have hlog : logDeriv (hypoAuxQuotient a b i) u =
      ∑ q ∈ Finset.univ.erase i, (a q : ℝ) * (-(b q)⁻¹ - u)⁻¹ := by
    rw [hg_eq, logDeriv_fun_div (f := fun _ ↦ N) (g := D) u hN hDu (differentiableAt_const N)
      hDiffD, logDeriv_const, Pi.zero_apply, zero_sub,
      logDeriv_fun_prod (f := fun q z ↦ (z + (b q)⁻¹) ^ a q)
        (fun q hq ↦ pow_ne_zero _ (hu q hq))
        (fun _ _ ↦ (differentiableAt_id.add_const _).pow _), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [logDeriv_fun_pow (differentiableAt_id.add_const _) (a q), logDeriv_apply,
      ((hasDerivAt_id' u).add_const (b q)⁻¹).deriv,
      show -(b q)⁻¹ - u = -(u + (b q)⁻¹) by ring, inv_neg]; ring
  rw [← hlog, logDeriv_apply, mul_div_cancel₀ _ hgu]
private lemma scaled_recurrence_term_eq (Aq B Z I A M : ℝ) {d m : ℕ} (hmd : m ≤ d) :
    ((d : ℝ) + 1)⁻¹ * (Aq / B * Z * (I / (m ! : ℝ) * A * M)) =
      (d.choose m : ℝ) * I * (Aq * (((d - m)! : ℝ) * Z)) /
        (((d : ℝ) + 1) * (d ! : ℝ)) * A * (M * B⁻¹) := by
  have hchoose : (d.choose m : ℝ) * (m ! : ℝ) * ((d - m)! : ℝ) = (d ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmd
  have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hd_fac : (d ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [div_eq_mul_inv Aq B, div_eq_mul_inv I (m ! : ℝ),
    ← one_mul (((d : ℝ) + 1)⁻¹ * _), ← div_self hd_fac, ← hchoose]
  field_simp [hm_fac, hd_fac, hd1]
private lemma nakagamiSumWeightAux_eq_scaled_iteratedDeriv {L : ℕ} (a : Fin L → ℕ)
    {b : Fin L → ℝ} (hb : ∀ q, b q ≠ 0) (hdist : Pairwise (fun q r ↦ b q ≠ b r)) (i : Fin L)
    (d : ℕ) :
    nakagamiSumWeightAux a b i d =
      (iteratedDeriv d (hypoAuxQuotient a b i) (-(b i)⁻¹) / (d ! : ℝ)) *
        b i ^ a i * ((b i)⁻¹) ^ d := by
  have hz₀ : ∀ q ∈ Finset.univ.erase i, -(b i)⁻¹ + (b q)⁻¹ ≠ 0 := fun q hq ↦ by
    rw [neg_add_eq_sub, sub_ne_zero]
    exact (inv_scale_injective hdist).ne (Finset.ne_of_mem_erase hq)
  induction d using Nat.strongRecOn with
  | ind d ih =>
    cases d with
    | zero =>
      simp only [nakagamiSumWeightAux_zero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, pow_zero, mul_one]
      rw [congrFun (hypoAuxQuotient_eq a hdist i) (-(b i)⁻¹),
        show (∏ p : Σ q : Fin L, Fin (a q), nakagamiHypoRate a b p) =
          ∏ q : Fin L, ((b q)⁻¹) ^ a q from prod_sigma_fin a (fun q ↦ (b q)⁻¹),
        ← Finset.mul_prod_erase Finset.univ (fun q ↦ ((b q)⁻¹) ^ a q) (Finset.mem_univ i)]
      have hbi : ((b i)⁻¹) ^ a i * b i ^ a i = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (hb i), one_pow]
      rw [div_mul_eq_mul_div, mul_right_comm, hbi, one_mul, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      have hq_ne := hb q; have hi_ne := hb i
      have hsub : (1 - b q / b i)⁻¹ = (b q)⁻¹ / (-(b i)⁻¹ + (b q)⁻¹) := by
        field_simp [hq_ne, hi_ne]; ring
      rw [zpow_neg, zpow_natCast, ← inv_pow, hsub, div_pow]
    | succ d =>
      let ψ : ℝ → ℝ := fun z ↦ ∑ q ∈ Finset.univ.erase i, (a q : ℝ) * (-(b q)⁻¹ - z)⁻¹
      have hnhds : {u : ℝ | (∏ q ∈ Finset.univ.erase i, (u + (b q)⁻¹)) ≠ 0} ∈ 𝓝 (-(b i)⁻¹) :=
        (isOpen_ne.preimage (by fun_prop : Continuous fun u : ℝ ↦
          ∏ q ∈ Finset.univ.erase i, (u + (b q)⁻¹))).mem_nhds (Finset.prod_ne_zero_iff.mpr hz₀)
      have hev_deriv : deriv (hypoAuxQuotient a b i) =ᶠ[𝓝 (-(b i)⁻¹)] hypoAuxQuotient a b i * ψ :=
        Filter.eventually_of_mem hnhds fun _ hu ↦
          deriv_hypoAuxQuotient a hb hdist i (Finset.prod_ne_zero_iff.mp hu)
      have hcd_g : ContDiffAt ℝ d (hypoAuxQuotient a b i) (-(b i)⁻¹) := by
        rw [hypoAuxQuotient_eq a hdist i]
        exact contDiffAt_const.div (by fun_prop : ContDiff ℝ d _).contDiffAt
          (Finset.prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (hz₀ q hq))
      have hne_sub : ∀ q ∈ Finset.univ.erase i, -(b i)⁻¹ ≠ -(b q)⁻¹ := fun q hq h ↦
        hz₀ q hq (by linarith)
      have hcd_term (n : ℕ) (q : Fin L) (hq : q ∈ Finset.univ.erase i) :
          ContDiffAt ℝ n (fun z : ℝ ↦ (a q : ℝ) * (-(b q)⁻¹ - z)⁻¹) (-(b i)⁻¹) :=
        contDiffAt_const.mul ((contDiffAt_const.sub contDiffAt_id).inv
          (sub_ne_zero.mpr (hne_sub q hq).symm))
      have hψ_deriv (m : ℕ) : iteratedDeriv (d - m) ψ (-(b i)⁻¹) =
          ∑ q ∈ Finset.univ.erase i, (a q : ℝ) * (((d - m)! : ℝ) *
            (1 / b i - 1 / b q) ^ (-((d - m + 1 : ℕ) : ℤ))) := by
        rw [iteratedDeriv_fun_sum (f := fun q z ↦ (a q : ℝ) * (-(b q)⁻¹ - z)⁻¹)
          (hcd_term (d - m))]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_inv_const_sub _ (hne_sub q hq),
          show -(b q)⁻¹ - -(b i)⁻¹ = 1 / b i - 1 / b q by ring, zpow_neg, zpow_natCast, inv_pow]
      rw [nakagamiSumWeightAux_succ, Finset.mul_sum, iteratedDeriv_succ',
        hev_deriv.iteratedDeriv_eq d, iteratedDeriv_mul hcd_g (ContDiffAt.sum (hcd_term d)),
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Finset.sum_div,
        Finset.sum_mul, Finset.sum_mul,
        Finset.sum_congr rfl fun m (_ : m ∈ Finset.range (d + 1)) ↦ by
          rw [hψ_deriv m, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, Finset.sum_mul],
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun j ↦ d + 1 - j) (fun m ↦ d + 1 - m)
        (fun j hj ↦ ?_) (fun m hm ↦ ?_) (fun j hj ↦ ?_) (fun m hm ↦ ?_) fun j hj ↦ ?_
      any_goals simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
      any_goals simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢
      any_goals omega
      · rw [ih (d + 1 - j) (by omega), show d - (d + 1 - j) + 1 = j by omega,
          show ((b i)⁻¹) ^ (d + 1) = ((b i)⁻¹) ^ (d + 1 - j) * (b i ^ j)⁻¹ by
            rw [← inv_pow, ← pow_add, Nat.sub_add_cancel hj.2]]
        exact scaled_recurrence_term_eq _ _ _ _ _ _ (by omega)
private lemma nakagamiSumWeight_eq_hypoCoeff_of_ne_zero {L : ℕ} (a : Fin L → ℕ)
    {b : Fin L → ℝ} (hb : ∀ i, b i ≠ 0) (hdist : Pairwise (fun i j ↦ b i ≠ b j)) (i : Fin L)
    {k : ℕ} (hk1 : 1 ≤ k) (hka : k ≤ a i) :
    nakagamiSumWeight a b i k =
      TauCeti.Probability.hypoexponentialCoeff (nakagamiHypoRate a b) (b i)⁻¹ k /
        ((b i)⁻¹) ^ k := by
  rw [nakagamiSumWeight_of_le a b i hk1 hka,
    nakagamiSumWeightAux_eq_scaled_iteratedDeriv a hb hdist i (a i - k),
    TauCeti.Probability.hypoexponentialCoeff_def, card_filter_nakagamiHypoRate_eq a hdist i]
  set d := a i - k
  have hpow : b i ^ a i * ((b i)⁻¹) ^ d = (((b i)⁻¹) ^ k)⁻¹ := by
    rw [show a i = k + d by omega, pow_add, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (hb i), one_pow, mul_one, inv_pow, inv_inv]
  rw [mul_assoc, hpow, ← div_eq_mul_inv]; unfold hypoAuxQuotient; rfl

/-- **Karagiannidis--Sagias--Tsiftsis partial-fraction bridge**: for pairwise distinct `0 < b i`,
every weight `Ξ(i, k)` (`1 ≤ k ≤ a i`) equals
`TauCeti.Probability.hypoexponentialCoeff (nakagamiHypoRate a b) (b i)⁻¹ k / ((b i)⁻¹) ^ k`. -/
theorem nakagamiSumWeight_eq_hypoexponentialCoeff_div_pow {L : ℕ} (a : Fin L → ℕ)
    {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) (i : Fin L) {k : ℕ} (hk1 : 1 ≤ k) (hka : k ≤ a i) :
    nakagamiSumWeight a b i k =
      TauCeti.Probability.hypoexponentialCoeff (nakagamiHypoRate a b) (b i)⁻¹ k /
        ((b i)⁻¹) ^ k :=
  nakagamiSumWeight_eq_hypoCoeff_of_ne_zero a (fun j ↦ (hb j).ne') hdist i hk1 hka
private lemma sum_nakagamiSumWeight_eq_one_of_ne_zero {L : ℕ} (hL : 0 < L) {a : Fin L → ℕ}
    (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, b i ≠ 0)
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) :
    (∑ i : Fin L, ∑ k ∈ Finset.Icc 1 (a i), nakagamiSumWeight a b i k) = 1 := by
  have : Nonempty (Σ q : Fin L, Fin (a q)) := ⟨⟨⟨0, hL⟩, ⟨0, ha ⟨0, hL⟩⟩⟩⟩
  rw [← TauCeti.Probability.sum_hypoexponentialCoeff_div_pow
    (r := nakagamiHypoRate a b) (fun p ↦ inv_ne_zero (hb p.1)), image_nakagamiHypoRate_eq ha b,
    Finset.sum_image fun _ _ _ _ hij ↦ inv_scale_injective hdist hij]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_filter_nakagamiHypoRate_eq a hdist i]
  exact Finset.sum_congr rfl fun k hk ↦ nakagamiSumWeight_eq_hypoCoeff_of_ne_zero a hb hdist i
    (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
/-- **General partial-fraction Laplace identity**: for `0 < L`, `∀ i, 1 ≤ a i`, pairwise distinct
`0 < b i`, and `∀ i, 1 + b i * s ≠ 0`,
`∑_{i=1}^L ∑_{k=1}^{a_i} Ξ(i, k) * (1 + b_i * s)^{-k} = ∏_{i=1}^L (1 + b_i * s)^{-a_i}`. -/
theorem sum_nakagamiSumWeight_laplace {L : ℕ} (hL : 0 < L) {a : Fin L → ℕ}
    (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) {s : ℝ} (hs : ∀ i, 1 + b i * s ≠ 0) :
    (∑ i : Fin L, ∑ k ∈ Finset.Icc 1 (a i),
      nakagamiSumWeight a b i k * (1 + b i * s) ^ (-(k : ℤ))) =
      ∏ i : Fin L, (1 + b i * s) ^ (-(a i : ℤ)) := by
  have : Nonempty (Σ q : Fin L, Fin (a q)) := ⟨⟨⟨0, hL⟩, ⟨0, ha ⟨0, hL⟩⟩⟩⟩
  have hfrac (i : Fin L) : (b i)⁻¹ / (s + (b i)⁻¹) = (1 + b i * s)⁻¹ := by
    have hbi := (hb i).ne'; field_simp [hbi]; ring
  have hzs : ∀ p : Σ q : Fin L, Fin (a q), s + nakagamiHypoRate a b p ≠ 0 := fun p ↦ by
    rw [nakagamiHypoRate_def]; have hbi := (hb p.1).ne'; intro h0
    exact hs p.1 (by have := congrArg (b p.1 * ·) h0; field_simp [hbi] at this; linarith)
  have hpf := TauCeti.Probability.prod_div_add_eq_sum_hypoexponentialCoeff (K := ℝ)
    (nakagamiHypoRate a b) (z := s) (by simpa using hzs)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hpf
  have hlhs : (∏ p : Σ q : Fin L, Fin (a q),
      nakagamiHypoRate a b p / (s + nakagamiHypoRate a b p)) =
      ∏ i : Fin L, (1 + b i * s) ^ (-(a i : ℤ)) := by
    rw [show (fun p : Σ q : Fin L, Fin (a q) ↦
        nakagamiHypoRate a b p / (s + nakagamiHypoRate a b p)) =
      fun p ↦ (b p.1)⁻¹ / (s + (b p.1)⁻¹) from rfl,
      prod_sigma_fin a fun q ↦ (b q)⁻¹ / (s + (b q)⁻¹)]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hfrac i, inv_pow, zpow_neg, zpow_natCast]
  rw [← hlhs, hpf, image_nakagamiHypoRate_eq ha b,
    Finset.sum_image fun _ _ _ _ hij ↦ inv_scale_injective hdist hij]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_filter_nakagamiHypoRate_eq a hdist i]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hka⟩ := Finset.mem_Icc.mp hk
  rw [nakagamiSumWeight_eq_hypoexponentialCoeff_div_pow a hb hdist i hk1 hka, zpow_neg,
    zpow_natCast, ← inv_pow, ← hfrac i, div_pow,
    div_mul_div_cancel₀ (pow_ne_zero k (inv_ne_zero (hb i).ne'))]
/-- **General weight normalization**: the partial-fraction weights `Ξ(i, k)` sum to `1`. -/
theorem sum_nakagamiSumWeight_eq_one {L : ℕ} (hL : 0 < L) {a : Fin L → ℕ}
    (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) :
    (∑ i : Fin L, ∑ k ∈ Finset.Icc 1 (a i), nakagamiSumWeight a b i k) = 1 :=
  sum_nakagamiSumWeight_eq_one_of_ne_zero hL ha (fun i ↦ (hb i).ne') hdist

/-- Special Case 1 (Rayleigh fading, `a_i = 1`): `Ξ(i, 1) = ∏_{q ≠ i} (1 - b_q / b_i)⁻¹`. -/
theorem nakagamiSumWeight_rayleigh {L : ℕ} (b : Fin L → ℝ) (i : Fin L) :
    nakagamiSumWeight (fun _ ↦ 1) b i 1 = ∏ q ∈ Finset.univ.erase i, (1 - b q / b i)⁻¹ := by
  simpa using nakagamiSumWeight_top (fun _ ↦ 1) b i le_rfl
/-- Special Case 2 (Single active PU, `L = 1`, `a_0 = m ≥ 1`): `Ξ(0, m) = 1`. -/
@[simp] theorem nakagamiSumWeight_single_top {m : ℕ} (hm : 1 ≤ m) (b : Fin 1 → ℝ) :
    nakagamiSumWeight (fun _ ↦ m) b 0 m = 1 := by
  rw [nakagamiSumWeight_top (fun _ ↦ m) b 0 hm,
    show (Finset.univ : Finset (Fin 1)).erase 0 = ∅ by decide, Finset.prod_empty]
/-- Special Case 2 (Single active PU, `L = 1`, `a_0 = m`): `Ξ(0, k) = 0` for `1 ≤ k < m`. -/
@[simp] theorem nakagamiSumWeight_single_of_lt {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    (b : Fin 1 → ℝ) : nakagamiSumWeight (fun _ ↦ m) b 0 k = 0 := by
  rw [show k = m - (m - k) by omega, nakagamiSumWeight_sub (fun _ ↦ m) b 0 (by omega) (by omega),
    show (Finset.univ : Finset (Fin 1)).erase 0 = ∅ by decide, Finset.sum_empty, mul_zero]
/-- Single-PU (`L = 1`, `1 ≤ m`) partial-fraction weights sum to `1`. -/
theorem sum_nakagamiSumWeight_single {m : ℕ} (hm : 1 ≤ m) (b : Fin 1 → ℝ) :
    (∑ i : Fin 1, ∑ k ∈ Finset.Icc 1 m, nakagamiSumWeight (fun _ ↦ m) b i k) = 1 := by
  rw [Fin.sum_univ_one, show Finset.Icc 1 m = insert m (Finset.Ico 1 m) by ext k; simp; omega,
    Finset.sum_insert (by simp), nakagamiSumWeight_single_top hm b,
    Finset.sum_eq_zero fun k hk ↦ nakagamiSumWeight_single_of_lt (Finset.mem_Ico.mp hk).1
      (Finset.mem_Ico.mp hk).2 b, add_zero]
private lemma eval_neg_basisDivisor_inv (b_i : ℝ) {b_q : ℝ} (hq : b_q ≠ 0) (s : ℝ) :
    eval (-s) (Lagrange.basisDivisor b_i⁻¹ b_q⁻¹) = (1 - b_q / b_i)⁻¹ * (1 + b_q * s) := by
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C,
    show b_i⁻¹ - b_q⁻¹ = -b_q⁻¹ * (1 - b_q / b_i) by field_simp [hq]; ring,
    show -s - b_q⁻¹ = -b_q⁻¹ * (1 + b_q * s) by field_simp [hq]; ring, mul_inv]
  have hq_inv : -b_q⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hq)
  rw [show (-b_q⁻¹)⁻¹ * (1 - b_q / b_i)⁻¹ * (-b_q⁻¹ * (1 + b_q * s)) =
    (1 - b_q / b_i)⁻¹ * ((-b_q⁻¹)⁻¹ * -b_q⁻¹) * (1 + b_q * s) by ring,
    inv_mul_cancel₀ hq_inv, mul_one]
/-- Polynomial Lagrange identity `∑_{i=1}^L Ξ(i, 1) * ∏_{q ≠ i} (1 + b_q * s) = 1`. -/
theorem sum_nakagamiSumWeight_rayleigh_mul_prod {L : ℕ} (hL : 0 < L) {b : Fin L → ℝ}
    (hb : ∀ i, 0 < b i) (hdist : Pairwise (fun i j ↦ b i ≠ b j)) (s : ℝ) :
    (∑ i : Fin L, nakagamiSumWeight (fun _ ↦ 1) b i 1 *
      ∏ q ∈ Finset.univ.erase i, (1 + b q * s)) = 1 := by
  have hvs : Set.InjOn (fun i : Fin L ↦ (b i)⁻¹) (Finset.univ : Finset (Fin L)) :=
    fun _ _ _ _ hij ↦ inv_scale_injective hdist hij
  have hbasis := congrArg (eval (-s)) (Lagrange.sum_basis hvs ⟨⟨0, hL⟩, Finset.mem_univ _⟩)
  rw [eval_finsetSum, eval_one] at hbasis
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hbasis
  rw [nakagamiSumWeight_rayleigh, Lagrange.basis, eval_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun q _ ↦ (eval_neg_basisDivisor_inv (b i) (hb q).ne' s).symm
/-- Partial-fraction expansion of the Rayleigh MGF/Laplace product. -/
theorem sum_nakagamiSumWeight_rayleigh_laplace {L : ℕ} (hL : 0 < L) {b : Fin L → ℝ}
    (hb : ∀ i, 0 < b i) (hdist : Pairwise (fun i j ↦ b i ≠ b j)) {s : ℝ}
    (hs : ∀ i, 1 + b i * s ≠ 0) :
    (∑ i : Fin L, ∑ k ∈ Finset.Icc 1 1,
      nakagamiSumWeight (fun _ ↦ 1) b i k * (1 + b i * s) ^ (-(k : ℤ))) =
      ∏ i : Fin L, (1 + b i * s)⁻¹ := by
  simpa using sum_nakagamiSumWeight_laplace hL (fun _ ↦ le_rfl) hb hdist hs
/-- In the Rayleigh fading case (`a_i = 1`), the partial-fraction weights sum to `1`. -/
theorem sum_nakagamiSumWeight_rayleigh {L : ℕ} (hL : 0 < L) {b : Fin L → ℝ}
    (hb : ∀ i, 0 < b i) (hdist : Pairwise (fun i j ↦ b i ≠ b j)) :
    (∑ i : Fin L, ∑ k ∈ Finset.Icc 1 1, nakagamiSumWeight (fun _ ↦ 1) b i k) = 1 :=
  sum_nakagamiSumWeight_eq_one hL (fun _ ↦ le_rfl) hb hdist
/-- Non-Rayleigh two-user normalization (`L = 2`, `a = ![2, 1]`) for distinct nonzero scales. -/
theorem sum_nakagamiSumWeight_two_two_one {b : Fin 2 → ℝ}
    (hb0 : b 0 ≠ 0) (hb1 : b 1 ≠ 0) (hne : b 0 ≠ b 1) :
    (∑ i : Fin 2, ∑ k ∈ Finset.Icc 1 (![2, 1] i), nakagamiSumWeight ![2, 1] b i k) = 1 := by
  refine sum_nakagamiSumWeight_eq_one_of_ne_zero (a := ![2, 1]) (by decide) (by decide)
    (Fin.forall_fin_two.mpr ⟨hb0, hb1⟩) fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> simp_all [hne.symm]

/-! ### Section 3: Shifted Sum-of-Squared-Nakagami Law and PDF $f_{\sigma^2}(y)$ -/

/-- Probability distribution of `c + ∑_{i=1}^L P_i`, defined by translating
`TauCeti.Probability.hypoexponentialMeasure (nakagamiHypoRate a b)` by `c`. -/
def nakagamiSumShiftedMeasure {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (c : ℝ) : Measure ℝ :=
  (TauCeti.Probability.hypoexponentialMeasure (nakagamiHypoRate a b)).map (fun u : ℝ ↦ u + c)
/-- Unfolding lemma for `nakagamiSumShiftedMeasure`. -/
theorem nakagamiSumShiftedMeasure_def {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (c : ℝ) :
    nakagamiSumShiftedMeasure a b c =
      (TauCeti.Probability.hypoexponentialMeasure (nakagamiHypoRate a b)).map
        (fun u : ℝ ↦ u + c) := by unfold nakagamiSumShiftedMeasure; rfl
/-- For `∀ i, 0 < b i`, `nakagamiSumShiftedMeasure a b c` is a probability measure. -/
theorem isProbabilityMeasure_nakagamiSumShiftedMeasure {L : ℕ} (a : Fin L → ℕ)
    {b : Fin L → ℝ} (hb : ∀ i, 0 < b i) (c : ℝ) :
    IsProbabilityMeasure (nakagamiSumShiftedMeasure a b c) := by
  rw [nakagamiSumShiftedMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
    (TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure fun p ↦ inv_pos.mpr (hb p.1))
/-- If `P_i : Fin L → Ω → ℝ` are mutually independent with laws `gammaScaleMeasure (a i) (b i)`
(`∀ i, 1 ≤ a i`, `∀ i, 0 < b i`), then `ω ↦ (∑ i, P_i i ω) + c` has law
`nakagamiSumShiftedMeasure a b c`. -/
theorem hasLaw_sum_add_const_nakagamiSumShiftedMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ} {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i)
    {b : Fin L → ℝ} (hb : ∀ i, 0 < b i) {P_i : Fin L → Ω → ℝ} (hindep : iIndepFun P_i P)
    (hP : ∀ i, HasLaw (P_i i) (ProbabilityTheory.gammaScaleMeasure (a i) (b i)) P) (c : ℝ) :
    HasLaw (fun ω ↦ (∑ i : Fin L, P_i i ω) + c) (nakagamiSumShiftedMeasure a b c) P := by
  have hmeas_sum : AEMeasurable (fun ω ↦ ∑ i : Fin L, P_i i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hP i).aemeasurable
  have hr : ∀ p : Σ i : Fin L, Fin (a i), 0 < nakagamiHypoRate a b p :=
    fun p ↦ inv_pos.mpr (hb p.1)
  have _ : IsProbabilityMeasure (P.map (fun ω ↦ ∑ i : Fin L, P_i i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_sum).mpr inferInstance
  have _ : IsProbabilityMeasure
      (TauCeti.Probability.hypoexponentialMeasure (nakagamiHypoRate a b)) :=
    TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hr
  have hsum_map : P.map (fun ω ↦ ∑ i : Fin L, P_i i ω) =
      TauCeti.Probability.hypoexponentialMeasure (nakagamiHypoRate a b) := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [congrFun (hindep.charFun_map_fun_sum_eq_prod (fun i ↦ (hP i).aemeasurable)) t,
      Finset.prod_apply, TauCeti.Probability.charFun_hypoexponentialMeasure hr t,
      show (fun p : Σ i : Fin L, Fin (a i) ↦
          (nakagamiHypoRate a b p : ℂ) / (nakagamiHypoRate a b p - Complex.I * t)) =
        fun p ↦ (((b p.1)⁻¹ : ℝ) : ℂ) / ((((b p.1)⁻¹ : ℝ) : ℂ) - Complex.I * t) from rfl,
      prod_sigma_fin a fun q ↦ (((b q)⁻¹ : ℝ) : ℂ) / ((((b q)⁻¹ : ℝ) : ℂ) - Complex.I * t)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [(hP i).map_eq, ProbabilityTheory.charFun_gammaScaleMeasure (Nat.cast_pos.mpr (ha i))
      (hb i) t, Complex.ofReal_natCast, Complex.cpow_neg, Complex.cpow_natCast, ← inv_pow]
    congr 1; have hbi : (b i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb i).ne'
    push_cast; field_simp [hbi]
  simpa [nakagamiSumShiftedMeasure_def, Function.comp_def] using
    (hasLaw_map (by fun_prop : Measurable fun u : ℝ ↦ u + c).aemeasurable).comp
      (⟨hmeas_sum, hsum_map⟩ : HasLaw (fun ω ↦ ∑ i : Fin L, P_i i ω) _ P)

/-- Under the all-idle occupancy configuration `allIdleConfig M` (`L = 0`),
`nakagamiSumShiftedMeasure` collapses to the point mass `Measure.dirac c`. -/
@[simp] theorem nakagamiSumShiftedMeasure_allIdleConfig {M : ℕ} (m : Fin M → ℕ)
    (b : Fin M → ℝ) (c : ℝ) :
    nakagamiSumShiftedMeasure (activePUParam (allIdleConfig M) m)
        (activePUParam (allIdleConfig M) b) c =
      Measure.dirac c := by
  have : IsEmpty (Σ i : Fin (activePUCount (allIdleConfig M)),
      Fin (activePUParam (allIdleConfig M) m i)) :=
    ⟨fun p ↦ Fin.elim0 (p.1.cast (activePUCount_allIdleConfig M))⟩
  rw [nakagamiSumShiftedMeasure_def, TauCeti.Probability.hypoexponentialMeasure_of_isEmpty,
    Measure.map_dirac' (by fun_prop), zero_add]

/-- **End-to-end fading variance law (Eqs. (3) & (7))**: if the channel amplitudes `‖h i ·‖` are
mutually independent with `TauCeti.Probability.nakagamiMeasure (m i) (σ_h_sq i)` laws (`1 ≤ m i`,
`0 < d i`, `0 < σ_h_sq i`, `0 < σ_s_sq i`), then the conditional per-component Gaussian variance
`condComponentVariance Θ d ξ σ_s_sq σ_w_sq (fun i ↦ h i ω)` has law `nakagamiSumShiftedMeasure`
with active-PU shapes `activePUParam Θ m`, active-PU Gamma scales
`activePUParam Θ (puChannelScale m d ξ σ_h_sq σ_s_sq)`, and noise floor
`noiseHalfVariance σ_w_sq`. -/
theorem hasLaw_condComponentVariance_nakagamiSumShiftedMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} (Θ : OccupancyConfig M)
    {m : Fin M → ℕ} (hm : ∀ i, 1 ≤ m i) {d : Fin M → ℝ} (ξ : Fin M → ℝ)
    {σ_h_sq σ_s_sq : Fin M → ℝ} (hd : ∀ i, 0 < d i) (hσh : ∀ i, 0 < σ_h_sq i)
    (hσs : ∀ i, 0 < σ_s_sq i) (σ_w_sq : ℝ)
    {h : Fin M → Ω → ℂ} (hindep : iIndepFun (fun i ω ↦ ‖h i ω‖) P)
    (hh_law : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖)
      (TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i)) P) :
    HasLaw (fun ω ↦ condComponentVariance Θ d ξ σ_s_sq σ_w_sq (fun i ↦ h i ω))
      (nakagamiSumShiftedMeasure (activePUParam Θ m)
        (activePUParam Θ (puChannelScale m d ξ σ_h_sq σ_s_sq))
        (noiseHalfVariance σ_w_sq)) P := by
  let idx : Fin (activePUCount Θ) → Fin M := fun k ↦ (activePUIndex Θ k).1
  have hidx_inj : Function.Injective idx := Subtype.val_injective.comp (activePUIndex Θ).injective
  let g : Fin (activePUCount Θ) → ℝ → ℝ :=
    fun k x ↦ (d (idx k) ^ (-ξ (idx k)) * (σ_s_sq (idx k) / 2)) * x ^ 2
  let P_act : Fin (activePUCount Θ) → Ω → ℝ := fun k ω ↦ g k ‖h (idx k) ω‖
  have hP_indep : iIndepFun P_act P :=
    (hindep.precomp hidx_inj).comp g (fun k ↦ by dsimp [g]; fun_prop)
  have hP_law (k : Fin (activePUCount Θ)) :
      HasLaw (P_act k)
        (ProbabilityTheory.gammaScaleMeasure ((activePUParam Θ m k : ℕ) : ℝ)
          (activePUParam Θ (puChannelScale m d ξ σ_h_sq σ_s_sq) k)) P := by
    have hg_meas : Measurable (g k) := by dsimp [g]; fun_prop
    have hmap := map_receivedPower_nakagamiMeasure (ξ (idx k)) (Nat.cast_pos.mpr (hm (idx k)))
      (hd (idx k)) (hσh (idx k)) (hσs (idx k))
    rw [activePUParam_def, activePUParam_def, puChannelScale_def]
    exact (⟨hg_meas.aemeasurable, hmap⟩ : HasLaw (g k) _ _).comp (hh_law (idx k))
  have hsum := hasLaw_sum_add_const_nakagamiSumShiftedMeasure
    (one_le_activePUParam Θ hm) (activePUParam_pos Θ (puChannelScale_pos hm ξ hd hσh hσs))
    hP_indep hP_law (noiseHalfVariance σ_w_sq)
  have heq : (fun ω ↦ condComponentVariance Θ d ξ σ_s_sq σ_w_sq (fun i ↦ h i ω)) =
      fun ω ↦ (∑ k : Fin (activePUCount Θ), P_act k ω) + noiseHalfVariance σ_w_sq := by
    ext ω
    have hsum_act := sum_activePUParam Θ
      (fun j : Fin M ↦ (d j ^ (-ξ j) * (σ_s_sq j / 2)) * ‖h j ω‖ ^ 2)
    simp only [activePUParam_def] at hsum_act
    rw [condComponentVariance_eq_sum_activePUs, noiseHalfVariance_def]
    dsimp [P_act, g, idx]
    rw [hsum_act]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rwa [heq]

/-- Individual shifted Erlang mode density on `(c, ∞)`. -/
def shiftedGammaModePDF (b_i c : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  (y - c) ^ (k - 1) / (b_i ^ k * ((k - 1).factorial : ℝ)) * Real.exp (-(y - c) / b_i)
/-- Unfolding lemma for `shiftedGammaModePDF`. -/
theorem shiftedGammaModePDF_def (b_i c : ℝ) (k : ℕ) (y : ℝ) :
    shiftedGammaModePDF b_i c k y =
      (y - c) ^ (k - 1) / (b_i ^ k * ((k - 1).factorial : ℝ)) * Real.exp (-(y - c) / b_i) := by
  unfold shiftedGammaModePDF; rfl
/-- For `0 < b_i` and `c ≤ y`, `shiftedGammaModePDF b_i c k y` is nonnegative. -/
theorem shiftedGammaModePDF_nonneg {b_i c y : ℝ} (hb : 0 < b_i) (hy : c ≤ y) (k : ℕ) :
    0 ≤ shiftedGammaModePDF b_i c k y := by
  rw [shiftedGammaModePDF_def]; have := sub_nonneg.mpr hy
  have : 0 < ((k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (k - 1))
  positivity
/-- On `[c, ∞)`, `shiftedGammaModePDF` equals `ProbabilityTheory.gammaPDFReal k b_i⁻¹ (y - c)`. -/
theorem shiftedGammaModePDF_eq_gammaPDFReal {b_i c y : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hy : c ≤ y) :
    shiftedGammaModePDF b_i c k y = ProbabilityTheory.gammaPDFReal k b_i⁻¹ (y - c) := by
  rw [TauCeti.Probability.gammaPDFReal_nat_eq hk (sub_nonneg.mpr hy), shiftedGammaModePDF_def,
    inv_pow, show -(y - c) / b_i = -(b_i⁻¹ * (y - c)) by ring]; ring

private lemma indicator_Ioi_zero_comp_add_right (g : ℝ → ℝ) (c : ℝ) :
    (Ioi (0 : ℝ)).indicator (fun x ↦ g (x + c)) = fun x ↦ (Ioi c).indicator g (x + c) := by
  ext x; by_cases hx : (0 : ℝ) < x
  · rw [indicator_of_mem (mem_Ioi.2 hx), indicator_of_mem (mem_Ioi.2 (by linarith))]
  · rw [indicator_of_notMem hx, indicator_of_notMem (by simp [mem_Ioi]; linarith)]
private lemma integrableOn_Ioi_comp_add_right_iff (g : ℝ → ℝ) (c : ℝ) :
    IntegrableOn (fun x : ℝ ↦ g (x + c)) (Ioi 0) ↔ IntegrableOn g (Ioi c) := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi,
    indicator_Ioi_zero_comp_add_right]
  exact (measurePreserving_add_right volume c).integrable_comp_emb
    (MeasurableEquiv.addRight c).measurableEmbedding (g := (Ioi c).indicator g)
private lemma integral_Ioi_comp_add_right (g : ℝ → ℝ) (c : ℝ) :
    ∫ x in Ioi (0 : ℝ), g (x + c) = ∫ y in Ioi c, g y := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    indicator_Ioi_zero_comp_add_right]
  exact integral_add_right_eq_self ((Ioi c).indicator g) c
private lemma exp_mul_shiftedGammaModePDF_add_eq {b_i c s x : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-(s * (x + c - c))) * shiftedGammaModePDF b_i c k (x + c) =
      (b_i ^ k * ((k - 1).factorial : ℝ))⁻¹ *
        (x ^ ((k : ℝ) - 1) * Real.exp (-((b_i⁻¹ + s) * x))) := by
  rw [shiftedGammaModePDF_def, add_sub_cancel_right, ← Real.rpow_natCast x (k - 1),
    Nat.cast_sub hk, Nat.cast_one,
    show Real.exp (-((b_i⁻¹ + s) * x)) = Real.exp (-(s * x)) * Real.exp (-x / b_i) by
      rw [← Real.exp_add]; congr 1; ring]; ring

/-- Integrability of `y ↦ exp (-(s * (y - c))) * shiftedGammaModePDF b_i c k y` on `(c, ∞)`. -/
theorem integrableOn_exp_mul_shiftedGammaModePDF {b_i c s : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hb : 0 < b_i) (hs : 0 ≤ s) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(s * (y - c))) * shiftedGammaModePDF b_i c k y)
      (Ioi c) := by
  rw [← integrableOn_Ioi_comp_add_right_iff]
  have hint : IntegrableOn (fun x : ℝ ↦ (b_i ^ k * ((k - 1).factorial : ℝ))⁻¹ *
      (x ^ ((k : ℝ) - 1) * Real.exp (-((b_i⁻¹ + s) * x)))) (Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (Nat.cast_pos.mpr hk)
      (add_pos_of_pos_of_nonneg (inv_pos.mpr hb) hs) le_rfl).const_mul _
  exact hint.congr_fun (fun _ _ ↦ (exp_mul_shiftedGammaModePDF_add_eq hk).symm) measurableSet_Ioi
/-- Shifted Laplace transform `(1 + b_i * s) ^ (-k)` of `shiftedGammaModePDF` on `(c, ∞)`. -/
theorem integral_Ioi_exp_mul_shiftedGammaModePDF {b_i c s : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hb : 0 < b_i) (hs : 0 ≤ s) :
    (∫ y in Ioi c, Real.exp (-(s * (y - c))) * shiftedGammaModePDF b_i c k y) =
      (1 + b_i * s) ^ (-(k : ℤ)) := by
  rw [← integral_Ioi_comp_add_right, setIntegral_congr_fun measurableSet_Ioi
    (fun _ _ ↦ exp_mul_shiftedGammaModePDF_add_eq hk), integral_const_mul,
    Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (Nat.cast_pos.mpr hk)
      (add_pos_of_pos_of_nonneg (inv_pos.mpr hb) hs)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hfac_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hrpow : (b_i⁻¹ + s) ^ (-((m + 1 : ℕ) : ℝ)) = ((b_i⁻¹ + s) ^ (m + 1))⁻¹ := by
    rw [← Int.cast_natCast (m + 1), ← Int.cast_neg, Real.rpow_intCast, zpow_neg, zpow_natCast]
  have hprod : b_i ^ (m + 1) * (b_i⁻¹ + s) ^ (m + 1) = (1 + b_i * s) ^ (m + 1) := by
    rw [← mul_pow]; congr 1; have hb_ne := hb.ne'; field_simp [hb_ne]
  rw [hrpow, Nat.cast_succ, Real.Gamma_nat_eq_factorial, Nat.add_sub_cancel, mul_inv, zpow_neg,
    zpow_natCast, ← hprod, mul_inv]; field_simp [hfac_ne]
/-- Integrability of `shiftedGammaModePDF b_i c k` on `(c, ∞)`. -/
theorem integrableOn_shiftedGammaModePDF {b_i c : ℝ} {k : ℕ} (hk : 1 ≤ k) (hb : 0 < b_i) :
    IntegrableOn (shiftedGammaModePDF b_i c k) (Ioi c) := by
  simpa using integrableOn_exp_mul_shiftedGammaModePDF (c := c) (s := 0) hk hb le_rfl
/-- Unit total integral of `shiftedGammaModePDF b_i c k` on `(c, ∞)`. -/
theorem integral_Ioi_shiftedGammaModePDF {b_i c : ℝ} {k : ℕ} (hk : 1 ≤ k) (hb : 0 < b_i) :
    (∫ y in Ioi c, shiftedGammaModePDF b_i c k y) = 1 := by
  simpa using integral_Ioi_exp_mul_shiftedGammaModePDF (c := c) (s := 0) hk hb le_rfl

/-- Shifted sum-of-squared-Nakagami probability density function `f_{σ²}(y)` (Eq. (7)). -/
def nakagamiSumShiftedPDF {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (c y : ℝ) : ℝ :=
  ∑ i : Fin L, ∑ k ∈ Finset.Icc 1 (a i),
    nakagamiSumWeight a b i k * (y - c) ^ (k - 1) /
      (b i ^ k * ((k - 1).factorial : ℝ)) * Real.exp (-(y - c) / b i)
/-- Unfolding lemma for `nakagamiSumShiftedPDF`. -/
theorem nakagamiSumShiftedPDF_def {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ) (c y : ℝ) :
    nakagamiSumShiftedPDF a b c y =
      ∑ i : Fin L, ∑ k ∈ Finset.Icc 1 (a i),
        nakagamiSumWeight a b i k * (y - c) ^ (k - 1) /
          (b i ^ k * ((k - 1).factorial : ℝ)) * Real.exp (-(y - c) / b i) := by
  unfold nakagamiSumShiftedPDF; rfl
/-- Linear-combination expansion of `nakagamiSumShiftedPDF` in `shiftedGammaModePDF` kernels. -/
theorem nakagamiSumShiftedPDF_eq_sum_shiftedGammaModePDF {L : ℕ} (a : Fin L → ℕ)
    (b : Fin L → ℝ) (c y : ℝ) :
    nakagamiSumShiftedPDF a b c y =
      ∑ i : Fin L, ∑ k ∈ Finset.Icc 1 (a i),
        nakagamiSumWeight a b i k * shiftedGammaModePDF (b i) c k y := by
  unfold nakagamiSumShiftedPDF shiftedGammaModePDF
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- On `(c, ∞)`, `nakagamiSumShiftedPDF a b c y` equals the shifted hypoexponential density
`TauCeti.Probability.hypoexponentialPDFReal (nakagamiHypoRate a b) (y - c)`. -/
theorem nakagamiSumShiftedPDF_eq_hypoexponentialPDFReal {L : ℕ} {a : Fin L → ℕ}
    (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) {c y : ℝ} (hy : c < y) :
    nakagamiSumShiftedPDF a b c y =
      TauCeti.Probability.hypoexponentialPDFReal (nakagamiHypoRate a b) (y - c) := by
  have hr : ∀ p : Σ q : Fin L, Fin (a q), 0 < nakagamiHypoRate a b p :=
    fun p ↦ inv_pos.mpr (hb p.1)
  rw [TauCeti.Probability.hypoexponentialPDFReal_eq_sum_gammaPDFReal hr (sub_pos.mpr hy),
    image_nakagamiHypoRate_eq ha b,
    Finset.sum_image fun _ _ _ _ hij ↦ inv_scale_injective hdist hij,
    nakagamiSumShiftedPDF_eq_sum_shiftedGammaModePDF]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_filter_nakagamiHypoRate_eq a hdist i]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hka⟩ := Finset.mem_Icc.mp hk
  rw [nakagamiSumWeight_eq_hypoexponentialCoeff_div_pow a hb hdist i hk1 hka,
    shiftedGammaModePDF_eq_gammaPDFReal hk1 hy.le]
/-- For `∀ i, 1 ≤ a i`, pairwise distinct `0 < b i`, and `c ≤ y`, the composite density
`nakagamiSumShiftedPDF a b c y` is nonnegative. -/
theorem nakagamiSumShiftedPDF_nonneg {L : ℕ} {a : Fin L → ℕ}
    (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) {c y : ℝ} (hy : c ≤ y) :
    0 ≤ nakagamiSumShiftedPDF a b c y := by
  have hcont : Continuous (nakagamiSumShiftedPDF a b c) := by
    unfold nakagamiSumShiftedPDF; fun_prop
  have hsub : Ici c ⊆ {u : ℝ | 0 ≤ nakagamiSumShiftedPDF a b c u} := by
    rw [← closure_Ioi]
    refine closure_minimal (fun u (hu : c < u) ↦ ?_) (isClosed_le continuous_const hcont)
    rw [mem_ofPred_eq, nakagamiSumShiftedPDF_eq_hypoexponentialPDFReal ha hb hdist hu]
    exact TauCeti.Probability.hypoexponentialPDFReal_nonneg _ _
  exact hsub hy
/-- **Lebesgue `withDensity` presentation of `nakagamiSumShiftedMeasure`**: for `0 < L`,
`∀ i, 1 ≤ a i`, and pairwise distinct `0 < b i`, `nakagamiSumShiftedMeasure a b c` has Lebesgue
density `(Ioi c).indicator (nakagamiSumShiftedPDF a b c)`. -/
theorem nakagamiSumShiftedMeasure_eq_withDensity {L : ℕ} (hL : 0 < L)
    {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) (c : ℝ) :
    nakagamiSumShiftedMeasure a b c =
      volume.withDensity
        (fun y ↦ ENNReal.ofReal ((Ioi c).indicator (nakagamiSumShiftedPDF a b c) y)) := by
  have : Nonempty (Σ q : Fin L, Fin (a q)) := ⟨⟨⟨0, hL⟩, ⟨0, ha ⟨0, hL⟩⟩⟩⟩
  rw [nakagamiSumShiftedMeasure_def, TauCeti.Probability.hypoexponentialMeasure_eq_withDensity _]
  change (volume.withDensity _).map (MeasurableEquiv.addRight c) = _
  rw [(MeasurableEquiv.addRight c).map_withDensity,
    show (⇑(MeasurableEquiv.addRight c) : ℝ → ℝ) = (· + c) from rfl,
    (measurePreserving_add_right volume c).map_eq]
  congr 1; funext y
  have hsymm : (MeasurableEquiv.addRight c).symm y = y - c :=
    ((MeasurableEquiv.addRight c).symm_apply_eq).mpr (sub_add_cancel y c).symm
  rw [hsymm, TauCeti.Probability.hypoexponentialPDF_eq_ofReal]
  congr 1; by_cases hy : c < y
  · rw [indicator_of_mem (mem_Ioi.mpr hy),
      nakagamiSumShiftedPDF_eq_hypoexponentialPDFReal ha hb hdist hy]
  · rw [indicator_of_notMem (show y ∉ Ioi c from hy),
      TauCeti.Probability.hypoexponentialPDFReal_of_nonpos _ (sub_nonpos.mpr (not_lt.mp hy))]

/-- Single-PU reduction (`L = 1`, `a_0 = m ≥ 1`) of `nakagamiSumShiftedPDF`. -/
theorem nakagamiSumShiftedPDF_single {m : ℕ} (hm : 1 ≤ m) (b : Fin 1 → ℝ) (c y : ℝ) :
    nakagamiSumShiftedPDF (fun _ ↦ m) b c y = shiftedGammaModePDF (b 0) c m y := by
  rw [nakagamiSumShiftedPDF_eq_sum_shiftedGammaModePDF, Fin.sum_univ_one,
    show Finset.Icc 1 m = insert m (Finset.Ico 1 m) by ext k; simp; omega,
    Finset.sum_insert (by simp), nakagamiSumWeight_single_top hm b, one_mul,
    Finset.sum_eq_zero fun k hk ↦ by
      rw [nakagamiSumWeight_single_of_lt (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2 b,
        zero_mul], add_zero]
/-- Rayleigh fading reduction (`a_i = 1`) of `nakagamiSumShiftedPDF`. -/
theorem nakagamiSumShiftedPDF_rayleigh {L : ℕ} (b : Fin L → ℝ) (c y : ℝ) :
    nakagamiSumShiftedPDF (fun _ ↦ 1) b c y =
      ∑ i : Fin L,
        (∏ q ∈ Finset.univ.erase i, (1 - b q / b i)⁻¹) * (b i)⁻¹ *
          Real.exp (-(y - c) / b i) := by
  rw [nakagamiSumShiftedPDF_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show Finset.Icc (1 : ℕ) 1 = {1} from rfl, Finset.sum_singleton, nakagamiSumWeight_rayleigh]
  simp [div_eq_mul_inv]
private lemma exp_mul_nakagamiSumShiftedPDF_eq_sum {L : ℕ} (a : Fin L → ℕ) (b : Fin L → ℝ)
    (c s : ℝ) :
    (fun y : ℝ ↦ Real.exp (-(s * (y - c))) * nakagamiSumShiftedPDF a b c y) =
      fun y : ℝ ↦ ∑ i : Fin L, ∑ k ∈ Finset.Icc 1 (a i),
        nakagamiSumWeight a b i k *
          (Real.exp (-(s * (y - c))) * shiftedGammaModePDF (b i) c k y) := by
  ext y; rw [nakagamiSumShiftedPDF_eq_sum_shiftedGammaModePDF, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Integrability of `y ↦ exp (-(s * (y - c))) * nakagamiSumShiftedPDF a b c y` on `(c, ∞)`. -/
theorem integrableOn_exp_mul_nakagamiSumShiftedPDF {L : ℕ} (a : Fin L → ℕ) {b : Fin L → ℝ}
    (hb : ∀ i, 0 < b i) (c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(s * (y - c))) * nakagamiSumShiftedPDF a b c y)
      (Ioi c) := by
  rw [exp_mul_nakagamiSumShiftedPDF_eq_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun _ hk ↦
    (integrableOn_exp_mul_shiftedGammaModePDF (Finset.mem_Icc.mp hk).1 (hb i) hs).const_mul _
/-- Shifted Laplace transform of `nakagamiSumShiftedPDF` on `(c, ∞)` as a weighted sum. -/
theorem integral_Ioi_exp_mul_nakagamiSumShiftedPDF {L : ℕ} (a : Fin L → ℕ) {b : Fin L → ℝ}
    (hb : ∀ i, 0 < b i) (c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ y in Ioi c, Real.exp (-(s * (y - c))) * nakagamiSumShiftedPDF a b c y) =
      ∑ i : Fin L, ∑ k ∈ Finset.Icc 1 (a i),
        nakagamiSumWeight a b i k * (1 + b i * s) ^ (-(k : ℤ)) := by
  rw [exp_mul_nakagamiSumShiftedPDF_eq_sum, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun _ hk ↦
      (integrableOn_exp_mul_shiftedGammaModePDF (Finset.mem_Icc.mp hk).1 (hb i) hs).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun _ hk ↦
    (integrableOn_exp_mul_shiftedGammaModePDF (Finset.mem_Icc.mp hk).1 (hb i) hs).const_mul _]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_const_mul,
    integral_Ioi_exp_mul_shiftedGammaModePDF (Finset.mem_Icc.mp hk).1 (hb i) hs]
/-- **Product-form shifted Laplace transform of `nakagamiSumShiftedPDF`** on `(c, ∞)`. -/
theorem integral_Ioi_exp_mul_nakagamiSumShiftedPDF_eq_prod {L : ℕ} (hL : 0 < L)
    {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) (c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ y in Ioi c, Real.exp (-(s * (y - c))) * nakagamiSumShiftedPDF a b c y) =
      ∏ i : Fin L, (1 + b i * s) ^ (-(a i : ℤ)) := by
  rw [integral_Ioi_exp_mul_nakagamiSumShiftedPDF a hb c hs]
  exact sum_nakagamiSumWeight_laplace hL ha hb hdist fun i ↦
    (by linarith [mul_nonneg (hb i).le hs] : 0 < 1 + b i * s).ne'
/-- Integrability of `nakagamiSumShiftedPDF a b c` on `(c, ∞)`. -/
theorem integrableOn_nakagamiSumShiftedPDF {L : ℕ} (a : Fin L → ℕ) {b : Fin L → ℝ}
    (hb : ∀ i, 0 < b i) (c : ℝ) : IntegrableOn (nakagamiSumShiftedPDF a b c) (Ioi c) := by
  simpa using integrableOn_exp_mul_nakagamiSumShiftedPDF a hb c (s := 0) le_rfl
/-- Total integral of `nakagamiSumShiftedPDF a b c` on `(c, ∞)` equals the sum of weights. -/
theorem integral_Ioi_nakagamiSumShiftedPDF_eq_sum_weights {L : ℕ} (a : Fin L → ℕ)
    {b : Fin L → ℝ} (hb : ∀ i, 0 < b i) (c : ℝ) :
    (∫ y in Ioi c, nakagamiSumShiftedPDF a b c y) =
      ∑ i : Fin L, ∑ k ∈ Finset.Icc 1 (a i), nakagamiSumWeight a b i k := by
  simpa using integral_Ioi_exp_mul_nakagamiSumShiftedPDF a hb c (s := 0) le_rfl
/-- **General PDF normalization**: `nakagamiSumShiftedPDF a b c` integrates to `1` on `(c, ∞)`. -/
theorem integral_Ioi_nakagamiSumShiftedPDF {L : ℕ} (hL : 0 < L) {a : Fin L → ℕ}
    (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) (c : ℝ) :
    (∫ y in Ioi c, nakagamiSumShiftedPDF a b c y) = 1 := by
  rw [integral_Ioi_nakagamiSumShiftedPDF_eq_sum_weights a hb c,
    sum_nakagamiSumWeight_eq_one hL ha hb hdist]
/-- Single-PU normalization (`L = 1`, `1 ≤ m`, `0 < b 0`) of `nakagamiSumShiftedPDF`. -/
theorem integral_Ioi_nakagamiSumShiftedPDF_single {m : ℕ} (hm : 1 ≤ m) {b : Fin 1 → ℝ}
    (hb : ∀ i, 0 < b i) (c : ℝ) :
    (∫ y in Ioi c, nakagamiSumShiftedPDF (fun _ ↦ m) b c y) = 1 := by
  rw [integral_Ioi_nakagamiSumShiftedPDF_eq_sum_weights (fun _ ↦ m) hb c,
    sum_nakagamiSumWeight_single hm b]
/-- Rayleigh fading normalization (`a_i = 1`, `0 < L`, pairwise distinct `b_i > 0`). -/
theorem integral_Ioi_nakagamiSumShiftedPDF_rayleigh {L : ℕ} (hL : 0 < L) {b : Fin L → ℝ}
    (hb : ∀ i, 0 < b i) (hdist : Pairwise (fun i j ↦ b i ≠ b j)) (c : ℝ) :
    (∫ y in Ioi c, nakagamiSumShiftedPDF (fun _ ↦ 1) b c y) = 1 :=
  integral_Ioi_nakagamiSumShiftedPDF hL (fun _ ↦ le_rfl) hb hdist c
/-- Rayleigh fading shifted Laplace transform `∏_{i=1}^L (1 + b_i * s)⁻¹` (`0 ≤ s`). -/
theorem integral_Ioi_exp_mul_nakagamiSumShiftedPDF_rayleigh {L : ℕ} (hL : 0 < L)
    {b : Fin L → ℝ} (hb : ∀ i, 0 < b i) (hdist : Pairwise (fun i j ↦ b i ≠ b j)) (c : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    (∫ y in Ioi c, Real.exp (-(s * (y - c))) * nakagamiSumShiftedPDF (fun _ ↦ 1) b c y) =
      ∏ i : Fin L, (1 + b i * s)⁻¹ := by
  simpa using integral_Ioi_exp_mul_nakagamiSumShiftedPDF_eq_prod hL (fun _ ↦ le_rfl) hb hdist c hs
/-- Two-user (`L = 2`, `a = ![2, 1]`) normalization of `nakagamiSumShiftedPDF`. -/
theorem integral_Ioi_nakagamiSumShiftedPDF_two_two_one {b : Fin 2 → ℝ}
    (hb : ∀ i, 0 < b i) (hne : b 0 ≠ b 1) (c : ℝ) :
    (∫ y in Ioi c, nakagamiSumShiftedPDF ![2, 1] b c y) = 1 := by
  rw [integral_Ioi_nakagamiSumShiftedPDF_eq_sum_weights ![2, 1] hb c,
    sum_nakagamiSumWeight_two_two_one (hb 0).ne' (hb 1).ne' hne]

end Papers.arxiv_1803_09085
