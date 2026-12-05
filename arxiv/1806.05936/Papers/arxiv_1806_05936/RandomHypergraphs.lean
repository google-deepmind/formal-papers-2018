module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bienvenu, Barbara F. Csima, Matthew
   Harrison-Trainor, "Optimal bounds for single-source Kolmogorov extractors", arXiv:1806.05936v1,
   https://arxiv.org/abs/1806.05936. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_05936.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Chernoff Bounds and Random Uniform Hypergraphs

This module formalizes the multiplicative Chernoff tail bounds (Mitzenmacher–Upfal) and the
probabilistic construction of sparse `k`-uniform multi-hypergraphs with bounded induced edge counts
in small vertex subsets.

## Main declarations

- `Papers.arxiv_1806_05936.chernoff_upper_six`: upper-tail multiplicative Chernoff inequality
  `P(X ≥ δ μ) ≤ 2 ^ (-δ μ)` for `δ ≥ 6` on independent `[0, 1]`-valued sums.
- `Papers.arxiv_1806_05936.chernoff_lower_sq`: lower-tail quadratic Chernoff inequality
  `P(X ≤ (1 - δ) μ) ≤ exp (-δ ^ 2 * μ / 2)` on independent `[0, 1]`-valued sums.
- `Papers.arxiv_1806_05936.ae_mem_zero_one_pi_bernoulliMeasure`,
  `Papers.arxiv_1806_05936.chernoff_upper_six_pi_bernoulli`,
  `Papers.arxiv_1806_05936.chernoff_lower_sq_pi_bernoulli`,
  `Papers.arxiv_1806_05936.chernoff_upper_six_of_hasLaw_binomial`,
  `Papers.arxiv_1806_05936.chernoff_lower_sq_of_hasLaw_binomial`: Bernoulli product-space and
  `Bin(n, p)` specializations of the Chernoff bounds.
- `Papers.arxiv_1806_05936.thm_main_pos_eventually`,
  `Papers.arxiv_1806_05936.thm_main_pos`: probabilistic construction of `k`-uniform
  multi-hypergraphs on `Fin (2 ^ n)` with at least `2 ^ ((k - (k - 1) * β) * n)` hyperedges and
  `e(U) < 2 ^ (α * (k - (k - 1) * β) * n + d)` whenever `|U| ≤ 2 ^ (β * n)`.
- `Papers.arxiv_1806_05936.thm_main_pos_sanity_witness`: non-vacuity witness at
  `(k = 2, α = 1/2, β = 1/3)`.

## Source correspondence

- `dimension_extractors_6.tex` (`arXiv:1806.05936v1`, Section 3.2,
  lines 465–518):
  - Theorem 3.6 (Chernoff bound, lines 469–480): `Papers.arxiv_1806_05936.chernoff_upper_six`,
    `Papers.arxiv_1806_05936.chernoff_lower_sq`.
  - Theorem 3.7 (lines 484–518):
    `Papers.arxiv_1806_05936.thm_main_pos_eventually`,
    `Papers.arxiv_1806_05936.thm_main_pos`.
- Adapted from `arXiv:1806.05936v1`.

## Formalization Notes

- Theorem 3.7 (line 485) quantifies over all `n`, which is impossible when `2 ^ n < k` because
  a `k`-uniform hyperedge requires `k` distinct vertices; `thm_main_pos` includes the necessary
  guard `k ≤ 2 ^ n` for all `1 ≤ k`, while `thm_main_pos_eventually` states the `N ≤ n` form.
-/

public section

namespace Papers.arxiv_1806_05936

open MeasureTheory ProbabilityTheory
open scoped Finset Nat ProbabilityTheory unitInterval

section ChernoffBounds

private lemma mul_log_two_le_bennettRate_sub_one {δ : ℝ} (hδ : 6 ≤ δ) :
    δ * Real.log 2 ≤ bennettRate (δ - 1) := by
  have hexp_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog3 : 1 < Real.log 3 := by
    have h := Real.log_lt_log (Real.exp_pos 1) hexp_lt
    rwa [Real.log_exp] at h
  have hlog_half : Real.log 3 ≤ Real.log (δ / 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog_div : Real.log (δ / 2) = Real.log δ - Real.log 2 :=
    Real.log_div (by linarith) (by norm_num)
  have hlog_bound : 1 + Real.log 2 ≤ Real.log δ := by linarith
  have hmul : δ * (1 + Real.log 2) ≤ δ * Real.log δ :=
    mul_le_mul_of_nonneg_left hlog_bound (by linarith)
  rw [bennettRate_def]
  have h1 : 1 + (δ - 1) = δ := by ring
  rw [h1]
  linarith

/-- Upper-tail multiplicative Chernoff bound at deviation factor `δ ≥ 6`: for mutually
independent `[0, 1]`-valued random variables `X : ι → Ω → ℝ` on a measure space `(Ω, μ)`,
`μ.real {ω | δ * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω} ≤ 2 ^ (-δ * ∑ i ∈ s, μ[X i])`. -/
theorem chernoff_upper_six {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ : 6 ≤ δ) :
    μ.real {ω | δ * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      (2 : ℝ) ^ (-δ * (∑ i ∈ s, μ[X i])) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have hm : 0 ≤ m :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  have hben :=
    h_indep.measureReal_sum_ge_one_add_mul_le_exp_bennettRate hX h01 (by linarith : 0 ≤ δ - 1)
  have h1 : 1 + (δ - 1) = δ := by ring
  rw [h1] at hben
  refine hben.trans ?_
  have hrate := mul_le_mul_of_nonneg_left (mul_log_two_le_bennettRate_sub_one hδ) hm
  have hexp_le : Real.exp (-m * bennettRate (δ - 1)) ≤ Real.exp ((-δ * m) * Real.log 2) := by
    refine Real.exp_le_exp.mpr ?_
    linarith
  refine hexp_le.trans_eq ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2) (-δ * m)]

/-- Lower-tail quadratic multiplicative Chernoff bound: for mutually independent `[0, 1]`-valued
random variables `X : ι → Ω → ℝ` on a measure space `(Ω, μ)` and `0 ≤ δ ≤ 1`,
`μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, μ[X i])} ≤
Real.exp (-δ ^ 2 * (∑ i ∈ s, μ[X i]) / 2)`. -/
theorem chernoff_lower_sq {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {δ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, μ[X i])} ≤
      Real.exp (-δ ^ 2 * (∑ i ∈ s, μ[X i]) / 2) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have hm : 0 ≤ m :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  rcases hδ1.eq_or_lt with rfl | hδ_lt
  · simp only [sub_self, zero_mul, one_pow, neg_mul]
    refine (h_indep.measureReal_sum_le_zero_le_exp_neg hX h01).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  · refine (h_indep.measureReal_sum_le_one_sub_mul_le_exp_bennettRate hX h01 hδ0 hδ_lt).trans ?_
    have hrate := mul_le_mul_of_nonneg_left (sq_div_two_le_bennettRate_neg hδ0 hδ_lt) hm
    exact Real.exp_le_exp.mpr (by linarith)

/-- Under a finite product of native Bernoulli laws `Ber((1 : ℕ), 0, p)`, every coordinate
almost surely takes values in `{0, 1}`. -/
theorem ae_mem_zero_one_pi_bernoulliMeasure (ι : Type*) [Fintype ι] (p : unitInterval) :
    ∀ᵐ ω ∂(Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)), ∀ i : ι, ω i = 0 ∨ ω i = 1 := by
  rw [ae_all_iff]
  intro i
  have hmp := measurePreserving_eval (fun _ : ι ↦ Ber((1 : ℕ), 0, p)) i
  have hset : ({ω : ι → ℕ | ¬(ω i = 0 ∨ ω i = 1)} : Set (ι → ℕ)) =
      (fun ω : ι → ℕ ↦ ω i) ⁻¹' ({0, 1} : Set ℕ)ᶜ := by
    ext ω
    simp [Set.mem_insert_iff]
  rw [ae_iff, hset, hmp.measure_preimage]
  · exact bernoulliMeasure_apply_of_notMem_of_notMem p
      ((measurableSet_singleton 0).union (measurableSet_singleton 1)).compl (by simp) (by simp)
  · exact ((measurableSet_singleton 0).union (measurableSet_singleton 1)).compl.nullMeasurableSet

private lemma iIndepFun_cast_eval_pi_bernoulli (ι : Type*) [Fintype ι] (p : unitInterval) :
    iIndepFun (fun (i : ι) (ω : ι → ℕ) ↦ (ω i : ℝ))
      (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)) := by
  simpa [Function.comp_def] using
    (iIndepFun_eval_pi_bernoulliMeasure ι p).comp
      (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)

private lemma aemeasurable_cast_eval_pi_bernoulli {ι : Type*} [Fintype ι] (p : unitInterval)
    (i : ι) :
    AEMeasurable (fun ω : ι → ℕ ↦ (ω i : ℝ))
      (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)) :=
  (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : ι ↦ p) i).aemeasurable

private lemma ae_mem_Icc_cast_eval_pi_bernoulli {ι : Type*} [Fintype ι] (p : unitInterval)
    (i : ι) :
    ∀ᵐ ω ∂(Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)), (ω i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [ae_mem_zero_one_pi_bernoulliMeasure ι p] with ω hω
  rcases hω i with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma sum_integral_cast_eval_pi_bernoulli {ι : Type*} [Fintype ι] (p : unitInterval)
    (s : Finset ι) :
    (∑ i ∈ s, ∫ ω : ι → ℕ, (ω i : ℝ) ∂(Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p))) =
      (p : ℝ) * #s := by
  have hcoord : ∀ i : ι,
      ∫ ω : ι → ℕ, (ω i : ℝ) ∂(Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)) = (p : ℝ) :=
    fun i ↦ TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
      (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : ι ↦ p) i)
  simp [hcoord, mul_comm]

/-- Upper-tail Chernoff bound at deviation factor `δ ≥ 6` for a finite sub-sum over `s` of
independent `Ber((1 : ℕ), 0, p)` coordinates. -/
theorem chernoff_upper_six_pi_bernoulli {ι : Type*} [Fintype ι] (p : unitInterval)
    (s : Finset ι) {δ : ℝ} (hδ : 6 ≤ δ) :
    (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)).real
        {ω | δ * ((p : ℝ) * #s) ≤ ∑ i ∈ s, (ω i : ℝ)} ≤
      (2 : ℝ) ^ (-δ * ((p : ℝ) * #s)) := by
  have h := chernoff_upper_six (iIndepFun_cast_eval_pi_bernoulli ι p) (s := s)
    (fun i _ ↦ aemeasurable_cast_eval_pi_bernoulli p i)
    (fun i _ ↦ ae_mem_Icc_cast_eval_pi_bernoulli p i) hδ
  rwa [sum_integral_cast_eval_pi_bernoulli p s] at h

/-- Lower-tail quadratic Chernoff bound for a finite sub-sum over `s` of independent
`Ber((1 : ℕ), 0, p)` coordinates (`0 ≤ δ ≤ 1`). -/
theorem chernoff_lower_sq_pi_bernoulli {ι : Type*} [Fintype ι] (p : unitInterval)
    (s : Finset ι) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)).real
        {ω | ∑ i ∈ s, (ω i : ℝ) ≤ (1 - δ) * ((p : ℝ) * #s)} ≤
      Real.exp (-δ ^ 2 * ((p : ℝ) * #s) / 2) := by
  have h := chernoff_lower_sq (iIndepFun_cast_eval_pi_bernoulli ι p) (s := s)
    (fun i _ ↦ aemeasurable_cast_eval_pi_bernoulli p i)
    (fun i _ ↦ ae_mem_Icc_cast_eval_pi_bernoulli p i) hδ0 hδ1
  rwa [sum_integral_cast_eval_pi_bernoulli p s] at h

/-- Upper-tail Chernoff bound at deviation factor `δ ≥ 6` for a random variable `X` with
binomial law `Bin(n, p)`. -/
theorem chernoff_upper_six_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {δ : ℝ}
    (hX : HasLaw X Bin(n, p) P) (hδ : 6 ≤ δ) :
    P.real {ω | δ * ((p : ℝ) * n) ≤ (X ω : ℝ)} ≤ (2 : ℝ) ^ (-δ * ((p : ℝ) * n)) := by
  have hsum : HasLaw (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, ω i) Bin(n, p)
      (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) := by
    simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin n) p
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ δ * ((p : ℝ) * n) ≤ (k : ℝ)) MeasurableSet.of_discrete,
    ← hsum.measureReal_eq (p := fun k : ℕ ↦ δ * ((p : ℝ) * n) ≤ (k : ℝ))
      MeasurableSet.of_discrete]
  simpa [Nat.cast_sum, Finset.card_univ, Fintype.card_fin] using
    chernoff_upper_six_pi_bernoulli p (Finset.univ : Finset (Fin n)) hδ

/-- Lower-tail quadratic Chernoff bound for a random variable `X` with binomial law `Bin(n, p)`
(`0 ≤ δ ≤ 1`). -/
theorem chernoff_lower_sq_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {δ : ℝ}
    (hX : HasLaw X Bin(n, p) P) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (X ω : ℝ) ≤ (1 - δ) * ((p : ℝ) * n)} ≤
      Real.exp (-δ ^ 2 * ((p : ℝ) * n) / 2) := by
  have hsum : HasLaw (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, ω i) Bin(n, p)
      (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) := by
    simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin n) p
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ (k : ℝ) ≤ (1 - δ) * ((p : ℝ) * n))
      MeasurableSet.of_discrete,
    ← hsum.measureReal_eq (p := fun k : ℕ ↦ (k : ℝ) ≤ (1 - δ) * ((p : ℝ) * n))
      MeasurableSet.of_discrete]
  simpa [Nat.cast_sum, Finset.card_univ, Fintype.card_fin] using
    chernoff_lower_sq_pi_bernoulli p (Finset.univ : Finset (Fin n)) hδ0 hδ1

end ChernoffBounds

section RandomHypergraphs

private lemma lt_mul_sub_of_lt_thresholdRatio {k : ℕ} (hk : 2 ≤ k) {α β : ℝ}
    (hα0 : 0 ≤ α) (hβ : β < thresholdRatio k α) :
    β < α * ((k : ℝ) - ((k : ℝ) - 1) * β) := by
  have hden := one_add_sub_one_mul_pos (by omega : 1 ≤ k) hα0
  rw [thresholdRatio_def, lt_div_iff₀ hden] at hβ
  linarith

private lemma exp_growth_eventually {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 * (n : ℝ) < (2 : ℝ) ^ (ε * (n : ℝ)) := by
  set b : ℝ := (2 : ℝ) ^ ε
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hε
  set δ : ℝ := b - 1
  have hδ : 0 < δ := sub_pos.mpr hb
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 / δ ^ 2 + 1)
  refine ⟨max 2 N₀, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnN₀ : (N₀ : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpow_eq : (2 : ℝ) ^ (ε * (n : ℝ)) = (δ + 1) ^ n := by
    have hb_eq : δ + 1 = b := by ring
    rw [hb_eq, ← Real.rpow_natCast b n, ← Real.rpow_mul (by norm_num)]
  rw [hpow_eq]
  have hsum := add_pow δ 1 n
  have hsingle :
      δ ^ 2 * 1 ^ (n - 2) * (n.choose 2 : ℝ) ≤
        ∑ m ∈ Finset.range (n + 1), δ ^ m * 1 ^ (n - m) * (n.choose m : ℝ) :=
    Finset.single_le_sum (f := fun m ↦ δ ^ m * 1 ^ (n - m) * (n.choose m : ℝ))
      (fun m _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 2 < n + 1))
  rw [← hsum] at hsingle
  simp only [one_pow, mul_one] at hsingle
  have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hn1 : 1 ≤ n := by omega
    have h2r : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pred hn1] at h2r
    linarith
  rw [hch] at hsingle
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hgt4 : 4 < ((n : ℝ) - 1) * δ ^ 2 := by
    have h1 : 4 / δ ^ 2 < (n : ℝ) - 1 := by linarith
    exact (div_lt_iff₀ hδ2).mp h1
  have hmul : 4 * (n : ℝ) < (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 := by nlinarith
  have h2n : 2 * (n : ℝ) < δ ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by linarith
  exact h2n.trans_le hsingle

private lemma choose_ge_div_two_pow_factorial {m k : ℕ} (hmk : 2 * k ≤ m) :
    (m : ℝ) ^ k / ((2 ^ k * k.factorial : ℕ) : ℝ) ≤ (m.choose k : ℝ) := by
  have hpow := Nat.pow_le_choose (α := ℝ) k m
  have hm_ge : (m : ℝ) / 2 ≤ ((m + 1 - k : ℕ) : ℝ) := by
    have hnat : m ≤ 2 * (m + 1 - k) := by omega
    have hnatr : (m : ℝ) ≤ 2 * ((m + 1 - k : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hm_pow : ((m : ℝ) / 2) ^ k ≤ ((m + 1 - k : ℕ) : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) hm_ge k
  have hkpos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hdiv :
      ((m : ℝ) / 2) ^ k / (k.factorial : ℝ) ≤
        ((m + 1 - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) :=
    div_le_div_of_nonneg_right hm_pow hkpos.le
  refine le_trans ?_ (hdiv.trans hpow)
  rw [div_pow, div_div, Nat.cast_mul, Nat.cast_pow]
  simp [mul_comm]

private lemma sum_pow_le_two_mul_pow {N : ℕ} (hN : 2 ≤ N) :
    ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), N ^ j ≤ 2 * N ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ]
    have ih := sum_pow_le_two_mul_pow hN m
    have hmul : 2 * N ^ m ≤ N * N ^ m := Nat.mul_le_mul_right (N ^ m) hN
    calc
      ∑ j ∈ Finset.range (m + 1), N ^ j + N ^ (m + 1)
        ≤ 2 * N ^ m + N ^ (m + 1) := Nat.add_le_add_right ih _
      _ ≤ N * N ^ m + N ^ (m + 1) := Nat.add_le_add_right hmul _
      _ = 2 * N ^ (m + 1) := by rw [pow_succ']; ring

private lemma card_filter_card_le_le {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    #(Finset.univ.filter (fun U : Finset (Fin N) ↦ #U ≤ m)) ≤ 2 * N ^ m := by
  have hsub :
      Finset.univ.filter (fun U : Finset (Fin N) ↦ #U ≤ m) ⊆
        (Finset.range (m + 1)).biUnion
          (fun j ↦ (Finset.univ : Finset (Fin N)).powersetCard j) := by
    intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    rw [Finset.mem_biUnion]
    exact ⟨#U, Finset.mem_range.mpr (Nat.lt_succ_of_le hU),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, rfl⟩⟩
  calc
    #(Finset.univ.filter (fun U : Finset (Fin N) ↦ #U ≤ m))
      ≤ #((Finset.range (m + 1)).biUnion
          (fun j ↦ (Finset.univ : Finset (Fin N)).powersetCard j)) := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range (m + 1),
          #((Finset.univ : Finset (Fin N)).powersetCard j) := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (m + 1), N.choose j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ j ∈ Finset.range (m + 1), N ^ j :=
        Finset.sum_le_sum fun j _ ↦ Nat.choose_le_pow N j
    _ ≤ 2 * N ^ m := sum_pow_le_two_mul_pow hN m

private def randomHypergraph (n k : ℕ)
    (ω : ↥((Finset.univ : Finset (Fin (2 ^ n))).powersetCard k) → ℕ) :
    MultiHypergraph (Fin (2 ^ n)) ↥((Finset.univ : Finset (Fin (2 ^ n))).powersetCard k) where
  verts := Finset.univ
  edges := Finset.univ.filter (fun e ↦ ω e = 1)
  inc e := if ω e = 1 then e.1 else ∅
  inc_subset_verts e he := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp [he]
  inc_eq_empty_of_notMem e he := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp [he]

private lemma randomHypergraph_verts (n k : ℕ)
    (ω : ↥((Finset.univ : Finset (Fin (2 ^ n))).powersetCard k) → ℕ) :
    (randomHypergraph n k ω).verts = Finset.univ := rfl

private lemma randomHypergraph_isUniform (n k : ℕ)
    (ω : ↥((Finset.univ : Finset (Fin (2 ^ n))).powersetCard k) → ℕ) :
    (randomHypergraph n k ω).IsUniform k := by
  intro e he
  simp only [randomHypergraph, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  simp only [he, ↓reduceIte]
  exact (Finset.mem_powersetCard.mp e.2).2

private lemma randomHypergraph_card_edges {n k : ℕ}
    {ω : ↥((Finset.univ : Finset (Fin (2 ^ n))).powersetCard k) → ℕ}
    (h01 : ∀ e, ω e = 0 ∨ ω e = 1) :
    (#(randomHypergraph n k ω).edges : ℝ) = ∑ e, (ω e : ℝ) := by
  have hsum :
      ∀ e : ↥((Finset.univ : Finset (Fin (2 ^ n))).powersetCard k),
        (ω e : ℝ) = if ω e = 1 then 1 else 0 := fun e ↦ by
    rcases h01 e with h0 | h1
    · simp [h0]
    · simp [h1]
  simp_rw [hsum]
  rw [← Finset.sum_filter (p := fun e ↦ ω e = 1)]
  simp [randomHypergraph]

private lemma randomHypergraph_edgeCount {n k : ℕ}
    {ω : ↥((Finset.univ : Finset (Fin (2 ^ n))).powersetCard k) → ℕ}
    (h01 : ∀ e, ω e = 0 ∨ ω e = 1) (U : Finset (Fin (2 ^ n))) :
    (edgeCount (randomHypergraph n k ω) U : ℝ) =
      ∑ e ∈ Finset.univ.filter (fun e ↦ e.1 ⊆ U), (ω e : ℝ) := by
  classical
  have hfilt :
      inducedEdges (randomHypergraph n k ω) U =
        (Finset.univ.filter (fun e ↦ e.1 ⊆ U)).filter (fun e ↦ ω e = 1) := by
    ext e
    rw [mem_inducedEdges_iff]
    simp only [randomHypergraph, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, hsub⟩
      simp only [h1, ↓reduceIte] at hsub
      exact ⟨hsub, h1⟩
    · rintro ⟨hsub, h1⟩
      exact ⟨h1, by simp [h1, hsub]⟩
  rw [edgeCount_def, hfilt]
  have hsum :
      ∀ e : ↥((Finset.univ : Finset (Fin (2 ^ n))).powersetCard k),
        (ω e : ℝ) = if ω e = 1 then 1 else 0 := fun e ↦ by
    rcases h01 e with h0 | h1
    · simp [h0]
    · simp [h1]
  simp_rw [hsum]
  rw [← Finset.sum_filter (p := fun e ↦ ω e = 1)]
  simp

private lemma card_subset_edges_le {n k : ℕ} (U : Finset (Fin (2 ^ n))) :
    #(Finset.univ.filter
        (fun e : ↥((Finset.univ : Finset (Fin (2 ^ n))).powersetCard k) ↦ e.1 ⊆ U)) ≤
      (#U) ^ k := by
  let S :=
    Finset.univ.filter
      (fun e : ↥((Finset.univ : Finset (Fin (2 ^ n))).powersetCard k) ↦ e.1 ⊆ U)
  have hinj : Set.InjOn (fun e : ↥((Finset.univ : Finset (Fin (2 ^ n))).powersetCard k) ↦ e.1)
      (S : Set ↥((Finset.univ : Finset (Fin (2 ^ n))).powersetCard k)) :=
    fun _ _ _ _ h ↦ Subtype.ext h
  have hmaps :
      ∀ e ∈ S, e.1 ∈ U.powersetCard k := fun e he ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact Finset.mem_powersetCard.mpr ⟨he, (Finset.mem_powersetCard.mp e.2).2⟩
  have hcard : #S ≤ #(U.powersetCard k) :=
    Finset.card_le_card_of_injOn (fun e ↦ e.1) hmaps hinj
  rw [Finset.card_powersetCard] at hcard
  exact hcard.trans (Nat.choose_le_pow #U k)

private lemma exp_neg_two_lt_one_fourth : Real.exp (-2 : ℝ) < 1 / 4 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [hsq]
    nlinarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) hexp2

private lemma exists_random_hypergraph_at_n {k n : ℕ} (hk : 2 ≤ k) {α β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (h2k : 2 * k ≤ 2 ^ n)
    (hD_le : ((4 + k + k.factorial : ℕ) : ℝ) ≤ ((k : ℝ) - 1) * β * (n : ℝ))
    (hn3 : 3 * 2 ^ (4 + k + k.factorial) ≤ n)
    (hgrowth :
      2 * (n : ℝ) * (2 : ℝ) ^ (β * (n : ℝ)) <
        (2 : ℝ) ^ (α * ((k : ℝ) - ((k : ℝ) - 1) * β) * (n : ℝ))) :
    ∃ (E : Type) (G : MultiHypergraph (Fin (2 ^ n)) E),
      G.verts = Finset.univ ∧
      G.IsUniform k ∧
      (2 : ℝ) ^ (((k : ℝ) - ((k : ℝ) - 1) * β) * (n : ℝ)) ≤ (#G.edges : ℝ) ∧
      ∀ U : Finset (Fin (2 ^ n)), (#U : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) →
        (edgeCount G U : ℝ) <
          (2 : ℝ) ^ (α * ((k : ℝ) - ((k : ℝ) - 1) * β) * (n : ℝ)) := by
  classical
  let D : ℕ := 4 + k + k.factorial
  let γ : ℝ := (k : ℝ) - ((k : ℝ) - 1) * β
  have hk_cast : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hγ1 : 1 ≤ γ := by dsimp [γ]; nlinarith
  have hγ_pos : 0 < γ := by linarith
  have hn_ge3 : 3 ≤ n := by
    have hpow_ge1 : 1 ≤ 2 ^ (4 + k + k.factorial) :=
      Nat.one_le_pow (4 + k + k.factorial) 2 (by norm_num)
    omega
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos_nat
  let p_val : ℝ := (2 : ℝ) ^ (-((k : ℝ) - 1) * β * (n : ℝ) + (D : ℝ))
  have hp0 : 0 < p_val := Real.rpow_pos_of_pos (by norm_num) _
  have hp1 : p_val ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
    change ((D : ℕ) : ℝ) ≤ _ at hD_le
    linarith
  let p : unitInterval := ⟨p_val, hp0.le, hp1⟩
  let E := ↥((Finset.univ : Finset (Fin (2 ^ n))).powersetCard k)
  let μ : Measure (E → ℕ) := Measure.pi fun _ : E ↦ Ber((1 : ℕ), 0, p)
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let A₀ : Set (E → ℕ) := {ω | ∀ e : E, ω e = 0 ∨ ω e = 1}
  have hA₀_ae : ∀ᵐ ω ∂μ, ω ∈ A₀ := ae_mem_zero_one_pi_bernoulliMeasure E p
  have hA₀_real : μ.real A₀ᶜ = 0 := by
    have hnull : μ A₀ᶜ = 0 := ae_iff.mp hA₀_ae
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  let T : ℝ := (2 : ℝ) ^ (γ * (n : ℝ))
  have hT_ge1 : 1 ≤ T :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hγ_pos.le (Nat.cast_nonneg n))
  let B₁ : Set (E → ℕ) := {ω | ∑ e : E, (ω e : ℝ) < T}
  have hcardE : Fintype.card E = (2 ^ n).choose k := by
    dsimp [E]
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h16_le : (16 : ℝ) ≤ (2 : ℝ) ^ (D : ℝ) / ((2 ^ k * k.factorial : ℕ) : ℝ) := by
    have hfac_lt : k.factorial < 2 ^ (k.factorial) := Nat.lt_two_pow_self
    have h2D : 16 * (2 ^ k * k.factorial) ≤ 2 ^ D := by
      dsimp [D]
      rw [pow_add, pow_add]
      have h16 : (2 ^ 4 : ℕ) = 16 := by norm_num
      rw [h16]
      calc
        16 * (2 ^ k * k.factorial) = 16 * 2 ^ k * k.factorial := by ring
        _ ≤ 16 * 2 ^ k * 2 ^ (k.factorial) := Nat.mul_le_mul_left _ hfac_lt.le
    have h2Dr : (16 : ℝ) * ((2 ^ k * k.factorial : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast h2D
    have hden_pos : (0 : ℝ) < ((2 ^ k * k.factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (pow_pos (by norm_num) k) (Nat.factorial_pos k)
    exact (le_div_iff₀ hden_pos).mpr h2Dr
  have hμE_ge : 16 * T ≤ (p : ℝ) * Fintype.card E := by
    have hch := choose_ge_div_two_pow_factorial h2k
    rw [← hcardE] at hch
    have hpow_kn : ((2 ^ n : ℕ) : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) * (n : ℝ)) := by
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast ((2 : ℝ) ^ (n : ℝ)) k,
        ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [hpow_kn] at hch
    have hp_mul :
        (p : ℝ) * ((2 : ℝ) ^ ((k : ℝ) * (n : ℝ)) / ((2 ^ k * k.factorial : ℕ) : ℝ)) =
          ((2 : ℝ) ^ (D : ℝ) / ((2 ^ k * k.factorial : ℕ) : ℝ)) * T := by
      change p_val * ((2 : ℝ) ^ ((k : ℝ) * (n : ℝ)) / ((2 ^ k * k.factorial : ℕ) : ℝ)) = _
      dsimp [p_val, T, γ]
      have hmul_pow :
          (2 : ℝ) ^ (-((k : ℝ) - 1) * β * (n : ℝ) + (D : ℝ)) *
              (2 : ℝ) ^ ((k : ℝ) * (n : ℝ)) =
            (2 : ℝ) ^ (D : ℝ) * (2 : ℝ) ^ (((k : ℝ) - ((k : ℝ) - 1) * β) * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1
        ring
      rw [mul_div_assoc', hmul_pow, div_mul_eq_mul_div]
    calc
      16 * T ≤ ((2 : ℝ) ^ (D : ℝ) / ((2 ^ k * k.factorial : ℕ) : ℝ)) * T :=
        mul_le_mul_of_nonneg_right h16_le (by linarith)
      _ = (p : ℝ) * ((2 : ℝ) ^ ((k : ℝ) * (n : ℝ)) /
            ((2 ^ k * k.factorial : ℕ) : ℝ)) := hp_mul.symm
      _ ≤ (p : ℝ) * Fintype.card E := mul_le_mul_of_nonneg_left hch hp0.le
  have hB₁_prob : μ.real B₁ < 1 / 4 := by
    have hsub : B₁ ⊆ {ω : E → ℕ | ∑ e ∈ Finset.univ, (ω e : ℝ) ≤
        (1 - 1 / 2) * ((p : ℝ) * #(Finset.univ : Finset E))} := by
      intro ω hω
      simp only [B₁, Set.mem_ofPred_eq] at hω ⊢
      rw [Finset.card_univ]
      linarith
    have hch := chernoff_lower_sq_pi_bernoulli p (Finset.univ : Finset E)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hexp_le :
        Real.exp (-(1 / 2 : ℝ) ^ 2 * ((p : ℝ) * #(Finset.univ : Finset E)) / 2) ≤
          Real.exp (-2 : ℝ) := by
      rw [Finset.card_univ]
      refine Real.exp_le_exp.mpr ?_
      linarith
    exact (((measureReal_mono hsub).trans hch).trans hexp_le).trans_lt exp_neg_two_lt_one_fourth
  let M_n : ℝ := 2 * (n : ℝ) * (2 : ℝ) ^ (β * (n : ℝ))
  have hM_pos : 0 < M_n := by positivity
  let m : ℕ := Nat.floor ((2 : ℝ) ^ (β * (n : ℝ)))
  let 𝒰 : Finset (Finset (Fin (2 ^ n))) := Finset.univ.filter (fun U ↦ #U ≤ m)
  let E_U : Finset (Fin (2 ^ n)) → Finset E := fun U ↦ Finset.univ.filter (fun e : E ↦ e.1 ⊆ U)
  let B₂ : Set (E → ℕ) := ⋃ U ∈ 𝒰, {ω : E → ℕ | M_n ≤ ∑ e ∈ E_U U, (ω e : ℝ)}
  have hU_bound :
      ∀ U ∈ 𝒰, μ.real {ω : E → ℕ | M_n ≤ ∑ e ∈ E_U U, (ω e : ℝ)} ≤ (2 : ℝ) ^ (-M_n) := by
    intro U hU
    simp only [𝒰, Finset.mem_filter, Finset.mem_univ, true_and] at hU
    have hU_real : (#U : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) :=
      (Nat.le_floor_iff (by positivity)).mp hU
    by_cases hEU : (E_U U).Nonempty
    · set μ_U : ℝ := (p : ℝ) * #(E_U U)
      have hEU_pos : (0 : ℝ) < #(E_U U) := by exact_mod_cast hEU.card_pos
      have hμU_pos : 0 < μ_U := mul_pos hp0 hEU_pos
      have hEU_le : (#(E_U U) : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * β * (n : ℝ)) := by
        have h1 : (#(E_U U) : ℝ) ≤ (#U : ℝ) ^ k := by
          exact_mod_cast card_subset_edges_le U
        have h2 : (#U : ℝ) ^ k ≤ ((2 : ℝ) ^ (β * (n : ℝ))) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hU_real k
        have h3 : ((2 : ℝ) ^ (β * (n : ℝ))) ^ k = (2 : ℝ) ^ ((k : ℝ) * β * (n : ℝ)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (β * (n : ℝ))) k, ← Real.rpow_mul (by norm_num)]
          congr 1
          ring
        exact h1.trans (h2.trans_eq h3)
      have hμU_le : μ_U ≤ (2 : ℝ) ^ (D : ℝ) * (2 : ℝ) ^ (β * (n : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hEU_le hp0.le
        have hpow :
            (p : ℝ) * (2 : ℝ) ^ ((k : ℝ) * β * (n : ℝ)) =
              (2 : ℝ) ^ (D : ℝ) * (2 : ℝ) ^ (β * (n : ℝ)) := by
          change p_val * (2 : ℝ) ^ ((k : ℝ) * β * (n : ℝ)) = _
          dsimp [p_val]
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1
          ring
        exact hmul.trans_eq hpow
      have h6_le_δ : 6 ≤ M_n / μ_U := by
        rw [le_div_iff₀ hμU_pos]
        have hn_r : 3 * (2 : ℝ) ^ (D : ℝ) ≤ (n : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast hn3
        have h6M : 6 * (2 : ℝ) ^ (D : ℝ) ≤ 2 * (n : ℝ) := by linarith
        calc
          6 * μ_U ≤ 6 * ((2 : ℝ) ^ (D : ℝ) * (2 : ℝ) ^ (β * (n : ℝ))) := by linarith
          _ = (6 * (2 : ℝ) ^ (D : ℝ)) * (2 : ℝ) ^ (β * (n : ℝ)) := by ring
          _ ≤ (2 * (n : ℝ)) * (2 : ℝ) ^ (β * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h6M (by positivity)
          _ = M_n := by ring
      have hch := chernoff_upper_six_pi_bernoulli p (E_U U) h6_le_δ
      have hmul_eq : (M_n / μ_U) * ((p : ℝ) * #(E_U U)) = M_n := div_mul_cancel₀ M_n hμU_pos.ne'
      have hneg_eq : -(M_n / μ_U) * ((p : ℝ) * #(E_U U)) = -M_n := by linarith
      rw [hmul_eq, hneg_eq] at hch
      exact hch
    · rw [Finset.not_nonempty_iff_eq_empty] at hEU
      have hempty : {ω : E → ℕ | M_n ≤ ∑ e ∈ E_U U, (ω e : ℝ)} = ∅ := by
        ext ω
        simp only [hEU, Finset.sum_empty, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_le]
        exact hM_pos
      rw [hempty, measureReal_empty]
      positivity
  have hB₂_prob : μ.real B₂ ≤ 1 / 4 := by
    have hunion := measureReal_biUnion_finset_le (μ := μ) 𝒰
      (fun U ↦ {ω : E → ℕ | M_n ≤ ∑ e ∈ E_U U, (ω e : ℝ)})
    have hsum_le :
        (∑ U ∈ 𝒰, μ.real {ω : E → ℕ | M_n ≤ ∑ e ∈ E_U U, (ω e : ℝ)}) ≤
          (#𝒰 : ℝ) * (2 : ℝ) ^ (-M_n) := by
      calc
        ∑ U ∈ 𝒰, μ.real {ω : E → ℕ | M_n ≤ ∑ e ∈ E_U U, (ω e : ℝ)}
          ≤ ∑ _U ∈ 𝒰, (2 : ℝ) ^ (-M_n) := Finset.sum_le_sum hU_bound
        _ = (#𝒰 : ℝ) * (2 : ℝ) ^ (-M_n) := by simp
    have h2n_ge2 : 2 ≤ 2 ^ n := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn_pos_nat
    have hcardU_nat : #𝒰 ≤ 2 * (2 ^ n) ^ m := card_filter_card_le_le h2n_ge2 m
    have hcardU_real : (#𝒰 : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * (2 : ℝ) ^ (β * (n : ℝ))) := by
      have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) := Nat.floor_le (by positivity)
      have h1 : (#𝒰 : ℝ) ≤ 2 * ((2 ^ n : ℕ) : ℝ) ^ m := by exact_mod_cast hcardU_nat
      have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) :=
        Real.one_le_rpow (by norm_num) (Nat.cast_nonneg n)
      have h2 : ((2 ^ n : ℕ) : ℝ) ^ m ≤ (2 : ℝ) ^ ((n : ℝ) * (2 : ℝ) ^ (β * (n : ℝ))) := by
        push_cast
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast ((2 : ℝ) ^ (n : ℝ)) m]
        calc
          ((2 : ℝ) ^ (n : ℝ)) ^ (m : ℝ)
            ≤ ((2 : ℝ) ^ (n : ℝ)) ^ ((2 : ℝ) ^ (β * (n : ℝ))) :=
              Real.rpow_le_rpow_of_exponent_le h2n_ge1 hm_le
          _ = (2 : ℝ) ^ ((n : ℝ) * (2 : ℝ) ^ (β * (n : ℝ))) := by
              rw [← Real.rpow_mul (by norm_num)]
      linarith
    have hprod_le :
        (#𝒰 : ℝ) * (2 : ℝ) ^ (-M_n) ≤
          2 * (2 : ℝ) ^ (-(n : ℝ) * (2 : ℝ) ^ (β * (n : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_right hcardU_real (by positivity : 0 ≤ (2 : ℝ) ^ (-M_n))
      refine h1.trans_eq ?_
      rw [mul_assoc, ← Real.rpow_add (by norm_num)]
      congr 2
      dsimp [M_n]
      ring
    have h2βn_ge1 : 1 ≤ (2 : ℝ) ^ (β * (n : ℝ)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hβ0.le (Nat.cast_nonneg n))
    have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge3
    have hexp_neg3 : -(n : ℝ) * (2 : ℝ) ^ (β * (n : ℝ)) ≤ -3 := by nlinarith
    have hfinal : 2 * (2 : ℝ) ^ (-(n : ℝ) * (2 : ℝ) ^ (β * (n : ℝ))) ≤ 1 / 4 := by
      have hle : (2 : ℝ) ^ (-(n : ℝ) * (2 : ℝ) ^ (β * (n : ℝ))) ≤ (2 : ℝ) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_neg3
      have hval : (2 : ℝ) * (2 : ℝ) ^ (-3 : ℝ) = 1 / 4 := by
        rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
        norm_num
      exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans_eq hval
    exact hunion.trans (hsum_le.trans (hprod_le.trans hfinal))
  have hbad_lt : μ.real (A₀ᶜ ∪ B₁ ∪ B₂) < 1 := by
    have hu1 : μ.real (A₀ᶜ ∪ B₁ ∪ B₂) ≤ μ.real (A₀ᶜ ∪ B₁) + μ.real B₂ :=
      measureReal_union_le _ _
    have hu2 : μ.real (A₀ᶜ ∪ B₁) ≤ μ.real A₀ᶜ + μ.real B₁ := measureReal_union_le _ _
    linarith
  have hexists : ∃ ω : E → ℕ, ω ∉ A₀ᶜ ∪ B₁ ∪ B₂ := by
    by_contra hnone
    push Not at hnone
    have huniv : A₀ᶜ ∪ B₁ ∪ B₂ = Set.univ := Set.eq_univ_iff_forall.mpr hnone
    have huniv_real : μ.real Set.univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    rw [huniv, huniv_real] at hbad_lt
    exact lt_irrefl (1 : ℝ) hbad_lt
  obtain ⟨ω, hω⟩ := hexists
  have hω_A₀ : ω ∈ A₀ := by
    by_contra hnot
    exact hω (Or.inl (Or.inl hnot))
  have hω_B₁ : ω ∉ B₁ := fun h ↦ hω (Or.inl (Or.inr h))
  have hω_B₂ : ω ∉ B₂ := fun h ↦ hω (Or.inr h)
  refine ⟨E, randomHypergraph n k ω, randomHypergraph_verts n k ω,
    randomHypergraph_isUniform n k ω, ?_, fun U hU ↦ ?_⟩
  · rw [randomHypergraph_card_edges hω_A₀]
    simp only [B₁, Set.mem_ofPred_eq, not_lt] at hω_B₁
    exact hω_B₁
  · have hU_mem : U ∈ 𝒰 := by
      simp only [𝒰, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Nat.le_floor_iff (by positivity)).mpr hU
    have hnot : ¬ M_n ≤ ∑ e ∈ E_U U, (ω e : ℝ) := fun hle ↦
      hω_B₂ (Set.mem_iUnion₂.mpr ⟨U, hU_mem, hle⟩)
    rw [randomHypergraph_edgeCount hω_A₀ U]
    exact (not_le.mp hnot).trans hgrowth

private lemma exists_random_hypergraph_eventually {k : ℕ} (hk : 2 ≤ k) {α β : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hβ : β < thresholdRatio k α) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (E : Type) (G : MultiHypergraph (Fin (2 ^ n)) E),
        G.verts = Finset.univ ∧
        G.IsUniform k ∧
        (2 : ℝ) ^ (((k : ℝ) - ((k : ℝ) - 1) * β) * (n : ℝ)) ≤ (#G.edges : ℝ) ∧
        ∀ U : Finset (Fin (2 ^ n)), (#U : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) →
          (edgeCount G U : ℝ) <
            (2 : ℝ) ^ (α * ((k : ℝ) - ((k : ℝ) - 1) * β) * (n : ℝ)) := by
  let D : ℕ := 4 + k + k.factorial
  let γ : ℝ := (k : ℝ) - ((k : ℝ) - 1) * β
  have hβ_lt : β < α * γ := lt_mul_sub_of_lt_thresholdRatio hk hα0.le hβ
  have hε : 0 < α * γ - β := sub_pos.mpr hβ_lt
  obtain ⟨N₁, hN₁⟩ := exp_growth_eventually hε
  have hk1_β_pos : 0 < ((k : ℝ) - 1) * β := by
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    exact mul_pos hk1 hβ0
  let N₂ : ℕ := Nat.ceil ((D : ℝ) / (((k : ℝ) - 1) * β))
  refine ⟨max (2 * k) (max N₂ (max (3 * 2 ^ D) N₁)), fun n hn ↦ ?_⟩
  have h2k_n : 2 * k ≤ n := le_trans (le_max_left _ _) hn
  have h2k_pow : 2 * k ≤ 2 ^ n := h2k_n.trans (Nat.lt_two_pow_self.le)
  have hN₂_n : N₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hD_le : (D : ℝ) ≤ ((k : ℝ) - 1) * β * (n : ℝ) := by
    have h1 : (D : ℝ) / (((k : ℝ) - 1) * β) ≤ (N₂ : ℝ) := Nat.le_ceil _
    have h2 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN₂_n
    have h3 := (div_le_iff₀ hk1_β_pos).mp (h1.trans h2)
    linarith
  have hn3 : 3 * 2 ^ D ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hN₁_n : N₁ ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hgrowth_base := hN₁ n hN₁_n
  have hgrowth :
      2 * (n : ℝ) * (2 : ℝ) ^ (β * (n : ℝ)) < (2 : ℝ) ^ (α * γ * (n : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_right hgrowth_base
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (β * (n : ℝ)))
    refine hmul.trans_eq ?_
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  exact exists_random_hypergraph_at_n hk hβ0 hβ1 h2k_pow hD_le hn3 hgrowth

/-- Asymptotic form of the hypergraph existence theorem for `k ≥ 1` and `α, β ∈ (0, 1)` with
`β < thresholdRatio k α`: there exist `d, N : ℕ` such that for every `n ≥ N`, some `k`-uniform
multi-hypergraph `G` on `Fin (2 ^ n)` has at least `2 ^ ((k - (k - 1) * β) * n)` hyperedges and
`edgeCount G U < 2 ^ (α * (k - (k - 1) * β) * n + d)` whenever `#U ≤ 2 ^ (β * n)`. -/
theorem thm_main_pos_eventually {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ : β < thresholdRatio k α) :
    ∃ d N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (E : Type) (G : MultiHypergraph (Fin (2 ^ n)) E),
        G.verts = Finset.univ ∧ G.IsUniform k ∧
        (2 : ℝ) ^ (((k : ℝ) - ((k : ℝ) - 1) * β) * (n : ℝ)) ≤ (#G.edges : ℝ) ∧
        ∀ U : Finset (Fin (2 ^ n)), (#U : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) →
          (edgeCount G U : ℝ) <
            (2 : ℝ) ^ (α * ((k : ℝ) - ((k : ℝ) - 1) * β) * (n : ℝ) + (d : ℝ)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨0, 1, fun n hn ↦ ⟨Fin (2 ^ n), singletonHypergraph n, ?_⟩⟩
    obtain ⟨hv, hu, he, hU⟩ := singletonHypergraph_spec n
    refine ⟨hv, hu, by simp [he, Real.rpow_natCast], fun U hU_le ↦ ?_⟩
    rw [hU U]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hα_gt : β < α := by simpa [thresholdRatio_one] using hβ
    refine hU_le.trans_lt ?_
    simp only [Nat.cast_one, sub_self, zero_mul, sub_zero, mul_one, Nat.cast_zero, add_zero]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (mul_lt_mul_of_pos_right hα_gt hn_pos)
  · have hβ1 : β < 1 := hβ.trans (thresholdRatio_mem_Ioo hk hα0 hα1).2
    obtain ⟨N, hN⟩ := exists_random_hypergraph_eventually hk2 hα0 hβ0 hβ1 hβ
    refine ⟨0, N, fun n hn ↦ ?_⟩
    obtain ⟨E, G, hv, hu, he, hU⟩ := hN n hn
    exact ⟨E, G, hv, hu, he, fun U hU_le ↦ by simpa only [Nat.cast_zero, add_zero] using hU U hU_le⟩

/-- Hypergraph construction for single-source Kolmogorov extractors (`k ≥ 1`, `α, β ∈ (0, 1)`,
`β < thresholdRatio k α`): there exists `d : ℕ` such that for every `n` with `k ≤ 2 ^ n`, some
`k`-uniform multi-hypergraph `G` on `Fin (2 ^ n)` has at least `2 ^ ((k - (k - 1) * β) * n)`
hyperedges while `edgeCount G U < 2 ^ (α * (k - (k - 1) * β) * n + d)` for all `U` with
`#U ≤ 2 ^ (β * n)`. -/
theorem thm_main_pos {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hβ : β < thresholdRatio k α) :
    ∃ d : ℕ, ∀ n : ℕ, k ≤ 2 ^ n →
      ∃ (E : Type) (G : MultiHypergraph (Fin (2 ^ n)) E),
        G.verts = Finset.univ ∧ G.IsUniform k ∧
        (2 : ℝ) ^ (((k : ℝ) - ((k : ℝ) - 1) * β) * (n : ℝ)) ≤ (#G.edges : ℝ) ∧
        ∀ U : Finset (Fin (2 ^ n)), (#U : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) →
          (edgeCount G U : ℝ) <
            (2 : ℝ) ^ (α * ((k : ℝ) - ((k : ℝ) - 1) * β) * (n : ℝ) + (d : ℝ)) := by
  obtain ⟨d₀, N, hN⟩ := thm_main_pos_eventually hk hα0 hα1 hβ0 hβ
  let γ : ℝ := (k : ℝ) - ((k : ℝ) - 1) * β
  have hk_cast : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hγ_pos : 0 < γ := by dsimp [γ]; nlinarith
  let M₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (γ * (N : ℝ)))
  let d : ℕ := max d₀ (M₀ + 1)
  refine ⟨d, fun n hn ↦ ?_⟩
  by_cases hnN : N ≤ n
  · obtain ⟨E, G, hv, hu, he, hU⟩ := hN n hnN
    refine ⟨E, G, hv, hu, he, fun U hU_le ↦ (hU U hU_le).trans_le ?_⟩
    have hd_ge : (d₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_max_left d₀ (M₀ + 1)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have hn_lt : n ≤ N := le_of_not_ge hnN
    have hcard_univ : k ≤ #(Finset.univ : Finset (Fin (2 ^ n))) := by
      simpa [Finset.card_univ, Fintype.card_fin] using hn
    obtain ⟨e₀, _, he₀_card⟩ := Finset.exists_subset_card_eq hcard_univ
    let m : ℕ := Nat.ceil ((2 : ℝ) ^ (γ * (n : ℝ)))
    let G : MultiHypergraph (Fin (2 ^ n)) (Fin m) :=
      { verts := Finset.univ, edges := Finset.univ, inc := fun _ ↦ e₀
        inc_subset_verts := fun _ _ ↦ Finset.subset_univ _
        inc_eq_empty_of_notMem := fun _ h ↦ False.elim (h (Finset.mem_univ _)) }
    refine ⟨Fin m, G, rfl, fun _ _ ↦ he₀_card, ?_, fun U _ ↦ ?_⟩
    · simpa [G, Finset.card_univ, Fintype.card_fin] using Nat.le_ceil ((2 : ℝ) ^ (γ * (n : ℝ)))
    · have hed_le : edgeCount G U ≤ m := by
        simpa [G, Finset.card_univ, Fintype.card_fin] using edgeCount_le_card_edges G U
      have hm_le_M₀ : m ≤ M₀ := Nat.ceil_mono <| Real.rpow_le_rpow_of_exponent_le (by norm_num) <|
        mul_le_mul_of_nonneg_left (by exact_mod_cast hn_lt) hγ_pos.le
      have hM₀_lt_pow : (M₀ : ℝ) < (2 : ℝ) ^ (d : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast ((Nat.lt_succ_self M₀).trans_le (le_max_right d₀ (M₀ + 1))).trans
          Nat.lt_two_pow_self
      have hpow_le : (2 : ℝ) ^ (d : ℝ) ≤ (2 : ℝ) ^ (α * γ * (n : ℝ) + (d : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [mul_nonneg (mul_nonneg hα0.le hγ_pos.le) (Nat.cast_nonneg n)])
      exact ((show (edgeCount G U : ℝ) ≤ (M₀ : ℝ) by exact_mod_cast hed_le.trans hm_le_M₀).trans_lt
        hM₀_lt_pow).trans_le hpow_le

/-- Intended-domain non-vacuity witness for `thm_main_pos` at `k = 2`, `α = 1 / 2`, `β = 1 / 3`. -/
theorem thm_main_pos_sanity_witness :
    (1 : ℕ) ≤ 2 ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 1 ∧
      (1 / 3 : ℝ) < thresholdRatio 2 (1 / 2) ∧
      ∃ d : ℕ, ∀ n : ℕ, 2 ≤ 2 ^ n →
        ∃ (E : Type) (G : MultiHypergraph (Fin (2 ^ n)) E),
          G.verts = Finset.univ ∧ G.IsUniform 2 ∧
          (2 : ℝ) ^ (((2 : ℝ) - ((2 : ℝ) - 1) * (1 / 3 : ℝ)) * (n : ℝ)) ≤ (#G.edges : ℝ) ∧
          ∀ U : Finset (Fin (2 ^ n)), (#U : ℝ) ≤ (2 : ℝ) ^ ((1 / 3 : ℝ) * (n : ℝ)) →
            (edgeCount G U : ℝ) <
              (2 : ℝ) ^ ((1 / 2 : ℝ) * ((2 : ℝ) - ((2 : ℝ) - 1) * (1 / 3 : ℝ)) * (n : ℝ) +
                (d : ℝ)) := by
  have hthr : (1 / 3 : ℝ) < thresholdRatio 2 (1 / 2) := by rw [thresholdRatio_def]; norm_num
  refine ⟨by omega, by norm_num, by norm_num, by norm_num, by norm_num, hthr,
    thm_main_pos (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1) hthr⟩

end RandomHypergraphs

end Papers.arxiv_1806_05936

end
