module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Jose Besa, William E. Devanny, David
   Eppstein, Michael T. Goodrich, Timothy Johnson, "Optimally Sorting Evolving Data",
   arXiv:1805.03350, https://arxiv.org/abs/1805.03350. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1805_03350.Defs
public import Papers.arxiv_1805_03350.Probability
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balls-and-Bins Sum-of-Squares Concentration (Theorem 3) and Majorization Coupling

This module proves **Theorem 3** (`thm:balls-bins-squared`: exponential concentration of the sum
of squared bin loads in balls-and-bins) and the integer-majorization rank-order coupling showing
that any adaptive forbidden-bin + bin-label-exchange counter process is stochastically dominated
by uniform balls-and-bins into `n - 1` bins (Section 4.2 of
`main.tex`, `arXiv:1805.03350`).

## Main definitions

* `Papers.arxiv_1805_03350.Majorizes`: integer majorization `a ≺ b` on `Fin n → ℕ`.
* `Papers.arxiv_1805_03350.padZero`: pad a `(n - 1)`-bin count vector with a zero bin.
* `Papers.arxiv_1805_03350.adaptiveCount`: counter vector evolved by an adaptive forbidden-bin
  injection and adaptive post-step label permutation.

## Main results

* `balls_bins_sum_sq_whp_le`: general `m ≤ (10/9) * c * n` sum-of-squares exponential tail bound
  for any `c ≥ 1`.
* `balls_bins_sum_sq_whp`: **Theorem 3** (`thm:balls-bins-squared`): for `c > e` and `m ≤ c * n`
  balls into `n` bins, `Pr[∑ X_k^2 ≥ 3 c^2 n] ≤ exp(-c₁ n^{1/6})`.
* `balls_bins_pred_sum_sq_whp`: `(n - 1)`-bin specialization used in Lemma 5.
* `sum_sq_le_of_majorizes`: Abel-summation monotonicity `a ≺ b → ∑ a_i^2 ≤ ∑ b_i^2`.
* `adaptive_forbidden_bin_stoch_dom`: stochastic domination of any adaptive forbidden-bin +
  exchange counter process by uniform balls-and-bins into `n - 1` bins.
-/

public section

namespace Papers.arxiv_1805_03350

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Elementary Numerical Bounds (`exp 1` and `log 2`) -/

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma exp_one_le_27_div_8 : Real.exp 1 ≤ 27 / 8 := by
  have h1 : (2 : ℝ) / 3 ≤ Real.exp (-(1 / 3 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
  rw [Real.exp_neg] at h1
  have h2 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have hpos : (0 : ℝ) < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
    have hmul : (2 : ℝ) / 3 * Real.exp (1 / 3 : ℝ) ≤ 1 := by
      calc (2 : ℝ) / 3 * Real.exp (1 / 3 : ℝ)
        _ ≤ (Real.exp (1 / 3 : ℝ))⁻¹ * Real.exp (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
    linarith
  have h3 : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h3]
  calc (Real.exp (1 / 3 : ℝ)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h2 3
    _ = 27 / 8 := by norm_num

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hmul : (1 : ℝ) / 2 * Real.exp (1 / 2 : ℝ) ≤ 1 := by
    calc (1 : ℝ) / 2 * Real.exp (1 / 2 : ℝ)
      _ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
  linarith

/-! ### Truncated Poisson Measure and Conditional Second Moment -/

private noncomputable def truncPoissonMeasure (r : ℝ≥0) (M : ℕ) : Measure ℕ :=
  (ProbabilityTheory.poissonMeasure r {k : ℕ | k < M})⁻¹ •
    (ProbabilityTheory.poissonMeasure r).restrict {k : ℕ | k < M}

private lemma poissonMeasure_lt_pos (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) :
    0 < ProbabilityTheory.poissonMeasure r {k : ℕ | k < M} := by
  have hsub : ({0} : Set ℕ) ⊆ {k : ℕ | k < M} := by
    intro k hk; rw [Set.mem_singleton_iff] at hk; subst hk; exact hM
  have h0 : 0 < ProbabilityTheory.poissonMeasure r {0} := by
    rw [ProbabilityTheory.poissonMeasure_singleton]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, ENNReal.ofReal_pos]
    exact Real.exp_pos _
  exact lt_of_lt_of_le h0 (measure_mono hsub)

private lemma isProbabilityMeasure_truncPoissonMeasure (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) :
    IsProbabilityMeasure (truncPoissonMeasure r M) := by
  constructor
  unfold truncPoissonMeasure
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (ne_of_gt (poissonMeasure_lt_pos r hM)) (measure_ne_top _ _)

private lemma truncPoissonMeasure_apply_singleton (r : ℝ≥0) (M k : ℕ) :
    truncPoissonMeasure r M {k} =
      if k < M then
        (ProbabilityTheory.poissonMeasure r {j : ℕ | j < M})⁻¹ *
          ProbabilityTheory.poissonMeasure r {k}
      else 0 := by
  unfold truncPoissonMeasure
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply .of_discrete]
  by_cases hk : k < M
  · have hinter : ({k} : Set ℕ) ∩ {j : ℕ | j < M} = {k} := by
      ext j; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hk⟩⟩
    rw [hinter]; simp [hk]
  · have hinter : ({k} : Set ℕ) ∩ {j : ℕ | j < M} = ∅ := by
      ext j; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl; exact hk
    rw [hinter, measure_empty, mul_zero]; simp [hk]

/-- On `Zᶜ = {y | ∀ i, y i < M}`, the product `Poisson(r)` measure is pointwise bounded by the
product of `truncPoissonMeasure r M`. -/
private lemma poissonPiMeasure_inter_compl_le_pi_trunc (n : ℕ) (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M)
    (E : Set (Fin n → ℕ)) :
    let Z : Set (Fin n → ℕ) := {y | ∃ i : Fin n, M ≤ y i}
    (poissonPiMeasure n r).real (E ∩ Zᶜ) ≤
      (Measure.pi fun _ : Fin n ↦ truncPoissonMeasure r M).real E := by
  classical
  intro Z
  let _ : ∀ _ : Fin n, IsProbabilityMeasure (truncPoissonMeasure r M) := fun _ ↦
    isProbabilityMeasure_truncPoissonMeasure r hM
  let νpi : Measure (Fin n → ℕ) := Measure.pi fun _ : Fin n ↦ truncPoissonMeasure r M
  have hle_enn : poissonPiMeasure n r (E ∩ Zᶜ) ≤ νpi E := by
    let p := ProbabilityTheory.poissonMeasure r {k : ℕ | k < M}
    have hp_le : p ≤ 1 := by
      calc p ≤ ProbabilityTheory.poissonMeasure r Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hinv_ge : 1 ≤ p⁻¹ := by
      rw [ENNReal.one_le_inv]; exact hp_le
    have hsum_eq : ∀ (μ : Measure (Fin n → ℕ)) (A : Set (Fin n → ℕ)),
        μ A = ∑' y : Fin n → ℕ, if y ∈ A then μ {y} else 0 := by
      intro μ A
      have hA : A = ⋃ y : {y // y ∈ A}, ({y.1} : Set (Fin n → ℕ)) := by
        ext x; simp
      have hdisj : Pairwise
          (Function.onFun Disjoint fun y : {y // y ∈ A} ↦ ({y.1} : Set (Fin n → ℕ))) := by
        intro y₁ y₂ hne
        exact Set.disjoint_singleton.mpr (fun h ↦ hne (Subtype.ext h))
      conv_lhs => rw [hA]
      rw [measure_iUnion hdisj (fun _ ↦ .of_discrete), tsum_subtype A (fun y ↦ μ {y})]
      rfl
    rw [hsum_eq (poissonPiMeasure n r) (E ∩ Zᶜ), hsum_eq νpi E]
    refine tsum_le_tsum fun y ↦ ?_
    by_cases hy : y ∈ E ∩ Zᶜ
    · have hyE : y ∈ E := hy.1
      have hyZ : ∀ i : Fin n, y i < M := by
        intro i; by_contra hge; exact hy.2 ⟨i, not_lt.mp hge⟩
      simp only [hy, hyE, ↓reduceIte]
      have hpi1 : poissonPiMeasure n r {y} =
          ∏ i : Fin n, ProbabilityTheory.poissonMeasure r {y i} := by
        have hsing : ({y} : Set (Fin n → ℕ)) = Set.univ.pi (fun i : Fin n ↦ {y i}) := by
          ext z; simp [funext_iff]
        rw [hsing, poissonPiMeasure_pi]
      have hpi2 : νpi {y} = ∏ i : Fin n, truncPoissonMeasure r M {y i} :=
        Measure.pi_singleton _ _
      rw [hpi1, hpi2]
      refine Finset.prod_le_prod fun i _ ↦ ?_
      rw [truncPoissonMeasure_apply_singleton]
      simp only [hyZ i, ↓reduceIte]
      calc ProbabilityTheory.poissonMeasure r {y i}
        _ = 1 * ProbabilityTheory.poissonMeasure r {y i} := (one_mul _).symm
        _ ≤ p⁻¹ * ProbabilityTheory.poissonMeasure r {y i} :=
            mul_le_mul_of_nonneg_right hinv_ge zero_le
    · simp [hy]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle_enn

/-- Conditioning a `Poisson(r)` variable on `Y < M` can only decrease `E[Y^2]`:
`∫ k, k^2 ∂(truncPoissonMeasure r M) ≤ r + r^2`. -/
private lemma truncPoissonMeasure_integral_sq_le (r : ℝ≥0) {M : ℕ} (hM : 1 ≤ M) :
    ∫ k : ℕ, ((k : ℝ) ^ 2) ∂(truncPoissonMeasure r M) ≤ (r : ℝ) + (r : ℝ) ^ 2 := by
  let S : Set ℕ := {k : ℕ | k < M}
  let Po := ProbabilityTheory.poissonMeasure r
  have hp_pos : 0 < Po S := poissonMeasure_lt_pos r hM
  have hp_netop : Po S ≠ ⊤ := measure_ne_top Po S
  have hp_real_pos : 0 < Po.real S := ENNReal.toReal_pos (ne_of_gt hp_pos) hp_netop
  have hint_sq : Integrable (fun k : ℕ ↦ ((k : ℝ) ^ 2)) Po := by
    -- Summability of `Po.real {k} * k^2` follows from `poissonMeasure_integral_sq` via `HasSum`.
    have hsum_exp : HasSum (fun j : ℕ ↦ (r : ℝ) ^ j / (j.factorial : ℝ)) (Real.exp (r : ℝ)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (r : ℝ)
    have h1 : Summable (fun k : ℕ ↦ (r : ℝ) ^ k / (k.factorial : ℝ) * (k : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      have hrew : (fun n : ℕ ↦ (r : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) *
            ((n + 1 : ℕ) : ℝ)) = fun n : ℕ ↦ (r : ℝ) * ((r : ℝ) ^ n / (n.factorial : ℝ)) := by
        funext n; rw [pow_succ', Nat.factorial_succ]; push_cast
        have : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      rw [hrew]; exact hsum_exp.summable.mul_left _
    have h2 : Summable (fun k : ℕ ↦ (r : ℝ) ^ k / (k.factorial : ℝ) *
        ((k : ℝ) * ((k : ℝ) - 1))) := by
      rw [← summable_nat_add_iff 2]
      have hrew : (fun n : ℕ ↦ (r : ℝ) ^ (n + 2) / ((n + 2).factorial : ℝ) *
          (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1))) =
          fun n : ℕ ↦ (r : ℝ) ^ 2 * ((r : ℝ) ^ n / (n.factorial : ℝ)) := by
        funext n
        have hpow : (r : ℝ) ^ (n + 2) = (r : ℝ) ^ 2 * (r : ℝ) ^ n := by ring
        have hfac : ((n + 2).factorial : ℝ) =
            ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
        rw [hpow, hfac]; push_cast
        have : (n : ℝ) + 1 ≠ 0 := by positivity
        have : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp; ring
      rw [hrew]; exact hsum_exp.summable.mul_left _
    have hsummable : Summable (fun k : ℕ ↦
        Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) * (k : ℝ) ^ 2) := by
      have hadd := (h1.add h2).mul_left (Real.exp (-(r : ℝ)))
      convert hadd using 1; funext k; ring
    have hfin : ∫⁻ k : ℕ, ‖(k : ℝ) ^ 2‖ₑ ∂Po < ⊤ := by
      have htsum : ∫⁻ k : ℕ, ‖(k : ℝ) ^ 2‖ₑ ∂Po =
          ∑' k : ℕ, ENNReal.ofReal
            (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) * (k : ℝ) ^ 2) := by
        have hdirac : Po = Measure.sum fun k : ℕ ↦
            Po {k} • Measure.dirac k := by
          ext A _
          rw [Measure.sum_apply _ .of_discrete]
          have hA : A = ⋃ k : {k // k ∈ A}, ({k.1} : Set ℕ) := by ext x; simp
          have hdisj : Pairwise
              (Function.onFun Disjoint fun k : {k // k ∈ A} ↦ ({k.1} : Set ℕ)) :=
            fun k₁ k₂ hne ↦ Set.disjoint_singleton.mpr (fun h ↦ hne (Subtype.ext h))
          conv_lhs => rw [hA]
          rw [measure_iUnion hdisj (fun _ ↦ .of_discrete), tsum_subtype A (fun k ↦ Po {k})]
          congr 1; funext k
          by_cases hk : k ∈ A <;> simp [Set.indicator, hk]
        conv_lhs => rw [hdirac]
        rw [lintegral_sum_measure]
        congr 1; funext k
        rw [lintegral_smul_measure, lintegral_dirac' _ .of_discrete, smul_eq_mul,
          ProbabilityTheory.poissonMeasure_singleton, Real.eNorm_eq_ofReal (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
      rw [htsum, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsummable]
      exact ENNReal.ofReal_lt_top
    exact ⟨Measurable.aestronglyMeasurable .of_discrete, hfin⟩
  -- Express `∫ k^2 ∂ν = (Po.real S)⁻¹ * ∫ k in S, k^2 ∂Po`.
  have hnu_int : ∫ k : ℕ, ((k : ℝ) ^ 2) ∂(truncPoissonMeasure r M) =
      (Po.real S)⁻¹ * ∫ k in S, ((k : ℝ) ^ 2) ∂Po := by
    unfold truncPoissonMeasure
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← measureReal_def]
  rw [hnu_int, inv_mul_le_iff₀ hp_real_pos]
  -- Split `∫ k^2 ∂Po = ∫_S k^2 + ∫_{Sᶜ} k^2` and apply monotonicity at threshold `M^2`.
  have hsplit : (∫ k in S, ((k : ℝ) ^ 2) ∂Po) + (∫ k in Sᶜ, ((k : ℝ) ^ 2) ∂Po) =
      (r : ℝ) + (r : ℝ) ^ 2 := by
    rw [integral_add_compl .of_discrete hint_sq]
    exact poissonMeasure_integral_sq r
  have hS_ub : ∫ k in S, ((k : ℝ) ^ 2) ∂Po ≤ (M : ℝ) ^ 2 * Po.real S := by
    have h1 : ∫ k in S, ((k : ℝ) ^ 2) ∂Po ≤ ∫ _k in S, ((M : ℝ) ^ 2) ∂Po := by
      refine setIntegral_mono_on hint_sq.integrableOn (integrableOn_const (measure_ne_top Po S))
        .of_discrete fun k hk ↦ ?_
      have hkm : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_of_lt hk)
      nlinarith
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using h1
  have hSc_lb : (M : ℝ) ^ 2 * Po.real Sᶜ ≤ ∫ k in Sᶜ, ((k : ℝ) ^ 2) ∂Po := by
    have h1 : ∫ _k in Sᶜ, ((M : ℝ) ^ 2) ∂Po ≤ ∫ k in Sᶜ, ((k : ℝ) ^ 2) ∂Po := by
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top Po Sᶜ)) hint_sq.integrableOn
        .of_discrete fun k hk ↦ ?_
      have hmk : (M : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (not_lt.mp hk)
      nlinarith
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using h1
  have hprob_sum : Po.real S + Po.real Sᶜ = 1 := by
    rw [measureReal_def, measureReal_def, measure_compl .of_discrete hp_netop, measure_univ,
      ENNReal.toReal_sub_of_le (by calc Po S ≤ Po Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ) ENNReal.one_ne_top]
    simp
  have hSc_nn : 0 ≤ Po.real Sᶜ := ENNReal.toReal_nonneg
  have hcross : (∫ k in S, ((k : ℝ) ^ 2) ∂Po) * Po.real Sᶜ ≤
      Po.real S * ∫ k in Sᶜ, ((k : ℝ) ^ 2) ∂Po := by
    calc (∫ k in S, ((k : ℝ) ^ 2) ∂Po) * Po.real Sᶜ
      _ ≤ ((M : ℝ) ^ 2 * Po.real S) * Po.real Sᶜ :=
          mul_le_mul_of_nonneg_right hS_ub hSc_nn
      _ = Po.real S * ((M : ℝ) ^ 2 * Po.real Sᶜ) := by ring
      _ ≤ Po.real S * ∫ k in Sᶜ, ((k : ℝ) ^ 2) ∂Po :=
          mul_le_mul_of_nonneg_left hSc_lb (le_of_lt hp_real_pos)
  have h1 : (∫ k in S, ((k : ℝ) ^ 2) ∂Po) * (Po.real S + Po.real Sᶜ) =
      ∫ k in S, ((k : ℝ) ^ 2) ∂Po := by rw [hprob_sum, mul_one]
  have h2 : Po.real S * ((∫ k in S, ((k : ℝ) ^ 2) ∂Po) + ∫ k in Sᶜ, ((k : ℝ) ^ 2) ∂Po) =
      Po.real S * ((r : ℝ) + (r : ℝ) ^ 2) := by rw [hsplit]
  linarith

/-! ### Elementary Exponential Absorption for `n^{1/6}` -/

private lemma poly_sqrt_mul_exp_sixth_le (C A a : ℝ) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      C * Real.sqrt (n : ℝ) * (A * (n : ℝ) * Real.exp (-a * (n : ℝ) ^ (1 / 6 : ℝ))) ≤
        Real.exp (-(a / 2) * (n : ℝ) ^ (1 / 6 : ℝ)) := by
  -- Use `exp(x) ≥ x^10 / 10!` for `x = (a/2) * n^{1/6}`: `x^10 = (a/2)^10 * n^{5/3} ≥ C*A*n^{3/2}`!
  have ha2 : 0 < a / 2 := by linarith
  let K : ℝ := C * A * (Nat.factorial 10 : ℝ) / (a / 2) ^ 10
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max K 1 ^ 6)
  refine ⟨max N₁ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hu6 : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    norm_num
  have hsqrt_eq : Real.sqrt (n : ℝ) = ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    congr 1; norm_num
  have hu_gt : K ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
    have hle1 : max K 1 ^ 6 < (n : ℝ) :=
      lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
    have h6 : (max K 1) ^ 6 < ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 6 := hu6.symm ▸ hle1
    have hlt : max K 1 < (n : ℝ) ^ (1 / 6 : ℝ) := by
      by_contra hnot
      push Not at hnot
      exact not_le_of_gt h6 (pow_le_pow_left₀ (le_of_lt hu_pos) hnot 6)
    exact le_trans (le_max_left _ _) (le_of_lt hlt)
  have hu_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
    have : (1 : ℝ) ^ 6 ≤ ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 6 := by
      rw [one_pow, hu6]; exact_mod_cast hn1
    by_contra hnot; push Not at hnot
    have : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 6 < 1 ^ 6 :=
      pow_lt_pow_left₀ hnot (le_of_lt hu_pos) (by norm_num)
    linarith
  set u := (n : ℝ) ^ (1 / 6 : ℝ)
  have hexp10 : ((a / 2) * u) ^ 10 / (Nat.factorial 10 : ℝ) ≤ Real.exp ((a / 2) * u) :=
    Real.pow_div_factorial_le_exp ((a / 2) * u) (by positivity) 10
  have hpoly : C * Real.sqrt (n : ℝ) * (A * (n : ℝ)) ≤
      ((a / 2) * u) ^ 10 / (Nat.factorial 10 : ℝ) := by
    rw [hsqrt_eq, ← hu6]
    have hden_pos : (0 : ℝ) < (a / 2) ^ 10 := by positivity
    have hfac_pos : (0 : ℝ) < (Nat.factorial 10 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 10)
    have hCA : C * A * (Nat.factorial 10 : ℝ) ≤ (a / 2) ^ 10 * u := by
      have := (div_le_iff₀ hden_pos).mp hu_gt
      linarith
    have hpow : C * A * (Nat.factorial 10 : ℝ) * u ^ 9 ≤ (a / 2) ^ 10 * u ^ 10 := by
      calc C * A * (Nat.factorial 10 : ℝ) * u ^ 9
        _ ≤ ((a / 2) ^ 10 * u) * u ^ 9 := mul_le_mul_of_nonneg_right hCA (by positivity)
        _ = (a / 2) ^ 10 * u ^ 10 := by ring
    rw [le_div_iff₀ hfac_pos]
    calc C * u ^ 3 * (A * u ^ 6) * (Nat.factorial 10 : ℝ)
      _ = C * A * (Nat.factorial 10 : ℝ) * u ^ 9 := by ring
      _ ≤ (a / 2) ^ 10 * u ^ 10 := hpow
      _ = ((a / 2) * u) ^ 10 := by ring
  have hle : C * Real.sqrt (n : ℝ) * (A * (n : ℝ)) ≤ Real.exp ((a / 2) * u) :=
    hpoly.trans hexp10
  calc C * Real.sqrt (n : ℝ) * (A * (n : ℝ) * Real.exp (-a * u))
    _ = (C * Real.sqrt (n : ℝ) * (A * (n : ℝ))) * Real.exp (-a * u) := by ring
    _ ≤ Real.exp ((a / 2) * u) * Real.exp (-a * u) :=
        mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-(a / 2) * u) := by rw [← Real.exp_add]; congr 1; ring

/-! ### Theorem 3 (`thm:balls-bins-squared`) and Variants -/

/-- Truncated Hoeffding bound for the sum of squares of `n` i.i.d. `Poisson(r)` variables on the
event `Zᶜ = {y | ∀ i, y i < M}`. -/
private lemma poissonPiMeasure_sum_sq_inter_compl_le {n M : ℕ} {c u : ℝ} {r : ℝ≥0}
    (hc : 1 ≤ c) (hn_pos : (0 : ℝ) < (n : ℝ)) (hu_pos : 0 < u) (hu_ge2 : (2 : ℝ) ≤ u)
    (hu6_eq : u ^ 6 = (n : ℝ)) (hM1 : 1 ≤ M) (hM_le : (M : ℝ) ≤ 8 * c * u)
    (hr_le : (r : ℝ) ≤ (10 / 9 : ℝ) * c) :
    let E : Set (Fin n → ℕ) :=
      {y | 3 * c ^ 2 * (n : ℝ) ≤ ∑ i : Fin n, ((y i : ℕ) : ℝ) ^ 2}
    let Z : Set (Fin n → ℕ) := {y | ∃ i : Fin n, M ≤ y i}
    (poissonPiMeasure n r).real (E ∩ Zᶜ) ≤ Real.exp (-(1 / 8192 : ℝ) * u) := by
  intro E Z
  let _ : IsProbabilityMeasure (truncPoissonMeasure r M) :=
    isProbabilityMeasure_truncPoissonMeasure r hM1
  let ν := truncPoissonMeasure r M
  let νpi : Measure (Fin n → ℕ) := Measure.pi fun _ : Fin n ↦ ν
  have hdom := poissonPiMeasure_inter_compl_le_pi_trunc n r hM1 E
  refine hdom.trans ?_
  let X : Fin n → (Fin n → ℕ) → ℝ := fun i y ↦ ((y i : ℕ) : ℝ) ^ 2
  have hX_indep : iIndepFun X νpi := by
    simpa [X, νpi] using
      ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ ν)
        (X := fun (_ : Fin n) (k : ℕ) ↦ ((k : ℝ) ^ 2))
        (fun _ ↦ Measurable.aemeasurable .of_discrete)
  have hX_meas : ∀ i : Fin n, AEMeasurable (X i) νpi := fun _ ↦
    Measurable.aemeasurable .of_discrete
  have hX_bdd : ∀ i : Fin n, ∀ᵐ y ∂νpi, X i y ∈ Set.Icc (0 : ℝ) ((M : ℝ) ^ 2) := by
    intro i
    rw [ae_iff]
    have hsub : {y : Fin n → ℕ | ¬ X i y ∈ Set.Icc (0 : ℝ) ((M : ℝ) ^ 2)} ⊆
        {y : Fin n → ℕ | M ≤ y i} := by
      intro y hy
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, X] at hy ⊢
      by_contra hlt
      push Not at hlt
      have hy_le : ((y i : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt hlt
      have hsq : ((y i : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hy_le 2
      exact hy ⟨by positivity, hsq⟩
    have hzero : νpi {y : Fin n → ℕ | M ≤ y i} = 0 := by
      have hrect : {y : Fin n → ℕ | M ≤ y i} =
          Set.univ.pi (fun j : Fin n ↦ if j = i then {k : ℕ | M ≤ k} else Set.univ) := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
        constructor
        · intro h j; split_ifs with hj
          · subst hj; exact h
          · exact Set.mem_univ _
        · intro h; simpa using h i
      rw [hrect, Measure.pi_pi, Finset.prod_eq_single i]
      · simp only [↓reduceIte, ν, truncPoissonMeasure, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, Measure.restrict_apply .of_discrete]
        have hemp : ({k : ℕ | M ≤ k} ∩ {k : ℕ | k < M}) = ∅ := by
          ext k; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and]; omega
        rw [hemp, measure_empty, mul_zero]
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact measure_mono_null hsub hzero
  have hEX_le : ∀ i : Fin n, ∫ y, X i y ∂νpi ≤ (190 / 81 : ℝ) * c ^ 2 := by
    intro i
    have hmp : MeasurePreserving (fun y : Fin n → ℕ ↦ y i) νpi ν :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ν) i
    have hint_eq : ∫ y, X i y ∂νpi = ∫ k : ℕ, ((k : ℝ) ^ 2) ∂ν := by
      rw [← hmp.map_eq,
        integral_map (Measurable.aemeasurable .of_discrete)
          (Measurable.aestronglyMeasurable .of_discrete)]
    rw [hint_eq]
    have hsq := truncPoissonMeasure_integral_sq_le r hM1
    nlinarith [r.coe_nonneg]
  have hX_int : ∀ i : Fin n, Integrable (X i) νpi := fun i ↦
    Integrable.of_mem_Icc 0 ((M : ℝ) ^ 2) (hX_meas i) (hX_bdd i)
  have hint_sum : ∫ y, (∑ i : Fin n, X i y) ∂νpi = ∑ i : Fin n, ∫ y, X i y ∂νpi := by
    suffices ∀ s : Finset (Fin n),
        ∫ y, (∑ i ∈ s, X i y) ∂νpi = ∑ i ∈ s, ∫ y, X i y ∂νpi from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert b t hb ih =>
      simp_rw [Finset.sum_insert hb]
      have hst : Integrable (fun y ↦ ∑ i ∈ t, X i y) νpi := by
        clear ih hb
        induction t using Finset.induction_on with
        | empty => simp
        | insert d q hd ihq =>
          simp_rw [Finset.sum_insert hd]; exact (hX_int d).add ihq
      rw [integral_add (hX_int b) hst, ih]
  have hEsum_le : ∫ y, (∑ i : Fin n, X i y) ∂νpi ≤ (190 / 81 : ℝ) * c ^ 2 * (n : ℝ) := by
    rw [hint_sum]
    calc ∑ i : Fin n, ∫ y, X i y ∂νpi
      _ ≤ ∑ _i : Fin n, ((190 / 81 : ℝ) * c ^ 2) := Finset.sum_le_sum fun i _ ↦ hEX_le i
      _ = (190 / 81 : ℝ) * c ^ 2 * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsub_E : E ⊆ {y : Fin n → ℕ | (c ^ 2 / 2) * (n : ℝ) ≤
      (∑ i : Fin n, X i y) - ∫ y', (∑ i : Fin n, X i y') ∂νpi} := by
    intro y hy
    simp only [E, X, Set.mem_ofPred_eq] at hy ⊢
    nlinarith
  have hhoeff := hoeffding_inequality hX_indep hX_meas hX_bdd (t := c ^ 2 / 2) (by positivity)
  have hmono : νpi.real E ≤
      Real.exp (-2 * (n : ℝ) ^ 2 * (c ^ 2 / 2) ^ 2 /
        ∑ _i : Fin n, ((M : ℝ) ^ 2 - 0) ^ 2) :=
    (measureReal_mono hsub_E (measure_ne_top _ _)).trans hhoeff
  refine hmono.trans (Real.exp_le_exp.mpr ?_)
  have hden_eq : ∑ _i : Fin n, ((M : ℝ) ^ 2 - 0) ^ 2 = (n : ℝ) * (M : ℝ) ^ 4 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hden_eq]
  have hM4_le : (M : ℝ) ^ 4 ≤ 4096 * c ^ 4 * u ^ 4 := by
    calc (M : ℝ) ^ 4 ≤ (8 * c * u) ^ 4 := pow_le_pow_left₀ (by positivity) hM_le 4
      _ = 4096 * c ^ 4 * u ^ 4 := by ring
  have hden_pos : 0 < (n : ℝ) * (M : ℝ) ^ 4 := by positivity
  rw [div_le_iff₀ hden_pos]
  have hnum : -2 * (n : ℝ) ^ 2 * (c ^ 2 / 2) ^ 2 = -(1 / 2 : ℝ) * c ^ 4 * (n : ℝ) ^ 2 := by
    ring
  rw [hnum]
  have h_ineq : (1 / 8192 : ℝ) * u * ((n : ℝ) * (M : ℝ) ^ 4) ≤
      (1 / 2 : ℝ) * c ^ 4 * (n : ℝ) ^ 2 := by
    have hstep1 : (1 / 8192 : ℝ) * u * ((n : ℝ) * (M : ℝ) ^ 4) ≤
        (1 / 8192 : ℝ) * u * ((n : ℝ) * (4096 * c ^ 4 * u ^ 4)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hM4_le (le_of_lt hn_pos)) (by positivity)
    have hstep2 : (1 / 8192 : ℝ) * u * ((n : ℝ) * (4096 * c ^ 4 * u ^ 4)) =
        (1 / 2 : ℝ) * c ^ 4 * (n : ℝ) * u ^ 5 := by ring
    have hu5 : u ^ 5 ≤ u ^ 6 := by
      have : u ^ 6 = u ^ 5 * u := by ring
      have hu5nn : 0 ≤ u ^ 5 := pow_nonneg (le_of_lt hu_pos) 5
      nlinarith
    have hstep3 : (1 / 2 : ℝ) * c ^ 4 * (n : ℝ) * u ^ 5 ≤
        (1 / 2 : ℝ) * c ^ 4 * (n : ℝ) * u ^ 6 :=
      mul_le_mul_of_nonneg_left hu5 (by positivity)
    calc (1 / 8192 : ℝ) * u * ((n : ℝ) * (M : ℝ) ^ 4)
      _ ≤ (1 / 2 : ℝ) * c ^ 4 * (n : ℝ) * u ^ 5 := hstep2 ▸ hstep1
      _ ≤ (1 / 2 : ℝ) * c ^ 4 * (n : ℝ) * u ^ 6 := hstep3
      _ = (1 / 2 : ℝ) * c ^ 4 * (n : ℝ) ^ 2 := by rw [hu6_eq]; ring
  linarith

/-- General sum-of-squares exponential concentration for balls-and-bins:
for any `c ≥ 1`, there exist `c₁ > 0` and `N₀ ≥ 64` such that for all `n ≥ N₀` and any
`m ≤ (10 / 9) * c * n`, throwing `m` balls uniformly into `n` bins yields
`Pr[∑ X_k^2 ≥ 3 c^2 n] ≤ exp(-c₁ n^{1/6})`. -/
theorem balls_bins_sum_sq_whp_le {c : ℝ} (hc : 1 ≤ c) :
    ∃ (c₁ : ℝ), 0 < c₁ ∧ ∃ (N₀ : ℕ), 64 ≤ N₀ ∧ ∀ (n m : ℕ) (hn1 : 1 ≤ n), N₀ ≤ n →
      (m : ℝ) ≤ (10 / 9 : ℝ) * c * (n : ℝ) →
      ballsBinsProb m n hn1
        (fun ω ↦ 3 * c ^ 2 * (n : ℝ) ≤ ∑ i : Fin n, ((binCount ω i : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-c₁ * (n : ℝ) ^ (1 / 6 : ℝ)) := by
  let a : ℝ := 1 / 8192
  have ha : 0 < a := by positivity
  obtain ⟨N₁, hN₁⟩ := poly_sqrt_mul_exp_sixth_le
    (Real.exp 1 * Real.sqrt ((10 / 9 : ℝ) * c)) 3 a ha
  refine ⟨a / 2, by positivity, max N₁ 64, le_max_right _ _, ?_⟩
  intro n m h1n hn hm_le
  have hn64 : 64 ≤ n := le_trans (le_max_right _ _) hn
  have hnN1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hm0 : m = 0
  · subst hm0
    have hzero : ballsBinsProb 0 n h1n
        (fun ω ↦ 3 * c ^ 2 * (n : ℝ) ≤ ∑ i : Fin n, ((binCount ω i : ℕ) : ℝ) ^ 2) = 0 := by
      classical
      rw [ballsBinsProb_eq, ballsBinsPMF_eq_uniformOfFintype]
      let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
      have hemp : (Finset.univ.filter fun ω : Fin 0 → Fin n ↦
          3 * c ^ 2 * (n : ℝ) ≤ ∑ i : Fin n, ((binCount ω i : ℕ) : ℝ) ^ 2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ω hω
        have hle := (Finset.mem_filter.mp hω).2
        have hsum0 : ∑ i : Fin n, ((binCount ω i : ℕ) : ℝ) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have h0 : binCount ω i = 0 := by simp [binCount_eq_card]
          simp [h0]
        rw [hsum0] at hle
        have hpos : (0 : ℝ) < 3 * c ^ 2 * (n : ℝ) := by positivity
        linarith
      simp [hemp]
    rw [hzero]
    exact le_of_lt (Real.exp_pos _)
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let r : ℝ≥0 := ⟨(m : ℝ) / (n : ℝ), by positivity⟩
    have hr_le : (r : ℝ) ≤ (10 / 9 : ℝ) * c := by
      change (m : ℝ) / (n : ℝ) ≤ (10 / 9 : ℝ) * c
      rw [div_le_iff₀ hn_pos]; exact hm_le
    -- Apply Lemma 1 (`poisson_approximation`).
    have hpois := poisson_approximation hm1 h1n
      (fun y : Fin n → ℕ ↦ 3 * c ^ 2 * (n : ℝ) ≤ ∑ i : Fin n, ((y i : ℕ) : ℝ) ^ 2)
    have hballs_le : ballsBinsProb m n h1n
        (fun ω ↦ 3 * c ^ 2 * (n : ℝ) ≤ ∑ i : Fin n, ((binCount ω i : ℕ) : ℝ) ^ 2) ≤
        Real.exp 1 * Real.sqrt m *
          (poissonPiMeasure n r).real
            {y | 3 * c ^ 2 * (n : ℝ) ≤ ∑ i : Fin n, ((y i : ℕ) : ℝ) ^ 2} := by
      rw [ballsBinsProb_eq]; exact hpois
    -- Truncation threshold `M = ⌈2 e c n^{1/6}⌉ + 1`.
    set u : ℝ := (n : ℝ) ^ (1 / 6 : ℝ)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
    have hu_ge2 : (2 : ℝ) ≤ u := by
      have h6 : (2 : ℝ) ^ 6 ≤ u ^ 6 := by
        have hu6 : u ^ 6 = (n : ℝ) := by
          dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
        rw [hu6]; norm_num; exact_mod_cast hn64
      by_contra hnot; push Not at hnot
      have : u ^ 6 < (2 : ℝ) ^ 6 := pow_lt_pow_left₀ hnot (le_of_lt hu_pos) (by norm_num)
      linarith
    have hu6_eq : u ^ 6 = (n : ℝ) := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
    let M : ℕ := Nat.ceil (2 * Real.exp 1 * c * u) + 1
    have hM1 : 1 ≤ M := by omega
    have hM_ge : 2 * Real.exp 1 * c * u ≤ (M : ℝ) := by
      have h1 : 2 * Real.exp 1 * c * u ≤ (Nat.ceil (2 * Real.exp 1 * c * u) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (2 * Real.exp 1 * c * u) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast Nat.le_succ _
      linarith
    have hM_le : (M : ℝ) ≤ 8 * c * u := by
      have h1 : (Nat.ceil (2 * Real.exp 1 * c * u) : ℝ) < 2 * Real.exp 1 * c * u + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (M : ℝ) = (Nat.ceil (2 * Real.exp 1 * c * u) : ℝ) + 1 := by
        dsimp only [M]; push_cast; rfl
      have he := exp_one_le_27_div_8
      have hcu : 2 ≤ c * u := by nlinarith
      nlinarith
    have h2erM : 2 * Real.exp 1 * (r : ℝ) ≤ (M : ℝ) := by
      have hpos_ec : 0 ≤ 2 * Real.exp 1 * c := by positivity
      have h1 : 2 * Real.exp 1 * (r : ℝ) ≤ 2 * Real.exp 1 * ((10 / 9 : ℝ) * c) :=
        mul_le_mul_of_nonneg_left hr_le (by positivity)
      have h2 : 2 * Real.exp 1 * ((10 / 9 : ℝ) * c) ≤ 2 * Real.exp 1 * c * u := by
        have h10 : (10 / 9 : ℝ) ≤ u := by linarith
        nlinarith
      linarith
    -- Split `E ⊆ Z ∪ (E ∩ Zᶜ)`.
    let E : Set (Fin n → ℕ) :=
      {y | 3 * c ^ 2 * (n : ℝ) ≤ ∑ i : Fin n, ((y i : ℕ) : ℝ) ^ 2}
    let Z : Set (Fin n → ℕ) := {y | ∃ i : Fin n, M ≤ y i}
    let μ := poissonPiMeasure n r
    have hsplit_E : μ.real E ≤ μ.real Z + μ.real (E ∩ Zᶜ) := by
      have hsub : E ⊆ Z ∪ (E ∩ Zᶜ) := fun y hy ↦ by
        by_cases hyZ : y ∈ Z
        · exact Or.inl hyZ
        · exact Or.inr ⟨hy, hyZ⟩
      calc μ.real E ≤ μ.real (Z ∪ (E ∩ Zᶜ)) := measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ μ.real Z + μ.real (E ∩ Zᶜ) := measureReal_union_le _ _
    -- Bound `μ.real Z ≤ 2 * n * exp (-2 * u)`.
    have hZ_le : μ.real Z ≤ 2 * (n : ℝ) * Real.exp (-2 * u) := by
      have hZ_union : Z = ⋃ i : Fin n, {y : Fin n → ℕ | M ≤ y i} := by
        ext y; simp [Z]
      have hcoord : ∀ i : Fin n, μ.real {y : Fin n → ℕ | M ≤ y i} =
          (ProbabilityTheory.poissonMeasure r).real {k : ℕ | M ≤ k} := by
        intro i
        have hrect : {y : Fin n → ℕ | M ≤ y i} =
            Set.univ.pi (fun j : Fin n ↦ if j = i then {k : ℕ | M ≤ k} else Set.univ) := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
          constructor
          · intro h j; split_ifs with hj
            · subst hj; exact h
            · exact Set.mem_univ _
          · intro h; simpa using h i
        rw [measureReal_def, hrect, poissonPiMeasure_pi]
        rw [Finset.prod_eq_single i]
        · simp [measureReal_def]
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hZ_sum : μ.real Z ≤ ∑ i : Fin n, μ.real {y : Fin n → ℕ | M ≤ y i} := by
        rw [hZ_union]
        have hbi : (⋃ i : Fin n, {y : Fin n → ℕ | M ≤ y i}) =
            ⋃ i ∈ (Finset.univ : Finset (Fin n)), {y : Fin n → ℕ | M ≤ y i} := by simp
        rw [hbi]
        exact measureReal_biUnion_finset_le Finset.univ _
      have htail := poissonMeasure_tail_le r hM1 h2erM
      have hq_le : Real.exp 1 * (r : ℝ) / (M : ℝ) ≤ 1 / 2 := by
        have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
        rw [div_le_iff₀ hMpos]; linarith
      have hpow_le : (Real.exp 1 * (r : ℝ) / (M : ℝ)) ^ M ≤ Real.exp (-2 * u) := by
        have h1 : (Real.exp 1 * (r : ℝ) / (M : ℝ)) ^ M ≤ (1 / 2 : ℝ) ^ M :=
          pow_le_pow_left₀ (by positivity) hq_le M
        have h2 : (1 / 2 : ℝ) ^ M = Real.exp (-((M : ℝ) * Real.log 2)) := by
          rw [one_div, inv_pow, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        have h3 : 2 * u ≤ (M : ℝ) * Real.log 2 := by
          have he2 := two_le_exp_one
          have hlog := half_le_log_two
          have hM_lb : 4 * u ≤ (M : ℝ) := by nlinarith
          nlinarith
        rw [h2] at h1
        exact h1.trans (Real.exp_le_exp.mpr (by linarith))
      have hexp_r : Real.exp (-(r : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [r.coe_nonneg])
      have hsingle : (ProbabilityTheory.poissonMeasure r).real {k : ℕ | M ≤ k} ≤
          2 * Real.exp (-2 * u) := by
        calc (ProbabilityTheory.poissonMeasure r).real {k : ℕ | M ≤ k}
          _ ≤ 2 * Real.exp (-(r : ℝ)) * (Real.exp 1 * (r : ℝ) / (M : ℝ)) ^ M := htail
          _ ≤ 2 * 1 * Real.exp (-2 * u) := by
              have hnn1 : 0 ≤ (Real.exp 1 * (r : ℝ) / (M : ℝ)) ^ M := by positivity
              have hle1 : 2 * Real.exp (-(r : ℝ)) ≤ 2 * 1 := by linarith
              exact mul_le_mul hle1 hpow_le hnn1 (by positivity)
          _ = 2 * Real.exp (-2 * u) := by ring
      calc μ.real Z ≤ ∑ i : Fin n, μ.real {y : Fin n → ℕ | M ≤ y i} := hZ_sum
        _ = ∑ _i : Fin n, (ProbabilityTheory.poissonMeasure r).real {k : ℕ | M ≤ k} :=
            Finset.sum_congr rfl fun i _ ↦ hcoord i
        _ = (n : ℝ) * (ProbabilityTheory.poissonMeasure r).real {k : ℕ | M ≤ k} := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (2 * Real.exp (-2 * u)) :=
            mul_le_mul_of_nonneg_left hsingle (le_of_lt hn_pos)
        _ = 2 * (n : ℝ) * Real.exp (-2 * u) := by ring
    -- Bound `μ.real (E ∩ Zᶜ) ≤ exp (-a * u)` via Hoeffding on truncated Poisson product.
    have hEZc_le : μ.real (E ∩ Zᶜ) ≤ Real.exp (-a * u) :=
      poissonPiMeasure_sum_sq_inter_compl_le hc hn_pos hu_pos hu_ge2 hu6_eq hM1 hM_le hr_le
    -- Combine `μ.real E ≤ 3 * n * exp (-a * u)` and absorb `e * √m`.
    have hE_le : μ.real E ≤ 3 * (n : ℝ) * Real.exp (-a * u) := by
      have ha2 : a ≤ 2 := by dsimp only [a]; norm_num
      have hexp_cmp : Real.exp (-2 * u) ≤ Real.exp (-a * u) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_right ha2 (le_of_lt hu_pos)
        linarith only [hmul]
      have h1 : 2 * (n : ℝ) * Real.exp (-2 * u) ≤ 2 * (n : ℝ) * Real.exp (-a * u) :=
        mul_le_mul_of_nonneg_left hexp_cmp (by positivity)
      have h2 : Real.exp (-a * u) ≤ (n : ℝ) * Real.exp (-a * u) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1n
        have hmul := mul_le_mul_of_nonneg_right hn1 (le_of_lt (Real.exp_pos (-a * u)))
        linarith only [hmul]
      linarith only [hsplit_E, hZ_le, hEZc_le, h1, h2]
    have hsqrt_m : Real.sqrt (m : ℝ) ≤ Real.sqrt ((10 / 9 : ℝ) * c) * Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hm_le
    have hfinal : Real.exp 1 * Real.sqrt (m : ℝ) * μ.real E ≤
        (Real.exp 1 * Real.sqrt ((10 / 9 : ℝ) * c)) * Real.sqrt (n : ℝ) *
          (3 * (n : ℝ) * Real.exp (-a * u)) := by
      have h1 : Real.exp 1 * Real.sqrt (m : ℝ) ≤
          (Real.exp 1 * Real.sqrt ((10 / 9 : ℝ) * c)) * Real.sqrt (n : ℝ) :=
        calc Real.exp 1 * Real.sqrt (m : ℝ)
          _ ≤ Real.exp 1 * (Real.sqrt ((10 / 9 : ℝ) * c) * Real.sqrt (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt_m (le_of_lt (Real.exp_pos 1))
          _ = (Real.exp 1 * Real.sqrt ((10 / 9 : ℝ) * c)) * Real.sqrt (n : ℝ) :=
              (mul_assoc _ _ _).symm
      exact mul_le_mul h1 hE_le ENNReal.toReal_nonneg (by positivity)
    exact (hballs_le.trans hfinal).trans (hN₁ n hnN1)

/-- **Theorem 3 (`thm:balls-bins-squared`)**:
If `m ≤ c * n` balls (in particular `c * n` balls) are thrown uniformly at random into `n` bins
with `c > e`, then the sum of squared bin loads exceeds `3 * c^2 * n` with at most exponentially
small probability `exp(-c₁ * n^{1/6})`. -/
theorem balls_bins_sum_sq_whp {c : ℝ} (hc : Real.exp 1 < c) :
    ∃ (c₁ : ℝ), 0 < c₁ ∧ ∃ (N₀ : ℕ), 1 ≤ N₀ ∧ ∀ (n m : ℕ) (hn1 : 1 ≤ n), N₀ ≤ n →
      (m : ℝ) ≤ c * (n : ℝ) →
      ballsBinsProb m n hn1
        (fun ω ↦ 3 * c ^ 2 * (n : ℝ) ≤ ∑ i : Fin n, ((binCount ω i : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-c₁ * (n : ℝ) ^ (1 / 6 : ℝ)) := by
  have hc1 : 1 ≤ c := by linarith [two_le_exp_one]
  obtain ⟨c₁, hc₁, N₀, hN₀64, hbound⟩ := balls_bins_sum_sq_whp_le hc1
  refine ⟨c₁, hc₁, N₀, by omega, fun n m hn1 hn hm ↦ ?_⟩
  have hm' : (m : ℝ) ≤ (10 / 9 : ℝ) * c * (n : ℝ) := by nlinarith
  exact hbound n m hn1 hn hm'

/-- `(n - 1)`-bin specialization of Theorem 3 used in Lemma 5: for any `c ≥ 1`, throwing `m ≤ c * n`
balls into `n - 1` bins yields `∑ X_k^2 < 3 * c^2 * (n - 1)` with exponentially high probability
`1 - exp(-c₁ * (n - 1)^{1/6})`. -/
theorem balls_bins_pred_sum_sq_whp {c : ℝ} (hc : 1 ≤ c) :
    ∃ (c₁ : ℝ), 0 < c₁ ∧ ∃ (N₀ : ℕ), 10 ≤ N₀ ∧ ∀ (n m : ℕ) (hn2 : 2 ≤ n), N₀ ≤ n →
      (m : ℝ) ≤ c * (n : ℝ) →
      ballsBinsProb m (n - 1) (by omega)
        (fun ω ↦ 3 * c ^ 2 * ((n - 1 : ℕ) : ℝ) ≤
          ∑ i : Fin (n - 1), ((binCount ω i : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-c₁ * ((n - 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) := by
  obtain ⟨c₁, hc₁, N₀, hN₀64, hbound⟩ := balls_bins_sum_sq_whp_le hc
  refine ⟨c₁, hc₁, max (N₀ + 1) 10, le_max_right _ _, fun n m hn2 hn hm ↦ ?_⟩
  have hn10 : 10 ≤ n := le_trans (le_max_right _ _) hn
  have hnN0 : N₀ ≤ n - 1 := by have := le_trans (le_max_left _ _) hn; omega
  have hm' : (m : ℝ) ≤ (10 / 9 : ℝ) * c * ((n - 1 : ℕ) : ℝ) := by
    have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [hn_sub]
    have h10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
    nlinarith
  exact hbound (n - 1) m (by omega) hnN0 hm'

/-! ### Integer Majorization and Abel Summation -/

/-- Sum of the first `k` entries of `f : Fin n → ℕ`. -/
private def prefixSum {n : ℕ} (f : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), f i

private lemma prefixSum_zero {n : ℕ} (f : Fin n → ℕ) : prefixSum f 0 = 0 := by
  simp [prefixSum]

private lemma prefixSum_succ {n : ℕ} (f : Fin n → ℕ) {k : ℕ} (hk : k < n) :
    prefixSum f (k + 1) = prefixSum f k + f ⟨k, hk⟩ := by
  unfold prefixSum
  have hins : (Finset.univ.filter fun i : Fin n ↦ i.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n ↦ i.val < k) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnm : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by simp
  rw [hins, Finset.sum_insert hnm, add_comm]

private lemma prefixSum_self {n : ℕ} (f : Fin n → ℕ) :
    prefixSum f n = ∑ i : Fin n, f i := by
  unfold prefixSum
  have hall : (Finset.univ.filter fun i : Fin n ↦ i.val < n) = Finset.univ := by
    ext i; simp
  rw [hall]

/-- Integer majorization `a ≺ b` on `Fin n → ℕ`: equal totals and every top-`k` prefix sum of the
descending rearrangement of `a` is at most that of `b`. -/
def Majorizes {n : ℕ} (a b : Fin n → ℕ) : Prop :=
  (∑ i : Fin n, a i = ∑ i : Fin n, b i) ∧
  ∀ k ≤ n, prefixSum (a ∘ Tuple.sortDesc a) k ≤ prefixSum (b ∘ Tuple.sortDesc b) k

theorem majorizes_refl {n : ℕ} (a : Fin n → ℕ) : Majorizes a a :=
  ⟨rfl, fun _ _ ↦ le_rfl⟩

theorem majorizes_comp_perm_left {n : ℕ} {a b : Fin n → ℕ} (h : Majorizes a b)
    (σ : Equiv.Perm (Fin n)) : Majorizes (a ∘ σ) b := by
  refine ⟨?_, ?_⟩
  · simpa [Function.comp_apply] using (Equiv.sum_comp σ a).trans h.1
  · intro k hk
    rw [Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc]
    exact h.2 k hk

theorem majorizes_comp_perm_right {n : ℕ} {a b : Fin n → ℕ} (h : Majorizes a b)
    (σ : Equiv.Perm (Fin n)) : Majorizes a (b ∘ σ) := by
  refine ⟨?_, ?_⟩
  · simpa [Function.comp_apply] using h.1.trans (Equiv.sum_comp σ b).symm
  · intro k hk
    rw [Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc]
    exact h.2 k hk

/-- Abel-summation monotonicity of sum of squares under integer majorization:
`a ≺ b → ∑ a_i^2 ≤ ∑ b_i^2`. -/
theorem sum_sq_le_of_majorizes {n : ℕ} {a b : Fin n → ℕ} (h : Majorizes a b) :
    ∑ i : Fin n, (a i) ^ 2 ≤ ∑ i : Fin n, (b i) ^ 2 := by
  set a' := a ∘ Tuple.sortDesc a
  set b' := b ∘ Tuple.sortDesc b
  have ha_anti : Antitone a' := Tuple.antitone_sortDesc a
  have hb_anti : Antitone b' := Tuple.antitone_sortDesc b
  have hsum_a : ∑ i : Fin n, (a i) ^ 2 = ∑ i : Fin n, (a' i) ^ 2 :=
    (Equiv.sum_comp (Tuple.sortDesc a) (fun x ↦ (a x) ^ 2)).symm
  have hsum_b : ∑ i : Fin n, (b i) ^ 2 = ∑ i : Fin n, (b' i) ^ 2 :=
    (Equiv.sum_comp (Tuple.sortDesc b) (fun x ↦ (b x) ^ 2)).symm
  rw [hsum_a, hsum_b]
  -- Prove by induction on `k ≤ n`:
  -- `∑_{i < k} ((b' i)^2 - (a' i)^2) ≥ w_k * (S_b(k) - S_a(k))` (in `ℤ`), where
  -- `w_k = b'(k-1) + a'(k-1)` for `k ≥ 1` (and `0` for `k = 0`).
  suffices hind : ∀ k (hk : k ≤ n),
      (if hpos : 0 < k then
        (((b' ⟨k - 1, by omega⟩ : ℤ) + (a' ⟨k - 1, by omega⟩ : ℤ)) *
          ((prefixSum b' k : ℤ) - (prefixSum a' k : ℤ)))
       else 0) ≤
      ((prefixSum (fun i ↦ (b' i) ^ 2) k : ℤ) - (prefixSum (fun i ↦ (a' i) ^ 2) k : ℤ)) by
    have htop := hind n le_rfl
    have hSn : prefixSum b' n = prefixSum a' n := by
      rw [prefixSum_self, prefixSum_self]
      have h1 : ∑ i : Fin n, a' i = ∑ i : Fin n, a i := Equiv.sum_comp (Tuple.sortDesc a) a
      have h2 : ∑ i : Fin n, b' i = ∑ i : Fin n, b i := Equiv.sum_comp (Tuple.sortDesc b) b
      rw [h1, h2, h.1]
    simp only [hSn, sub_self, mul_zero, dite_eq_ite, ite_self, prefixSum_self] at htop
    omega
  intro k
  induction k with
  | zero =>
    intro _; simp [prefixSum_zero]
  | succ k ih =>
    intro hk
    have hk_lt : k < n := by omega
    have ih' := ih (by omega)
    simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    rw [prefixSum_succ (fun i ↦ (b' i) ^ 2) hk_lt, prefixSum_succ (fun i ↦ (a' i) ^ 2) hk_lt,
      prefixSum_succ b' hk_lt, prefixSum_succ a' hk_lt]
    push_cast
    cases k with
    | zero =>
      simp only [prefixSum_zero, Nat.cast_zero, zero_add]
      nlinarith
    | succ m =>
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at ih'
      have hDk : (0 : ℤ) ≤ (prefixSum b' (m + 1) : ℤ) - (prefixSum a' (m + 1) : ℤ) := by
        have hle : prefixSum a' (m + 1) ≤ prefixSum b' (m + 1) := h.2 (m + 1) (by omega)
        omega
      have hwa : a' ⟨m + 1, hk_lt⟩ ≤ a' ⟨m, by omega⟩ :=
        ha_anti (by simp [Fin.le_def])
      have hwb : b' ⟨m + 1, hk_lt⟩ ≤ b' ⟨m, by omega⟩ :=
        hb_anti (by simp [Fin.le_def])
      have hdw : (0 : ℤ) ≤ ((b' ⟨m, by omega⟩ : ℤ) + (a' ⟨m, by omega⟩ : ℤ)) -
          ((b' ⟨m + 1, hk_lt⟩ : ℤ) + (a' ⟨m + 1, hk_lt⟩ : ℤ)) := by omega
      nlinarith

/-! ### One-Step Integer Majorization Lemma -/

private lemma antitone_comp_sortDesc {n : ℕ} {f : Fin n → ℕ} (hf : Antitone f) :
    f ∘ Tuple.sortDesc f = f := by
  have hst : IsStable f (1 : Equiv.Perm (Fin n)) := by
    rw [Tuple.isStable_iff]
    intro i j _; simp
  have heq : (1 : Equiv.Perm (Fin n)) = Tuple.sortDesc f :=
    (Tuple.eq_sortDesc_iff (f := f) (σ := 1)).mpr ⟨hf, hst⟩
  rw [← heq]; rfl

/-- Updating index `ℓ` of an antitone `a*` by `+1` has descending rearrangement equal to updating
the leftmost tie `ℓ₀ ≤ ℓ` (with `a* ℓ₀ = a* ℓ`) by `+1`. -/
private lemma sortDesc_update_succ_of_antitone {n : ℕ} {a : Fin n → ℕ} (ha : Antitone a)
    (ℓ : Fin n) :
    ∃ ℓ₀ : Fin n, ℓ₀ ≤ ℓ ∧ (∀ i : Fin n, ℓ₀ ≤ i → i ≤ ℓ → a i = a ℓ) ∧
      (∀ i : Fin n, i < ℓ₀ → a ℓ < a i) ∧
      Function.update a ℓ (a ℓ + 1) ∘ Tuple.sortDesc (Function.update a ℓ (a ℓ + 1)) =
        Function.update a ℓ₀ (a ℓ₀ + 1) := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < n, a ⟨m, hm⟩ = a ℓ := ⟨ℓ.val, ℓ.isLt, rfl⟩
  let m₀ := Nat.find hex
  have hm₀_spec := Nat.find_spec hex
  have hm₀_lt : m₀ < n := hm₀_spec.1
  let ℓ₀ : Fin n := ⟨m₀, hm₀_lt⟩
  have hℓ₀_eq : a ℓ₀ = a ℓ := hm₀_spec.2
  have hℓ₀_le : ℓ₀ ≤ ℓ := Nat.find_min' hex ⟨ℓ.isLt, rfl⟩
  have hconst : ∀ i : Fin n, ℓ₀ ≤ i → i ≤ ℓ → a i = a ℓ := fun i h1 h2 ↦
    le_antisymm (hℓ₀_eq ▸ ha h1) (ha h2)
  have hstrict : ∀ i : Fin n, i < ℓ₀ → a ℓ < a i := by
    intro i hi
    have hge : a ℓ ≤ a i := ha (le_of_lt (lt_of_lt_of_le hi hℓ₀_le))
    have hne : a i ≠ a ℓ := fun heq ↦
      Nat.find_min hex hi ⟨i.isLt, heq⟩
    omega
  refine ⟨ℓ₀, hℓ₀_le, hconst, hstrict, ?_⟩
  let a' := Function.update a ℓ (a ℓ + 1)
  let σ : Equiv.Perm (Fin n) := Equiv.swap ℓ₀ ℓ
  have hcomp : a' ∘ σ = Function.update a ℓ₀ (a ℓ₀ + 1) := by
    funext i
    dsimp only [Function.comp_apply, a', σ]
    by_cases hi0 : i = ℓ₀
    · subst hi0; simp [Equiv.swap_apply_left, hℓ₀_eq]
    · by_cases hiℓ : i = ℓ
      · subst hiℓ
        rw [Equiv.swap_apply_right, Function.update_of_ne (Ne.symm hi0),
          Function.update_of_ne hi0, hℓ₀_eq]
      · rw [Equiv.swap_apply_of_ne_of_ne hi0 hiℓ, Function.update_of_ne hiℓ,
          Function.update_of_ne hi0]
  have hanti : Antitone (Function.update a ℓ₀ (a ℓ₀ + 1)) := by
    intro i j hij
    by_cases hi0 : i = ℓ₀
    · subst hi0
      by_cases hj0 : j = ℓ₀
      · subst hj0; exact le_rfl
      · rw [Function.update_self, Function.update_of_ne hj0]
        have hle := ha hij
        omega
    · rw [Function.update_of_ne hi0]
      by_cases hj0 : j = ℓ₀
      · subst hj0
        rw [Function.update_self, hℓ₀_eq]
        have hlt := hstrict i (lt_of_le_of_ne hij hi0)
        omega
      · rw [Function.update_of_ne hj0]
        exact ha hij
  have h1 := Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc (f := a') (σ := σ)
  rw [← h1, hcomp]
  exact antitone_comp_sortDesc hanti

private lemma prefixSum_update_succ {n : ℕ} (a : Fin n → ℕ) (ℓ₀ : Fin n) (k : ℕ) :
    prefixSum (Function.update a ℓ₀ (a ℓ₀ + 1)) k =
      prefixSum a k + if ℓ₀.val < k then 1 else 0 := by
  unfold prefixSum
  by_cases hmem : ℓ₀ ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k)
  · have hlt : ℓ₀.val < k := (Finset.mem_filter.mp hmem).2
    simp only [hlt, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem, Function.update_self]
    have hrest : ∑ i ∈ (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).erase ℓ₀,
        Function.update a ℓ₀ (a ℓ₀ + 1) i =
        ∑ i ∈ (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).erase ℓ₀, a i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest]; omega
  · have hnot : ¬ (ℓ₀.val < k) := fun hlt ↦ hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    simp only [hnot, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ ℓ₀ := fun heq ↦ hmem (heq ▸ hi)
    rw [Function.update_of_ne hne]

/-- Core integer-majorization step: if `a ≺ b` (both antitone) and `j ≤ ℓ`, then incrementing
`a` at `ℓ` and `b` at `j` preserves majorization (`a + e_ℓ ≺ b + e_j`). -/
private lemma majorizes_update_succ_of_le {n : ℕ} {a b : Fin n → ℕ}
    (ha : Antitone a) (hb : Antitone b) (hmaj : Majorizes a b)
    {j ℓ : Fin n} (hjl : j ≤ ℓ) :
    Majorizes (Function.update a ℓ (a ℓ + 1)) (Function.update b j (b j + 1)) := by
  obtain ⟨ℓ₀, hℓ₀_le, hconst_a, _, hsort_a⟩ := sortDesc_update_succ_of_antitone ha ℓ
  obtain ⟨j₀, hj₀_le, hconst_b, hstrict_b, hsort_b⟩ := sortDesc_update_succ_of_antitone hb j
  have hsum_a : ∑ i : Fin n, Function.update a ℓ (a ℓ + 1) i = (∑ i : Fin n, a i) + 1 := by
    rw [← prefixSum_self, prefixSum_update_succ, prefixSum_self]; simp [ℓ.isLt]
  have hsum_b : ∑ i : Fin n, Function.update b j (b j + 1) i = (∑ i : Fin n, b i) + 1 := by
    rw [← prefixSum_self, prefixSum_update_succ, prefixSum_self]; simp [j.isLt]
  refine ⟨by rw [hsum_a, hsum_b, hmaj.1], fun k hk ↦ ?_⟩
  rw [hsort_a, hsort_b, prefixSum_update_succ, prefixSum_update_succ]
  have hpref : ∀ m ≤ n, prefixSum a m ≤ prefixSum b m := fun m hm ↦ by
    have h := hmaj.2 m hm
    rwa [antitone_comp_sortDesc ha, antitone_comp_sortDesc hb] at h
  have hpk := hpref k hk
  by_cases h1 : ℓ₀.val < k
  · by_cases h2 : j₀.val < k
    · simp only [h1, h2, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte, add_zero]
      -- Need `prefixSum a k + 1 ≤ prefixSum b k`, i.e., `prefixSum a k < prefixSum b k`.
      by_contra hnot
      have heq : prefixSum a k = prefixSum b k := by omega
      have hkj0 : k ≤ j₀.val := by omega
      have hk1 : 1 ≤ k := by omega
      have hprev := hpref (k - 1) (by omega)
      have hsk_a := prefixSum_succ a (k := k - 1) (by omega)
      have hsk_b := prefixSum_succ b (k := k - 1) (by omega)
      rw [Nat.sub_add_cancel hk1] at hsk_a hsk_b
      have hba : b ⟨k - 1, by omega⟩ ≤ a ⟨k - 1, by omega⟩ := by omega
      have ha_km1 : a ⟨k - 1, by omega⟩ = a ℓ :=
        hconst_a ⟨k - 1, by omega⟩ (by simp only [Fin.le_def]; omega)
          (by simp only [Fin.le_def] at hj₀_le hjl ⊢; omega)
      -- For every `m` with `k ≤ m ≤ j₀`, `b m ≤ a m`, and strictly at `m = j₀`!
      have h_tail_lt : ∀ m (hm : m ≤ j₀.val), k ≤ m →
          prefixSum b (m + 1) < prefixSum a (m + 1) ∨
          (m < j₀.val ∧ prefixSum b (m + 1) ≤ prefixSum a (m + 1)) := by
        intro m
        induction m with
        | zero => intro _ hkm; omega
        | succ m ih =>
          intro hm hkm
          have hm_lt : m + 1 < n := by have := j₀.isLt; omega
          rw [prefixSum_succ b hm_lt, prefixSum_succ a hm_lt]
          have ha_eq : a ⟨m + 1, hm_lt⟩ = a ℓ :=
            hconst_a ⟨m + 1, hm_lt⟩ (by simp only [Fin.le_def]; omega)
              (by simp only [Fin.le_def] at hj₀_le hjl ⊢; omega)
          have hb_le : b ⟨m + 1, hm_lt⟩ ≤ b ⟨k - 1, by omega⟩ :=
            hb (by simp only [Fin.le_def]; omega)
          have hprev_le : prefixSum b (m + 1) ≤ prefixSum a (m + 1) := by
            rcases eq_or_lt_of_le hkm with heq_k | hlt_k
            · rw [← heq_k, heq]
            · rcases ih (by omega) (by omega) with hlt' | ⟨_, hle'⟩ <;> omega
          rcases eq_or_lt_of_le hm with heq_j0 | hlt_j0
          · left
            have hj0_eq : (⟨m + 1, hm_lt⟩ : Fin n) = j₀ := Fin.ext heq_j0
            have hbj0_eq : b j₀ = b j := hconst_b j₀ le_rfl hj₀_le
            have hstrict' : b j₀ < b ⟨k - 1, by omega⟩ := by
              rw [hbj0_eq]; exact hstrict_b ⟨k - 1, by omega⟩ (by simp only [Fin.lt_def]; omega)
            have hstrict'' : b ⟨m + 1, hm_lt⟩ < a ⟨m + 1, hm_lt⟩ := by
              rw [ha_eq, hj0_eq]; omega
            omega
          · right
            refine ⟨hlt_j0, by omega⟩
      have hcontra := h_tail_lt j₀.val le_rfl hkj0
      have hj0_ub := hpref (j₀.val + 1) (by have := j₀.isLt; omega)
      rcases hcontra with hlt | ⟨hlt_self, _⟩
      · omega
      · exact lt_irrefl _ hlt_self
  · simp only [h1, ↓reduceIte, add_zero]
    exact hpk.trans (Nat.le_add_right _ _)

private lemma sortDesc_last_of_zero {n : ℕ} (hn : 1 ≤ n) {b : Fin n → ℕ}
    (hb0 : b ⟨n - 1, by omega⟩ = 0) :
    Tuple.sortDesc b ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let σ := Tuple.sortDesc b
  let j := σ.symm last
  suffices hj : j = last by
    have : σ j = last := Equiv.apply_symm_apply σ last
    rwa [hj] at this
  by_contra hne
  have hj_lt : j < last := lt_of_le_of_ne (by simp only [Fin.le_def, last]; omega) hne
  let k := σ last
  have hbk_le : b k ≤ b last := by
    have h := Tuple.antitone_sortDesc b (le_of_lt hj_lt)
    simpa [k, j, σ] using h
  have hblast : b last = 0 := hb0
  have hbk0 : b k = b last := by omega
  have hst := (Tuple.isStable_iff b σ).mp (Tuple.isStable_sortDesc b) hbk0
  have hkl : k ≤ last := by simp only [Fin.le_def, last]; omega
  have hinv := hst.mp hkl
  have hinv_k : σ⁻¹ k = last := Equiv.symm_apply_apply σ last
  have hinv_last : σ⁻¹ last = j := rfl
  rw [hinv_k, hinv_last] at hinv
  exact not_le_of_gt hj_lt hinv

/-! ### Adaptive Forbidden-Bin Counter Process and Stochastic Domination -/

/-- Pad an `(n - 1)`-bin count vector with a zero bin at index `n - 1`. -/
def padZero {n : ℕ} (x : Fin (n - 1) → ℕ) : Fin n → ℕ :=
  fun i ↦ if h : i.val < n - 1 then x ⟨i.val, h⟩ else 0

theorem padZero_last {n : ℕ} (hn : 2 ≤ n) (x : Fin (n - 1) → ℕ) :
    padZero x ⟨n - 1, by omega⟩ = 0 := by
  simp [padZero]

theorem padZero_sum_sq {n : ℕ} (hn : 2 ≤ n) (x : Fin (n - 1) → ℕ) :
    ∑ i : Fin n, (padZero x i) ^ 2 = ∑ i : Fin (n - 1), (x i) ^ 2 := by
  have hsplit : ∑ i : Fin n, (padZero x i) ^ 2 =
      (∑ i ∈ Finset.univ.erase ⟨n - 1, by omega⟩, (padZero x i) ^ 2) +
        (padZero x ⟨n - 1, by omega⟩) ^ 2 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
  rw [hsplit, padZero_last hn, zero_pow (by norm_num), add_zero]
  refine Finset.sum_bij (fun i _ ↦ (⟨i.val, by
      have hi : i ≠ ⟨n - 1, by omega⟩ := Finset.ne_of_mem_erase ‹_›
      have : i.val ≠ n - 1 := fun hv ↦ hi (Fin.ext hv)
      omega⟩ : Fin (n - 1))) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j _
    refine ⟨⟨j.val, by omega⟩,
      Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩, by ext; rfl⟩
  · intro i hi
    have hne : i.val ≠ n - 1 := fun hv ↦ Finset.ne_of_mem_erase hi (Fin.ext hv)
    have hlt : i.val < n - 1 := by omega
    simp [padZero, hlt]

/-- Counter evolution over `m` steps given an adaptive forbidden-bin injection `hit` and an adaptive
post-step label permutation `perm`. -/
def adaptiveCount {n : ℕ} : (m : ℕ) →
    (hit : ∀ t < m, (Fin t → Fin (n - 1)) → Fin (n - 1) ↪ Fin n) →
    (perm : ∀ t < m, (Fin (t + 1) → Fin (n - 1)) → Equiv.Perm (Fin n)) →
    (Fin m → Fin (n - 1)) → Fin n → ℕ
  | 0, _, _, _ => 0
  | m + 1, hit, perm, ω =>
      let prev := adaptiveCount m
        (fun t ht ↦ hit t (by omega))
        (fun t ht ↦ perm t (by omega))
        (fun k ↦ ω ⟨k.val, by omega⟩)
      let x := hit m (Nat.lt_succ_self m) (fun k ↦ ω ⟨k.val, by omega⟩) (ω ⟨m, Nat.lt_succ_self m⟩)
      (Function.update prev x (prev x + 1)) ∘ perm m (Nat.lt_succ_self m) ω

theorem adaptiveCount_zero {n : ℕ}
    (hit : ∀ t < 0, (Fin t → Fin (n - 1)) → Fin (n - 1) ↪ Fin n)
    (perm : ∀ t < 0, (Fin (t + 1) → Fin (n - 1)) → Equiv.Perm (Fin n))
    (ω : Fin 0 → Fin (n - 1)) :
    adaptiveCount 0 hit perm ω = 0 := by rfl

theorem adaptiveCount_succ {n m : ℕ}
    (hit : ∀ t < m + 1, (Fin t → Fin (n - 1)) → Fin (n - 1) ↪ Fin n)
    (perm : ∀ t < m + 1, (Fin (t + 1) → Fin (n - 1)) → Equiv.Perm (Fin n))
    (ω : Fin (m + 1) → Fin (n - 1)) :
    adaptiveCount (m + 1) hit perm ω =
      (Function.update
        (adaptiveCount m (fun t ht ↦ hit t (by omega)) (fun t ht ↦ perm t (by omega))
          (fun k ↦ ω ⟨k.val, by omega⟩))
        (hit m (Nat.lt_succ_self m) (fun k ↦ ω ⟨k.val, by omega⟩) (ω ⟨m, Nat.lt_succ_self m⟩))
        (adaptiveCount m (fun t ht ↦ hit t (by omega)) (fun t ht ↦ perm t (by omega))
          (fun k ↦ ω ⟨k.val, by omega⟩)
          (hit m (Nat.lt_succ_self m) (fun k ↦ ω ⟨k.val, by omega⟩)
            (ω ⟨m, Nat.lt_succ_self m⟩)) + 1)) ∘
        perm m (Nat.lt_succ_self m) ω := by rfl

private lemma one_step_majorizing_equiv {n : ℕ} (hn : 2 ≤ n) {a b : Fin n → ℕ}
    (hmaj : Majorizes a b) (hb0 : b ⟨n - 1, by omega⟩ = 0)
    (hit : Fin (n - 1) ↪ Fin n) :
    ∃ φ : Fin (n - 1) ≃ Fin (n - 1), ∀ r : Fin (n - 1),
      Majorizes (Function.update a (hit r) (a (hit r) + 1))
        (Function.update b ⟨(φ r).val, by omega⟩ (b ⟨(φ r).val, by omega⟩ + 1)) := by
  classical
  let σa := Tuple.sortDesc a
  let σb := Tuple.sortDesc b
  -- Find the unique rank `r_forbid : Fin n` missed by `σa.symm ∘ hit`.
  let f : Fin (n - 1) ↪ Fin n := hit.trans σa.symm.toEmbedding
  have hmiss : ∃ rf : Fin n, ∀ r : Fin (n - 1), f r ≠ rf := by
    by_contra hall; push Not at hall
    have hsurj : Finset.univ ⊆ Finset.univ.image f := by
      intro x _; rcases hall x with ⟨r, hr⟩
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩
    have hcard : n ≤ n - 1 := by
      calc n = (Finset.univ : Finset (Fin n)).card := by simp
        _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsurj
        _ ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_image_le
        _ = n - 1 := by simp
    omega
  obtain ⟨rf, hrf⟩ := hmiss
  -- Order-preserving skip bijection `Fin (n - 1) ≃ {x : Fin n // x ≠ rf}`.
  let skip : Fin (n - 1) → Fin n := fun j ↦
    if h : j.val < rf.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
  let unskip : (x : Fin n) → x ≠ rf → Fin (n - 1) := fun x hne ↦
    if h : x.val < rf.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by
      have : x.val ≠ rf.val := fun hv ↦ hne (Fin.ext hv); omega⟩
  have hskip_unskip : ∀ x (hne : x ≠ rf), skip (unskip x hne) = x := by
    intro x hne
    dsimp only [skip, unskip]
    have hval : x.val ≠ rf.val := fun hv ↦ hne (Fin.ext hv)
    by_cases h : x.val < rf.val
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hnot : ¬ (x.val - 1 < rf.val) := by omega
      simp only [hnot, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)
  have hunskip_le : ∀ x (hne : x ≠ rf), (unskip x hne).val ≤ x.val := by
    intro x hne; dsimp only [unskip]; split_ifs <;> dsimp <;> omega
  -- `rankMap : Fin (n - 1) ≃ Fin (n - 1)` mapping `r ↦ unskip (f r)`.
  have hrankMap_inj : Function.Injective (fun r : Fin (n - 1) ↦ unskip (f r) (hrf r)) := by
    intro r₁ r₂ heq
    have h1 := congrArg skip heq
    dsimp only at h1
    rw [hskip_unskip _ (hrf r₁), hskip_unskip _ (hrf r₂)] at h1
    exact f.injective h1
  let rankEquiv : Fin (n - 1) ≃ Fin (n - 1) :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hrankMap_inj)
  -- `bEquiv : Fin (n - 1) ≃ Fin (n - 1)` restricting `σb` to the first `n - 1` positions.
  have hσb_last : σb ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := sortDesc_last_of_zero (by omega) hb0
  have hσb_lt : ∀ j : Fin (n - 1), (σb ⟨j.val, by omega⟩).val < n - 1 := by
    intro j
    have hne : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have hne' : σb ⟨j.val, by omega⟩ ≠ ⟨n - 1, by omega⟩ := by
      rw [← hσb_last]; exact σb.injective.ne hne
    have : (σb ⟨j.val, by omega⟩).val ≠ n - 1 := fun hv ↦ hne' (Fin.ext hv)
    omega
  have hbMap_inj : Function.Injective
      (fun j : Fin (n - 1) ↦ (⟨(σb ⟨j.val, by omega⟩).val, hσb_lt j⟩ : Fin (n - 1))) := by
    intro j₁ j₂ heq
    have hv : (σb ⟨j₁.val, by omega⟩).val = (σb ⟨j₂.val, by omega⟩).val := by
      simpa using congrArg Fin.val heq
    have h1 : σb ⟨j₁.val, by omega⟩ = σb ⟨j₂.val, by omega⟩ := Fin.ext hv
    exact Fin.ext (by simpa using congrArg Fin.val (σb.injective h1))
  let bEquiv : Fin (n - 1) ≃ Fin (n - 1) :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hbMap_inj)
  refine ⟨rankEquiv.trans bEquiv, fun r ↦ ?_⟩
  let ℓ : Fin n := f r
  let j : Fin n := ⟨(rankEquiv r).val, by omega⟩
  have hjl : j ≤ ℓ := by
    simp only [Fin.le_def, j, rankEquiv, Equiv.ofBijective_apply]
    exact hunskip_le (f r) (hrf r)
  have hmaj_sorted : Majorizes (a ∘ σa) (b ∘ σb) :=
    majorizes_comp_perm_right (majorizes_comp_perm_left hmaj σa) σb
  have hstep := majorizes_update_succ_of_le (Tuple.antitone_sortDesc a) (Tuple.antitone_sortDesc b)
    hmaj_sorted hjl
  -- Relate `update (a ∘ σa) ℓ` to `(update a (hit r)) ∘ σa`, and similarly for `b`.
  have ha_eq : Function.update (a ∘ σa) ℓ ((a ∘ σa) ℓ + 1) =
      Function.update a (hit r) (a (hit r) + 1) ∘ σa := by
    have hσa_ℓ : σa ℓ = hit r := by simp [ℓ, f]
    funext i; dsimp only [Function.comp_apply]
    by_cases hi : i = ℓ
    · subst hi; simp [hσa_ℓ]
    · have hne : σa i ≠ hit r := fun h ↦ hi (σa.injective (h.trans hσa_ℓ.symm))
      rw [Function.update_of_ne hi, Function.update_of_ne hne]; rfl
  have hb_eq : Function.update (b ∘ σb) j ((b ∘ σb) j + 1) =
      Function.update b ⟨((rankEquiv.trans bEquiv) r).val, by omega⟩
        (b ⟨((rankEquiv.trans bEquiv) r).val, by omega⟩ + 1) ∘ σb := by
    have hσb_j : σb j = ⟨((rankEquiv.trans bEquiv) r).val, by omega⟩ := by
      apply Fin.ext; simp [j, bEquiv]
    funext i; dsimp only [Function.comp_apply]
    by_cases hi : i = j
    · subst hi; rw [Function.update_self, hσb_j, Function.update_self]
    · have hne : σb i ≠ ⟨((rankEquiv.trans bEquiv) r).val, by omega⟩ := fun h ↦
        hi (σb.injective (h.trans hσb_j.symm))
      rw [Function.update_of_ne hi, Function.update_of_ne hne]; rfl
  rw [ha_eq, hb_eq] at hstep
  have hstep' := majorizes_comp_perm_right (majorizes_comp_perm_left hstep σa.symm) σb.symm
  have hcancel_a : (Function.update a (hit r) (a (hit r) + 1) ∘ σa) ∘ σa.symm =
      Function.update a (hit r) (a (hit r) + 1) := by
    funext i; simp
  have hcancel_b : (Function.update b ⟨((rankEquiv.trans bEquiv) r).val, by omega⟩
      (b ⟨((rankEquiv.trans bEquiv) r).val, by omega⟩ + 1) ∘ σb) ∘ σb.symm =
      Function.update b ⟨((rankEquiv.trans bEquiv) r).val, by omega⟩
        (b ⟨((rankEquiv.trans bEquiv) r).val, by omega⟩ + 1) := by
    funext i; simp
  rwa [hcancel_a, hcancel_b] at hstep'

private lemma binCount_snoc {m k : ℕ} (η : Fin (m + 1) → Fin k) :
    binCount η =
      Function.update (binCount (fun j : Fin m ↦ η ⟨j.val, by omega⟩))
        (η ⟨m, Nat.lt_succ_self m⟩)
        (binCount (fun j : Fin m ↦ η ⟨j.val, by omega⟩) (η ⟨m, Nat.lt_succ_self m⟩) + 1) := by
  funext i
  rw [binCount_eq_card]
  by_cases hi : i = η ⟨m, Nat.lt_succ_self m⟩
  · subst hi
    rw [Function.update_self, binCount_eq_card]
    have hmem : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∈
        Finset.univ.filter (fun j : Fin (m + 1) ↦ η j = η ⟨m, Nat.lt_succ_self m⟩) := by simp
    rw [← Finset.card_erase_add_one hmem]
    congr 1
    refine Finset.card_bij (fun j hj ↦ (⟨j.val, by
        have hne : j ≠ ⟨m, Nat.lt_succ_self m⟩ := Finset.ne_of_mem_erase hj
        have : j.val ≠ m := fun hv ↦ hne (Fin.ext hv); omega⟩ : Fin m)) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_erase, Finset.mem_filter] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2.2⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr
        ⟨by simp [Fin.ext_iff]; omega,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩⟩, by ext; rfl⟩
  · rw [Function.update_of_ne hi, binCount_eq_card]
    refine Finset.card_bij (fun j hj ↦ (⟨j.val, by
        have hval : η j = i := (Finset.mem_filter.mp hj).2
        have hne : j ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h ↦ hi (hval ▸ h ▸ rfl)
        have : j.val ≠ m := fun hv ↦ hne (Fin.ext hv); omega⟩ : Fin m)) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, by ext; rfl⟩

/-- Inductive construction of a measure-preserving bijection coupling any adaptive forbidden-bin
+ label-exchange counter process to uniform balls-and-bins into `n - 1` bins via majorization. -/
private lemma exists_majorizing_bijection {n : ℕ} (hn : 2 ≤ n) :
    ∀ (m : ℕ)
      (hit : ∀ t < m, (Fin t → Fin (n - 1)) → Fin (n - 1) ↪ Fin n)
      (perm : ∀ t < m, (Fin (t + 1) → Fin (n - 1)) → Equiv.Perm (Fin n)),
      ∃ Φ : (Fin m → Fin (n - 1)) ≃ (Fin m → Fin (n - 1)),
        ∀ ω : Fin m → Fin (n - 1),
          Majorizes (adaptiveCount m hit perm ω) (padZero (binCount (Φ ω))) := by
  intro m
  induction m with
  | zero =>
    intro hit perm
    refine ⟨Equiv.refl _, fun ω ↦ ?_⟩
    simp only [Equiv.refl_apply]
    have h0 : padZero (binCount ω) = 0 := by
      funext i; unfold padZero; split_ifs
      · simp [binCount_eq_card]
      · rfl
    rw [h0]; exact majorizes_refl 0
  | succ m ih =>
    intro hit perm
    let hit' := fun t (ht : t < m) ↦ hit t (by omega)
    let perm' := fun t (ht : t < m) ↦ perm t (by omega)
    obtain ⟨Φ_pre, hΦ_pre⟩ := ih hit' perm'
    have hstep : ∀ ω_pre : Fin m → Fin (n - 1),
        ∃ φ : Fin (n - 1) ≃ Fin (n - 1), ∀ r : Fin (n - 1),
          Majorizes
            (Function.update (adaptiveCount m hit' perm' ω_pre)
              (hit m (Nat.lt_succ_self m) ω_pre r)
              (adaptiveCount m hit' perm' ω_pre (hit m (Nat.lt_succ_self m) ω_pre r) + 1))
            (Function.update (padZero (binCount (Φ_pre ω_pre)))
              ⟨(φ r).val, by omega⟩
              (padZero (binCount (Φ_pre ω_pre)) ⟨(φ r).val, by omega⟩ + 1)) :=
      fun ω_pre ↦ one_step_majorizing_equiv hn (hΦ_pre ω_pre) (padZero_last hn _)
        (hit m (Nat.lt_succ_self m) ω_pre)
    choose φ hφ using hstep
    let split : (Fin (m + 1) → Fin (n - 1)) ≃ (Fin m → Fin (n - 1)) × Fin (n - 1) :=
      { toFun := fun ω ↦ (fun k ↦ ω ⟨k.val, by omega⟩, ω ⟨m, Nat.lt_succ_self m⟩)
        invFun := fun p k ↦ if hk : k.val < m then p.1 ⟨k.val, hk⟩ else p.2
        left_inv := fun ω ↦ by
          funext k; by_cases hk : k.val < m
          · simp [hk]
          · simp only [hk, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
        right_inv := fun ⟨p₁, p₂⟩ ↦ by
          ext k
          · simp [k.isLt]
          · simp }
    let fiberEquiv : ((Fin m → Fin (n - 1)) × Fin (n - 1)) ≃
        ((Fin m → Fin (n - 1)) × Fin (n - 1)) :=
      { toFun := fun p ↦ (Φ_pre p.1, φ p.1 p.2)
        invFun := fun q ↦ (Φ_pre.symm q.1, (φ (Φ_pre.symm q.1)).symm q.2)
        left_inv := fun ⟨p₁, p₂⟩ ↦ by simp
        right_inv := fun ⟨q₁, q₂⟩ ↦ by simp }
    let Φ := (split.trans fiberEquiv).trans split.symm
    refine ⟨Φ, fun ω ↦ ?_⟩
    let ω_pre : Fin m → Fin (n - 1) := fun k ↦ ω ⟨k.val, by omega⟩
    let r : Fin (n - 1) := ω ⟨m, Nat.lt_succ_self m⟩
    have hΦ_pre_eq : (fun k : Fin m ↦ Φ ω ⟨k.val, by omega⟩) = Φ_pre ω_pre := by
      funext k; simp [Φ, split, fiberEquiv, ω_pre, k.isLt]
    have hΦ_last : Φ ω ⟨m, Nat.lt_succ_self m⟩ = φ ω_pre r := by
      simp [Φ, split, fiberEquiv, ω_pre, r]
    have hpad_upd : padZero (binCount (Φ ω)) =
        Function.update (padZero (binCount (Φ_pre ω_pre)))
          ⟨(φ ω_pre r).val, by omega⟩
          (padZero (binCount (Φ_pre ω_pre)) ⟨(φ ω_pre r).val, by omega⟩ + 1) := by
      funext i
      rw [binCount_snoc (Φ ω), hΦ_pre_eq, hΦ_last]
      by_cases hi : i = ⟨(φ ω_pre r).val, by omega⟩
      · subst hi
        have hlt : (φ ω_pre r).val < n - 1 := (φ ω_pre r).isLt
        simp [padZero, hlt]
      · rw [Function.update_of_ne hi]
        unfold padZero
        split_ifs with hlt
        · have hne : (⟨i.val, hlt⟩ : Fin (n - 1)) ≠ φ ω_pre r := fun h ↦
            hi (Fin.ext (by simpa using congrArg Fin.val h))
          rw [Function.update_of_ne hne]
        · rfl
    rw [hpad_upd]
    exact majorizes_comp_perm_left (hφ ω_pre r) (perm m (Nat.lt_succ_self m) ω)

/-- **Stochastic Domination (`main.tex:675-688`)**:
For any adaptive forbidden-bin + bin-label-exchange counter process on `n ≥ 2` items over `m` steps
and any threshold `κ : ℕ`, the probability that `∑ C_i^2 ≥ κ` is at most the probability that
throwing `m` balls uniformly at random into `n - 1` bins yields `∑ X_i^2 ≥ κ`. -/
theorem adaptive_forbidden_bin_stoch_dom {n m : ℕ} (hn : 2 ≤ n)
    (hit : ∀ t < m, (Fin t → Fin (n - 1)) → Fin (n - 1) ↪ Fin n)
    (perm : ∀ t < m, (Fin (t + 1) → Fin (n - 1)) → Equiv.Perm (Fin n))
    (κ : ℕ) :
    swapProb n m hn (fun ω ↦ κ ≤ ∑ i : Fin n, (adaptiveCount m hit perm ω i) ^ 2) ≤
      ballsBinsProb m (n - 1) (by omega)
        (fun η ↦ κ ≤ ∑ i : Fin (n - 1), (binCount η i) ^ 2) := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_majorizing_bijection hn m hit perm
  rw [swapProb_eq_card_div, ballsBinsProb_eq, ballsBinsPMF_eq_uniformOfFintype]
  let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcard_dom : (Fintype.card (Fin m → Fin (n - 1)) : ℝ) = ((n - 1 : ℕ) : ℝ) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  rw [hcard_dom]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hcard_le : (Finset.univ.filter fun ω : Fin m → Fin (n - 1) ↦
        κ ≤ ∑ i : Fin n, (adaptiveCount m hit perm ω i) ^ 2).card ≤
      (Finset.univ.filter fun η : Fin m → Fin (n - 1) ↦
        κ ≤ ∑ i : Fin (n - 1), (binCount η i) ^ 2).card := by
    refine Finset.card_le_card_of_injOn Φ ?_ (fun _ _ _ _ h ↦ Φ.injective h)
    intro ω hω
    have hκ : κ ≤ ∑ i : Fin n, (adaptiveCount m hit perm ω i) ^ 2 :=
      (Finset.mem_filter.mp hω).2
    have hsq := sum_sq_le_of_majorizes (hΦ ω)
    rw [padZero_sum_sq hn] at hsq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hκ.trans hsq⟩
  simp only [Set.mem_ofPred_eq]
  convert (Nat.cast_le (α := ℝ)).mpr hcard_le

end Papers.arxiv_1805_03350
