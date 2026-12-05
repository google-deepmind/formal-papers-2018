module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Paredes, L. Duenas-Osorio, K. S. Meel,
   M. Y. Vardi, "Principled Network Reliability Approximation: A Counting-Based Approach",
   arXiv:1806.00917, https://arxiv.org/abs/1806.00917, DOI:
   https://doi.org/10.1016/j.ress.2019.04.025. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Finset.Median
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_1806_00917.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample Complexity of Median-of-Means PAC Estimation

Formalization of the Appendix (Lemmas 4 and 5 and Theorem 6, `main.tex:776-858`) together with
the Section 1 Bernoulli relative-variance calculation (`main.tex:222`) and Section 3.2 Bounded
Relative Variance (BRV) specialization (`main.tex:397`) of Paredes, Duenas-Osorio, Meel, and
Vardi (`arXiv:1806.00917`):

* **Lemma 4 (`lemma:meanvar`, `main.tex:779-805`)**: `sampleMean_integral_eq` and
  `sampleMean_variance_eq` ($\sigma_{Y_n}^2 = \frac{1}{n} \sigma_Y^2$).
* **Lemma 5 (`lemma:boost_confidence`, `main.tex:807-820`)**: `hasLaw_sum_bernoulli` and
  `prob_sum_bernoulli_le_half`
  ($\Pr(X_r \le r/2) = \sum_{i=0}^{\lfloor r/2 \rfloor} \binom{r}{i} s^i (1 - s)^{r - i}$).
* **Theorem 6 (`theom:markov`, `main.tex:823-855`)**:
  - `binomial_lower_half_le`: $\sum_{i=0}^{\lfloor r/2 \rfloor} \binom{r}{i} s^i (1 - s)^{r - i}
    \le (4s - 4s^2)^{r / 2}$ for $s \in [1/2, 1]$.
  - `medianOfMeans_pac_general` and `medianOfMeans_pac_three_quarters`: median-of-means
    $(\epsilon, \delta)$-PAC estimator on any probability space carrying an i.i.d. sample array,
    using `Cslib.median` (`CslibFrontier.Foundations.Data.Finset.Median`).
  - `exists_pac_estimator_sample_complexity`: product-space construction from any single
    random variable $Y \in L^2(\mu)$ with $\mu_Y > 0$, with explicit sample-size bound
    $N = O(\frac{\sigma_Y^2}{\mu_Y^2} \epsilon^{-2} \log(1/\delta))$.
  - Section 1 Bernoulli/CMC relative variance (`bernoulli_relative_variance`) and Section 3.2
    BRV sample-size specialization (`brv_block_size_le`).
-/

public section

namespace Papers.arxiv_1806_00917

open MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal

/-! ### 1. Lemma 4: Mean and Variance of the Sample Mean (`lemma:meanvar`) -/

section SampleMean

/-- Empirical mean $Y_n = \frac{1}{n} \sum_{i=1}^n Y_i$ of `n` random variables
(`lemma:meanvar`, `main.tex:783`). -/
noncomputable def sampleMean {Ω : Type*} (n : ℕ) (Y : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω

/-- Evaluation formula for `sampleMean`. -/
theorem sampleMean_apply {Ω : Type*} (n : ℕ) (Y : Fin n → Ω → ℝ) (ω : Ω) :
    sampleMean n Y ω = (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω := by
  rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `sampleMean n Y` is in `L²(μ)` when each coordinate `Y i` is identically distributed with
`Y₀ ∈ L²(μ)`. -/
theorem sampleMean_memLp {μ : Measure Ω}
    {n : ℕ} {Y : Fin n → Ω → ℝ} {Y₀ : Ω → ℝ}
    (hY₀ : MemLp Y₀ 2 μ) (hident : ∀ i, IdentDistrib (Y i) Y₀ μ μ) :
    MemLp (sampleMean n Y) 2 μ := by
  have hmem : ∀ i : Fin n, MemLp (Y i) 2 μ := fun i ↦ (hident i).memLp_iff.mpr hY₀
  have hsum : MemLp (fun ω ↦ ∑ i : Fin n, Y i ω) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ hmem i
  exact hsum.const_mul (n : ℝ)⁻¹

/-- `sampleMean n Y` has expectation $\mu_{Y_n} = \mu_Y$ (`main.tex:793`). -/
theorem sampleMean_integral_eq {μ : Measure Ω}
    {n : ℕ} (hn : 0 < n) {Y : Fin n → Ω → ℝ} {Y₀ : Ω → ℝ}
    (hY₀ : Integrable Y₀ μ) (hident : ∀ i, IdentDistrib (Y i) Y₀ μ μ) :
    μ[sampleMean n Y] = μ[Y₀] := by
  have hint : ∀ i : Fin n, Integrable (Y i) μ := fun i ↦ (hident i).integrable_iff.mpr hY₀
  have hfn : sampleMean n Y = fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω := rfl
  rw [hfn, integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
  have heq : ∀ i : Fin n, μ[Y i] = μ[Y₀] := fun i ↦ (hident i).integral_eq
  simp_rw [heq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp

/-- **Lemma 4 (`lemma:meanvar`, `main.tex:779-805`)**: for `n > 0` i.i.d. copies $Y_1, \dots, Y_n$
of $Y_0 \in L^2(\mu)$, the sample mean $Y_n = \frac{1}{n} \sum_{i=1}^n Y_i$ satisfies
$\sigma_{Y_n}^2 = \frac{1}{n} \sigma_{Y_0}^2$. -/
theorem sampleMean_variance_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {Y : Fin n → Ω → ℝ} {Y₀ : Ω → ℝ}
    (hY₀ : MemLp Y₀ 2 μ) (hindep : iIndepFun Y μ)
    (hident : ∀ i, IdentDistrib (Y i) Y₀ μ μ) :
    Var[sampleMean n Y; μ] = Var[Y₀; μ] / (n : ℝ) := by
  have hmem : ∀ i : Fin n, MemLp (Y i) 2 μ := fun i ↦ (hident i).memLp_iff.mpr hY₀
  have hfn : sampleMean n Y = fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω := rfl
  rw [hfn, variance_const_mul, variance_fun_sum hmem]
  have hdiag :
      ∀ i : Fin n, (∑ j : Fin n, cov[Y i, Y j; μ]) = Var[Y₀; μ] := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [covariance_self (hmem i).aestronglyMeasurable.aemeasurable, (hident i).variance_eq]
    · intro j _ hji
      exact (hindep.indepFun hji.symm).covariance_eq_zero (hmem i) (hmem j)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hdiag]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp

/-- Chebyshev relative-error bound for `sampleMean` (`main.tex:831-842`): for positive mean
$\mu_Y > 0$, $\epsilon > 0$, and $n > 0$,
$\Pr(|Y_n - \mu_Y| / \mu_Y \ge \epsilon) \le \sigma_Y^2 / (n \epsilon^2 \mu_Y^2)$. -/
theorem sampleMean_chebyshev_rel_err {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {Y : Fin n → Ω → ℝ} {Y₀ : Ω → ℝ}
    (hY₀ : MemLp Y₀ 2 μ) (hmean : 0 < μ[Y₀])
    (hindep : iIndepFun Y μ) (hident : ∀ i, IdentDistrib (Y i) Y₀ μ μ)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |sampleMean n Y ω - μ[Y₀]| / μ[Y₀]} ≤
      Var[Y₀; μ] / ((n : ℝ) * ε ^ 2 * μ[Y₀] ^ 2) := by
  have hmem := sampleMean_memLp hY₀ hident
  have hint := sampleMean_integral_eq hn (hY₀.integrable one_le_two) hident
  have hvar := sampleMean_variance_eq hn hY₀ hindep hident
  have hset :
      {ω | ε ≤ |sampleMean n Y ω - μ[Y₀]| / μ[Y₀]} =
        {ω | ε * μ[Y₀] ≤ |sampleMean n Y ω - μ[sampleMean n Y]|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hint, le_div_iff₀ hmean]
  rw [hset]
  have hcheb := meas_ge_le_variance_div_sq hmem (mul_pos hε hmean)
  have hreal :
      μ.real {ω | ε * μ[Y₀] ≤ |sampleMean n Y ω - μ[sampleMean n Y]|} ≤
        Var[sampleMean n Y; μ] / (ε * μ[Y₀]) ^ 2 := by
    rw [measureReal_def]
    have hnonneg : 0 ≤ Var[sampleMean n Y; μ] / (ε * μ[Y₀]) ^ 2 :=
      div_nonneg (variance_nonneg _ _) (sq_nonneg _)
    exact (ENNReal.toReal_le_of_le_ofReal hnonneg hcheb)
  refine hreal.trans_eq ?_
  rw [hvar]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hμ0 : μ[Y₀] ≠ 0 := ne_of_gt hmean
  field_simp

end SampleMean

/-! ### 2. Lemma 5: Binomial Sum of i.i.d. Bernoulli Trials (`lemma:boost_confidence`) -/

section BoostConfidence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Convolution of independent `Ber(1, 0, s)` and `Bin(r, s)` random variables has law
`Bin(r + 1, s)`. -/
private lemma hasLaw_add_bernoulli_binomial {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Ω → ℕ} {r : ℕ} {s : I}
    (hind : IndepFun A B μ)
    (hA : HasLaw A (bernoulliMeasure (1 : ℕ) 0 s) μ)
    (hB : HasLaw B (binomial r s) μ) :
    HasLaw (fun ω ↦ A ω + B ω) (binomial (r + 1) s) μ where
  aemeasurable := hA.aemeasurable.add hB.aemeasurable
  map_eq := by
    have hmap_ne_top : ∀ (S : Set ℕ), μ.map (fun ω ↦ A ω + B ω) S ≠ ⊤ := fun _ ↦ measure_ne_top _ _
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [← ENNReal.ofReal_toReal (hmap_ne_top {k}), ← measureReal_def, binomial_singleton]
    congr 1
    have hAB : AEMeasurable (fun ω ↦ A ω + B ω) μ := hA.aemeasurable.add hB.aemeasurable
    rw [map_measureReal_apply_of_aemeasurable hAB (MeasurableSet.singleton k)]
    have hA_ae : ∀ᵐ ω ∂μ, A ω = 0 ∨ A ω = 1 := by
      rw [hA.ae_iff (p := fun x ↦ x = 0 ∨ x = 1) .of_discrete, ae_iff]
      exact bernoulliMeasure_apply_of_notMem_of_notMem s .of_discrete (by simp) (by simp)
    have hprob_inter : ∀ a b : ℕ,
        μ.real ({ω | A ω = a} ∩ {ω | B ω = b}) =
          (bernoulliMeasure (1 : ℕ) 0 s).real {a} * (binomial r s).real {b} := by
      intro a b
      have hmeasA : MeasurableSet[MeasurableSpace.comap A inferInstance] {ω | A ω = a} :=
        ⟨{a}, .of_discrete, rfl⟩
      have hmeasB : MeasurableSet[MeasurableSpace.comap B inferInstance] {ω | B ω = b} :=
        ⟨{b}, .of_discrete, rfl⟩
      have hinter := hind.meas_inter hmeasA hmeasB
      rw [measureReal_def, hinter, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        hA.measureReal_eq (p := (· = a)) .of_discrete,
        hB.measureReal_eq (p := (· = b)) .of_discrete]
      rfl
    have hBer0 : (bernoulliMeasure (1 : ℕ) 0 s).real {0} = 1 - (s : ℝ) := by
      rw [bernoulliMeasure_real_apply_of_notMem_of_mem s .of_discrete (by simp) (by simp)]
    have hBer1 : (bernoulliMeasure (1 : ℕ) 0 s).real {1} = (s : ℝ) := by
      rw [bernoulliMeasure_real_apply_of_mem_of_notMem s .of_discrete (by simp) (by simp)]
    cases k with
    | zero =>
      have hset : (fun ω ↦ A ω + B ω) ⁻¹' {0} = {ω | A ω = 0} ∩ {ω | B ω = 0} := by
        ext ω; simp [Nat.add_eq_zero_iff]
      rw [hset, hprob_inter 0 0, hBer0, binomial_real_zero]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero, pow_succ']
    | succ k =>
      have hS_ae :
          ((fun ω ↦ A ω + B ω) ⁻¹' {k + 1} : Set Ω) =ᵐ[μ]
            ({ω | A ω = 0} ∩ {ω | B ω = k + 1}) ∪ ({ω | A ω = 1} ∩ {ω | B ω = k}) := by
        filter_upwards [hA_ae] with ω hω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
          Set.mem_ofPred_eq]
        rcases hω with h | h <;> rw [h] <;> omega
      have hdisj :
          Disjoint ({ω | A ω = 0} ∩ {ω | B ω = k + 1}) ({ω | A ω = 1} ∩ {ω | B ω = k}) := by
        rw [Set.disjoint_left]
        intro ω h0 h1
        have : (0 : ℕ) = 1 := h0.1.symm.trans h1.1
        omega
      have hnull1 : NullMeasurableSet ({ω | A ω = 1} ∩ {ω | B ω = k}) μ :=
        (hA.aemeasurable.nullMeasurable (.of_discrete : MeasurableSet {1})).inter
          (hB.aemeasurable.nullMeasurable (.of_discrete : MeasurableSet {k}))
      rw [measureReal_congr hS_ae, measureReal_union₀ hnull1 hdisj.aedisjoint,
        hprob_inter 0 (k + 1), hprob_inter 1 k, hBer0, hBer1,
        binomial_real_singleton, binomial_real_singleton]
      rcases lt_or_ge k r with hkr | hrk
      · have hsub : r - k = (r - (k + 1)) + 1 := by omega
        have hsub2 : r + 1 - (k + 1) = r - k := by omega
        rw [hsub2, Nat.choose_succ_succ, Nat.cast_add, hsub]
        ring
      · rcases eq_or_lt_of_le hrk with rfl | hlt
        · simp only [Nat.choose_self, Nat.choose_succ_self, Nat.cast_zero, zero_mul, mul_zero,
            zero_add, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, one_mul, pow_succ']
        · have h1 : r.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have h2 : r.choose k = 0 := Nat.choose_eq_zero_of_lt hlt
          have h3 : (r + 1).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [h1, h2, h3]

/-- Sum of `r` i.i.d. `Ber(1, 0, s)` random variables has binomial law `Bin(r, s)`
(`lemma:boost_confidence`, `main.tex:819`). -/
theorem hasLaw_sum_bernoulli {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r : ℕ} {s : I} {X : Fin r → Ω → ℕ}
    (hindep : iIndepFun X μ)
    (hX : ∀ i : Fin r, HasLaw (X i) (bernoulliMeasure (1 : ℕ) 0 s) μ) :
    HasLaw (fun ω ↦ ∑ i : Fin r, X i ω) (binomial r s) μ := by
  induction r with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, binomial_zero]
    exact ⟨aemeasurable_const, by rw [Measure.map_const]; simp⟩
  | succ r ih =>
    have htail_indep : iIndepFun (fun i : Fin r ↦ X i.succ) μ :=
      hindep.precomp (Fin.succ_injective r)
    have htail_law :
        HasLaw (fun ω ↦ ∑ i : Fin r, X i.succ ω) (binomial r s) μ :=
      ih htail_indep (fun i ↦ hX i.succ)
    have hind : IndepFun (X 0) (fun ω ↦ ∑ i : Fin r, X i.succ ω) μ := by
      have hnotMem : (0 : Fin (r + 1)) ∉ Finset.univ.image Fin.succ := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun i ↦ Fin.succ_ne_zero i
      have hsum_ind := hindep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hX i).aemeasurable) hnotMem
      have hfn_eq : (∑ j ∈ Finset.univ.image Fin.succ, X j) = fun ω ↦ ∑ i : Fin r, X i.succ ω := by
        ext ω
        rw [Finset.sum_apply, Finset.sum_image (fun a _ b _ h ↦ Fin.succ_injective _ h)]
      rw [hfn_eq] at hsum_ind
      exact hsum_ind.symm
    have hsum_eq : (fun ω ↦ ∑ i : Fin (r + 1), X i ω) =
        fun ω ↦ X 0 ω + ∑ i : Fin r, X i.succ ω := by
      ext ω
      exact Fin.sum_univ_succ (fun i ↦ X i ω)
    rw [hsum_eq]
    exact hasLaw_add_bernoulli_binomial hind (hX 0) htail_law

/-- **Lemma 5 (`lemma:boost_confidence`, `main.tex:807-820`)**: for `r` i.i.d. Bernoulli($s$)
random variables $X_1, \dots, X_r \in \{0, 1\}$, the sum $X_r = \sum_{i=1}^r X_i$ satisfies
$$\Pr(X_r \le r / 2) = \sum_{i=0}^{\lfloor r / 2 \rfloor} \binom{r}{i} s^i (1 - s)^{r - i}.$$ -/
theorem prob_sum_bernoulli_le_half {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r : ℕ} {s : I} {X : Fin r → Ω → ℕ}
    (hindep : iIndepFun X μ)
    (hX : ∀ i : Fin r, HasLaw (X i) (bernoulliMeasure (1 : ℕ) 0 s) μ) :
    μ.real {ω | ((∑ i : Fin r, X i ω : ℕ) : ℝ) ≤ (r : ℝ) / 2} =
      ∑ i ∈ Finset.range (r / 2 + 1),
        (r.choose i : ℝ) * (s : ℝ) ^ i * (1 - (s : ℝ)) ^ (r - i) := by
  have hlaw := hasLaw_sum_bernoulli hindep hX
  have hset :
      {ω | ((∑ i : Fin r, X i ω : ℕ) : ℝ) ≤ (r : ℝ) / 2} =
        {ω | ∑ i : Fin r, X i ω ≤ r / 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have h2 : (2 * ∑ i : Fin r, X i ω : ℝ) ≤ r := by linarith
      have h2n : 2 * ∑ i : Fin r, X i ω ≤ r := by exact_mod_cast h2
      omega
    · intro h
      have h2n : 2 * ∑ i : Fin r, X i ω ≤ r := by omega
      have h2 : (2 : ℝ) * ((∑ i : Fin r, X i ω : ℕ) : ℝ) ≤ r := by exact_mod_cast h2n
      linarith
  rw [hset, hlaw.measureReal_eq (p := (· ≤ r / 2)) .of_discrete]
  have hIic : ({k : ℕ | k ≤ r / 2} : Set ℕ) = ⋃ i ∈ Finset.range (r / 2 + 1), ({i} : Set ℕ) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_singleton_iff,
      exists_prop, exists_eq_right']
    omega
  rw [hIic, measureReal_biUnion_finset]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact binomial_real_singleton r i s
  · intro i _ j _ hij
    exact Set.disjoint_singleton.mpr hij
  · intro i _; exact MeasurableSet.singleton i

end BoostConfidence

/-! ### 3. Theorem 6: Binomial Bound, Median-of-Means, and Sample Complexity (`theom:markov`) -/

section MedianOfMeans

/-- **Binomial lower-half bound (`main.tex:844-849`)**: for $p \in [1/2, 1]$ and $r \in \mathbb{N}$,
$$\sum_{i=0}^{\lfloor r/2 \rfloor} \binom{r}{i} p^i (1 - p)^{r - i}
  \le (4 p - 4 p^2)^{r / 2}.$$ -/
theorem binomial_lower_half_le (r : ℕ) {p : ℝ} (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 1) :
    ∑ i ∈ Finset.range (r / 2 + 1), (r.choose i : ℝ) * p ^ i * (1 - p) ^ (r - i) ≤
      (4 * p - 4 * p ^ 2) ^ ((r : ℝ) / 2) := by
  have hp0 : 0 ≤ p := by linarith
  have h1p0 : 0 ≤ 1 - p := by linarith
  have hprod_nn : 0 ≤ p * (1 - p) := mul_nonneg hp0 h1p0
  have hterm :
      ∀ i ∈ Finset.range (r / 2 + 1),
        (r.choose i : ℝ) * p ^ i * (1 - p) ^ (r - i) ≤
          (r.choose i : ℝ) * (p * (1 - p)) ^ ((r : ℝ) / 2) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h2i : 2 * i ≤ r := by omega
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hLHS_nn : 0 ≤ p ^ i * (1 - p) ^ (r - i) :=
      mul_nonneg (pow_nonneg hp0 _) (pow_nonneg h1p0 _)
    have hRHS_nn : 0 ≤ (p * (1 - p)) ^ ((r : ℝ) / 2) := Real.rpow_nonneg hprod_nn _
    have hsq :
        (p ^ i * (1 - p) ^ (r - i)) ^ 2 ≤ ((p * (1 - p)) ^ ((r : ℝ) / 2)) ^ 2 := by
      have hrhs : ((p * (1 - p)) ^ ((r : ℝ) / 2)) ^ 2 = (p * (1 - p)) ^ r := by
        rw [← Real.rpow_natCast ((p * (1 - p)) ^ ((r : ℝ) / 2)) 2,
          ← Real.rpow_mul hprod_nn, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),
          Real.rpow_natCast]
      rw [hrhs, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      set d := r - 2 * i
      have hr_eq : r = 2 * i + d := by omega
      have h2ri : (r - i) * 2 = r + d := by omega
      have hi2 : i * 2 = 2 * i := by omega
      rw [hi2, h2ri, hr_eq]
      have hpow_le : (1 - p) ^ d ≤ p ^ d := pow_le_pow_left₀ h1p0 (by linarith) d
      have hfac_nn : 0 ≤ p ^ (2 * i) * (1 - p) ^ (2 * i + d) :=
        mul_nonneg (pow_nonneg hp0 _) (pow_nonneg h1p0 _)
      calc
        p ^ (2 * i) * (1 - p) ^ (2 * i + d + d)
            = (p ^ (2 * i) * (1 - p) ^ (2 * i + d)) * (1 - p) ^ d := by rw [pow_add]; ring
        _ ≤ (p ^ (2 * i) * (1 - p) ^ (2 * i + d)) * p ^ d :=
            mul_le_mul_of_nonneg_left hpow_le hfac_nn
        _ = p ^ (2 * i + d) * (1 - p) ^ (2 * i + d) := by rw [pow_add]; ring
    exact (sq_le_sq₀ hLHS_nn hRHS_nn).mp hsq
  calc
    ∑ i ∈ Finset.range (r / 2 + 1), (r.choose i : ℝ) * p ^ i * (1 - p) ^ (r - i)
        ≤ ∑ i ∈ Finset.range (r / 2 + 1), (r.choose i : ℝ) * (p * (1 - p)) ^ ((r : ℝ) / 2) :=
          Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (r / 2 + 1), (r.choose i : ℝ)) * (p * (1 - p)) ^ ((r : ℝ) / 2) := by
          rw [Finset.sum_mul]
    _ ≤ (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) * (p * (1 - p)) ^ ((r : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hprod_nn _)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.cast_nonneg _)
          exact Finset.range_mono (by omega)
    _ = (2 : ℝ) ^ r * (p * (1 - p)) ^ ((r : ℝ) / 2) := by
          have hsum : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by
            exact_mod_cast Nat.sum_range_choose r
          rw [hsum]
    _ = (4 * p - 4 * p ^ 2) ^ ((r : ℝ) / 2) := by
          have h4 : (4 : ℝ) ^ ((r : ℝ) / 2) = (2 : ℝ) ^ r := by
            have h2sq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            rw [h2sq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              mul_div_cancel₀ _ (by norm_num), Real.rpow_natCast]
          have halg : 4 * p - 4 * p ^ 2 = 4 * (p * (1 - p)) := by ring
          rw [halg, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hprod_nn, h4]

/-- Monotonicity of $(4s - 4s^2)^{r/2}$ on $[1/2, 1]$: larger success probability yields a
smaller failure bound. -/
theorem four_mul_sub_sq_rpow_le (r : ℕ) {s p : ℝ} (hs : 1 / 2 ≤ s) (hsp : s ≤ p) (hp : p ≤ 1) :
    (4 * p - 4 * p ^ 2) ^ ((r : ℝ) / 2) ≤ (4 * s - 4 * s ^ 2) ^ ((r : ℝ) / 2) := by
  refine Real.rpow_le_rpow (by nlinarith) (by nlinarith) (by positivity)

/-- **Median failure inclusion (`main.tex:843`)**: using `Cslib.median`, if `|median v - μ| ≥ t`,
then at most `⌊r / 2⌋` coordinates of `v : Fin r → ℝ` satisfy `|v i - μ| < t`. -/
theorem card_good_le_half_of_abs_median_sub_ge {r : ℕ} (v : Fin r → ℝ) {μ t : ℝ}
    (hfail : t ≤ |Cslib.median v - μ|) :
    (Finset.univ.filter (fun i : Fin r ↦ |v i - μ| < t)).card ≤ r / 2 := by
  classical
  by_contra hgt
  push Not at hgt
  set G : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ |v i - μ| < t)
  have h2G : r < 2 * G.card := by omega
  have hGne : G.Nonempty := Finset.card_pos.mp (by omega)
  let a := G.inf' hGne v
  let b := G.sup' hGne v
  have ha_gt : μ - t < a := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    rw [abs_lt] at hlt
    linarith
  have hb_lt : b < μ + t := by
    rw [Finset.sup'_lt_iff]
    intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    rw [abs_lt] at hlt
    linarith
  have hcard_a :
      Fintype.card (Fin r) < 2 * (Finset.univ.filter (fun j : Fin r ↦ a ≤ v j)).card := by
    rw [Fintype.card_fin]
    have hsub : G ⊆ Finset.univ.filter (fun j : Fin r ↦ a ≤ v j) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, Finset.inf'_le v hj⟩
    have := Finset.card_le_card hsub
    omega
  have hcard_b :
      Fintype.card (Fin r) < 2 * (Finset.univ.filter (fun j : Fin r ↦ v j ≤ b)).card := by
    rw [Fintype.card_fin]
    have hsub : G ⊆ Finset.univ.filter (fun j : Fin r ↦ v j ≤ b) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, Finset.le_sup' v hj⟩
    have := Finset.card_le_card hsub
    omega
  have hlo : a ≤ Cslib.median v := Cslib.le_median hcard_a
  have hhi : Cslib.median v ≤ b := Cslib.median_le hcard_b
  have habs : |Cslib.median v - μ| < t := by
    rw [abs_lt]
    constructor <;> linarith
  exact not_lt_of_ge hfail habs

/-- Product-measure currying identity: pushing forward `Measure.pi (fun _ : Fin r × Fin n ↦ ν)`
along `Equiv.curry` yields the nested product measure
`Measure.pi (fun _ : Fin r ↦ Measure.pi (fun _ : Fin n ↦ ν))`. -/
private lemma map_curry_pi_eq {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (r n : ℕ) :
    (Measure.pi (fun _ : Fin r × Fin n ↦ ν)).map (Equiv.curry (Fin r) (Fin n) α) =
      Measure.pi (fun _ : Fin r ↦ Measure.pi (fun _ : Fin n ↦ ν)) := by
  let e : (Fin r × Fin n → α) ≃ᵐ (Fin r → Fin n → α) :=
    { toEquiv := Equiv.curry (Fin r) (Fin n) α
      measurable_toFun := Measurable.of_eval fun i ↦
        Measurable.of_eval fun j ↦ measurable_pi_apply (i, j)
      measurable_invFun := Measurable.of_eval fun (p : Fin r × Fin n) ↦
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1) }
  have hsymm :
      (Measure.pi (fun _ : Fin r ↦ Measure.pi (fun _ : Fin n ↦ ν))).map e.symm =
        Measure.pi (fun _ : Fin r × Fin n ↦ ν) := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply e.symm.measurable (.univ_pi hs)]
    have hpre :
        e.symm ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun i : Fin r ↦ Set.univ.pi (fun j : Fin n ↦ s (i, j))) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
      rfl
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : Fin r × Fin n ↦ ν (s p))).symm
  calc
    (Measure.pi (fun _ : Fin r × Fin n ↦ ν)).map e
        = ((Measure.pi (fun _ : Fin r ↦ Measure.pi (fun _ : Fin n ↦ ν))).map e.symm).map e := by
          rw [hsymm]
    _ = (Measure.pi (fun _ : Fin r ↦ Measure.pi (fun _ : Fin n ↦ ν))).map (e ∘ e.symm) := by
          rw [Measure.map_map e.measurable e.symm.measurable]
    _ = Measure.pi (fun _ : Fin r ↦ Measure.pi (fun _ : Fin n ↦ ν)) := by
          simp

/-- Block independence and identical distribution: if `Y : Fin r × Fin n → Ω → ℝ` are i.i.d.
copies of `Y₀`, then for any measurable block summary `g : (Fin n → ℝ) → γ`, the `r` block
summaries `i ↦ fun ω ↦ g (fun j ↦ Y (i, j) ω)` are mutually independent and share the law
`(Measure.pi (fun _ : Fin n ↦ μ.map Y₀)).map g`. -/
private lemma block_comp_iIndepFun_and_hasLaw {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r n : ℕ} {Y : Fin r × Fin n → Ω → ℝ} {Y₀ : Ω → ℝ}
    (hY₀ : AEMeasurable Y₀ μ)
    (hindep : iIndepFun Y μ) (hident : ∀ p, IdentDistrib (Y p) Y₀ μ μ)
    (g : (Fin n → ℝ) → γ) (hg : Measurable g) :
    iIndepFun (fun i ω ↦ g (fun j ↦ Y (i, j) ω)) μ ∧
      ∀ i : Fin r,
        HasLaw (fun ω ↦ g (fun j ↦ Y (i, j) ω))
          ((Measure.pi (fun _ : Fin n ↦ μ.map Y₀)).map g) μ := by
  have hY_meas : ∀ p, AEMeasurable (Y p) μ := fun p ↦ (hident p).aemeasurable_fst
  have hmap_eq : ∀ p, μ.map (Y p) = μ.map Y₀ := fun p ↦ (hident p).map_eq
  have hprob_map : IsProbabilityMeasure (μ.map Y₀) :=
    (Measure.isProbabilityMeasure_map_iff hY₀).mpr inferInstance
  let Φ : Ω → (Fin r → Fin n → ℝ) := fun ω i j ↦ Y (i, j) ω
  have hΦ_meas : AEMeasurable Φ μ :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hY_meas (i, j)
  have hΦ_law : μ.map Φ = Measure.pi (fun _ : Fin r ↦ Measure.pi (fun _ : Fin n ↦ μ.map Y₀)) := by
    have hflat : μ.map (fun ω p ↦ Y p ω) = Measure.pi (fun _ : Fin r × Fin n ↦ μ.map Y₀) := by
      rw [hindep.map_fun_eq_pi_map hY_meas]
      congr 1; funext p; exact hmap_eq p
    have hcurry_meas : Measurable (Equiv.curry (Fin r) (Fin n) ℝ) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (i, j)
    have hcomp : Φ = (Equiv.curry (Fin r) (Fin n) ℝ) ∘ (fun ω p ↦ Y p ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hcurry_meas.aemeasurable
      (aemeasurable_pi_iff.mpr hY_meas), hflat, map_curry_pi_eq]
  have hrow_law :
      ∀ i : Fin r,
        HasLaw (fun ω ↦ g (fun j ↦ Y (i, j) ω))
          ((Measure.pi (fun _ : Fin n ↦ μ.map Y₀)).map g) μ := by
    intro i
    have hrow_meas : AEMeasurable (fun ω j ↦ Y (i, j) ω) μ :=
      aemeasurable_pi_iff.mpr fun j ↦ hY_meas (i, j)
    refine ⟨hg.comp_aemeasurable hrow_meas, ?_⟩
    have h1 : (fun ω ↦ g (fun j ↦ Y (i, j) ω)) = (g ∘ fun M : Fin r → Fin n → ℝ ↦ M i) ∘ Φ := rfl
    rw [h1, ← AEMeasurable.map_map_of_aemeasurable
      (hg.comp (measurable_pi_apply i)).aemeasurable hΦ_meas, hΦ_law,
      ← Measure.map_map hg (measurable_pi_apply i),
      (MeasureTheory.measurePreserving_eval _ i).map_eq]
  have hind_blocks : iIndepFun (fun i ω ↦ g (fun j ↦ Y (i, j) ω)) μ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hrow_law i).aemeasurable)]
    have h1 : (fun ω i ↦ g (fun j ↦ Y (i, j) ω)) =
        (fun M : Fin r → Fin n → ℝ ↦ fun i ↦ g (M i)) ∘ Φ := rfl
    have hG_meas : Measurable (fun M : Fin r → Fin n → ℝ ↦ fun i ↦ g (M i)) :=
      Measurable.of_eval fun i ↦ hg.comp (measurable_pi_apply i)
    rw [h1, ← AEMeasurable.map_map_of_aemeasurable hG_meas.aemeasurable hΦ_meas, hΦ_law,
      Measure.pi_map_pi (fun _ ↦ hg.aemeasurable)]
    congr 1; funext i; exact (hrow_law i).map_eq.symm
  exact ⟨hind_blocks, hrow_law⟩

/-- The median-of-means estimator constructed from `r` blocks of `n` samples each
(`theom:markov`, `main.tex:843`), using `Cslib.median`. -/
noncomputable def medianOfMeansEstimator {Ω : Type*} (r n : ℕ)
    (Y : Fin r × Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  Cslib.median (fun i : Fin r ↦ sampleMean n (fun j ↦ Y (i, j)) ω)

/-- **Theorem 6 (`theom:markov`, parametric form, `main.tex:823-855`)**:
Given $Y_0 \in L^2(\mu)$ with positive mean $\mu_{Y_0} > 0$, confidence-boosting threshold
$s \in (1/2, 1)$, error parameters $\epsilon, \delta \in (0, 1)$, block size $n \ge 1$ satisfying
$\sigma_{Y_0}^2 / ((1 - s) \epsilon^2 \mu_{Y_0}^2) \le n$, repetition count $r \in \mathbb{N}$
satisfying $(4 s - 4 s^2)^{r / 2} \le \delta$, and an i.i.d. array $Y : \mathrm{Fin}\,r \times
\mathrm{Fin}\,n \to \Omega \to \mathbb{R}$ of copies of $Y_0$, the median-of-means estimator
is an $(\epsilon, \delta)$-PAC approximation of $\mu_{Y_0}$. -/
theorem medianOfMeans_pac_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r n : ℕ} (hn : 0 < n)
    {Y : Fin r × Fin n → Ω → ℝ} {Y₀ : Ω → ℝ}
    (hY₀ : MemLp Y₀ 2 μ) (hmean : 0 < μ[Y₀])
    (hindep : iIndepFun Y μ) (hident : ∀ p, IdentDistrib (Y p) Y₀ μ μ)
    {ε δ s : ℝ} (hε : 0 < ε) (hs_lo : 1 / 2 < s) (hs_hi : s < 1)
    (hn_bound : Var[Y₀; μ] / ((1 - s) * ε ^ 2 * μ[Y₀] ^ 2) ≤ (n : ℝ))
    (hr_bound : (4 * s - 4 * s ^ 2) ^ ((r : ℝ) / 2) ≤ δ) :
    IsPACApprox μ (medianOfMeansEstimator r n Y) μ[Y₀] ε δ := by
  classical
  rw [isPACApprox_iff]
  -- Define block-level indicator of success: `|sampleMean_i - μ_Y| / μ_Y < ε`
  let goodFn : (Fin n → ℝ) → ℕ :=
    fun v ↦ if |((n : ℝ)⁻¹ * ∑ j : Fin n, v j) - μ[Y₀]| / μ[Y₀] < ε then 1 else 0
  have havg_meas : Measurable (fun v : Fin n → ℝ ↦ ((n : ℝ)⁻¹ * ∑ j : Fin n, v j)) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
  have hgood_meas : Measurable goodFn := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt
      ((continuous_abs.measurable.comp (havg_meas.sub measurable_const)).div measurable_const)
      measurable_const
  let X : Fin r → Ω → ℕ := fun i ω ↦ goodFn (fun j ↦ Y (i, j) ω)
  obtain ⟨hX_indep, hX_law⟩ :=
    block_comp_iIndepFun_and_hasLaw hY₀.aestronglyMeasurable.aemeasurable hindep hident
      goodFn hgood_meas
  -- Define success probability `p_succ` of a single block under the common block law
  let ν_block : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ μ.map Y₀)
  have hprob_Y₀ : IsProbabilityMeasure (μ.map Y₀) :=
    (Measure.isProbabilityMeasure_map_iff hY₀.aestronglyMeasurable.aemeasurable).mpr inferInstance
  let goodSet : Set (Fin n → ℝ) := {v | |((n : ℝ)⁻¹ * ∑ j : Fin n, v j) - μ[Y₀]| / μ[Y₀] < ε}
  have hgoodSet_meas : MeasurableSet goodSet :=
    measurableSet_lt
      ((continuous_abs.measurable.comp (havg_meas.sub measurable_const)).div measurable_const)
      measurable_const
  let p_succ : I := ⟨ν_block.real goodSet, measureReal_nonneg, measureReal_le_one⟩
  -- Show each `X i` has law `bernoulliMeasure 1 0 p_succ`
  have hX_ber : ∀ i : Fin r, HasLaw (X i) (bernoulliMeasure (1 : ℕ) 0 p_succ) μ := by
    intro i
    have hlaw_i := hX_law i
    have hmap_eq : ν_block.map goodFn = bernoulliMeasure (1 : ℕ) 0 p_succ := by
      have hgood_eq : goodFn = goodSet.indicator (fun _ ↦ (1 : ℕ)) := by
        ext v; simp [goodFn, goodSet, Set.indicator]
      rw [hgood_eq]
      exact (hasLaw_indicator_one_bernoulliMeasure (P := ν_block) (M := ℕ)
        hgoodSet_meas.nullMeasurableSet).map_eq
    exact ⟨hlaw_i.aemeasurable, hlaw_i.map_eq.trans hmap_eq⟩
  -- Lower bound `s ≤ p_succ` using Chebyshev's inequality on block `0` (or directly on `ν_block`)
  have hs_le_p : s ≤ (p_succ : ℝ) := by
    -- Compute `ν_block.real goodSetᶜ` via Chebyshev on product measure `ν_block`
    let Z : Fin n → (Fin n → ℝ) → ℝ := fun j v ↦ v j
    have hZ_indep : iIndepFun Z ν_block :=
      iIndepFun_pi (fun _ ↦ aemeasurable_id)
    have hZ_ident : ∀ j : Fin n, IdentDistrib (Z j) id ν_block (μ.map Y₀) := fun j ↦
      ⟨(measurable_pi_apply j).aemeasurable, aemeasurable_id,
        ((MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ.map Y₀) j).map_eq).trans
          Measure.map_id.symm⟩
    let j0 : Fin n := ⟨0, hn⟩
    have hZ_ident0 : ∀ j : Fin n, IdentDistrib (Z j) (Z j0) ν_block ν_block := fun j ↦
      (hZ_ident j).trans (hZ_ident j0).symm
    have hZ0_memLp : MemLp (Z j0) 2 ν_block := by
      have hident_id : IdentDistrib Y₀ id μ (μ.map Y₀) :=
        ⟨hY₀.aestronglyMeasurable.aemeasurable, aemeasurable_id, by simp⟩
      exact (hZ_ident j0).memLp_iff.mpr (hident_id.memLp_iff.mp hY₀)
    have hZ0_int : ν_block[Z j0] = μ[Y₀] := by
      rw [(hZ_ident j0).integral_eq, (hasLaw_map hY₀.aestronglyMeasurable.aemeasurable).integral_eq]
      rfl
    have hZ0_var : Var[Z j0; ν_block] = Var[Y₀; μ] := by
      rw [(hZ_ident j0).variance_eq, (hasLaw_map hY₀.aestronglyMeasurable.aemeasurable).variance_eq]
    have hcheb := sampleMean_chebyshev_rel_err hn hZ0_memLp (hZ0_int.symm ▸ hmean)
      hZ_indep hZ_ident0 hε
    rw [hZ0_int, hZ0_var] at hcheb
    have hbad_eq : goodSetᶜ = {v : Fin n → ℝ | ε ≤ |sampleMean n Z v - μ[Y₀]| / μ[Y₀]} := by
      ext v
      simp only [Set.mem_compl_iff, goodSet, Set.mem_ofPred_eq, not_lt, sampleMean_apply, Z]
    have h1ms : 0 < 1 - s := by linarith
    have hden : 0 < (n : ℝ) * ε ^ 2 * μ[Y₀] ^ 2 := by positivity
    have hbound_1ms : Var[Y₀; μ] / ((n : ℝ) * ε ^ 2 * μ[Y₀] ^ 2) ≤ 1 - s := by
      rw [div_le_iff₀ hden]
      have hn_mul : Var[Y₀; μ] ≤ (n : ℝ) * ((1 - s) * ε ^ 2 * μ[Y₀] ^ 2) := by
        have hden' : 0 < (1 - s) * ε ^ 2 * μ[Y₀] ^ 2 := by positivity
        exact (div_le_iff₀ hden').mp hn_bound
      linarith
    have hcompl : ν_block.real goodSetᶜ = 1 - ν_block.real goodSet :=
      probReal_compl_eq_one_sub hgoodSet_meas
    have hbad_le : ν_block.real goodSetᶜ ≤ 1 - s := by
      rw [hbad_eq]
      exact hcheb.trans hbound_1ms
    change s ≤ ν_block.real goodSet
    linarith
  -- Inclusion: median failure implies `∑ i, X i ω ≤ r / 2`
  have hsub :
      {ω | ε ≤ |medianOfMeansEstimator r n Y ω - μ[Y₀]| / μ[Y₀]} ⊆
        {ω | ((∑ i : Fin r, X i ω : ℕ) : ℝ) ≤ (r : ℝ) / 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hfail :
        ε * μ[Y₀] ≤
          |Cslib.median (fun i : Fin r ↦ sampleMean n (fun j ↦ Y (i, j)) ω) - μ[Y₀]| := by
      rwa [le_div_iff₀ hmean] at hω
    have hcard := card_good_le_half_of_abs_median_sub_ge
      (fun i : Fin r ↦ sampleMean n (fun j ↦ Y (i, j)) ω) hfail
    let S_good : Finset (Fin r) :=
      Finset.univ.filter (fun i : Fin r ↦ |sampleMean n (fun j ↦ Y (i, j)) ω - μ[Y₀]| < ε * μ[Y₀])
    have hsum_eq : ∑ i : Fin r, X i ω = S_good.card := by
      have hterm :
          ∀ i : Fin r,
            X i ω = if |sampleMean n (fun j ↦ Y (i, j)) ω - μ[Y₀]| < ε * μ[Y₀] then 1 else 0 := by
        intro i
        simp only [X, goodFn, sampleMean_apply, div_lt_iff₀ hmean]
      simp_rw [hterm, Finset.sum_boole, Nat.cast_id]
      rfl
    rw [hsum_eq]
    have hcard' : S_good.card ≤ r / 2 := hcard
    have h2 : 2 * S_good.card ≤ r := by omega
    have h2R : (2 : ℝ) * (S_good.card : ℝ) ≤ r := by exact_mod_cast h2
    linarith
  -- Chain measure monotonicity, Lemma 5, binomial lower-half bound, and monotonicity in `p_succ`
  calc
    μ.real {ω | ε ≤ |medianOfMeansEstimator r n Y ω - μ[Y₀]| / μ[Y₀]}
        ≤ μ.real {ω | ((∑ i : Fin r, X i ω : ℕ) : ℝ) ≤ (r : ℝ) / 2} := measureReal_mono hsub
    _ = ∑ i ∈ Finset.range (r / 2 + 1),
          (r.choose i : ℝ) * (p_succ : ℝ) ^ i * (1 - (p_succ : ℝ)) ^ (r - i) :=
        prob_sum_bernoulli_le_half hX_indep hX_ber
    _ ≤ (4 * (p_succ : ℝ) - 4 * (p_succ : ℝ) ^ 2) ^ ((r : ℝ) / 2) :=
        binomial_lower_half_le r (by linarith) p_succ.2.2
    _ ≤ (4 * s - 4 * s ^ 2) ^ ((r : ℝ) / 2) :=
        four_mul_sub_sq_rpow_le r (le_of_lt hs_lo) hs_le_p p_succ.2.2
    _ ≤ δ := hr_bound

/-- Explicit block size for $s = 3 / 4$ in Theorem 6 (`main.tex:839`, `main.tex:850`):
$n = \max(1, \lceil 4 \sigma_Y^2 / (\epsilon^2 \mu_Y^2) \rceil)$. -/
noncomputable def markovBlockSize (varY meanY ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (4 * varY / (ε ^ 2 * meanY ^ 2)))

/-- Explicit repetition count for $s = 3 / 4$ in Theorem 6 (`main.tex:852`):
$r = \lceil \frac{2}{\log(4 / 3)} \log(1 / \delta) \rceil$. -/
noncomputable def markovRepCount (δ : ℝ) : ℕ :=
  Nat.ceil (2 / Real.log (4 / 3) * Real.log (1 / δ))

/-- `markovBlockSize` is always positive. -/
theorem markovBlockSize_pos (varY meanY ε : ℝ) : 0 < markovBlockSize varY meanY ε := by
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- `markovBlockSize` satisfies the Chebyshev threshold for $s = 3 / 4$. -/
theorem markovBlockSize_ge (varY meanY ε : ℝ) :
    varY / ((1 - (3 / 4 : ℝ)) * ε ^ 2 * meanY ^ 2) ≤ (markovBlockSize varY meanY ε : ℝ) := by
  have h1 : varY / ((1 - (3 / 4 : ℝ)) * ε ^ 2 * meanY ^ 2) = 4 * varY / (ε ^ 2 * meanY ^ 2) := by
    ring
  rw [h1, markovBlockSize, Nat.cast_max]
  exact (Nat.le_ceil _).trans (le_max_right _ _)

/-- `markovRepCount δ` satisfies $(4 s - 4 s^2)^{r / 2} \le \delta$ for $s = 3 / 4$ and
$\delta > 0$ (`main.tex:850-853`). -/
theorem markovRepCount_bound {δ : ℝ} (hδ0 : 0 < δ) :
    (4 * (3 / 4 : ℝ) - 4 * (3 / 4 : ℝ) ^ 2) ^ ((markovRepCount δ : ℝ) / 2) ≤ δ := by
  have h34 : (4 * (3 / 4 : ℝ) - 4 * (3 / 4 : ℝ) ^ 2) = 3 / 4 := by norm_num
  rw [h34]
  have hlog43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hceil : 2 / Real.log (4 / 3) * Real.log (1 / δ) ≤ (markovRepCount δ : ℝ) :=
    Nat.le_ceil _
  have hlog_le : Real.log (1 / δ) ≤ ((markovRepCount δ : ℝ) / 2) * Real.log (4 / 3) := by
    have hmul : 2 * Real.log (1 / δ) ≤ (markovRepCount δ : ℝ) * Real.log (4 / 3) := by
      have h1 := mul_le_mul_of_nonneg_right hceil (le_of_lt hlog43_pos)
      have h2 : 2 / Real.log (4 / 3) * Real.log (1 / δ) * Real.log (4 / 3) =
          2 * Real.log (1 / δ) := by
        have hne : Real.log (4 / 3) ≠ 0 := ne_of_gt hlog43_pos
        field_simp
      linarith
    linarith
  have hlog34 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3) := by
    have hinv : (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ := by norm_num
    rw [hinv, Real.log_inv]
  have hlog_inv : Real.log (1 / δ) = -Real.log δ := by
    rw [one_div, Real.log_inv]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 4), hlog34]
  calc
    Real.exp (-Real.log (4 / 3) * ((markovRepCount δ : ℝ) / 2))
        ≤ Real.exp (Real.log δ) := by
          apply Real.exp_le_exp.mpr
          rw [hlog_inv] at hlog_le
          linarith
    _ = δ := Real.exp_log hδ0

/-- **Theorem 6 (`theom:markov`, explicit $s = 3 / 4$ instance, `main.tex:823-855`)**:
With `n = markovBlockSize Var[Y₀; μ] μ[Y₀] ε` and `r = markovRepCount δ`, the median-of-means
estimator on any i.i.d. array `Y : Fin r × Fin n → Ω → ℝ` is an $(\epsilon, \delta)$-PAC
approximation of $\mu_{Y_0}$. -/
theorem medianOfMeans_pac_three_quarters {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y₀ : Ω → ℝ}
    (hY₀ : MemLp Y₀ 2 μ) (hmean : 0 < μ[Y₀])
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    {Y : Fin (markovRepCount δ) × Fin (markovBlockSize Var[Y₀; μ] μ[Y₀] ε) → Ω → ℝ}
    (hindep : iIndepFun Y μ) (hident : ∀ p, IdentDistrib (Y p) Y₀ μ μ) :
    IsPACApprox μ
      (medianOfMeansEstimator (markovRepCount δ) (markovBlockSize Var[Y₀; μ] μ[Y₀] ε) Y)
      μ[Y₀] ε δ :=
  medianOfMeans_pac_general
    (markovBlockSize_pos _ _ _) hY₀ hmean hindep hident hε (by norm_num) (by norm_num)
    (markovBlockSize_ge _ _ _) (markovRepCount_bound hδ0)

/-- Explicit upper bound on the total sample size $N = n \cdot r$ in Theorem 6 (`main.tex:854`). -/
theorem markov_total_samples_le (varY meanY ε δ : ℝ)
    (hvar : 0 ≤ varY) (hmean : 0 < meanY) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((markovBlockSize varY meanY ε * markovRepCount δ : ℕ) : ℝ) ≤
      (4 * varY / (meanY ^ 2 * ε ^ 2) + 1) * (2 / Real.log (4 / 3) * Real.log (1 / δ) + 1) := by
  have hn_le : (markovBlockSize varY meanY ε : ℝ) ≤ 4 * varY / (meanY ^ 2 * ε ^ 2) + 1 := by
    have hcomm : 4 * varY / (ε ^ 2 * meanY ^ 2) = 4 * varY / (meanY ^ 2 * ε ^ 2) := by ring
    rw [markovBlockSize, hcomm, Nat.cast_max, Nat.cast_one]
    have hnonneg : 0 ≤ 4 * varY / (meanY ^ 2 * ε ^ 2) := by positivity
    have hceil : (Nat.ceil (4 * varY / (meanY ^ 2 * ε ^ 2)) : ℝ) <
        4 * varY / (meanY ^ 2 * ε ^ 2) + 1 := Nat.ceil_lt_add_one hnonneg
    exact max_le (by linarith) (le_of_lt hceil)
  have hr_le : (markovRepCount δ : ℝ) ≤ 2 / Real.log (4 / 3) * Real.log (1 / δ) + 1 := by
    rw [markovRepCount]
    have hlog43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    have hlogd : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
    exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
  rw [Nat.cast_mul]
  exact mul_le_mul hn_le hr_le (Nat.cast_nonneg _) (by positivity)

/-- **Theorem 6 (`theom:markov`, full product-space statement, `main.tex:823-855`)**:
For any random variable $Y_0 \in L^2(\mu)$ with positive mean $\mu_{Y_0} > 0$ and user-specified
parameters $\epsilon, \delta \in (0, 1)$, drawing
$N = \text{markovBlockSize} \cdot \text{markovRepCount}$ i.i.d. samples on the product
probability space `Measure.pi (fun _ : Fin r × Fin n ↦ μ)` suffices to compute an
$(\epsilon, \delta)$-PAC estimate of $\mu_{Y_0}$, with
$N \le (4 \frac{\sigma^2}{\mu^2} \epsilon^{-2} + 1)(\frac{2}{\log(4/3)} \log(1/\delta) + 1)$
(and $N \le C \cdot \frac{\sigma^2}{\mu^2} \epsilon^{-2} \log(1/\delta)$ for an explicit universal
constant $C$ whenever $\frac{\sigma^2}{\mu^2} \epsilon^{-2} \ge 1$ and $\delta \le 1/2$). -/
theorem exists_pac_estimator_sample_complexity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y₀ : Ω → ℝ}
    (hY₀ : MemLp Y₀ 2 μ) (hmean : 0 < μ[Y₀])
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let n := markovBlockSize Var[Y₀; μ] μ[Y₀] ε
    let r := markovRepCount δ
    let P := Measure.pi (fun _ : Fin r × Fin n ↦ μ)
    let est := medianOfMeansEstimator r n (fun p ω ↦ Y₀ (ω p))
    IsPACApprox P est μ[Y₀] ε δ ∧
      ((n * r : ℕ) : ℝ) ≤
        (4 * Var[Y₀; μ] / (μ[Y₀] ^ 2 * ε ^ 2) + 1) *
          (2 / Real.log (4 / 3) * Real.log (1 / δ) + 1) := by
  intro n r P est
  have hY_indep : iIndepFun (fun (p : Fin r × Fin n) (ω : Fin r × Fin n → Ω) ↦ Y₀ (ω p)) P :=
    iIndepFun_pi (fun _ ↦ hY₀.aestronglyMeasurable.aemeasurable)
  have hY_ident_orig :
      ∀ p : Fin r × Fin n,
        IdentDistrib (fun ω : Fin r × Fin n → Ω ↦ Y₀ (ω p)) Y₀ P μ := by
    intro p
    refine ⟨hY₀.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval _ p),
      hY₀.aestronglyMeasurable.aemeasurable, ?_⟩
    have hcomp : (fun ω : Fin r × Fin n → Ω ↦ Y₀ (ω p)) = Y₀ ∘ (fun ω ↦ ω p) := rfl
    have hY₀_map : AEMeasurable Y₀ (P.map (fun ω ↦ ω p)) := by
      rw [(MeasureTheory.measurePreserving_eval _ p).map_eq]
      exact hY₀.aestronglyMeasurable.aemeasurable
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hY₀_map (measurable_pi_apply p).aemeasurable,
      (MeasureTheory.measurePreserving_eval _ p).map_eq]
  have hr_pos : 0 < r := by
    have hlog43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    have hlogd : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
    exact Nat.ceil_pos.mpr (by positivity)
  have hn_pos : 0 < n := markovBlockSize_pos _ _ _
  let p₀ : Fin r × Fin n := (⟨0, hr_pos⟩, ⟨0, hn_pos⟩)
  let Y_base : (Fin r × Fin n → Ω) → ℝ := fun ω ↦ Y₀ (ω p₀)
  have hY_base_ident : IdentDistrib Y_base Y₀ P μ := hY_ident_orig p₀
  have hY_base_memLp : MemLp Y_base 2 P := hY_base_ident.memLp_iff.mpr hY₀
  have hY_base_int : P[Y_base] = μ[Y₀] := hY_base_ident.integral_eq
  have hY_base_var : Var[Y_base; P] = Var[Y₀; μ] := hY_base_ident.variance_eq
  have hident_base :
      ∀ p : Fin r × Fin n,
        IdentDistrib (fun ω : Fin r × Fin n → Ω ↦ Y₀ (ω p)) Y_base P P := fun p ↦
    (hY_ident_orig p).trans hY_base_ident.symm
  have hpac : IsPACApprox P est μ[Y₀] ε δ := by
    rw [← hY_base_int]
    exact medianOfMeans_pac_general hn_pos hY_base_memLp (hY_base_int.symm ▸ hmean)
      hY_indep hident_base hε (by norm_num) (by norm_num)
      (by rw [hY_base_var, hY_base_int]; exact markovBlockSize_ge _ _ _)
      (markovRepCount_bound hδ0)
  exact ⟨hpac, markov_total_samples_le Var[Y₀; μ] μ[Y₀] ε δ (variance_nonneg _ _) hmean hε hδ0 hδ1⟩

/-- Asymptotic big-O constant form of Theorem 6 (`main.tex:825`): whenever
$\sigma_Y^2 / (\mu_Y^2 \epsilon^2) \ge 1$ and $\delta \le 1 / 2$, the total sample count
satisfies $N \le C \cdot (\sigma_Y^2 / \mu_Y^2) \epsilon^{-2} \log(1/\delta)$ for the explicit
universal constant $C = 5 \cdot (2 / \log(4/3) + 1 / \log 2)$. -/
theorem markov_sample_complexity_bigO (varY meanY ε δ : ℝ)
    (hvar : 0 ≤ varY) (hmean : 0 < meanY) (hε : 0 < ε) (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hregime : 1 ≤ varY / (meanY ^ 2 * ε ^ 2)) :
    ((markovBlockSize varY meanY ε * markovRepCount δ : ℕ) : ℝ) ≤
      (5 * (2 / Real.log (4 / 3) + 1 / Real.log 2)) *
        (varY / meanY ^ 2 * ε⁻¹ ^ 2 * Real.log (1 / δ)) := by
  have hδ1 : δ < 1 := by linarith
  have htot := markov_total_samples_le varY meanY ε δ hvar hmean hε hδ0 hδ1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log (1 / δ) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ0]
    linarith
  have h1_le_log : 1 ≤ (1 / Real.log 2) * Real.log (1 / δ) := by
    rw [one_div, inv_mul_eq_div, one_le_div hlog2]
    exact hlog2_le
  have hfac1 : 4 * varY / (meanY ^ 2 * ε ^ 2) + 1 ≤ 5 * (varY / (meanY ^ 2 * ε ^ 2)) := by
    rw [mul_div_assoc]
    linarith
  have hfac2 :
      2 / Real.log (4 / 3) * Real.log (1 / δ) + 1 ≤
        (2 / Real.log (4 / 3) + 1 / Real.log 2) * Real.log (1 / δ) := by
    linarith
  have hlogd_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hlog43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  calc
    ((markovBlockSize varY meanY ε * markovRepCount δ : ℕ) : ℝ)
        ≤ (4 * varY / (meanY ^ 2 * ε ^ 2) + 1) *
            (2 / Real.log (4 / 3) * Real.log (1 / δ) + 1) := htot
    _ ≤ (5 * (varY / (meanY ^ 2 * ε ^ 2))) *
          ((2 / Real.log (4 / 3) + 1 / Real.log 2) * Real.log (1 / δ)) :=
        mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
    _ = (5 * (2 / Real.log (4 / 3) + 1 / Real.log 2)) *
          (varY / meanY ^ 2 * ε⁻¹ ^ 2 * Real.log (1 / δ)) := by
        have hmean0 : meanY ≠ 0 := ne_of_gt hmean
        have hε0 : ε ≠ 0 := ne_of_gt hε
        field_simp

end MedianOfMeans

/-! ### 4. Section 1 Bernoulli Scaling, Section 3.2 BRV Corollary, and Concrete Witness -/

section CorollariesAndWitness

private lemma bernoulliMeasure_memLp_id (u : I) :
    MemLp (id : ℝ → ℝ) 2 (bernoulliMeasure (1 : ℝ) 0 u) := by
  have hbd : ∀ᵐ x ∂bernoulliMeasure (1 : ℝ) 0 u, ‖(id : ℝ → ℝ) x‖ ≤ 1 := by
    rw [ae_iff]
    have hsub : {x : ℝ | ¬‖x‖ ≤ 1} ⊆ ({1, 0} : Set ℝ)ᶜ := by
      intro x hx hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl <;> norm_num at hx
    refine measure_mono_null hsub ?_
    exact bernoulliMeasure_apply_of_notMem_of_notMem u
      ((Set.finite_singleton (0 : ℝ) |>.insert 1).measurableSet.compl)
      (by simp) (by simp)
  exact MemLp.of_bound aemeasurable_id.aestronglyMeasurable 1 hbd

/-- **Section 1 Bernoulli / CMC relative variance (`main.tex:222`)**: for a Bernoulli random
variable $Y \sim \mathrm{Ber}(1, 0, u)$ with $u \in (0, 1]$,
$\mu_Y = u$, $\sigma_Y^2 = u (1 - u)$, and $\sigma_Y^2 / \mu_Y^2 = (1 - u) / u \le 1 / u$. -/
theorem bernoulli_relative_variance (u : I) (hu : 0 < (u : ℝ)) :
    let μ := bernoulliMeasure (1 : ℝ) 0 u
    μ[id] = (u : ℝ) ∧
      Var[id; μ] = (u : ℝ) * (1 - (u : ℝ)) ∧
      Var[id; μ] / (μ[id]) ^ 2 = (1 - (u : ℝ)) / (u : ℝ) := by
  intro μ
  have hmean : μ[id] = (u : ℝ) := by
    change ∫ z, z ∂bernoulliMeasure (1 : ℝ) 0 u = (u : ℝ)
    rw [integral_bernoulliMeasure]
    simp
  have hmemLp : MemLp (id : ℝ → ℝ) 2 μ := bernoulliMeasure_memLp_id u
  have hsq : μ[(id : ℝ → ℝ) ^ 2] = (u : ℝ) := by
    change ∫ z, z ^ 2 ∂bernoulliMeasure (1 : ℝ) 0 u = (u : ℝ)
    rw [integral_bernoulliMeasure]
    simp
  have hvar : Var[id; μ] = (u : ℝ) * (1 - (u : ℝ)) := by
    rw [variance_eq_sub hmemLp, hsq, hmean]
    ring
  have hrel : Var[id; μ] / (μ[id]) ^ 2 = (1 - (u : ℝ)) / (u : ℝ) := by
    rw [hvar, hmean]
    have hu0 : (u : ℝ) ≠ 0 := ne_of_gt hu
    field_simp
  exact ⟨hmean, hvar, hrel⟩

/-- **Section 3.2 Bounded Relative Variance (BRV) corollary (`main.tex:397`)**:
if an unbiased estimator $Y$ satisfies $\sigma_Y^2 / \mu_Y^2 \le C$, then the Theorem 6 block
size is bounded independently of $\mu_Y$ by $\max(1, \lceil 4 C / \epsilon^2 \rceil)$. -/
theorem brv_block_size_le {varY meanY ε C : ℝ} (hBRV : varY / meanY ^ 2 ≤ C) :
    markovBlockSize varY meanY ε ≤ max 1 (Nat.ceil (4 * C / ε ^ 2)) := by
  rw [markovBlockSize]
  refine max_le_max_left 1 (Nat.ceil_mono ?_)
  have hrewrite : 4 * varY / (ε ^ 2 * meanY ^ 2) = 4 * (varY / meanY ^ 2) / ε ^ 2 := by ring
  rw [hrewrite]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)

/-- Concrete non-degenerate joint-hypothesis witness for Theorem 6: for a fair Bernoulli($1/2$)
random variable ($\mu = 1/2$, $\sigma^2 = 1/4$) with $\epsilon = 1/2$ and $\delta = 1/2$,
`exists_pac_estimator_sample_complexity` yields a valid PAC estimator with `n = 16`. -/
theorem theorem6_bernoulli_witness :
    let u : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let μ := bernoulliMeasure (1 : ℝ) 0 u
    let n := markovBlockSize Var[id; μ] μ[id] (1 / 2)
    let r := markovRepCount (1 / 2)
    IsPACApprox (Measure.pi (fun _ : Fin r × Fin n ↦ μ))
      (medianOfMeansEstimator r n (fun p ω ↦ ω p)) (1 / 2) (1 / 2) (1 / 2) ∧
      n = 16 := by
  intro u μ n r
  have hber := bernoulli_relative_variance u (by norm_num : (0 : ℝ) < (u : ℝ))
  rcases hber with ⟨hmean, hvar, _⟩
  have hmean' : μ[id] = 1 / 2 := hmean
  have hvar' : Var[id; μ] = 1 / 4 := by rw [hvar]; norm_num
  have hmemLp : MemLp (id : ℝ → ℝ) 2 μ := bernoulliMeasure_memLp_id u
  have hpac := (exists_pac_estimator_sample_complexity hmemLp (by rw [hmean']; norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).1
  have hpac' : IsPACApprox (Measure.pi (fun _ : Fin r × Fin n ↦ μ))
      (medianOfMeansEstimator r n (fun p ω ↦ ω p)) (1 / 2) (1 / 2) (1 / 2) :=
    Eq.subst (motive := fun x ↦ IsPACApprox (Measure.pi (fun _ : Fin r × Fin n ↦ μ))
      (medianOfMeansEstimator r n (fun p ω ↦ ω p)) x (1 / 2) (1 / 2)) hmean' hpac
  have hn16 : n = 16 := by
    simp only [n, markovBlockSize, hvar', hmean']
    have h16 : 4 * (1 / 4 : ℝ) / ((1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2) = (16 : ℕ) := by norm_num
    rw [h16, Nat.ceil_natCast]
    norm_num
  exact ⟨hpac', hn16⟩

end CorollariesAndWitness

end Papers.arxiv_1806_00917
