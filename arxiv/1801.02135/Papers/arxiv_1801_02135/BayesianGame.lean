module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Luo, Yih-Fang Huang, Vijay Gupta, "A
   Consumer Behavior Based Approach to Multi-Stage EV Charging Station Placement",
   arXiv:1801.02135 (v1), https://arxiv.org/abs/1801.02135v1, DOI:
   https://doi.org/10.1109/VTCSpring.2015.7145593. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_1801_02135.Model
public import Papers.arxiv_1801_02135.NestedLogitDemand

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bayesian Game Optimal EV Charging Station Placement

Formalization of Section IV of Chao Luo, Yih-Fang Huang, and Vijay Gupta,
*A Consumer Behavior Based Approach to Multi-Stage EV Charging Station Placement*
(`arXiv:1801.02135v1`).

## Main declarations

* `Papers.arxiv_1801_02135.expectedProviderRevenue` and
  `Papers.arxiv_1801_02135.expectedProviderUtility`: Expected revenue $\mathbb{E}[R_{k,l}]$
  and expected net utility $\mathbb{E}[U_{k,l}]$ over competitor placement profiles $S_{-k}$
  (Section IV, Assumption 1, Remark 1, and equation (19)).
* `Papers.arxiv_1801_02135.binomialCompetitorCountMeasure`: Binomial$(2L, 0.5)$ distribution
  of total competitor charging stations (Section IV, Assumption 1).
* `Papers.arxiv_1801_02135.hasDerivAt_providerProfit_price` and
  `Papers.arxiv_1801_02135.SatisfiesBertrandFOC`: Exact price derivative
  $\partial \Pi_k / \partial p_k$ and Bertrand competition first-order conditions
  (Section IV, Assumption 2, equations (15)–(17)).
* `Papers.arxiv_1801_02135.NonnegTypeSpace`,
  `Papers.arxiv_1801_02135.decisionHypervolume`, and
  `Papers.arxiv_1801_02135.theorem1_strategy_decision_condition`: Decision hypervolume
  $\mathcal{H}(l) \subseteq \mathbb{R}_+^L$ and Theorem 1 (Strategy Decision Condition)
  (Section IV, equations (18)–(20)).
* `Papers.arxiv_1801_02135.isBestResponse_of_mem_decisionHypervolume`,
  `Papers.arxiv_1801_02135.convex_decisionHypervolume`, and
  `Papers.arxiv_1801_02135.pairwiseDisjoint_decisionHypervolume`: Best-response optimality
  via `GameTheory.IsBestResponse`, convexity, and pairwise disjointness of decision regions.

## Source correspondence

* Section IV, Assumption 1 & Remark 1: `expectedProviderRevenue`,
  `binomialCompetitorCountMeasure`, `binomialCompetitorCountMeasure_real_singleton`.
* Section IV, Assumption 2, equations (15)–(17): `hasDerivAt_providerProfit_price`,
  `SatisfiesBertrandFOC`.
* Section IV, Theorem 1, equations (18)–(20): `NonnegTypeSpace`, `decisionHypervolume`,
  `theorem1_strategy_decision_condition`, `isBestResponse_of_mem_decisionHypervolume`,
  `convex_decisionHypervolume`, `pairwiseDisjoint_decisionHypervolume`.
-/

public section

namespace Papers.arxiv_1801_02135

noncomputable section

/-- Total number of charging stations placed by the two competing service providers across
$2L$ candidate slots. -/
def competitorActiveCount {L : ℕ} (sOther : Fin 2 → Fin L → Bool) : ℕ :=
  activeStationCount (sOther 0) + activeStationCount (sOther 1)

lemma competitorActiveCount_def {L : ℕ} (sOther : Fin 2 → Fin L → Bool) :
    competitorActiveCount sOther =
      activeStationCount (sOther 0) + activeStationCount (sOther 1) := by
  unfold competitorActiveCount; rfl

theorem competitorActiveCount_le {L : ℕ} (sOther : Fin 2 → Fin L → Bool) :
    competitorActiveCount sOther ≤ 2 * L := by
  rw [competitorActiveCount_def, activeStationCount_def, activeStationCount_def]
  have h0 : (Finset.univ.filter fun j : Fin L ↦ sOther 0 j = true).card ≤ L :=
    le_trans (Finset.card_filter_le _ _) (by simp)
  have h1 : (Finset.univ.filter fun j : Fin L ↦ sOther 1 j = true).card ≤ L :=
    le_trans (Finset.card_filter_le _ _) (by simp)
  omega

/-- Binomial$(2L, 0.5)$ distribution modeling the total number of charging stations placed
by the two competing service providers under Assumption 1
($S_{-k} \sim \mathrm{Binomial}(2L, 0.5)$). -/
def binomialCompetitorCountMeasure (L : ℕ) : MeasureTheory.Measure ℕ :=
  ProbabilityTheory.binomial (2 * L) ⟨1 / 2, by norm_num⟩

lemma binomialCompetitorCountMeasure_def (L : ℕ) :
    binomialCompetitorCountMeasure L =
      ProbabilityTheory.binomial (2 * L) ⟨1 / 2, by norm_num⟩ := by
  unfold binomialCompetitorCountMeasure; rfl

theorem binomialCompetitorCountMeasure_real_singleton (L m : ℕ) :
    (binomialCompetitorCountMeasure L).real {m} =
      ((2 * L).choose m : ℝ) * (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (2 * L - m) := by
  rw [binomialCompetitorCountMeasure_def, ProbabilityTheory.binomial_real_singleton]
  norm_num

/-- Expected revenue $\mathbb{E}_{S_{-k}}[R_{k,l}] = \sum_{s_{-k}} f(s_{-k}) R_{k,l}(s_{-k})$
of service provider `k` choosing placement strategy `s` under competitor belief PMF `f`
(Section IV, Remark 1 and Theorem 1). -/
def expectedProviderRevenue {L : ℕ} (f : PMF (Fin 2 → Fin L → Bool))
    (revOf : (Fin 2 → Fin L → Bool) → (Fin L → Bool) → ℝ) (s : Fin L → Bool) : ℝ :=
  ∑ sOther : Fin 2 → Fin L → Bool, (f sOther).toReal * revOf sOther s

lemma expectedProviderRevenue_def {L : ℕ} (f : PMF (Fin 2 → Fin L → Bool))
    (revOf : (Fin 2 → Fin L → Bool) → (Fin L → Bool) → ℝ) (s : Fin L → Bool) :
    expectedProviderRevenue f revOf s =
      ∑ sOther : Fin 2 → Fin L → Bool, (f sOther).toReal * revOf sOther s := by
  unfold expectedProviderRevenue; rfl

/-- Expected net utility $\mathbb{E}[U_{k,l}(\Theta_k)] = \mathbb{E}[R_{k,l}] -
\Theta_k^{\mathrm{T}} S_{k,l} - w B_{k,l}$ of service provider `k` with type $\Theta_k$
under placement strategy $S_{k,l}$ (Section IV, equation (19)). -/
def expectedProviderUtility {L : ℕ} (expectedRev : (Fin L → Bool) → ℝ)
    (w : ℝ) (disturbance : (Fin L → Bool) → ℝ)
    (θ : Fin L → ℝ) (s : Fin L → Bool) : ℝ :=
  expectedRev s - setupCost θ s - w * disturbance s

lemma expectedProviderUtility_def {L : ℕ} (expectedRev : (Fin L → Bool) → ℝ)
    (w : ℝ) (disturbance : (Fin L → Bool) → ℝ)
    (θ : Fin L → ℝ) (s : Fin L → Bool) :
    expectedProviderUtility expectedRev w disturbance θ s =
      expectedRev s - setupCost θ s - w * disturbance s := by
  unfold expectedProviderUtility; rfl

/-- Exact derivative $\frac{\partial \Pi_k}{\partial p_k}$ of service provider `k`'s total
profit with respect to its uniform retail price $p_k$ under nested logit demand
(Section IV, equations (15)–(17)). -/
theorem hasDerivAt_providerProfit_price {N L : ℕ} [NeZero L]
    {σ : Fin 3 → ℝ} (hσ : ∀ t : Fin 3, σ t ≠ 0)
    (k : Fin 3) (energy : Fin N → ℝ) (w : Fin N → Fin 3 → ℝ)
    (α_k : ℝ) (base : Fin N → Fin L → ℝ)
    (v_other : Fin N → Fin 3 → Fin L → ℝ)
    (lmp θ : Fin L → ℝ) (s : Fin L → Bool) (p₀ : ℝ) :
    HasDerivAt
      (fun p ↦ providerProfit p lmp
        (expectedChargingDemand energy
          (fun n ↦ nestedLogitProb σ
            (fun t l ↦ totalObservableUtility (w n t)
              (if t = k then α_k * p + base n l else v_other n t l))) k)
        θ s)
      ((∑ j : Fin L, ∑ n : Fin N, energy n *
          nestedLogitProb σ
            (fun t l ↦ totalObservableUtility (w n t)
              (if t = k then α_k * p₀ + base n l else v_other n t l)) k j *
          placementIndicator s j) +
        ∑ j : Fin L, ∑ n : Fin N, (p₀ - lmp j) * energy n *
          (α_k * nestedLogitProb σ
            (fun t l ↦ totalObservableUtility (w n t)
              (if t = k then α_k * p₀ + base n l else v_other n t l)) k j *
            (1 - ∑ l : Fin L, nestedLogitProb σ
              (fun t l ↦ totalObservableUtility (w n t)
                (if t = k then α_k * p₀ + base n l else v_other n t l)) k l)) *
          placementIndicator s j)
      p₀ := by
  have hdemand : ∀ j : Fin L,
      HasDerivAt
        (fun p ↦ expectedChargingDemand energy
          (fun n ↦ nestedLogitProb σ
            (fun t l ↦ totalObservableUtility (w n t)
              (if t = k then α_k * p + base n l else v_other n t l))) k j)
        (∑ n : Fin N, energy n *
          (α_k * nestedLogitProb σ
            (fun t l ↦ totalObservableUtility (w n t)
              (if t = k then α_k * p₀ + base n l else v_other n t l)) k j *
            (1 - ∑ l : Fin L, nestedLogitProb σ
              (fun t l ↦ totalObservableUtility (w n t)
                (if t = k then α_k * p₀ + base n l else v_other n t l)) k l)))
        p₀ := by
    intro j
    have hfun :
        (fun p ↦ expectedChargingDemand energy
          (fun n ↦ nestedLogitProb σ
            (fun t l ↦ totalObservableUtility (w n t)
              (if t = k then α_k * p + base n l else v_other n t l))) k j) =
        fun p ↦ ∑ n : Fin N, energy n *
          nestedLogitProb σ
            (fun t l ↦ totalObservableUtility (w n t)
              (if t = k then α_k * p + base n l else v_other n t l)) k j := by
      ext p; rw [expectedChargingDemand_def]
    rw [hfun]
    exact HasDerivAt.fun_sum fun n _ ↦
      (hasDerivAt_nestedLogitProb_price hσ k (w n) α_k (base n) (v_other n) j p₀).const_mul
        (energy n)
  have hterm : ∀ j : Fin L,
      HasDerivAt
        (fun p ↦ (p - lmp j) *
          expectedChargingDemand energy
            (fun n ↦ nestedLogitProb σ
              (fun t l ↦ totalObservableUtility (w n t)
                (if t = k then α_k * p + base n l else v_other n t l))) k j *
          placementIndicator s j)
        ((1 * expectedChargingDemand energy
            (fun n ↦ nestedLogitProb σ
              (fun t l ↦ totalObservableUtility (w n t)
                (if t = k then α_k * p₀ + base n l else v_other n t l))) k j +
          (p₀ - lmp j) *
            ∑ n : Fin N, energy n *
              (α_k * nestedLogitProb σ
                (fun t l ↦ totalObservableUtility (w n t)
                  (if t = k then α_k * p₀ + base n l else v_other n t l)) k j *
                (1 - ∑ l : Fin L, nestedLogitProb σ
                  (fun t l ↦ totalObservableUtility (w n t)
                    (if t = k then α_k * p₀ + base n l else v_other n t l)) k l))) *
          placementIndicator s j)
        p₀ := by
    intro j
    have hp : HasDerivAt (fun p ↦ p - lmp j) 1 p₀ :=
      (hasDerivAt_id p₀).sub_const (lmp j)
    exact (hp.mul (hdemand j)).mul_const (placementIndicator s j)
  have hrev :
      HasDerivAt
        (fun p ↦ providerRevenue p lmp
          (expectedChargingDemand energy
            (fun n ↦ nestedLogitProb σ
              (fun t l ↦ totalObservableUtility (w n t)
                (if t = k then α_k * p + base n l else v_other n t l))) k)
          s)
        (∑ j : Fin L,
          (1 * expectedChargingDemand energy
              (fun n ↦ nestedLogitProb σ
                (fun t l ↦ totalObservableUtility (w n t)
                  (if t = k then α_k * p₀ + base n l else v_other n t l))) k j +
            (p₀ - lmp j) *
              ∑ n : Fin N, energy n *
                (α_k * nestedLogitProb σ
                  (fun t l ↦ totalObservableUtility (w n t)
                    (if t = k then α_k * p₀ + base n l else v_other n t l)) k j *
                  (1 - ∑ l : Fin L, nestedLogitProb σ
                    (fun t l ↦ totalObservableUtility (w n t)
                      (if t = k then α_k * p₀ + base n l else v_other n t l)) k l))) *
            placementIndicator s j)
        p₀ := by
    have hfun :
        (fun p ↦ providerRevenue p lmp
          (expectedChargingDemand energy
            (fun n ↦ nestedLogitProb σ
              (fun t l ↦ totalObservableUtility (w n t)
                (if t = k then α_k * p + base n l else v_other n t l))) k)
          s) =
        fun p ↦ ∑ j : Fin L, (p - lmp j) *
          expectedChargingDemand energy
            (fun n ↦ nestedLogitProb σ
              (fun t l ↦ totalObservableUtility (w n t)
                (if t = k then α_k * p + base n l else v_other n t l))) k j *
          placementIndicator s j := by
      ext p; rw [providerRevenue_def]
    rw [hfun]
    exact HasDerivAt.fun_sum fun j _ ↦ hterm j
  have hprof_fun :
      (fun p ↦ providerProfit p lmp
        (expectedChargingDemand energy
          (fun n ↦ nestedLogitProb σ
            (fun t l ↦ totalObservableUtility (w n t)
              (if t = k then α_k * p + base n l else v_other n t l))) k)
        θ s) =
      fun p ↦ providerRevenue p lmp
        (expectedChargingDemand energy
          (fun n ↦ nestedLogitProb σ
            (fun t l ↦ totalObservableUtility (w n t)
              (if t = k then α_k * p + base n l else v_other n t l))) k)
        s - setupCost θ s := by
    ext p; rw [providerProfit_def]
  rw [hprof_fun]
  convert hrev.sub_const (setupCost θ s) using 1
  simp_rw [expectedChargingDemand_def, add_mul, Finset.sum_add_distrib, one_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- First-order condition for Bertrand price competition across the three service providers:
for each provider $k \in \{1, 2, 3\}$, $\partial \Pi_k / \partial p_k = 0$
(Section IV, Assumption 2, equations (15)–(17)). -/
def SatisfiesBertrandFOC {N L : ℕ} (energy : Fin N → ℝ)
    (choiceProb : Fin N → Fin 3 → Fin L → ℝ)
    (dChoiceProb : Fin N → Fin 3 → Fin L → ℝ)
    (price : Fin 3 → ℝ) (lmp : Fin 3 → Fin L → ℝ)
    (strat : Fin 3 → Fin L → Bool) : Prop :=
  ∀ k : Fin 3,
    (∑ n : Fin N, ∑ j : Fin L,
        energy n * choiceProb n k j * placementIndicator (strat k) j) +
      (∑ n : Fin N, ∑ j : Fin L,
        (price k - lmp k j) * energy n * dChoiceProb n k j *
          placementIndicator (strat k) j) = 0

lemma satisfiesBertrandFOC_def {N L : ℕ} (energy : Fin N → ℝ)
    (choiceProb : Fin N → Fin 3 → Fin L → ℝ)
    (dChoiceProb : Fin N → Fin 3 → Fin L → ℝ)
    (price : Fin 3 → ℝ) (lmp : Fin 3 → Fin L → ℝ)
    (strat : Fin 3 → Fin L → Bool) :
    SatisfiesBertrandFOC energy choiceProb dChoiceProb price lmp strat =
      ∀ k : Fin 3,
        (∑ n : Fin N, ∑ j : Fin L,
            energy n * choiceProb n k j * placementIndicator (strat k) j) +
          (∑ n : Fin N, ∑ j : Fin L,
            (price k - lmp k j) * energy n * dChoiceProb n k j *
              placementIndicator (strat k) j) = 0 := by
  unfold SatisfiesBertrandFOC; rfl

/-- Nonnegative type space $\mathbb{R}_+^L = \{\Theta_k \in \mathbb{R}^L : \theta_{i,k} \ge 0\}$
of candidate charging-station setup costs (Section IV, Theorem 1). -/
def NonnegTypeSpace (L : ℕ) : Set (Fin L → ℝ) :=
  {θ | ∀ i : Fin L, 0 ≤ θ i}

lemma mem_nonnegTypeSpace_iff {L : ℕ} {θ : Fin L → ℝ} :
    θ ∈ NonnegTypeSpace L ↔ ∀ i : Fin L, 0 ≤ θ i := by
  unfold NonnegTypeSpace; exact Iff.rfl

/-- Decision hypervolume
$\mathcal{H}(l) = \{\Theta_k \in \mathbb{R}_+^L :
\Theta_k^{\mathrm{T}}(S_{k,j} - S_{k,l}) - (\mathbb{E}R_{k,j} - \mathbb{E}R_{k,l}) +
w(B_{k,j} - B_{k,l}) > 0;\ \forall j \neq l\}$
in which service provider `k` strictly prefers placement strategy `s_l` (Section IV,
Theorem 1, equation (18)). -/
def decisionHypervolume {L : ℕ} (expectedRev : (Fin L → Bool) → ℝ)
    (w : ℝ) (disturbance : (Fin L → Bool) → ℝ) (s_l : Fin L → Bool) :
    Set (Fin L → ℝ) :=
  {θ ∈ NonnegTypeSpace L |
    ∀ s_j : Fin L → Bool, s_j ≠ s_l →
      (∑ i : Fin L, θ i * (placementIndicator s_j i - placementIndicator s_l i)) -
        (expectedRev s_j - expectedRev s_l) +
        w * (disturbance s_j - disturbance s_l) > 0}

lemma mem_decisionHypervolume_iff {L : ℕ} {expectedRev : (Fin L → Bool) → ℝ}
    {w : ℝ} {disturbance : (Fin L → Bool) → ℝ} {s_l : Fin L → Bool} {θ : Fin L → ℝ} :
    θ ∈ decisionHypervolume expectedRev w disturbance s_l ↔
      θ ∈ NonnegTypeSpace L ∧
      ∀ s_j : Fin L → Bool, s_j ≠ s_l →
        (∑ i : Fin L, θ i * (placementIndicator s_j i - placementIndicator s_l i)) -
          (expectedRev s_j - expectedRev s_l) +
          w * (disturbance s_j - disturbance s_l) > 0 := by
  unfold decisionHypervolume; exact Iff.rfl

/-- **Theorem 1 (Strategy Decision Condition)**: For any nonnegative setup cost vector
$\Theta_k \in \mathbb{R}_+^L$, $\Theta_k$ lies in the decision hypervolume $\mathcal{H}(l)$ if
and only if placement strategy $S_{k,l}$ strictly maximizes expected utility
$\mathbb{E}[U_{k,l}] = \mathbb{E}[R_{k,l}] - \Theta_k^{\mathrm{T}} S_{k,l} - w B_{k,l}$
over all alternative strategies $S_{k,j} \neq S_{k,l}$ (Section IV, Theorem 1,
equations (18)–(20)). -/
theorem theorem1_strategy_decision_condition {L : ℕ}
    (expectedRev : (Fin L → Bool) → ℝ) (w : ℝ) (disturbance : (Fin L → Bool) → ℝ)
    {θ : Fin L → ℝ} (hθ : θ ∈ NonnegTypeSpace L) (s_l : Fin L → Bool) :
    θ ∈ decisionHypervolume expectedRev w disturbance s_l ↔
      ∀ s_j : Fin L → Bool, s_j ≠ s_l →
        expectedProviderUtility expectedRev w disturbance θ s_j <
          expectedProviderUtility expectedRev w disturbance θ s_l := by
  rw [mem_decisionHypervolume_iff]
  refine ⟨fun h s_j hne ↦ ?_, fun h ↦ ⟨hθ, fun s_j hne ↦ ?_⟩⟩
  · have hineq := h.2 s_j hne
    rw [expectedProviderUtility_def, expectedProviderUtility_def, setupCost_def, setupCost_def]
    have hdiff :
        (∑ i : Fin L, θ i * (placementIndicator s_j i - placementIndicator s_l i)) =
          (∑ i : Fin L, θ i * placementIndicator s_j i) -
            ∑ i : Fin L, θ i * placementIndicator s_l i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  · have hult := h s_j hne
    rw [expectedProviderUtility_def, expectedProviderUtility_def, setupCost_def, setupCost_def]
      at hult
    have hdiff :
        (∑ i : Fin L, θ i * (placementIndicator s_j i - placementIndicator s_l i)) =
          (∑ i : Fin L, θ i * placementIndicator s_j i) -
            ∑ i : Fin L, θ i * placementIndicator s_l i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith

/-- If $\Theta_k \in \mathcal{H}(l)$, then placement strategy $S_{k,l}$ is a best response
(`GameTheory.IsBestResponse`) in the three-provider interim expected-utility game. -/
theorem isBestResponse_of_mem_decisionHypervolume {L : ℕ}
    (expectedRev : Fin 3 → (Fin L → Bool) → ℝ) (w : ℝ)
    (disturbance : Fin 3 → (Fin L → Bool) → ℝ) (θ : Fin 3 → Fin L → ℝ)
    (k : Fin 3) {s_l : Fin L → Bool}
    (hmem : θ k ∈ decisionHypervolume (expectedRev k) w (disturbance k) s_l)
    (prof : Fin 3 → Fin L → Bool) :
    GameTheory.IsBestResponse
      (fun i (x : Fin 3 → Fin L → Bool) ↦
        expectedProviderUtility (expectedRev i) w (disturbance i) (θ i) (x i))
      k prof s_l := by
  rw [GameTheory.isBestResponse_iff]
  intro s_j
  simp only [Function.update_self]
  by_cases hne : s_j = s_l
  · subst hne; exact le_rfl
  · have hθ : θ k ∈ NonnegTypeSpace L := (mem_decisionHypervolume_iff.mp hmem).1
    exact le_of_lt
      ((theorem1_strategy_decision_condition (expectedRev k) w (disturbance k) hθ s_l).mp
        hmem s_j hne)

/-- Uniqueness of the optimal placement strategy inside $\mathcal{H}(l)$: no distinct
strategy $S_{k,j} \neq S_{k,l}$ can achieve at least the same expected utility. -/
theorem unique_optimal_strategy_of_mem_decisionHypervolume {L : ℕ}
    {expectedRev : (Fin L → Bool) → ℝ} {w : ℝ} {disturbance : (Fin L → Bool) → ℝ}
    {θ : Fin L → ℝ} {s_l s_j : Fin L → Bool}
    (hmem : θ ∈ decisionHypervolume expectedRev w disturbance s_l)
    (hge : expectedProviderUtility expectedRev w disturbance θ s_l ≤
      expectedProviderUtility expectedRev w disturbance θ s_j) :
    s_j = s_l := by
  by_contra hne
  have hθ : θ ∈ NonnegTypeSpace L := (mem_decisionHypervolume_iff.mp hmem).1
  have hlt :=
    (theorem1_strategy_decision_condition expectedRev w disturbance hθ s_l).mp hmem s_j hne
  linarith

/-- Convexity of the decision hypervolume $\mathcal{H}(l)$ in $\mathbb{R}_+^L$. -/
theorem convex_decisionHypervolume {L : ℕ}
    (expectedRev : (Fin L → Bool) → ℝ) (w : ℝ) (disturbance : (Fin L → Bool) → ℝ)
    (s_l : Fin L → Bool) :
    Convex ℝ (decisionHypervolume expectedRev w disturbance s_l) := by
  intro θ₁ h₁ θ₂ h₂ a b ha hb hab
  rw [mem_decisionHypervolume_iff] at h₁ h₂ ⊢
  refine ⟨fun i ↦ ?_, fun s_j hne ↦ ?_⟩
  · dsimp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h₁.1 i)) (mul_nonneg hb (h₂.1 i))
  · have hg₁ := h₁.2 s_j hne
    have hg₂ := h₂.2 s_j hne
    have hlin :
        (∑ i : Fin L, (a • θ₁ + b • θ₂) i *
          (placementIndicator s_j i - placementIndicator s_l i)) -
          (expectedRev s_j - expectedRev s_l) +
          w * (disturbance s_j - disturbance s_l) =
        a * ((∑ i : Fin L, θ₁ i * (placementIndicator s_j i - placementIndicator s_l i)) -
          (expectedRev s_j - expectedRev s_l) +
          w * (disturbance s_j - disturbance s_l)) +
        b * ((∑ i : Fin L, θ₂ i * (placementIndicator s_j i - placementIndicator s_l i)) -
          (expectedRev s_j - expectedRev s_l) +
          w * (disturbance s_j - disturbance s_l)) := by
      have hsum :
          (∑ i : Fin L, (a • θ₁ + b • θ₂) i *
            (placementIndicator s_j i - placementIndicator s_l i)) =
          a * (∑ i : Fin L, θ₁ i * (placementIndicator s_j i - placementIndicator s_l i)) +
          b * (∑ i : Fin L, θ₂ i * (placementIndicator s_j i - placementIndicator s_l i)) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum]
        refine congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun i _ ↦ by ring)
          (Finset.sum_congr rfl fun i _ ↦ by ring)
      rw [hsum]
      calc
        a * (∑ i : Fin L, θ₁ i * (placementIndicator s_j i - placementIndicator s_l i)) +
            b * (∑ i : Fin L, θ₂ i * (placementIndicator s_j i - placementIndicator s_l i)) -
            (expectedRev s_j - expectedRev s_l) +
            w * (disturbance s_j - disturbance s_l)
          = a * (∑ i : Fin L, θ₁ i * (placementIndicator s_j i - placementIndicator s_l i)) +
              b * (∑ i : Fin L, θ₂ i * (placementIndicator s_j i - placementIndicator s_l i)) -
              (a + b) * (expectedRev s_j - expectedRev s_l) +
              (a + b) * (w * (disturbance s_j - disturbance s_l)) := by
            rw [hab, one_mul, one_mul]
        _ = _ := by ring
    rw [hlin]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab
      rw [hab, zero_mul, zero_add, one_mul]
      exact hg₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hg₁) (mul_nonneg hb (le_of_lt hg₂))

/-- Pairwise disjointness of decision hypervolumes $\mathcal{H}(l_1)$ and $\mathcal{H}(l_2)$
for distinct placement strategies $S_{k,l_1} \neq S_{k,l_2}$. -/
theorem pairwiseDisjoint_decisionHypervolume {L : ℕ}
    (expectedRev : (Fin L → Bool) → ℝ) (w : ℝ) (disturbance : (Fin L → Bool) → ℝ) :
    Set.PairwiseDisjoint Set.univ (decisionHypervolume expectedRev w disturbance) := by
  intro s₁ _ s₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro θ h₁ h₂
  have hθ : θ ∈ NonnegTypeSpace L := (mem_decisionHypervolume_iff.mp h₁).1
  have hlt₁ :=
    (theorem1_strategy_decision_condition expectedRev w disturbance hθ s₁).mp h₁ s₂ hne.symm
  have hlt₂ :=
    (theorem1_strategy_decision_condition expectedRev w disturbance hθ s₂).mp h₂ s₁ hne
  linarith

/-- Non-vacuity verification on a concrete 2-location, 3-provider, 2-EV instance: all model
hypotheses hold jointly and the decision hypervolume $\mathcal{H}(s^\star)$ for placing a
station at location `0` only is nonempty and contains $\Theta_k = (2, 9) \in \mathbb{R}_+^2$. -/
theorem benchmark_two_location_decisionHypervolume_nonempty :
    let σ : Fin 3 → ℝ := ![0.5, 0.6, 0.8]
    let u : Fin 2 → Fin 3 → Fin 2 → ℝ :=
      fun n t l ↦ (n.val : ℝ) * 0.2 - (t.val : ℝ) * 0.3 + (l.val : ℝ) * 0.1
    let energy : Fin 2 → ℝ := ![15, 25]
    let expectedRev : (Fin 2 → Bool) → ℝ := fun s ↦
      (if s 0 then 12 else 0) + (if s 1 then 10 else 0)
    let disturbance : (Fin 2 → Bool) → ℝ := fun s ↦
      (if s 0 then 1 else 0) + (if s 1 then 2 else 0)
    let θ : Fin 2 → ℝ := ![2, 9]
    let sStar : Fin 2 → Bool := fun j ↦ decide (j = 0)
    (∀ n : Fin 2, ∑ k : Fin 3, ∑ j : Fin 2, nestedLogitProb σ (u n) k j = 1) ∧
    (∑ k : Fin 3, ∑ j : Fin 2,
      expectedChargingDemand energy (fun n ↦ nestedLogitProb σ (u n)) k j = 40) ∧
    θ ∈ decisionHypervolume expectedRev 1 disturbance sStar := by
  intro σ u energy expectedRev disturbance θ sStar
  refine ⟨fun n ↦ sum_nestedLogitProb_eq_one σ (u n), ?_, ?_⟩
  · rw [sum_expectedChargingDemand_eq_total_energy energy
      (fun n ↦ sum_nestedLogitProb_eq_one σ (u n))]
    simp [energy, Fin.sum_univ_two]
    norm_num
  · rw [mem_decisionHypervolume_iff]
    refine ⟨fun i ↦ ?_, fun s_j hne ↦ ?_⟩
    · fin_cases i <;> simp [θ]
    · simp only [Fin.sum_univ_two, expectedRev, disturbance, θ, sStar, placementIndicator_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, decide_true, ↓reduceIte]
      have hcases : (s_j 0 = false ∧ s_j 1 = false) ∨
          (s_j 0 = false ∧ s_j 1 = true) ∨
          (s_j 0 = true ∧ s_j 1 = true) := by
        cases h0 : s_j 0 <;> cases h1 : s_j 1
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exfalso
          apply hne
          ext i
          fin_cases i <;> simp [sStar, h0, h1]
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        simp [h0, h1] <;> norm_num

end

end Papers.arxiv_1801_02135
