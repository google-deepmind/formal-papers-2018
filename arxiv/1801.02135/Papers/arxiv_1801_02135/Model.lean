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

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Stage EV Charging Station Placement Model

Formalization of Section II of Chao Luo, Yih-Fang Huang, and Vijay Gupta,
*A Consumer Behavior Based Approach to Multi-Stage EV Charging Station Placement*
(`arXiv:1801.02135v1`).

## Main declarations

* `Papers.arxiv_1801_02135.placementIndicator`: Real indicator $s_{j,k} \in \{0, 1\}$ of a
  Boolean charging-station placement strategy $S_k \in \{0, 1\}^L$.
* `Papers.arxiv_1801_02135.providerRevenue` and `Papers.arxiv_1801_02135.providerProfit`:
  Total revenue $R_k$ and total profit $\Pi_k$ of service provider $k$ (Section II-A,
  equations (1)–(2)).
* `Papers.arxiv_1801_02135.gridDisturbance`: Power grid disturbance $B$ measured by the
  squared $2$-norm deviation of generator real and reactive power outputs on
  `EuclideanSpace ℝ (Fin M)` (Section II-B, equation (3)).
* `Papers.arxiv_1801_02135.avgDelayProb`, `Papers.arxiv_1801_02135.avgServiceCoverage`, and
  `Papers.arxiv_1801_02135.SatisfiesQoS`: Quality-of-Service metrics $\Upsilon_k, \Xi_k$ and
  upper-bound constraints (Section II-C, equation (4); Section II-D, equation (7)).
* `Papers.arxiv_1801_02135.providerUtility` and `Papers.arxiv_1801_02135.IsStageExtension`:
  Service provider net utility $U_k = \Pi_k - w B_k$ and multi-stage cumulative placement
  constraint (Section II-D, equations (5)–(6)).

## Source correspondence

* Section II-A, equations (1)–(2): `providerRevenue`, `providerProfit`,
  `providerProfit_eq_sales_sub_cost_sub_setup`.
* Section II-B, equation (3): `gridDisturbance`, `gridDisturbance_eq_sum`.
* Section II-C–D, equations (4)–(7): `avgDelayProb`, `avgServiceCoverage`, `SatisfiesQoS`,
  `providerUtility`, `IsStageExtension`.
-/

public section

namespace Papers.arxiv_1801_02135

noncomputable section

/-- Real-valued binary placement indicator $s_{j,k} \in \{0, 1\}$ for candidate location `j`
under Boolean placement decision `s : Fin L → Bool`. -/
def placementIndicator {L : ℕ} (s : Fin L → Bool) (j : Fin L) : ℝ :=
  if s j then 1 else 0

lemma placementIndicator_def {L : ℕ} (s : Fin L → Bool) (j : Fin L) :
    placementIndicator s j = if s j then 1 else 0 := by
  unfold placementIndicator; rfl

@[simp]
lemma placementIndicator_true {L : ℕ} {s : Fin L → Bool} {j : Fin L} (hj : s j = true) :
    placementIndicator s j = 1 := by
  simp [placementIndicator, hj]

@[simp]
lemma placementIndicator_false {L : ℕ} {s : Fin L → Bool} {j : Fin L} (hj : s j = false) :
    placementIndicator s j = 0 := by
  simp [placementIndicator, hj]

theorem placementIndicator_nonneg {L : ℕ} (s : Fin L → Bool) (j : Fin L) :
    0 ≤ placementIndicator s j := by
  cases h : s j <;> simp [h]

theorem placementIndicator_le_one {L : ℕ} (s : Fin L → Bool) (j : Fin L) :
    placementIndicator s j ≤ 1 := by
  cases h : s j <;> simp [h]

/-- Number of candidate locations selected by placement strategy `s : Fin L → Bool`. -/
def activeStationCount {L : ℕ} (s : Fin L → Bool) : ℕ :=
  (Finset.univ.filter fun j ↦ s j = true).card

lemma activeStationCount_def {L : ℕ} (s : Fin L → Bool) :
    activeStationCount s = (Finset.univ.filter fun j ↦ s j = true).card := by
  unfold activeStationCount; rfl

theorem sum_placementIndicator_eq_activeStationCount {L : ℕ} (s : Fin L → Bool) :
    ∑ j : Fin L, placementIndicator s j = (activeStationCount s : ℝ) := by
  simp [placementIndicator, activeStationCount, Finset.sum_boole]

/-- Total revenue $R_k = \sum_{j=1}^L (p_k - c_{j,k}) \psi_{j,k} s_{j,k}$ of a charging
service provider with uniform retail price `p`, locational marginal prices `lmp`, expected
candidate demands `demand`, and placement decision `s` (Section II-A, equation (2)). -/
def providerRevenue {L : ℕ} (p : ℝ) (lmp demand : Fin L → ℝ) (s : Fin L → Bool) : ℝ :=
  ∑ j : Fin L, (p - lmp j) * demand j * placementIndicator s j

lemma providerRevenue_def {L : ℕ} (p : ℝ) (lmp demand : Fin L → ℝ) (s : Fin L → Bool) :
    providerRevenue p lmp demand s =
      ∑ j : Fin L, (p - lmp j) * demand j * placementIndicator s j := by
  unfold providerRevenue; rfl

/-- Decomposition of total revenue into gross electricity sales minus wholesale LMP purchase
cost (Section II-A, equation (2)). -/
theorem providerRevenue_eq_sales_sub_cost {L : ℕ} (p : ℝ) (lmp demand : Fin L → ℝ)
    (s : Fin L → Bool) :
    providerRevenue p lmp demand s =
      p * (∑ j : Fin L, demand j * placementIndicator s j) -
        ∑ j : Fin L, lmp j * demand j * placementIndicator s j := by
  simp only [providerRevenue, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

@[simp]
theorem providerRevenue_const_false {L : ℕ} (p : ℝ) (lmp demand : Fin L → ℝ) :
    providerRevenue p lmp demand (fun _ ↦ false) = 0 := by
  simp [providerRevenue]

theorem providerRevenue_nonneg {L : ℕ} {p : ℝ} {lmp demand : Fin L → ℝ}
    (hp : ∀ j : Fin L, lmp j ≤ p) (hd : ∀ j : Fin L, 0 ≤ demand j) (s : Fin L → Bool) :
    0 ≤ providerRevenue p lmp demand s := by
  refine Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hp j)) (hd j)) (placementIndicator_nonneg s j)

/-- Total setup cost $\Theta_k^{\mathrm{T}} S_k = \sum_{j=1}^L \theta_{j,k} s_{j,k}$ of
station placement strategy `s` under candidate setup cost vector `θ` (Section II-A). -/
def setupCost {L : ℕ} (θ : Fin L → ℝ) (s : Fin L → Bool) : ℝ :=
  ∑ j : Fin L, θ j * placementIndicator s j

lemma setupCost_def {L : ℕ} (θ : Fin L → ℝ) (s : Fin L → Bool) :
    setupCost θ s = ∑ j : Fin L, θ j * placementIndicator s j := by
  unfold setupCost; rfl

@[simp]
theorem setupCost_const_false {L : ℕ} (θ : Fin L → ℝ) :
    setupCost θ (fun _ ↦ false) = 0 := by
  simp [setupCost]

theorem setupCost_nonneg {L : ℕ} {θ : Fin L → ℝ} (hθ : ∀ j : Fin L, 0 ≤ θ j)
    (s : Fin L → Bool) : 0 ≤ setupCost θ s :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hθ j) (placementIndicator_nonneg s j)

/-- Total profit $\Pi_k = R_k - \Theta_k^{\mathrm{T}} S_k$ of a charging service provider
(Section II-A, equation (1)). -/
def providerProfit {L : ℕ} (p : ℝ) (lmp demand θ : Fin L → ℝ) (s : Fin L → Bool) : ℝ :=
  providerRevenue p lmp demand s - setupCost θ s

lemma providerProfit_def {L : ℕ} (p : ℝ) (lmp demand θ : Fin L → ℝ) (s : Fin L → Bool) :
    providerProfit p lmp demand θ s = providerRevenue p lmp demand s - setupCost θ s := by
  unfold providerProfit; rfl

/-- Expansion of total profit as gross sales minus wholesale electricity purchase cost minus
total station setup cost (Section II-A, equation (1)). -/
theorem providerProfit_eq_sales_sub_cost_sub_setup {L : ℕ} (p : ℝ) (lmp demand θ : Fin L → ℝ)
    (s : Fin L → Bool) :
    providerProfit p lmp demand θ s =
      p * (∑ j : Fin L, demand j * placementIndicator s j) -
        (∑ j : Fin L, lmp j * demand j * placementIndicator s j) -
        ∑ j : Fin L, θ j * placementIndicator s j := by
  rw [providerProfit, providerRevenue_eq_sales_sub_cost, setupCost]

@[simp]
theorem providerProfit_const_false {L : ℕ} (p : ℝ) (lmp demand θ : Fin L → ℝ) :
    providerProfit p lmp demand θ (fun _ ↦ false) = 0 := by
  simp [providerProfit]

/-- Power grid disturbance $B = \|P_g^{\mathrm{base}} - P_g^{\mathrm{EV}}\|_2^2 +
\|Q_g^{\mathrm{base}} - Q_g^{\mathrm{EV}}\|_2^2$ across `M` generators (Section II-B,
equation (3)). -/
def gridDisturbance {M : ℕ} (pBase pEV qBase qEV : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ‖pBase - pEV‖ ^ 2 + ‖qBase - qEV‖ ^ 2

lemma gridDisturbance_def {M : ℕ} (pBase pEV qBase qEV : EuclideanSpace ℝ (Fin M)) :
    gridDisturbance pBase pEV qBase qEV = ‖pBase - pEV‖ ^ 2 + ‖qBase - qEV‖ ^ 2 := by
  unfold gridDisturbance; rfl

/-- Coordinate sum representation of the power grid disturbance metric on
`EuclideanSpace ℝ (Fin M)`. -/
theorem gridDisturbance_eq_sum {M : ℕ} (pBase pEV qBase qEV : EuclideanSpace ℝ (Fin M)) :
    gridDisturbance pBase pEV qBase qEV =
      (∑ m : Fin M, (pBase.ofLp m - pEV.ofLp m) ^ 2) +
        ∑ m : Fin M, (qBase.ofLp m - qEV.ofLp m) ^ 2 := by
  simp [gridDisturbance, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

theorem gridDisturbance_nonneg {M : ℕ} (pBase pEV qBase qEV : EuclideanSpace ℝ (Fin M)) :
    0 ≤ gridDisturbance pBase pEV qBase qEV := by
  unfold gridDisturbance
  positivity

theorem gridDisturbance_eq_zero_iff {M : ℕ} (pBase pEV qBase qEV : EuclideanSpace ℝ (Fin M)) :
    gridDisturbance pBase pEV qBase qEV = 0 ↔ pBase = pEV ∧ qBase = qEV := by
  unfold gridDisturbance
  constructor
  · intro h
    have hp : ‖pBase - pEV‖ ^ 2 = 0 := by
      have h1 : 0 ≤ ‖pBase - pEV‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ ‖qBase - qEV‖ ^ 2 := sq_nonneg _
      linarith
    have hq : ‖qBase - qEV‖ ^ 2 = 0 := by linarith
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp)),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hq))⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Average service delay probability $\Upsilon_k = \frac{1}{N} \sum_{i=1}^N \upsilon_{i,k}$
across `N` EV owners (Section II-C, equation (4)). -/
def avgDelayProb {N : ℕ} (delay : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, delay i) / (N : ℝ)

lemma avgDelayProb_def {N : ℕ} (delay : Fin N → ℝ) :
    avgDelayProb delay = (∑ i : Fin N, delay i) / (N : ℝ) := by
  unfold avgDelayProb; rfl

/-- Average service coverage $\Xi_k = \frac{1}{N} \sum_{i=1}^N \xi_{i,k}$ across `N` EV owners
(Section II-C, equation (4)). -/
def avgServiceCoverage {N : ℕ} (coverage : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, coverage i) / (N : ℝ)

lemma avgServiceCoverage_def {N : ℕ} (coverage : Fin N → ℝ) :
    avgServiceCoverage coverage = (∑ i : Fin N, coverage i) / (N : ℝ) := by
  unfold avgServiceCoverage; rfl

/-- Quality-of-Service constraints $\Upsilon_k \le \Upsilon^0$ and $\Xi_k \le \Xi^0$
(Section II-D, equation (7)). -/
def SatisfiesQoS {N : ℕ} (delay coverage : Fin N → ℝ) (delayBound coverageBound : ℝ) : Prop :=
  avgDelayProb delay ≤ delayBound ∧ avgServiceCoverage coverage ≤ coverageBound

lemma satisfiesQoS_def {N : ℕ} (delay coverage : Fin N → ℝ) (delayBound coverageBound : ℝ) :
    SatisfiesQoS delay coverage delayBound coverageBound =
      (avgDelayProb delay ≤ delayBound ∧ avgServiceCoverage coverage ≤ coverageBound) := by
  unfold SatisfiesQoS; rfl

lemma satisfiesQoS_iff {N : ℕ} {delay coverage : Fin N → ℝ} {delayBound coverageBound : ℝ} :
    SatisfiesQoS delay coverage delayBound coverageBound ↔
      avgDelayProb delay ≤ delayBound ∧ avgServiceCoverage coverage ≤ coverageBound := by
  unfold SatisfiesQoS; exact Iff.rfl

/-- Net utility $U_k = \Pi_k - w B_k$ of service provider `k` combining total profit and
weighted power grid disturbance penalty (Section II-D, equation (5)). -/
def providerUtility {L : ℕ} (p w disturbance : ℝ) (lmp demand θ : Fin L → ℝ)
    (s : Fin L → Bool) : ℝ :=
  providerProfit p lmp demand θ s - w * disturbance

lemma providerUtility_def {L : ℕ} (p w disturbance : ℝ) (lmp demand θ : Fin L → ℝ)
    (s : Fin L → Bool) :
    providerUtility p w disturbance lmp demand θ s =
      providerProfit p lmp demand θ s - w * disturbance := by
  unfold providerUtility; rfl

theorem providerUtility_eq_revenue_sub_setup_sub_penalty {L : ℕ} (p w disturbance : ℝ)
    (lmp demand θ : Fin L → ℝ) (s : Fin L → Bool) :
    providerUtility p w disturbance lmp demand θ s =
      providerRevenue p lmp demand s - setupCost θ s - w * disturbance := by
  unfold providerUtility providerProfit; rfl

/-- Multi-stage planning extension predicate: every station built in stage $T - 1$ (`sPrev`)
remains installed in stage $T$ (`sCurr`) (Section II-D, equation (6)). -/
def IsStageExtension {L : ℕ} (sPrev sCurr : Fin L → Bool) : Prop :=
  ∀ j : Fin L, sPrev j = true → sCurr j = true

lemma isStageExtension_def {L : ℕ} (sPrev sCurr : Fin L → Bool) :
    IsStageExtension sPrev sCurr = ∀ j : Fin L, sPrev j = true → sCurr j = true := by
  unfold IsStageExtension; rfl

lemma isStageExtension_iff {L : ℕ} {sPrev sCurr : Fin L → Bool} :
    IsStageExtension sPrev sCurr ↔ ∀ j : Fin L, sPrev j = true → sCurr j = true := by
  unfold IsStageExtension; exact Iff.rfl

theorem isStageExtension_refl {L : ℕ} (s : Fin L → Bool) : IsStageExtension s s :=
  fun _ h ↦ h

theorem isStageExtension_trans {L : ℕ} {s₁ s₂ s₃ : Fin L → Bool}
    (h₁₂ : IsStageExtension s₁ s₂) (h₂₃ : IsStageExtension s₂ s₃) :
    IsStageExtension s₁ s₃ :=
  fun j hj ↦ h₂₃ j (h₁₂ j hj)

theorem activeStationCount_le_of_isStageExtension {L : ℕ} {sPrev sCurr : Fin L → Bool}
    (h : IsStageExtension sPrev sCurr) :
    activeStationCount sPrev ≤ activeStationCount sCurr := by
  refine Finset.card_le_card fun j hj ↦ ?_
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, h j hj.2⟩

theorem setupCost_le_of_isStageExtension {L : ℕ} {θ : Fin L → ℝ} (hθ : ∀ j : Fin L, 0 ≤ θ j)
    {sPrev sCurr : Fin L → Bool} (h : IsStageExtension sPrev sCurr) :
    setupCost θ sPrev ≤ setupCost θ sCurr := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : sPrev j = true
  · rw [placementIndicator_true hj, placementIndicator_true (h j hj)]
  · have hfalse : sPrev j = false := Bool.eq_false_iff.mpr hj
    rw [placementIndicator_false hfalse, mul_zero]
    exact mul_nonneg (hθ j) (placementIndicator_nonneg sCurr j)

end

end Papers.arxiv_1801_02135
