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

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nested Logit EV Charging Demand Model

Formalization of Section III of Chao Luo, Yih-Fang Huang, and Vijay Gupta,
*A Consumer Behavior Based Approach to Multi-Stage EV Charging Station Placement*
(`arXiv:1801.02135v1`).

## Main declarations

* `Papers.arxiv_1801_02135.gevCDF`: Generalized extreme value (GEV) cumulative distribution
  function $F(\epsilon^n)$ of unobserved utilities across three charging-service nests
  (Section III-A, equation (8)).
* `Papers.arxiv_1801_02135.nestObservableUtility`,
  `Papers.arxiv_1801_02135.stationObservableUtility`, and
  `Papers.arxiv_1801_02135.totalObservableUtility`: Decomposition of observable utility
  $\overline{U}_{j,k}^n = \overline{W}_k^n + \overline{V}_{j,k}^n$ (Section III-A,
  equations (9)–(11)).
* `Papers.arxiv_1801_02135.nestedLogitProb`: Nested logit station choice probability
  $\Phi_{j,k}^n$ (Section III-A, equation (13)).
* `Papers.arxiv_1801_02135.nestedLogitProb_eq_withinNest_mul_marginalNest`: Factorization
  $\Phi_{j,k}^n = P_{j|k}^n P_k^n$ into within-nest conditional softmax probability and
  upper-level nest probability via `Finset.softmax` and `Finset.logSumExp`.
* `Papers.arxiv_1801_02135.hasDerivAt_nestedLogitProb_price`: Exact price partial derivative
  $\partial \Phi_{j,k}^n / \partial p_k = \alpha_k \Phi_{j,k}^n (1 - P_k^n)$ used in the
  Bertrand first-order conditions.
* `Papers.arxiv_1801_02135.expectedChargingDemand`: Expected charging demand
  $\psi_{j,k} = \sum_{n=1}^N q_n \Phi_{j,k}^n$ (Section III-A, equation (14)).

## Source correspondence

* Section III-A, equation (8): `gevCDF`, `gevCDF_pos`, `gevCDF_lt_one`.
* Section III-A, equations (9)–(11): `destIndicator`, `nestObservableUtility`,
  `stationObservableUtility`, `totalObservableUtility`.
* Section III-A, equations (12)–(13): `nestedLogitProb`, `sum_nestedLogitProb_eq_one`,
  `nestedLogitProb_eq_withinNest_mul_marginalNest`, `hasDerivAt_nestedLogitProb_price`.
* Section III-A, equation (14): `expectedChargingDemand`,
  `sum_expectedChargingDemand_eq_total_energy`.
-/

public section

namespace Papers.arxiv_1801_02135

noncomputable section

/-- Generalized extreme value (GEV) cumulative distribution function
$F(\epsilon^n) = \exp\bigl(-\sum_{k=1}^3
(\sum_{l=1}^L e^{-\epsilon_{l,k}^n/\sigma_k})^{\sigma_k}\bigr)$
of unobserved utility shocks across the three charging service providers (Section III-A,
equation (8)). -/
def gevCDF {L : ℕ} (σ : Fin 3 → ℝ) (eps : Fin 3 → Fin L → ℝ) : ℝ :=
  Real.exp (-∑ k : Fin 3, (∑ l : Fin L, Real.exp (-eps k l / σ k)) ^ σ k)

lemma gevCDF_def {L : ℕ} (σ : Fin 3 → ℝ) (eps : Fin 3 → Fin L → ℝ) :
    gevCDF σ eps = Real.exp (-∑ k : Fin 3, (∑ l : Fin L, Real.exp (-eps k l / σ k)) ^ σ k) := by
  unfold gevCDF; rfl

theorem gevCDF_pos {L : ℕ} (σ : Fin 3 → ℝ) (eps : Fin 3 → Fin L → ℝ) :
    0 < gevCDF σ eps := by
  unfold gevCDF
  exact Real.exp_pos _

theorem gevCDF_lt_one {L : ℕ} [NeZero L] (σ : Fin 3 → ℝ) (eps : Fin 3 → Fin L → ℝ) :
    gevCDF σ eps < 1 := by
  unfold gevCDF
  rw [Real.exp_lt_one_iff, neg_lt_zero]
  refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
  refine Real.rpow_pos_of_pos ?_ (σ k)
  exact Finset.sum_pos (fun l _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Destination proximity indicator $z_{j,k}^n \in \{0, 1\}$, equal to $1$ when station `j` lies
within distance threshold `dTh` of EV owner `n`'s travel destination (Section III-A). -/
def destIndicator (dist dTh : ℝ) : ℝ :=
  if dist ≤ dTh then 1 else 0

lemma destIndicator_def (dist dTh : ℝ) :
    destIndicator dist dTh = if dist ≤ dTh then 1 else 0 := by
  unfold destIndicator; rfl

@[simp]
lemma destIndicator_of_le {dist dTh : ℝ} (h : dist ≤ dTh) : destIndicator dist dTh = 1 := by
  simp [destIndicator, h]

@[simp]
lemma destIndicator_of_gt {dist dTh : ℝ} (h : dTh < dist) : destIndicator dist dTh = 0 := by
  simp [destIndicator, not_le.mpr h]

/-- Normalized observable utility $\overline{W}_0^n = 0$ of the outside good (home charging)
(Section III-A). -/
def outsideGoodUtility : ℝ := 0

lemma outsideGoodUtility_def : outsideGoodUtility = 0 := by
  unfold outsideGoodUtility; rfl

/-- Observable nest utility $\overline{W}_k^n = \gamma_{k,1} y_1^n + \gamma_{k,2} y_2^n$ of
choosing charging service provider `k` given EV owner travel purpose `y₁` and income `y₂`
(Section III-A, equation (10)). -/
def nestObservableUtility (γ₁ γ₂ y₁ y₂ : ℝ) : ℝ :=
  γ₁ * y₁ + γ₂ * y₂

lemma nestObservableUtility_def (γ₁ γ₂ y₁ y₂ : ℝ) :
    nestObservableUtility γ₁ γ₂ y₁ y₂ = γ₁ * y₁ + γ₂ * y₂ := by
  unfold nestObservableUtility; rfl

/-- Observable station-level utility
$\overline{V}_{j,k}^n = \alpha_k p_k + \mu_k d_{j,k}^n + \eta_k z_{j,k}^n +
\lambda_{k,1} x_{j,k,1} + \lambda_{k,2} x_{j,k,2} + \lambda_{k,3} x_{j,k,3}$
given retail price `p`, deviating distance `dist`, destination indicator `destInd`, and
three local amenity indicators `x₁, x₂, x₃` (Section III-A, equation (11)). -/
def stationObservableUtility (α p μ dist η destInd lam₁ lam₂ lam₃ x₁ x₂ x₃ : ℝ) : ℝ :=
  α * p + μ * dist + η * destInd + lam₁ * x₁ + lam₂ * x₂ + lam₃ * x₃

lemma stationObservableUtility_def (α p μ dist η destInd lam₁ lam₂ lam₃ x₁ x₂ x₃ : ℝ) :
    stationObservableUtility α p μ dist η destInd lam₁ lam₂ lam₃ x₁ x₂ x₃ =
      α * p + μ * dist + η * destInd + lam₁ * x₁ + lam₂ * x₂ + lam₃ * x₃ := by
  unfold stationObservableUtility; rfl

/-- Total observable utility $\overline{U}_{j,k}^n = \overline{W}_k^n + \overline{V}_{j,k}^n$
(Section III-A, equation (9)). -/
def totalObservableUtility (w v : ℝ) : ℝ :=
  w + v

lemma totalObservableUtility_def (w v : ℝ) : totalObservableUtility w v = w + v := by
  unfold totalObservableUtility; rfl

/-- Nested logit choice probability
$\Phi_{j,k}^n = \frac{e^{\overline{U}_{j,k}^n/\sigma_k}
(\sum_{l=1}^L e^{\overline{U}_{l,k}^n/\sigma_k})^{\sigma_k - 1}}
{\sum_{t=1}^3 (\sum_{l=1}^L e^{\overline{U}_{l,t}^n/\sigma_t})^{\sigma_t}}$
that EV owner `n` selects candidate station `j` of service provider `k` (Section III-A,
equation (13)). -/
def nestedLogitProb {L : ℕ} (σ : Fin 3 → ℝ) (u : Fin 3 → Fin L → ℝ)
    (k : Fin 3) (j : Fin L) : ℝ :=
  (Real.exp (u k j / σ k) * (∑ l : Fin L, Real.exp (u k l / σ k)) ^ (σ k - 1)) /
    ∑ t : Fin 3, (∑ l : Fin L, Real.exp (u t l / σ t)) ^ σ t

lemma nestedLogitProb_def {L : ℕ} (σ : Fin 3 → ℝ) (u : Fin 3 → Fin L → ℝ)
    (k : Fin 3) (j : Fin L) :
    nestedLogitProb σ u k j =
      (Real.exp (u k j / σ k) * (∑ l : Fin L, Real.exp (u k l / σ k)) ^ (σ k - 1)) /
        ∑ t : Fin 3, (∑ l : Fin L, Real.exp (u t l / σ t)) ^ σ t := by
  unfold nestedLogitProb; rfl

private lemma nestInnerSum_pos {L : ℕ} [NeZero L] (s : ℝ) (u_k : Fin L → ℝ) :
    0 < ∑ l : Fin L, Real.exp (u_k l / s) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma nestOuterSum_pos {L : ℕ} [NeZero L] (σ : Fin 3 → ℝ) (u : Fin 3 → Fin L → ℝ) :
    0 < ∑ t : Fin 3, (∑ l : Fin L, Real.exp (u t l / σ t)) ^ σ t :=
  Finset.sum_pos
    (fun t _ ↦ Real.rpow_pos_of_pos (nestInnerSum_pos (σ t) (u t)) (σ t))
    Finset.univ_nonempty

theorem nestedLogitProb_pos {L : ℕ} [NeZero L] (σ : Fin 3 → ℝ) (u : Fin 3 → Fin L → ℝ)
    (k : Fin 3) (j : Fin L) : 0 < nestedLogitProb σ u k j := by
  unfold nestedLogitProb
  refine div_pos ?_ (nestOuterSum_pos σ u)
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (nestInnerSum_pos (σ k) (u k)) _)

/-- Marginal probability of choosing service provider nest `k` obtained by summing
$\Phi_{j,k}^n$ over all candidate stations $j \in \{1, \dots, L\}$. -/
theorem sum_within_nest_nestedLogitProb {L : ℕ} [NeZero L] (σ : Fin 3 → ℝ)
    (u : Fin 3 → Fin L → ℝ) (k : Fin 3) :
    ∑ j : Fin L, nestedLogitProb σ u k j =
      ((∑ l : Fin L, Real.exp (u k l / σ k)) ^ σ k) /
        ∑ t : Fin 3, (∑ l : Fin L, Real.exp (u t l / σ t)) ^ σ t := by
  unfold nestedLogitProb
  rw [← Finset.sum_div, ← Finset.sum_mul]
  congr 1
  have hpos : 0 < ∑ l : Fin L, Real.exp (u k l / σ k) := nestInnerSum_pos (σ k) (u k)
  calc
    (∑ j : Fin L, Real.exp (u k j / σ k)) *
        (∑ l : Fin L, Real.exp (u k l / σ k)) ^ (σ k - 1)
      = (∑ l : Fin L, Real.exp (u k l / σ k)) ^ (1 : ℝ) *
          (∑ l : Fin L, Real.exp (u k l / σ k)) ^ (σ k - 1) := by
        rw [Real.rpow_one]
    _ = (∑ l : Fin L, Real.exp (u k l / σ k)) ^ (1 + (σ k - 1)) := by
        rw [← Real.rpow_add hpos]
    _ = (∑ l : Fin L, Real.exp (u k l / σ k)) ^ σ k := by
        rw [add_sub_cancel]

/-- Total probability conservation $\sum_{k=1}^3 \sum_{j=1}^L \Phi_{j,k}^n = 1$ across all
service providers and candidate locations. -/
theorem sum_nestedLogitProb_eq_one {L : ℕ} [NeZero L] (σ : Fin 3 → ℝ)
    (u : Fin 3 → Fin L → ℝ) :
    ∑ k : Fin 3, ∑ j : Fin L, nestedLogitProb σ u k j = 1 := by
  simp_rw [sum_within_nest_nestedLogitProb]
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (nestOuterSum_pos σ u))

/-- Inclusive value $I_k^n = \log\bigl(\sum_{l=1}^L e^{\overline{V}_{l,k}^n / \sigma_k}\bigr)$
of service provider nest `k` expressed via `Finset.logSumExp`. -/
def nestInclusiveValue {L : ℕ} (σ_k : ℝ) (v_k : Fin L → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin L)).logSumExp fun l ↦ v_k l / σ_k

lemma nestInclusiveValue_def {L : ℕ} (σ_k : ℝ) (v_k : Fin L → ℝ) :
    nestInclusiveValue σ_k v_k =
      (Finset.univ : Finset (Fin L)).logSumExp fun l ↦ v_k l / σ_k := by
  unfold nestInclusiveValue; rfl

/-- Within-nest conditional choice probability
$P_{j|k}^n = \frac{e^{\overline{V}_{j,k}^n / \sigma_k}}
{\sum_{l=1}^L e^{\overline{V}_{l,k}^n / \sigma_k}}$ expressed via `Finset.softmax`. -/
def withinNestChoiceProb {L : ℕ} (σ_k : ℝ) (v_k : Fin L → ℝ) (j : Fin L) : ℝ :=
  (Finset.univ : Finset (Fin L)).softmax (fun l ↦ v_k l / σ_k) j

lemma withinNestChoiceProb_def {L : ℕ} (σ_k : ℝ) (v_k : Fin L → ℝ) (j : Fin L) :
    withinNestChoiceProb σ_k v_k j =
      (Finset.univ : Finset (Fin L)).softmax (fun l ↦ v_k l / σ_k) j := by
  unfold withinNestChoiceProb; rfl

/-- Upper-level marginal nest choice probability
$P_k^n = \frac{e^{\overline{W}_k^n + \sigma_k I_k^n}}
{\sum_{t=1}^3 e^{\overline{W}_t^n + \sigma_t I_t^n}}$ expressed via `Finset.softmax`. -/
def marginalNestChoiceProb {L : ℕ} (σ : Fin 3 → ℝ) (w : Fin 3 → ℝ)
    (v : Fin 3 → Fin L → ℝ) (k : Fin 3) : ℝ :=
  (Finset.univ : Finset (Fin 3)).softmax
    (fun t ↦ w t + σ t * nestInclusiveValue (σ t) (v t)) k

lemma marginalNestChoiceProb_def {L : ℕ} (σ : Fin 3 → ℝ) (w : Fin 3 → ℝ)
    (v : Fin 3 → Fin L → ℝ) (k : Fin 3) :
    marginalNestChoiceProb σ w v k =
      (Finset.univ : Finset (Fin 3)).softmax
        (fun t ↦ w t + σ t * nestInclusiveValue (σ t) (v t)) k := by
  unfold marginalNestChoiceProb; rfl

private lemma rpow_sum_exp_div_eq_exp_inclusive {L : ℕ} [NeZero L] {s : ℝ} (hs : s ≠ 0)
    (w_t : ℝ) (v_t : Fin L → ℝ) :
    (∑ l : Fin L, Real.exp (totalObservableUtility w_t (v_t l) / s)) ^ s =
      Real.exp (w_t + s * nestInclusiveValue s v_t) := by
  have hsum :
      ∑ l : Fin L, Real.exp (totalObservableUtility w_t (v_t l) / s) =
        Real.exp (w_t / s) * ∑ l : Fin L, Real.exp (v_t l / s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [totalObservableUtility_def, add_div, Real.exp_add]
  have hvpos : 0 < ∑ l : Fin L, Real.exp (v_t l / s) := nestInnerSum_pos s v_t
  rw [hsum, Real.mul_rpow (le_of_lt (Real.exp_pos _)) (le_of_lt hvpos)]
  rw [← Real.exp_mul, div_mul_cancel₀ _ hs]
  have hrpow :
      (∑ l : Fin L, Real.exp (v_t l / s)) ^ s = Real.exp (s * nestInclusiveValue s v_t) := by
    rw [Real.rpow_def_of_pos hvpos, mul_comm, nestInclusiveValue_def, Finset.logSumExp_def]
  rw [hrpow, ← Real.exp_add]

/-- Factorization $\Phi_{j,k}^n = P_{j|k}^n P_k^n$ of the nested logit choice probability
into within-nest conditional choice probability and upper-level nest choice probability. -/
theorem nestedLogitProb_eq_withinNest_mul_marginalNest {L : ℕ} [NeZero L]
    {σ : Fin 3 → ℝ} (hσ : ∀ t : Fin 3, σ t ≠ 0)
    (w : Fin 3 → ℝ) (v : Fin 3 → Fin L → ℝ) (k : Fin 3) (j : Fin L) :
    nestedLogitProb σ (fun t l ↦ totalObservableUtility (w t) (v t l)) k j =
      withinNestChoiceProb (σ k) (v k) j * marginalNestChoiceProb σ w v k := by
  have hwithin :
      withinNestChoiceProb (σ k) (v k) j =
        Real.exp (totalObservableUtility (w k) (v k j) / σ k) /
          ∑ l : Fin L, Real.exp (totalObservableUtility (w k) (v k l) / σ k) := by
    rw [withinNestChoiceProb_def, Finset.softmax_apply]
    have hnum :
        Real.exp (totalObservableUtility (w k) (v k j) / σ k) =
          Real.exp (w k / σ k) * Real.exp (v k j / σ k) := by
      rw [totalObservableUtility_def, add_div, Real.exp_add]
    have hden :
        ∑ l : Fin L, Real.exp (totalObservableUtility (w k) (v k l) / σ k) =
          ∑ l : Fin L, Real.exp (w k / σ k) * Real.exp (v k l / σ k) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [totalObservableUtility_def, add_div, Real.exp_add]
    rw [hnum, hden, ← Finset.mul_sum,
      mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))]
  have hmarg :
      marginalNestChoiceProb σ w v k =
        ((∑ l : Fin L, Real.exp (totalObservableUtility (w k) (v k l) / σ k)) ^ σ k) /
          ∑ t : Fin 3,
            (∑ l : Fin L, Real.exp (totalObservableUtility (w t) (v t l) / σ t)) ^ σ t := by
    rw [marginalNestChoiceProb_def, Finset.softmax_apply]
    simp_rw [rpow_sum_exp_div_eq_exp_inclusive (hσ _)]
  rw [hwithin, hmarg, nestedLogitProb_def]
  have hdpos :
      0 < ∑ l : Fin L, Real.exp (totalObservableUtility (w k) (v k l) / σ k) :=
    nestInnerSum_pos (σ k) _
  have hdne :
      (∑ l : Fin L, Real.exp (totalObservableUtility (w k) (v k l) / σ k)) ≠ 0 :=
    ne_of_gt hdpos
  have hrpow :
      (∑ l : Fin L, Real.exp (totalObservableUtility (w k) (v k l) / σ k)) ^ (σ k - 1) *
        (∑ l : Fin L, Real.exp (totalObservableUtility (w k) (v k l) / σ k)) =
      (∑ l : Fin L, Real.exp (totalObservableUtility (w k) (v k l) / σ k)) ^ σ k := by
    calc
      (∑ l : Fin L, Real.exp (totalObservableUtility (w k) (v k l) / σ k)) ^ (σ k - 1) *
          (∑ l : Fin L, Real.exp (totalObservableUtility (w k) (v k l) / σ k))
        = (∑ l : Fin L, Real.exp (totalObservableUtility (w k) (v k l) / σ k)) ^ (σ k - 1) *
          (∑ l : Fin L, Real.exp (totalObservableUtility (w k) (v k l) / σ k)) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = (∑ l : Fin L, Real.exp (totalObservableUtility (w k) (v k l) / σ k)) ^
            ((σ k - 1) + 1) := by
          rw [← Real.rpow_add hdpos]
      _ = (∑ l : Fin L, Real.exp (totalObservableUtility (w k) (v k l) / σ k)) ^ σ k := by
          rw [sub_add_cancel]
  rw [div_mul_div_comm, ← hrpow, ← mul_assoc,
    ← mul_div_mul_right _ _ hdne, mul_comm (∑ t, _)]

/-- Invariance of the within-nest conditional choice probability $P_{j|k}^n$ under a uniform
retail price $p_k$ across all stations of service provider `k`. -/
theorem withinNestChoiceProb_price_invariant {L : ℕ} (σ_k α_k p_k : ℝ)
    (base : Fin L → ℝ) (j : Fin L) :
    withinNestChoiceProb σ_k (fun l ↦ α_k * p_k + base l) j =
      withinNestChoiceProb σ_k base j := by
  have hfun :
      (fun l ↦ (α_k * p_k + base l) / σ_k) =
        fun l ↦ base l / σ_k + α_k * p_k / σ_k := by
    ext l
    rw [add_div, add_comm]
  rw [withinNestChoiceProb_def, withinNestChoiceProb_def, hfun, Finset.softmax_add_const]

/-- Partial derivative $\frac{\partial \Phi_{j,k}^n}{\partial p_k} =
\alpha_k \Phi_{j,k}^n (1 - P_k^n)$ of the nested logit choice probability with respect to
service provider `k`'s uniform retail price `p_k` (Section IV, equations (15)–(17)). -/
theorem hasDerivAt_nestedLogitProb_price {L : ℕ} [NeZero L]
    {σ : Fin 3 → ℝ} (hσ : ∀ t : Fin 3, σ t ≠ 0)
    (k : Fin 3) (w : Fin 3 → ℝ) (α_k : ℝ) (base : Fin L → ℝ)
    (v_other : Fin 3 → Fin L → ℝ) (j : Fin L) (p₀ : ℝ) :
    HasDerivAt
      (fun p ↦ nestedLogitProb σ
        (fun t l ↦ totalObservableUtility (w t)
          (if t = k then α_k * p + base l else v_other t l)) k j)
      (α_k * nestedLogitProb σ
        (fun t l ↦ totalObservableUtility (w t)
          (if t = k then α_k * p₀ + base l else v_other t l)) k j *
        (1 - ∑ l : Fin L, nestedLogitProb σ
          (fun t l ↦ totalObservableUtility (w t)
            (if t = k then α_k * p₀ + base l else v_other t l)) k l))
      p₀ := by
  let a_k : ℝ := w k + σ k * nestInclusiveValue (σ k) base
  let B : ℝ := ∑ t ∈ Finset.univ.erase k,
    Real.exp (w t + σ t * nestInclusiveValue (σ t) (v_other t))
  have hBpos : 0 < B := by
    have hmem : ∃ t : Fin 3, t ≠ k := by
      fin_cases k
      · exact ⟨1, by intro h; cases h⟩
      · exact ⟨0, by intro h; cases h⟩
      · exact ⟨0, by intro h; cases h⟩
    rcases hmem with ⟨t₀, ht₀⟩
    exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
      ⟨t₀, Finset.mem_erase.mpr ⟨ht₀, Finset.mem_univ _⟩⟩
  have hrew : ∀ (l : Fin L) (p : ℝ),
      nestedLogitProb σ
        (fun t idx ↦ totalObservableUtility (w t)
          (if t = k then α_k * p + base idx else v_other t idx)) k l =
      withinNestChoiceProb (σ k) base l *
        (Real.exp (α_k * p + a_k) / (Real.exp (α_k * p + a_k) + B)) := by
    intro l p
    rw [nestedLogitProb_eq_withinNest_mul_marginalNest hσ]
    have hv_k : (fun idx ↦ if k = k then α_k * p + base idx else v_other k idx) =
        fun idx ↦ α_k * p + base idx := by
      ext idx; simp
    rw [hv_k, withinNestChoiceProb_price_invariant]
    congr 1
    rw [marginalNestChoiceProb_def, Finset.softmax_apply]
    have hinc_k :
        w k + σ k * nestInclusiveValue (σ k) (fun idx ↦ α_k * p + base idx) = α_k * p + a_k := by
      have hfun : (fun idx ↦ (α_k * p + base idx) / σ k) =
          fun idx ↦ base idx / σ k + α_k * p / σ k := by
        ext idx; rw [add_div, add_comm]
      rw [nestInclusiveValue_def, hfun, Finset.logSumExp_add_const Finset.univ_nonempty]
      dsimp [a_k, nestInclusiveValue]
      have hmul : σ k * (α_k * p / σ k) = α_k * p := mul_div_cancel₀ _ (hσ k)
      linarith
    have hsum_split :
        (∑ t : Fin 3, Real.exp (w t + σ t * nestInclusiveValue (σ t)
          (fun idx ↦ if t = k then α_k * p + base idx else v_other t idx))) =
          Real.exp (α_k * p + a_k) + B := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hterm_k :
          Real.exp (w k + σ k * nestInclusiveValue (σ k)
            (fun idx ↦ if k = k then α_k * p + base idx else v_other k idx)) =
            Real.exp (α_k * p + a_k) := by
        rw [hv_k, hinc_k]
      rw [hterm_k]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hne : t ≠ k := (Finset.mem_erase.mp ht).1
      have hvt : (fun idx ↦ if t = k then α_k * p + base idx else v_other t idx) = v_other t := by
        ext idx; simp [hne]
      rw [hvt]
    rw [hv_k, hinc_k, hsum_split]
  have hm_eq :
      ∑ l : Fin L, nestedLogitProb σ
        (fun t idx ↦ totalObservableUtility (w t)
          (if t = k then α_k * p₀ + base idx else v_other t idx)) k l =
      Real.exp (α_k * p₀ + a_k) / (Real.exp (α_k * p₀ + a_k) + B) := by
    simp_rw [hrew _ p₀]
    rw [← Finset.sum_mul]
    have hsum1 : ∑ l : Fin L, withinNestChoiceProb (σ k) base l = 1 := by
      simp_rw [withinNestChoiceProb_def]
      exact Finset.sum_softmax Finset.univ_nonempty _
    rw [hsum1, one_mul]
  have hlin : HasDerivAt (fun p ↦ α_k * p + a_k) (α_k * 1) p₀ :=
    ((hasDerivAt_id p₀).const_mul α_k).add_const a_k
  have hf : HasDerivAt (fun p ↦ Real.exp (α_k * p + a_k))
      (Real.exp (α_k * p₀ + a_k) * (α_k * 1)) p₀ :=
    (Real.hasDerivAt_exp _).comp p₀ hlin
  have hden_ne : Real.exp (α_k * p₀ + a_k) + B ≠ 0 :=
    ne_of_gt (add_pos (Real.exp_pos _) hBpos)
  have hquot := (hf.div (hf.add_const B) hden_ne).const_mul (withinNestChoiceProb (σ k) base j)
  have hfun_eq :
      (fun p ↦ nestedLogitProb σ
        (fun t idx ↦ totalObservableUtility (w t)
          (if t = k then α_k * p + base idx else v_other t idx)) k j) =
      fun p ↦ withinNestChoiceProb (σ k) base j *
        (Real.exp (α_k * p + a_k) / (Real.exp (α_k * p + a_k) + B)) :=
    funext (hrew j)
  rw [hfun_eq, hrew j p₀, hm_eq]
  convert hquot using 1
  field_simp [hden_ne]

/-- Expected charging demand $\psi_{j,k} = \sum_{n=1}^N q_n \Phi_{j,k}^n$ at candidate
location `j` of service provider `k` summed over `N` EV owners (Section III-A, equation (14)). -/
def expectedChargingDemand {N L : ℕ} (energy : Fin N → ℝ)
    (choiceProb : Fin N → Fin 3 → Fin L → ℝ) (k : Fin 3) (j : Fin L) : ℝ :=
  ∑ n : Fin N, energy n * choiceProb n k j

lemma expectedChargingDemand_def {N L : ℕ} (energy : Fin N → ℝ)
    (choiceProb : Fin N → Fin 3 → Fin L → ℝ) (k : Fin 3) (j : Fin L) :
    expectedChargingDemand energy choiceProb k j =
      ∑ n : Fin N, energy n * choiceProb n k j := by
  unfold expectedChargingDemand; rfl

theorem expectedChargingDemand_nonneg {N L : ℕ} {energy : Fin N → ℝ}
    {choiceProb : Fin N → Fin 3 → Fin L → ℝ}
    (hq : ∀ n : Fin N, 0 ≤ energy n) (hp : ∀ n k j, 0 ≤ choiceProb n k j)
    (k : Fin 3) (j : Fin L) :
    0 ≤ expectedChargingDemand energy choiceProb k j :=
  Finset.sum_nonneg fun n _ ↦ mul_nonneg (hq n) (hp n k j)

/-- Total demand conservation: summing expected charging demand across all three service
providers and all `L` candidate stations equals total planned EV charging energy
$\sum_{n=1}^N q_n$. -/
theorem sum_expectedChargingDemand_eq_total_energy {N L : ℕ} (energy : Fin N → ℝ)
    {choiceProb : Fin N → Fin 3 → Fin L → ℝ}
    (hprob : ∀ n : Fin N, ∑ k : Fin 3, ∑ j : Fin L, choiceProb n k j = 1) :
    ∑ k : Fin 3, ∑ j : Fin L, expectedChargingDemand energy choiceProb k j =
      ∑ n : Fin N, energy n := by
  simp_rw [expectedChargingDemand_def]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
    (t := (Finset.univ : Finset (Fin L)))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
    (t := (Finset.univ : Finset (Fin N)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin L)))
    (t := (Finset.univ : Finset (Fin N)))]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin L)))
    (t := (Finset.univ : Finset (Fin 3)))]
  simp_rw [← Finset.mul_sum]
  rw [hprob n, mul_one]

end

end Papers.arxiv_1801_02135
