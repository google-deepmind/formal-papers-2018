module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Luo, Yih-Fang Huang, Vijay Gupta,
   "Placement of EV Charging Stations --- Balancing Benefits among Multiple Entities",
   arXiv:1801.02129 (v1), https://arxiv.org/abs/1801.02129, DOI:
   https://doi.org/10.1109/TSG.2015.2508740. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# EV Charging Demand, Grid Impact, Profit, and QoS Constraints

Formalization of Sections II, III, and IV of Chao Luo, Yih-Fang Huang, and Vijay Gupta,
*Placement of EV Charging Stations---Balancing Benefits among Multiple Entities*
(`arXiv:1801.02129v1`).

## Main declarations

- `Papers.arxiv_1801_02129.IsPlacementPolicy`: binary placement indicator predicate
  $s_{j,k} \in \{0, 1\}$.
- `Papers.arxiv_1801_02129.providerUtility`, `stationUtility`, `observableUtility`:
  nested logit observable utility decomposition $\overline{U}_{j,k}^n = \overline{W}_k^n +
  \overline{V}_{j,k}^n$.
- `Papers.arxiv_1801_02129.choiceProb`, `sum_choiceProb_eq_one`, `hasDerivAt_choiceProb`:
  nested logit choice probabilities $\Phi_{j,k}^n$, normalization to $1$, and exact
  own-price partial derivative $\partial \Phi_{j,k}^n / \partial p_k$.
- `Papers.arxiv_1801_02129.chargingDemand`, `sum_chargingDemand_le`: aggregated charging
  demand $\psi_{j,k} = \sum_{n=1}^N q_n \Phi_{j,k}^n$ and upper bound under uniform demand
  caps.
- `Papers.arxiv_1801_02129.IsActivePowerBalanced`, `IsReactivePowerBalanced`,
  `gridDisturbance`: AC bus power flow equations and the $L^2$-squared generator deviation
  penalty $B$.
- `Papers.arxiv_1801_02129.providerRevenue`, `providerProfit`, `providerUtilityTotal`,
  `WithinQoSBounds`, `IsStageOptimalPolicy`: service provider profit, grid-penalized
  utility, Quality-of-Service constraints, and multi-stage planning optimality.

## Source correspondence

- `manuscript.tex` Section II (Eqs. (1)–(8)): profit, revenue, grid penalty weighting,
  Quality-of-Service constraints, and multi-stage objective.
- `manuscript.tex` Section III (Eqs. (9)–(15)): nested logit observable utility, choice
  probabilities, and aggregated charging demand.
- `manuscript.tex` Section IV (Eqs. (16)–(18)): AC power flow balance equations and generator
  power fluctuation metric $B$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1801_02129

open Finset

/-! ### Placement Policies (Section II) -/

/-- Binary placement indicator predicate $s_{j,k} \in \{0, 1\}$ for candidate locations
$j \in \{1, \dots, L\}$. -/
def IsPlacementPolicy {L : ℕ} (s : Fin L → ℝ) : Prop :=
  ∀ j : Fin L, s j = 0 ∨ s j = 1

theorem isPlacementPolicy_def {L : ℕ} (s : Fin L → ℝ) :
    IsPlacementPolicy s = ∀ j : Fin L, s j = 0 ∨ s j = 1 :=
  rfl

@[simp]
theorem isPlacementPolicy_iff {L : ℕ} {s : Fin L → ℝ} :
    IsPlacementPolicy s ↔ ∀ j : Fin L, s j = 0 ∨ s j = 1 :=
  Iff.rfl

theorem IsPlacementPolicy.nonneg {L : ℕ} {s : Fin L → ℝ} (hs : IsPlacementPolicy s) (j : Fin L) :
    0 ≤ s j := by
  rcases hs j with h0 | h1
  · simp [h0]
  · simp [h1]

theorem IsPlacementPolicy.le_one {L : ℕ} {s : Fin L → ℝ} (hs : IsPlacementPolicy s) (j : Fin L) :
    s j ≤ 1 := by
  rcases hs j with h0 | h1
  · simp [h0]
  · simp [h1]

/-! ### Nested Logit Consumer Choice and Charging Demand (Section III) -/

/-- Observable utility $\overline{W}_k^n = \alpha / t_k + \beta (p_k / i_n)$ of EV owner $n$
choosing service provider $k$ (charging level $k$). -/
def providerUtility (α β t p inc : ℝ) : ℝ :=
  α * (1 / t) + β * (p / inc)

theorem providerUtility_def (α β t p inc : ℝ) :
    providerUtility α β t p inc = α * (1 / t) + β * (p / inc) :=
  rfl

@[simp]
theorem providerUtility_apply (α β t p inc : ℝ) :
    providerUtility α β t p inc = α * (1 / t) + β * (p / inc) :=
  rfl

/-- Observable utility $\overline{V}_{j,k}^n = \mu_k d_{j,k}^n + \eta_k z_{j,k}^n +
\gamma_k r_{j,k} + \lambda_k g_{j,k} + \delta_k m_{j,k}$ of choosing candidate station $j$
given service provider $k$. -/
def stationUtility (μ η γ lam δ d z r g m : ℝ) : ℝ :=
  μ * d + η * z + γ * r + lam * g + δ * m

theorem stationUtility_def (μ η γ lam δ d z r g m : ℝ) :
    stationUtility μ η γ lam δ d z r g m = μ * d + η * z + γ * r + lam * g + δ * m :=
  rfl

@[simp]
theorem stationUtility_apply (μ η γ lam δ d z r g m : ℝ) :
    stationUtility μ η γ lam δ d z r g m = μ * d + η * z + γ * r + lam * g + δ * m :=
  rfl

/-- Total observable utility $\overline{U}_{j,k}^n = \overline{W}_k^n + \overline{V}_{j,k}^n$
for EV owner $n$ choosing station $j$ of provider $k$. -/
def observableUtility (w v : ℝ) : ℝ :=
  w + v

theorem observableUtility_def (w v : ℝ) :
    observableUtility w v = w + v :=
  rfl

@[simp]
theorem observableUtility_apply (w v : ℝ) :
    observableUtility w v = w + v :=
  rfl

/-- Inclusive-value exponential sum $\sum_{l=1}^L \exp(\overline{U}_{l,k}^n / \sigma_k)$
within nest (service provider) $k$. -/
def nestWeight {L : ℕ} (u : Fin L → ℝ) (σ : ℝ) : ℝ :=
  ∑ l : Fin L, Real.exp (u l / σ)

theorem nestWeight_def {L : ℕ} (u : Fin L → ℝ) (σ : ℝ) :
    nestWeight u σ = ∑ l : Fin L, Real.exp (u l / σ) :=
  rfl

theorem nestWeight_pos {L : ℕ} (hL : 0 < L) (u : Fin L → ℝ) (σ : ℝ) :
    0 < nestWeight u σ := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  rw [nestWeight_def]
  exact Finset.sum_pos (fun l _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Nested logit probability $\Phi_{j,k}^n$ that EV owner $n$ chooses candidate charging
station $j$ of service provider $k \in \{1, 2, 3\}$. -/
def choiceProb {L : ℕ} (u : Fin 3 → Fin L → ℝ) (σ : Fin 3 → ℝ) (k : Fin 3) (j : Fin L) : ℝ :=
  (Real.exp (u k j / σ k) * (nestWeight (u k) (σ k)) ^ (σ k - 1)) /
    ∑ t : Fin 3, (nestWeight (u t) (σ t)) ^ (σ t)

theorem choiceProb_def {L : ℕ} (u : Fin 3 → Fin L → ℝ) (σ : Fin 3 → ℝ) (k : Fin 3) (j : Fin L) :
    choiceProb u σ k j =
      (Real.exp (u k j / σ k) * (nestWeight (u k) (σ k)) ^ (σ k - 1)) /
        ∑ t : Fin 3, (nestWeight (u t) (σ t)) ^ (σ t) :=
  rfl

private theorem denom_pos {L : ℕ} (hL : 0 < L) (u : Fin 3 → Fin L → ℝ) (σ : Fin 3 → ℝ) :
    0 < ∑ t : Fin 3, (nestWeight (u t) (σ t)) ^ (σ t) :=
  Finset.sum_pos (fun t _ ↦ Real.rpow_pos_of_pos (nestWeight_pos hL (u t) (σ t)) (σ t))
    Finset.univ_nonempty

/-- Every nested logit choice probability $\Phi_{j,k}^n$ is strictly positive when $L > 0$. -/
theorem choiceProb_pos {L : ℕ} (hL : 0 < L) (u : Fin 3 → Fin L → ℝ) (σ : Fin 3 → ℝ)
    (k : Fin 3) (j : Fin L) : 0 < choiceProb u σ k j := by
  rw [choiceProb_def]
  refine div_pos (mul_pos (Real.exp_pos _) ?_) (denom_pos hL u σ)
  exact Real.rpow_pos_of_pos (nestWeight_pos hL (u k) (σ k)) _

/-- The nested logit choice probabilities $\Phi_{j,k}^n$ over all $k \in \{1, 2, 3\}$ and
$j \in \{1, \dots, L\}$ sum to $1$ whenever $L > 0$. -/
theorem sum_choiceProb_eq_one {L : ℕ} (hL : 0 < L) (u : Fin 3 → Fin L → ℝ) (σ : Fin 3 → ℝ) :
    ∑ k : Fin 3, ∑ j : Fin L, choiceProb u σ k j = 1 := by
  have hden : ∑ t : Fin 3, (nestWeight (u t) (σ t)) ^ (σ t) ≠ 0 :=
    (denom_pos hL u σ).ne'
  simp_rw [choiceProb_def, ← Finset.sum_div, ← Finset.sum_mul]
  have hnest : ∀ k : Fin 3,
      (∑ j : Fin L, Real.exp (u k j / σ k)) * (nestWeight (u k) (σ k)) ^ (σ k - 1) =
        (nestWeight (u k) (σ k)) ^ (σ k) := by
    intro k
    have hpos : 0 < nestWeight (u k) (σ k) := nestWeight_pos hL (u k) (σ k)
    rw [← nestWeight_def]
    conv_lhs =>
      lhs
      rw [← Real.rpow_one (nestWeight (u k) (σ k))]
    rw [← Real.rpow_add hpos, add_sub_cancel]
  simp_rw [hnest]
  exact div_self hden

/-- Whenever there is at least one candidate location ($0 < L$), every individual station choice
probability $\Phi_{j,k}^n$ lies strictly below $1$ (since all three service providers carry
strictly positive choice probability). -/
theorem choiceProb_lt_one {L : ℕ} (hL : 0 < L) (u : Fin 3 → Fin L → ℝ) (σ : Fin 3 → ℝ)
    (k : Fin 3) (j : Fin L) : choiceProb u σ k j < 1 := by
  have hsum : ∑ t : Fin 3, ∑ l : Fin L, choiceProb u σ t l = 1 :=
    sum_choiceProb_eq_one hL u σ
  obtain ⟨k', hk'⟩ : ∃ k' : Fin 3, k' ≠ k :=
    Fintype.exists_ne_of_one_lt_card (by decide : 1 < Fintype.card (Fin 3)) k
  have hk_le : choiceProb u σ k j ≤ ∑ l : Fin L, choiceProb u σ k l :=
    Finset.single_le_sum (fun l _ ↦ (choiceProb_pos hL u σ k l).le) (Finset.mem_univ j)
  have hk'_pos : 0 < ∑ l : Fin L, choiceProb u σ k' l :=
    lt_of_lt_of_le (choiceProb_pos hL u σ k' j)
      (Finset.single_le_sum (fun l _ ↦ (choiceProb_pos hL u σ k' l).le) (Finset.mem_univ j))
  have htwo :
      (∑ l : Fin L, choiceProb u σ k l) + (∑ l : Fin L, choiceProb u σ k' l) ≤
        ∑ t : Fin 3, ∑ l : Fin L, choiceProb u σ t l :=
    Finset.add_le_sum
      (fun t _ ↦ Finset.sum_nonneg fun l _ ↦ (choiceProb_pos hL u σ t l).le)
      (Finset.mem_univ k) (Finset.mem_univ k') hk'.symm
  linarith

private theorem nestWeight_shift {L : ℕ} (u : Fin L → ℝ) (σ c : ℝ) :
    nestWeight (fun l ↦ u l + c) σ = Real.exp (c / σ) * nestWeight u σ := by
  simp only [nestWeight_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [add_div, add_comm, Real.exp_add]

/-- Own-price partial derivative $\partial \Phi_{j,k}^n / \partial p_k =
(\beta / i_n) \Phi_{j,k}^n (1 - \sum_{l=1}^L \Phi_{l,k}^n)$ when provider $k$'s retail price
$p_k$ varies while competitors' prices are held fixed. -/
theorem hasDerivAt_choiceProb {L : ℕ} (hL : 0 < L)
    (u₀ : Fin 3 → Fin L → ℝ) (σ : Fin 3 → ℝ) (hσ : ∀ t, σ t ≠ 0)
    (β inc : ℝ) (k : Fin 3) (j : Fin L) (p : ℝ) :
    HasDerivAt
      (fun x ↦ choiceProb (Function.update u₀ k (fun l ↦ u₀ k l + β * (x / inc))) σ k j)
      ((β / inc) *
        choiceProb (Function.update u₀ k (fun l ↦ u₀ k l + β * (p / inc))) σ k j *
        (1 - ∑ l : Fin L,
          choiceProb (Function.update u₀ k (fun l' ↦ u₀ k l' + β * (p / inc))) σ k l))
      p := by
  let γ : ℝ := β / inc
  let num₀ : ℝ := Real.exp (u₀ k j / σ k) * (nestWeight (u₀ k) (σ k)) ^ (σ k - 1)
  let den_k₀ : ℝ := (nestWeight (u₀ k) (σ k)) ^ (σ k)
  let den_rem : ℝ :=
    ∑ t ∈ Finset.univ.erase k, (nestWeight (u₀ t) (σ t)) ^ (σ t)
  have hformula : ∀ (l : Fin L) (x : ℝ),
      choiceProb (Function.update u₀ k (fun l' ↦ u₀ k l' + β * (x / inc))) σ k l =
        (Real.exp (u₀ k l / σ k) * (nestWeight (u₀ k) (σ k)) ^ (σ k - 1) * Real.exp (γ * x)) /
          (den_k₀ * Real.exp (γ * x) + den_rem) := by
    intro l x
    have hshift : ∀ l' : Fin L, u₀ k l' + β * (x / inc) = u₀ k l' + γ * x := by
      intro l'
      dsimp [γ]
      ring
    rw [choiceProb_def]
    simp only [Function.update_self]
    have hnw : nestWeight (fun l' ↦ u₀ k l' + β * (x / inc)) (σ k) =
        Real.exp (γ * x / σ k) * nestWeight (u₀ k) (σ k) := by
      simpa only [hshift] using nestWeight_shift (u₀ k) (σ k) (γ * x)
    have hnum : Real.exp ((u₀ k l + β * (x / inc)) / σ k) *
        (nestWeight (fun l' ↦ u₀ k l' + β * (x / inc)) (σ k)) ^ (σ k - 1) =
        Real.exp (u₀ k l / σ k) * (nestWeight (u₀ k) (σ k)) ^ (σ k - 1) * Real.exp (γ * x) := by
      rw [hshift l, add_div, Real.exp_add, hnw,
        Real.mul_rpow (Real.exp_pos _).le (nestWeight_pos hL (u₀ k) (σ k)).le,
        ← Real.exp_mul]
      have hexp : Real.exp (γ * x / σ k) * Real.exp (γ * x / σ k * (σ k - 1)) =
          Real.exp (γ * x) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [hσ k]
        ring
      calc
        Real.exp (u₀ k l / σ k) * Real.exp (γ * x / σ k) *
            (Real.exp (γ * x / σ k * (σ k - 1)) * (nestWeight (u₀ k) (σ k)) ^ (σ k - 1))
          = (Real.exp (u₀ k l / σ k) * (nestWeight (u₀ k) (σ k)) ^ (σ k - 1)) *
              (Real.exp (γ * x / σ k) * Real.exp (γ * x / σ k * (σ k - 1))) := by ring
        _ = Real.exp (u₀ k l / σ k) * (nestWeight (u₀ k) (σ k)) ^ (σ k - 1) *
              Real.exp (γ * x) := by rw [hexp]
    have hden :
        ∑ t : Fin 3,
          (nestWeight (Function.update u₀ k (fun l' ↦ u₀ k l' + β * (x / inc)) t) (σ t)) ^ (σ t) =
        den_k₀ * Real.exp (γ * x) + den_rem := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [Function.update_self]
      have hterm_k : (nestWeight (fun l' ↦ u₀ k l' + β * (x / inc)) (σ k)) ^ (σ k) =
          den_k₀ * Real.exp (γ * x) := by
        rw [hnw, Real.mul_rpow (Real.exp_pos _).le (nestWeight_pos hL (u₀ k) (σ k)).le,
          ← Real.exp_mul]
        have hexp : γ * x / σ k * σ k = γ * x := div_mul_cancel₀ _ (hσ k)
        rw [hexp]
        dsimp [den_k₀]
        ring
      have hrem :
          ∑ t ∈ Finset.univ.erase k,
            (nestWeight (Function.update u₀ k (fun l' ↦ u₀ k l' + β * (x / inc)) t) (σ t)) ^ (σ t) =
          den_rem := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
      rw [hterm_k, hrem]
    rw [hnum, hden]
  have hden_pos : 0 < den_k₀ * Real.exp (γ * p) + den_rem := by
    have h1 : 0 < den_k₀ * Real.exp (γ * p) :=
      mul_pos (Real.rpow_pos_of_pos (nestWeight_pos hL (u₀ k) (σ k)) (σ k)) (Real.exp_pos _)
    have h2 : 0 ≤ den_rem :=
      Finset.sum_nonneg fun t _ ↦ (Real.rpow_pos_of_pos (nestWeight_pos hL (u₀ t) (σ t)) (σ t)).le
    linarith
  have hexp_deriv : HasDerivAt (fun x ↦ Real.exp (γ * x)) (γ * Real.exp (γ * p)) p := by
    have h1 : HasDerivAt (fun x ↦ γ * x) (γ * 1) p := (hasDerivAt_id p).const_mul γ
    have h2 := (Real.hasDerivAt_exp (γ * p)).comp p h1
    simpa [Function.comp_def, mul_comm] using h2
  have hnum_deriv : HasDerivAt (fun x ↦ num₀ * Real.exp (γ * x))
      (num₀ * (γ * Real.exp (γ * p))) p :=
    hexp_deriv.const_mul num₀
  have hden_deriv : HasDerivAt (fun x ↦ den_k₀ * Real.exp (γ * x) + den_rem)
      (den_k₀ * (γ * Real.exp (γ * p))) p :=
    (hexp_deriv.const_mul den_k₀).add_const den_rem
  have hquot := hnum_deriv.div hden_deriv hden_pos.ne'
  have hfun_eq :
      (fun x ↦ choiceProb (Function.update u₀ k (fun l ↦ u₀ k l + β * (x / inc))) σ k j) =
      (fun x ↦ (num₀ * Real.exp (γ * x)) / (den_k₀ * Real.exp (γ * x) + den_rem)) :=
    funext fun x ↦ hformula j x
  rw [hfun_eq]
  have hsum_k :
      ∑ l : Fin L,
        choiceProb (Function.update u₀ k (fun l' ↦ u₀ k l' + β * (p / inc))) σ k l =
      (den_k₀ * Real.exp (γ * p)) / (den_k₀ * Real.exp (γ * p) + den_rem) := by
    simp_rw [hformula _ p, ← Finset.sum_div, ← Finset.sum_mul]
    have hpos := nestWeight_pos hL (u₀ k) (σ k)
    rw [← nestWeight_def]
    nth_rw 1 [← Real.rpow_one (nestWeight (u₀ k) (σ k))]
    rw [← Real.rpow_add hpos, add_sub_cancel]
  have hval_eq :
      (num₀ * (γ * Real.exp (γ * p)) * (den_k₀ * Real.exp (γ * p) + den_rem) -
        num₀ * Real.exp (γ * p) * (den_k₀ * (γ * Real.exp (γ * p)))) /
      (den_k₀ * Real.exp (γ * p) + den_rem) ^ 2 =
      γ * choiceProb (Function.update u₀ k (fun l ↦ u₀ k l + β * (p / inc))) σ k j *
        (1 - ∑ l : Fin L,
          choiceProb (Function.update u₀ k (fun l' ↦ u₀ k l' + β * (p / inc))) σ k l) := by
    rw [hformula j p, hsum_k]
    dsimp [num₀]
    have hden' : Real.exp (γ * p) * den_k₀ + den_rem ≠ 0 := by linarith
    field_simp [hden_pos.ne', hden']
  convert hquot using 1
  exact hval_eq.symm

/-- Predicted aggregated charging demand $\psi_{j,k} = \sum_{n=1}^N q_n \Phi_{j,k}^n$ at
candidate station $j$ of service provider $k$. -/
def chargingDemand {N L : ℕ} (q : Fin N → ℝ) (phi : Fin N → Fin 3 → Fin L → ℝ)
    (k : Fin 3) (j : Fin L) : ℝ :=
  ∑ n : Fin N, q n * phi n k j

theorem chargingDemand_def {N L : ℕ} (q : Fin N → ℝ) (phi : Fin N → Fin 3 → Fin L → ℝ)
    (k : Fin 3) (j : Fin L) :
    chargingDemand q phi k j = ∑ n : Fin N, q n * phi n k j :=
  rfl

theorem chargingDemand_nonneg {N L : ℕ} {q : Fin N → ℝ} {phi : Fin N → Fin 3 → Fin L → ℝ}
    (hq : ∀ n, 0 ≤ q n) (hphi : ∀ n k j, 0 ≤ phi n k j) (k : Fin 3) (j : Fin L) :
    0 ≤ chargingDemand q phi k j :=
  Finset.sum_nonneg fun n _ ↦ mul_nonneg (hq n) (hphi n k j)

theorem sum_chargingDemand_le {N L : ℕ} {q : Fin N → ℝ} {phi : Fin N → Fin 3 → Fin L → ℝ}
    {qMax : ℝ} (hq : ∀ n, q n ≤ qMax)
    (hphi_sum : ∀ n, ∑ k : Fin 3, ∑ j : Fin L, phi n k j = 1) :
    ∑ k : Fin 3, ∑ j : Fin L, chargingDemand q phi k j ≤ (N : ℝ) * qMax := by
  simp_rw [chargingDemand_def]
  have hswap :
      ∑ k : Fin 3, ∑ j : Fin L, ∑ n : Fin N, q n * phi n k j =
        ∑ n : Fin N, q n * ∑ k : Fin 3, ∑ j : Fin L, phi n k j := by
    simp_rw [Finset.mul_sum]
    have h1 : ∀ k : Fin 3,
        (∑ j : Fin L, ∑ n : Fin N, q n * phi n k j) =
          ∑ n : Fin N, ∑ j : Fin L, q n * phi n k j :=
      fun _ ↦ Finset.sum_comm
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hswap]
  calc
    ∑ n : Fin N, q n * ∑ k : Fin 3, ∑ j : Fin L, phi n k j
      = ∑ n : Fin N, q n := by simp [hphi_sum]
    _ ≤ ∑ _n : Fin N, qMax := Finset.sum_le_sum fun n _ ↦ hq n
    _ = (N : ℝ) * qMax := by simp

/-! ### AC Power Flow and Generator Disturbance Metric (Section IV) -/

/-- Steady-state AC active power balance equation at each bus $i \in \{1, \dots, D\}$:
$0 = -P_i + \sum_{k=1}^D |v_i||v_k|(G_{ik}\cos\phi_{ik} + B_{ik}\sin\phi_{ik})$. -/
def IsActivePowerBalanced {D : ℕ} (P : Fin D → ℝ) (vMag : Fin D → ℝ)
    (G B phi : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∀ i : Fin D,
    0 = -P i + ∑ k : Fin D, |vMag i| * |vMag k| *
      (G i k * Real.cos (phi i k) + B i k * Real.sin (phi i k))

/-- Steady-state AC reactive power balance equation at each bus $i \in \{1, \dots, D\}$:
$0 = -Q_i + \sum_{k=1}^D |v_i||v_k|(G_{ik}\sin\phi_{ik} - B_{ik}\cos\phi_{ik})$. -/
def IsReactivePowerBalanced {D : ℕ} (Q : Fin D → ℝ) (vMag : Fin D → ℝ)
    (G B phi : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∀ i : Fin D,
    0 = -Q i + ∑ k : Fin D, |vMag i| * |vMag k| *
      (G i k * Real.sin (phi i k) - B i k * Real.cos (phi i k))

/-- Power grid disturbance penalty $B = \|\mathbf{P}_{\mathrm{g}}^{\mathrm{base}} -
\mathbf{P}_{\mathrm{g}}^{\mathrm{EV}}\|_2^2 + \|\mathbf{Q}_{\mathrm{g}}^{\mathrm{base}} -
\mathbf{Q}_{\mathrm{g}}^{\mathrm{EV}}\|_2^2$ measuring active and reactive generator power
fluctuations across $M$ generators. -/
def gridDisturbance {M : ℕ} (pBase pEV qBase qEV : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ‖pBase - pEV‖ ^ 2 + ‖qBase - qEV‖ ^ 2

theorem gridDisturbance_def {M : ℕ} (pBase pEV qBase qEV : EuclideanSpace ℝ (Fin M)) :
    gridDisturbance pBase pEV qBase qEV = ‖pBase - pEV‖ ^ 2 + ‖qBase - qEV‖ ^ 2 :=
  rfl

theorem gridDisturbance_eq_sum_sq {M : ℕ} (pBase pEV qBase qEV : EuclideanSpace ℝ (Fin M)) :
    gridDisturbance pBase pEV qBase qEV =
      ∑ m : Fin M, (pBase m - pEV m) ^ 2 + ∑ m : Fin M, (qBase m - qEV m) ^ 2 := by
  rw [gridDisturbance_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem gridDisturbance_nonneg {M : ℕ} (pBase pEV qBase qEV : EuclideanSpace ℝ (Fin M)) :
    0 ≤ gridDisturbance pBase pEV qBase qEV :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem gridDisturbance_eq_zero_iff {M : ℕ} (pBase pEV qBase qEV : EuclideanSpace ℝ (Fin M)) :
    gridDisturbance pBase pEV qBase qEV = 0 ↔ pBase = pEV ∧ qBase = qEV := by
  rw [gridDisturbance_def, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [sub_eq_zero]

/-! ### Profit, Revenue, Overall Utility, and QoS Constraints (Section II) -/

/-- Total operating revenue $R_k = p_k \Psi_k^{\mathrm{T}} S_k - \sum_{j=1}^L c_{j,k}
\psi_{j,k} s_{j,k}$ of service provider $k$ before station setup costs. -/
def providerRevenue {L : ℕ} (p : ℝ) (psi c s : Fin L → ℝ) : ℝ :=
  p * dotProduct psi s - ∑ j : Fin L, c j * psi j * s j

theorem providerRevenue_def {L : ℕ} (p : ℝ) (psi c s : Fin L → ℝ) :
    providerRevenue p psi c s = p * dotProduct psi s - ∑ j : Fin L, c j * psi j * s j :=
  rfl

theorem providerRevenue_eq_sum {L : ℕ} (p : ℝ) (psi c s : Fin L → ℝ) :
    providerRevenue p psi c s = ∑ j : Fin L, (p - c j) * psi j * s j := by
  rw [providerRevenue_def, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Total profit $\Pi_k = R_k - \Theta_k^{\mathrm{T}} S_k$ of service provider $k$. -/
def providerProfit {L : ℕ} (p : ℝ) (psi c theta s : Fin L → ℝ) : ℝ :=
  providerRevenue p psi c s - dotProduct theta s

theorem providerProfit_def {L : ℕ} (p : ℝ) (psi c theta s : Fin L → ℝ) :
    providerProfit p psi c theta s = providerRevenue p psi c s - dotProduct theta s :=
  rfl

/-- Overall utility $U_k = \Pi_k - w B_k$ balancing provider profit $\Pi_k$ against
the grid disturbance penalty $B_k$ weighted by $w \ge 0$. -/
def providerUtilityTotal (profit w gridPen : ℝ) : ℝ :=
  profit - w * gridPen

theorem providerUtilityTotal_def (profit w gridPen : ℝ) :
    providerUtilityTotal profit w gridPen = profit - w * gridPen :=
  rfl

@[simp]
theorem providerUtilityTotal_zero_weight (profit gridPen : ℝ) :
    providerUtilityTotal profit 0 gridPen = profit := by
  simp [providerUtilityTotal_def]

/-- Average service delay probability $\Upsilon_k = \frac{1}{N} \sum_{i=1}^N \upsilon_{i,k}$
across $N$ EVs. -/
def avgServiceDelay {N : ℕ} (delay : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, delay i) / (N : ℝ)

theorem avgServiceDelay_def {N : ℕ} (delay : Fin N → ℝ) :
    avgServiceDelay delay = (∑ i : Fin N, delay i) / (N : ℝ) :=
  rfl

/-- Average service coverage $\Xi_k = \frac{1}{N} \sum_{i=1}^N \xi_{i,k}$ across $N$ EVs. -/
def avgServiceCoverage {N : ℕ} (cov : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, cov i) / (N : ℝ)

theorem avgServiceCoverage_def {N : ℕ} (cov : Fin N → ℝ) :
    avgServiceCoverage cov = (∑ i : Fin N, cov i) / (N : ℝ) :=
  rfl

/-- Quality-of-Service feasibility predicate $\Upsilon_k \le \Upsilon^0$ and
$\Xi_k \le \Xi^0$. -/
def WithinQoSBounds {N : ℕ} (delay cov : Fin N → ℝ) (delayBound covBound : ℝ) : Prop :=
  avgServiceDelay delay ≤ delayBound ∧ avgServiceCoverage cov ≤ covBound

theorem withinQoSBounds_def {N : ℕ} (delay cov : Fin N → ℝ) (delayBound covBound : ℝ) :
    WithinQoSBounds delay cov delayBound covBound =
      (avgServiceDelay delay ≤ delayBound ∧ avgServiceCoverage cov ≤ covBound) :=
  rfl

@[simp]
theorem withinQoSBounds_iff {N : ℕ} {delay cov : Fin N → ℝ} {delayBound covBound : ℝ} :
    WithinQoSBounds delay cov delayBound covBound ↔
      avgServiceDelay delay ≤ delayBound ∧ avgServiceCoverage cov ≤ covBound :=
  Iff.rfl

/-- Stage-$T$ constrained expected-utility maximization optimality for placement policy
$S_k^T$ subject to Quality-of-Service feasibility. -/
def IsStageOptimalPolicy {L : ℕ} (feasible : (Fin L → ℝ) → Prop)
    (expUtil : (Fin L → ℝ) → ℝ) (sStar : Fin L → ℝ) : Prop :=
  feasible sStar ∧ ∀ s : Fin L → ℝ, feasible s → expUtil s ≤ expUtil sStar

theorem isStageOptimalPolicy_def {L : ℕ} (feasible : (Fin L → ℝ) → Prop)
    (expUtil : (Fin L → ℝ) → ℝ) (sStar : Fin L → ℝ) :
    IsStageOptimalPolicy feasible expUtil sStar =
      (feasible sStar ∧ ∀ s : Fin L → ℝ, feasible s → expUtil s ≤ expUtil sStar) :=
  rfl

@[simp]
theorem isStageOptimalPolicy_iff {L : ℕ} {feasible : (Fin L → ℝ) → Prop}
    {expUtil : (Fin L → ℝ) → ℝ} {sStar : Fin L → ℝ} :
    IsStageOptimalPolicy feasible expUtil sStar ↔
      feasible sStar ∧ ∀ s : Fin L → ℝ, feasible s → expUtil s ≤ expUtil sStar :=
  Iff.rfl

end Papers.arxiv_1801_02129
