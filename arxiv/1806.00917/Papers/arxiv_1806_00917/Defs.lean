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

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for K-Terminal Network Reliability and Counting Reduction

Core mathematical definitions from Section 2 of Paredes, Duenas-Osorio, Meel, and Vardi,
*Principled Network Reliability Approximation: A Counting-Based Approach* (`arXiv:1806.00917`):

* Open spanning subgraphs `openSubgraph` of a finite multigraph `G : Graph α β` induced by an
  edge-state realization `X : E(G) → Bool` (Section 2.1, `main.tex:239`).
* `K`-terminal connectivity `IsKConnected`, safe and failure domains `safeDomain` ($\Omega_s$)
  and `failureDomain` ($\Omega_f$), and safety indicator `safetyIndicator` ($\Phi$)
  (`main.tex:239`).
* Independent-edge realization probability `realizationProb` (Eq. (2), `eq:probx`, `main.tex:246`),
  network reliability `reliability` ($r_G(P)$) and unreliability `unreliability` ($u_G(P)$)
  (Eq. (1), `eq:brutef`, `main.tex:243`).
* Propositional CNF encoding `edgeConstraint` ($C_e$, Eq. (4), `eq-tran`, `main.tex:329`),
  `kRelNetCNF` ($\psi(X, S)$, Eq. (5), `eq-relnet`, `main.tex:332`) over `Cslib.Logic.PL.CNF`,
  and $\Sigma_1^1$ projected model set `projectedModels` ($R_F$) and count `projectedCount` ($\#F$)
  (`main.tex:265`, `main.tex:334`).
* Probably Approximately Correct $(\epsilon, \delta)$-approximation `IsPACApprox` (Eq. (3),
  `eq:pac`, `main.tex:254`) and multiplicative $(\epsilon, \delta)$-approximation `IsMultApprox`
  (`main.tex:388`).
-/

public section

namespace Papers.arxiv_1806_00917

open Cslib.Logic.PL MeasureTheory
open scoped Graph

/-! ### 1. Open Subgraphs and K-Terminal Connectivity -/

section Connectivity

variable {α β : Type*}

/-- The open spanning subgraph of `G : Graph α β` determined by a Boolean edge-state realization
`X : E(G) → Bool`, where `X e = true` means edge `e` survives and `X e = false` means `e` fails. -/
def openSubgraph (G : Graph α β) (X : E(G) → Bool) : Graph α β :=
  G.restrict {e | ∃ h : e ∈ E(G), X ⟨e, h⟩ = true}

/-- The vertex set of an open spanning subgraph equals `V(G)`. -/
@[simp]
theorem vertexSet_openSubgraph (G : Graph α β) (X : E(G) → Bool) :
    V(openSubgraph G X) = V(G) := by
  rfl

/-- An edge belongs to `openSubgraph G X` iff it is an edge of `G` marked active by `X`. -/
@[simp]
theorem mem_edgeSet_openSubgraph_iff (G : Graph α β) (X : E(G) → Bool) (e : β) :
    e ∈ E(openSubgraph G X) ↔ ∃ h : e ∈ E(G), X ⟨e, h⟩ = true := by
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Link characterization for `openSubgraph G X`. -/
theorem openSubgraph_isLink_iff (G : Graph α β) (X : E(G) → Bool) (e : β) (u v : α) :
    (openSubgraph G X).IsLink e u v ↔ G.IsLink e u v ∧ ∃ h : e ∈ E(G), X ⟨e, h⟩ = true := by
  simp only [openSubgraph, Graph.restrict_isLink, Set.mem_ofPred_eq, and_comm]

/-- `openSubgraph G X` is a subgraph of `G`. -/
theorem openSubgraph_le (G : Graph α β) (X : E(G) → Bool) : openSubgraph G X ≤ G := by
  exact Graph.restrict_le

/-- A graph `G` is `K`-connected when every pair of terminals in `K` is mutually reachable in `G`
(`main.tex:213`, `main.tex:239`). -/
def IsKConnected (G : Graph α β) (K : Set α) : Prop :=
  ∀ ⦃u v : α⦄, u ∈ K → v ∈ K → G.Reachable u v

/-- Characterization of `IsKConnected`. -/
theorem isKConnected_iff (G : Graph α β) (K : Set α) :
    IsKConnected G K ↔ ∀ ⦃u v : α⦄, u ∈ K → v ∈ K → G.Reachable u v := by
  exact Iff.rfl

/-- Any graph is vacuously `∅`-connected. -/
theorem isKConnected_empty (G : Graph α β) : IsKConnected G ∅ := by
  exact fun _ _ hu ↦ False.elim hu

/-- Any graph is `{u}`-connected whenever `u ∈ V(G)`. -/
theorem isKConnected_singleton (G : Graph α β) {u : α} (hu : u ∈ V(G)) :
    IsKConnected G {u} := by
  intro x y hx hy
  rw [Set.mem_singleton_iff] at hx hy
  subst hx; subst hy
  exact Graph.Reachable.refl hu

/-- All-terminal connectivity (`K = V(G)`) agrees with `Graph.Connected` on nonempty graphs
(`main.tex:215`). -/
theorem isKConnected_vertexSet_iff (G : Graph α β) (hV : V(G).Nonempty) :
    IsKConnected G V(G) ↔ G.Connected := by
  rw [isKConnected_iff, Graph.connected_iff_forall_reachable]
  exact ⟨fun h ↦ ⟨hV, h⟩, fun h ↦ h.2⟩

/-- The safe domain $\Omega_s = \{X \in \Omega : \Phi(X) = 1\}$ (`main.tex:239`). -/
def safeDomain (G : Graph α β) (K : Set α) : Set (E(G) → Bool) :=
  {X | IsKConnected (openSubgraph G X) K}

/-- The failure domain $\Omega_f = \{X \in \Omega : \Phi(X) = 0\}$ (`main.tex:239`). -/
def failureDomain (G : Graph α β) (K : Set α) : Set (E(G) → Bool) :=
  {X | ¬ IsKConnected (openSubgraph G X) K}

/-- Membership characterization for `safeDomain`. -/
theorem mem_safeDomain_iff (G : Graph α β) (K : Set α) (X : E(G) → Bool) :
    X ∈ safeDomain G K ↔ IsKConnected (openSubgraph G X) K := by
  exact Iff.rfl

/-- Membership characterization for `failureDomain`. -/
theorem mem_failureDomain_iff (G : Graph α β) (K : Set α) (X : E(G) → Bool) :
    X ∈ failureDomain G K ↔ ¬ IsKConnected (openSubgraph G X) K := by
  exact Iff.rfl

/-- The failure domain is the complement of the safe domain. -/
theorem failureDomain_eq_compl_safeDomain (G : Graph α β) (K : Set α) :
    failureDomain G K = (safeDomain G K)ᶜ := by
  rfl

/-- The safety indicator $\Phi : \Omega \to \{0, 1\}$, equal to `1` on `safeDomain` and `0` on
`failureDomain` (`main.tex:239`). -/
noncomputable def safetyIndicator (G : Graph α β) (K : Set α) (X : E(G) → Bool) : ℝ :=
  (safeDomain G K).indicator (fun _ ↦ (1 : ℝ)) X

/-- `safetyIndicator` takes value `1` on safe realizations. -/
theorem safetyIndicator_of_mem_safeDomain {G : Graph α β} {K : Set α} {X : E(G) → Bool}
    (hX : X ∈ safeDomain G K) :
    safetyIndicator G K X = 1 := by
  exact Set.indicator_of_mem hX _

/-- `safetyIndicator` takes value `0` on failing realizations. -/
theorem safetyIndicator_of_mem_failureDomain {G : Graph α β} {K : Set α} {X : E(G) → Bool}
    (hX : X ∈ failureDomain G K) :
    safetyIndicator G K X = 0 := by
  exact Set.indicator_of_notMem (show X ∉ safeDomain G K from hX) _

/-- `1 - safetyIndicator` is the indicator function of `failureDomain`. -/
theorem one_sub_safetyIndicator (G : Graph α β) (K : Set α) (X : E(G) → Bool) :
    1 - safetyIndicator G K X = (failureDomain G K).indicator (fun _ ↦ (1 : ℝ)) X := by
  by_cases hX : X ∈ safeDomain G K
  · have hnot : X ∉ failureDomain G K := fun hf ↦ hf hX
    rw [safetyIndicator_of_mem_safeDomain hX, Set.indicator_of_notMem hnot, sub_self]
  · have hf : X ∈ failureDomain G K := hX
    rw [safetyIndicator_of_mem_failureDomain hf, Set.indicator_of_mem hf, sub_zero]

end Connectivity

/-! ### 2. Independent-Edge Realization Probabilities, Reliability, and Unreliability -/

section Reliability

variable {α β : Type*}

/-- Probability of realization `X : E(G) → Bool` under independent edge failure probabilities
`p : E(G) → ℝ` (Eq. (2), `eq:probx`, `main.tex:246`):
$$\Pr(X) = \prod_{e \in E} p_e^{1 - x_e} (1 - p_e)^{x_e}.$$ -/
def realizationProb (G : Graph α β) [Fintype E(G)] (p : E(G) → ℝ) (X : E(G) → Bool) : ℝ :=
  ∏ e : E(G), if X e then 1 - p e else p e

/-- Product expansion of `realizationProb` (Eq. (2), `eq:probx`, `main.tex:246`). -/
theorem realizationProb_eq_prod (G : Graph α β) [Fintype E(G)] (p : E(G) → ℝ) (X : E(G) → Bool) :
    realizationProb G p X = ∏ e : E(G), if X e then 1 - p e else p e := by
  rfl

/-- Under uniform failure probability `1 / 2`, every realization has probability `1 / 2 ^ |E|`. -/
theorem realizationProb_half (G : Graph α β) [Fintype E(G)] (X : E(G) → Bool) :
    realizationProb G (fun _ ↦ (1 / 2 : ℝ)) X = (1 / 2 : ℝ) ^ Fintype.card E(G) := by
  have hterm : ∀ e : E(G), (if X e then 1 - (1 / 2 : ℝ) else (1 / 2 : ℝ)) = 1 / 2 := by
    intro e
    cases X e <;> norm_num
  simp only [realizationProb, hterm, Finset.prod_const, Finset.card_univ]

/-- Realization probabilities are nonnegative whenever all failure probabilities lie in `[0, 1]`. -/
theorem realizationProb_nonneg (G : Graph α β) [Fintype E(G)] {p : E(G) → ℝ}
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) (X : E(G) → Bool) :
    0 ≤ realizationProb G p X := by
  refine Finset.prod_nonneg fun e _ ↦ ?_
  cases X e
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (hp e).1
  · simp only [↓reduceIte]
    linarith [(hp e).2]

/-- Realization probabilities sum to `1` over all `X : E(G) → Bool`. -/
theorem sum_realizationProb_eq_one (G : Graph α β) [Fintype E(G)] [DecidableEq E(G)]
    (p : E(G) → ℝ) :
    ∑ X : E(G) → Bool, realizationProb G p X = 1 := by
  have hprod :
      (∏ e : E(G), ∑ b : Bool, if b = true then 1 - p e else p e) =
        ∑ X : E(G) → Bool, ∏ e : E(G), if X e = true then 1 - p e else p e :=
    Fintype.prod_sum (fun (e : E(G)) (b : Bool) ↦ if b = true then 1 - p e else p e)
  simp only [realizationProb, ← hprod]
  refine Finset.prod_eq_one fun e _ ↦ ?_
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

/-- `K`-terminal network reliability $r_G(P) = \sum_{X \in \Omega} \Phi(X) \Pr(X)$
(Eq. (1), `eq:brutef`, `main.tex:243`). -/
noncomputable def reliability (G : Graph α β) [Fintype E(G)] (K : Set α) (p : E(G) → ℝ) : ℝ := by
  classical
  exact ∑ X : E(G) → Bool, safetyIndicator G K X * realizationProb G p X

/-- `K`-terminal network unreliability $u_G(P) = \sum_{X \in \Omega} (1 - \Phi(X)) \Pr(X)$
(Eq. (1), `eq:brutef`, `main.tex:243`, `main.tex:349`). -/
noncomputable def unreliability (G : Graph α β) [Fintype E(G)] (K : Set α) (p : E(G) → ℝ) : ℝ := by
  classical
  exact ∑ X : E(G) → Bool, (1 - safetyIndicator G K X) * realizationProb G p X

/-- Reliability and unreliability sum to `1`. -/
theorem reliability_add_unreliability (G : Graph α β) [Fintype E(G)] (K : Set α) (p : E(G) → ℝ) :
    reliability G K p + unreliability G K p = 1 := by
  classical
  rw [reliability, unreliability, ← Finset.sum_add_distrib]
  have hterm : ∀ X : E(G) → Bool,
      safetyIndicator G K X * realizationProb G p X +
        (1 - safetyIndicator G K X) * realizationProb G p X = realizationProb G p X := fun X ↦ by
    ring
  simp_rw [hterm]
  exact sum_realizationProb_eq_one G p

/-- Reliability equals `1 - unreliability` (Eq. (1), `main.tex:243`). -/
theorem reliability_eq_one_sub_unreliability (G : Graph α β) [Fintype E(G)] (K : Set α)
    (p : E(G) → ℝ) :
    reliability G K p = 1 - unreliability G K p := by
  linarith [reliability_add_unreliability G K p]

/-- Unreliability equals `1 - reliability`. -/
theorem unreliability_eq_one_sub_reliability (G : Graph α β) [Fintype E(G)] (K : Set α)
    (p : E(G) → ℝ) :
    unreliability G K p = 1 - reliability G K p := by
  linarith [reliability_add_unreliability G K p]

/-- Finite set of safe realizations `Ω_s`. -/
noncomputable def safeDomainFinset (G : Graph α β) [Fintype E(G)] (K : Set α) :
    Finset (E(G) → Bool) := by
  classical
  exact Finset.univ.filter (fun X ↦ X ∈ safeDomain G K)

/-- Finite set of failing realizations `Ω_f`. -/
noncomputable def failureDomainFinset (G : Graph α β) [Fintype E(G)] (K : Set α) :
    Finset (E(G) → Bool) := by
  classical
  exact Finset.univ.filter (fun X ↦ X ∈ failureDomain G K)

/-- Membership in `safeDomainFinset`. -/
theorem mem_safeDomainFinset_iff (G : Graph α β) [Fintype E(G)] (K : Set α) (X : E(G) → Bool) :
    X ∈ safeDomainFinset G K ↔ X ∈ safeDomain G K := by
  classical
  simp only [safeDomainFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership in `failureDomainFinset`. -/
theorem mem_failureDomainFinset_iff (G : Graph α β) [Fintype E(G)] (K : Set α) (X : E(G) → Bool) :
    X ∈ failureDomainFinset G K ↔ X ∈ failureDomain G K := by
  classical
  simp only [failureDomainFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Reliability expressed as a sum over `safeDomainFinset`. -/
theorem reliability_eq_sum_safeDomain (G : Graph α β) [Fintype E(G)] (K : Set α) (p : E(G) → ℝ) :
    reliability G K p = ∑ X ∈ safeDomainFinset G K, realizationProb G p X := by
  classical
  rw [reliability, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun X ↦ X ∈ safeDomain G K)]
  have h1 :
      ∑ X ∈ Finset.univ.filter (fun X ↦ X ∈ safeDomain G K),
          safetyIndicator G K X * realizationProb G p X =
        ∑ X ∈ safeDomainFinset G K, realizationProb G p X := by
    refine Finset.sum_congr (by ext X; simp [mem_safeDomainFinset_iff]) fun X hX ↦ ?_
    rw [mem_safeDomainFinset_iff] at hX
    rw [safetyIndicator_of_mem_safeDomain hX, one_mul]
  have h2 :
      ∑ X ∈ Finset.univ.filter (fun X ↦ X ∉ safeDomain G K),
          safetyIndicator G K X * realizationProb G p X = 0 := by
    refine Finset.sum_eq_zero fun X hX ↦ ?_
    rw [Finset.mem_filter] at hX
    rw [safetyIndicator_of_mem_failureDomain hX.2, zero_mul]
  rw [h1, h2, add_zero]

/-- Unreliability expressed as a sum over `failureDomainFinset`. -/
theorem unreliability_eq_sum_failureDomain (G : Graph α β) [Fintype E(G)] (K : Set α)
    (p : E(G) → ℝ) :
    unreliability G K p = ∑ X ∈ failureDomainFinset G K, realizationProb G p X := by
  classical
  rw [unreliability,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun X ↦ X ∈ failureDomain G K)]
  have h1 :
      ∑ X ∈ Finset.univ.filter (fun X ↦ X ∈ failureDomain G K),
          (1 - safetyIndicator G K X) * realizationProb G p X =
        ∑ X ∈ failureDomainFinset G K, realizationProb G p X := by
    refine Finset.sum_congr (by ext X; simp [mem_failureDomainFinset_iff]) fun X hX ↦ ?_
    rw [mem_failureDomainFinset_iff] at hX
    rw [safetyIndicator_of_mem_failureDomain hX, sub_zero, one_mul]
  have h2 :
      ∑ X ∈ Finset.univ.filter (fun X ↦ X ∉ failureDomain G K),
          (1 - safetyIndicator G K X) * realizationProb G p X = 0 := by
    refine Finset.sum_eq_zero fun X hX ↦ ?_
    rw [Finset.mem_filter] at hX
    have hs : X ∈ safeDomain G K := by
      rw [mem_failureDomain_iff] at hX
      exact not_not.mp hX.2
    rw [safetyIndicator_of_mem_safeDomain hs, sub_self, zero_mul]
  rw [h1, h2, add_zero]

/-- Under uniform failure probability `1 / 2`, reliability is `|Ω_s| / 2 ^ |E|`. -/
theorem reliability_half_eq_card_div (G : Graph α β) [Fintype E(G)] (K : Set α) :
    reliability G K (fun _ ↦ (1 / 2 : ℝ)) =
      ((safeDomainFinset G K).card : ℝ) / (2 : ℝ) ^ Fintype.card E(G) := by
  rw [reliability_eq_sum_safeDomain]
  simp_rw [realizationProb_half]
  rw [Finset.sum_const, nsmul_eq_mul, one_div, inv_pow, div_eq_mul_inv]

/-- Under uniform failure probability `1 / 2`, unreliability is `|Ω_f| / 2 ^ |E|`. -/
theorem unreliability_half_eq_card_div (G : Graph α β) [Fintype E(G)] (K : Set α) :
    unreliability G K (fun _ ↦ (1 / 2 : ℝ)) =
      ((failureDomainFinset G K).card : ℝ) / (2 : ℝ) ^ Fintype.card E(G) := by
  rw [unreliability_eq_sum_failureDomain]
  simp_rw [realizationProb_half]
  rw [Finset.sum_const, nsmul_eq_mul, one_div, inv_pow, div_eq_mul_inv]

/-- Reliability is nonnegative when edge failure probabilities lie in `[0, 1]`. -/
theorem reliability_nonneg (G : Graph α β) [Fintype E(G)] (K : Set α) {p : E(G) → ℝ}
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ reliability G K p := by
  rw [reliability_eq_sum_safeDomain]
  exact Finset.sum_nonneg fun X _ ↦ realizationProb_nonneg G hp X

/-- Unreliability is nonnegative when edge failure probabilities lie in `[0, 1]`. -/
theorem unreliability_nonneg (G : Graph α β) [Fintype E(G)] (K : Set α) {p : E(G) → ℝ}
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ unreliability G K p := by
  rw [unreliability_eq_sum_failureDomain]
  exact Finset.sum_nonneg fun X _ ↦ realizationProb_nonneg G hp X

/-- Reliability is at most `1` when edge failure probabilities lie in `[0, 1]`. -/
theorem reliability_le_one (G : Graph α β) [Fintype E(G)] (K : Set α) {p : E(G) → ℝ}
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) :
    reliability G K p ≤ 1 := by
  linarith [reliability_add_unreliability G K p, unreliability_nonneg G K hp]

/-- Unreliability is at most `1` when edge failure probabilities lie in `[0, 1]`. -/
theorem unreliability_le_one (G : Graph α β) [Fintype E(G)] (K : Set α) {p : E(G) → ℝ}
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) :
    unreliability G K p ≤ 1 := by
  linarith [reliability_add_unreliability G K p, reliability_nonneg G K hp]

end Reliability

/-! ### 3. Propositional CNF Encoding and Projected Model Counting -/

section ProjectedCNF

variable {ι₁ ι₂ : Type*}

/-- The set of projected satisfying assignments of a $\Sigma_1^1$ formula
$F(X) = \exists S\,[\psi(X, S)]$ where $\psi$ is a CNF over `ι₁ ⊕ ι₂` (`main.tex:265`,
`main.tex:334`). -/
def projectedModels (φ : CNF (ι₁ ⊕ ι₂)) : Set (ι₁ → Bool) :=
  {X | ∃ S : ι₂ → Bool, φ.eval (Sum.elim X S) = true}

/-- Membership characterization for `projectedModels`. -/
theorem mem_projectedModels_iff (φ : CNF (ι₁ ⊕ ι₂)) (X : ι₁ → Bool) :
    X ∈ projectedModels φ ↔ ∃ S : ι₂ → Bool, φ.eval (Sum.elim X S) = true := by
  exact Iff.rfl

/-- The finite set of projected satisfying assignments of a $\Sigma_1^1$ formula over finite
problem variables `ι₁`. -/
noncomputable def projectedModelsFinset [Fintype ι₁] (φ : CNF (ι₁ ⊕ ι₂)) :
    Finset (ι₁ → Bool) := by
  classical
  exact Finset.univ.filter (fun X ↦ X ∈ projectedModels φ)

/-- Membership characterization for `projectedModelsFinset`. -/
theorem mem_projectedModelsFinset_iff [Fintype ι₁] (φ : CNF (ι₁ ⊕ ι₂)) (X : ι₁ → Bool) :
    X ∈ projectedModelsFinset φ ↔ X ∈ projectedModels φ := by
  classical
  simp only [projectedModelsFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The projected model count $\#F = |\{X \in \{0, 1\}^{\iota_1} \mid \exists S, \psi(X, S) = 1\}|$
(`main.tex:265`, `main.tex:334`). -/
noncomputable def projectedCount [Fintype ι₁] (φ : CNF (ι₁ ⊕ ι₂)) : ℕ :=
  (projectedModelsFinset φ).card

/-- `projectedCount` equals the cardinality of `projectedModelsFinset`. -/
theorem projectedCount_eq_card [Fintype ι₁] (φ : CNF (ι₁ ⊕ ι₂)) :
    projectedCount φ = (projectedModelsFinset φ).card := by
  rfl

variable {α β : Type*}

/-- Two-clause CNF transition constraint $C_e = [(s_u \wedge x_e) \to s_v] \wedge
[(s_v \wedge x_e) \to s_u]$ for an edge `e` with endpoints `u, v` (Eq. (4), `eq-tran`,
`main.tex:329`). -/
def edgeClauses {G : Graph α β} (u v : V(G)) (e : E(G)) : CNF (E(G) ⊕ V(G)) :=
  [Clause.imp [Sum.inr u, Sum.inl e] (Sum.inr v),
   Clause.imp [Sum.inr v, Sum.inl e] (Sum.inr u)]

/-- Semantics of `edgeClauses` under `Sum.elim X S`. -/
theorem edgeClauses_eval_iff {G : Graph α β} (u v : V(G)) (e : E(G))
    (X : E(G) → Bool) (S : V(G) → Bool) :
    (edgeClauses u v e).eval (Sum.elim X S) = true ↔
      ((S u = true ∧ X e = true) → S v = true) ∧
        ((S v = true ∧ X e = true) → S u = true) := by
  simp only [edgeClauses, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
    Clause.eval_imp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Sum.elim_inr, Sum.elim_inl, and_imp]

/-- A chosen ordered pair of endpoints of an edge `e : E(G)`. -/
private noncomputable def edgeEndLeft {G : Graph α β} (e : E(G)) : V(G) :=
  ⟨Classical.choose (G.exists_isLink_of_mem_edgeSet e.2),
    (Classical.choose_spec (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet e.2))).left_mem⟩

private noncomputable def edgeEndRight {G : Graph α β} (e : E(G)) : V(G) :=
  ⟨Classical.choose (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet e.2)),
    (Classical.choose_spec (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet e.2))).right_mem⟩

private theorem isLink_edgeEnds {G : Graph α β} (e : E(G)) :
    G.IsLink e.1 (edgeEndLeft e).1 (edgeEndRight e).1 :=
  Classical.choose_spec (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet e.2))

/-- The CNF transition constraint $C_e$ for an edge `e : E(G)` (Eq. (4), `eq-tran`,
`main.tex:329`). Because both directions are included, its semantics is independent of the choice
of endpoint ordering. -/
noncomputable def edgeConstraint (G : Graph α β) (e : E(G)) : CNF (E(G) ⊕ V(G)) :=
  edgeClauses (edgeEndLeft e) (edgeEndRight e) e

/-- `edgeConstraint G e` has length `2`. -/
theorem length_edgeConstraint (G : Graph α β) (e : E(G)) :
    (edgeConstraint G e).length = 2 := by
  rfl

/-- Semantics of `edgeConstraint G e`: whenever `e` links `u` and `v` in `G` and `X e = true`,
`S` assigns the same truth value to `u` and `v`. -/
theorem edgeConstraint_eval_iff (G : Graph α β) (e : E(G))
    (X : E(G) → Bool) (S : V(G) → Bool) :
    (edgeConstraint G e).eval (Sum.elim X S) = true ↔
      ∀ (u v : V(G)), G.IsLink e.1 u.1 v.1 → X e = true → S u = true → S v = true := by
  rw [edgeConstraint, edgeClauses_eval_iff]
  have hlink := isLink_edgeEnds e
  constructor
  · rintro ⟨h1, h2⟩ u v huv hXe hSu
    rcases hlink.eq_and_eq_or_eq_and_eq huv with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · have hu : edgeEndLeft e = u := Subtype.ext hl
      have hv : edgeEndRight e = v := Subtype.ext hr
      exact hv ▸ h1 ⟨hu ▸ hSu, hXe⟩
    · have hu : edgeEndRight e = u := Subtype.ext hr
      have hv : edgeEndLeft e = v := Subtype.ext hl
      exact hv ▸ h2 ⟨hu ▸ hSu, hXe⟩
  · intro hall
    exact ⟨fun ⟨hSu, hXe⟩ ↦ hall _ _ hlink hXe hSu,
      fun ⟨hSv, hXe⟩ ↦ hall _ _ hlink.symm hXe hSv⟩

/-- Positive terminal clause $\bigvee_{j \in \mathcal{K}} s_j$ (Eq. (5), `main.tex:332`). -/
noncomputable def posTerminalClause (G : Graph α β) [Fintype V(G)] (K : Set α) :
    Clause (E(G) ⊕ V(G)) := by
  classical
  exact ((Finset.univ : Finset V(G)).filter (fun v ↦ v.1 ∈ K)).toList.map
    (fun v ↦ (Sum.inr v, true))

/-- Negative terminal clause $\bigvee_{k \in \mathcal{K}} \neg s_k$ (Eq. (5), `main.tex:332`). -/
noncomputable def negTerminalClause (G : Graph α β) [Fintype V(G)] (K : Set α) :
    Clause (E(G) ⊕ V(G)) := by
  classical
  exact ((Finset.univ : Finset V(G)).filter (fun v ↦ v.1 ∈ K)).toList.map
    (fun v ↦ (Sum.inr v, false))

/-- Semantics of `posTerminalClause`. -/
theorem posTerminalClause_eval_iff (G : Graph α β) [Fintype V(G)] (K : Set α)
    (X : E(G) → Bool) (S : V(G) → Bool) :
    (posTerminalClause G K).eval (Sum.elim X S) = true ↔
      ∃ j : V(G), j.1 ∈ K ∧ S j = true := by
  classical
  simp only [posTerminalClause, Clause.eval_eq_true_iff, List.mem_map, Finset.mem_toList,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, ⟨j, hj, rfl⟩, hS⟩
    exact ⟨j, hj, hS⟩
  · rintro ⟨j, hj, hS⟩
    exact ⟨(Sum.inr j, true), ⟨j, hj, rfl⟩, hS⟩

/-- Semantics of `negTerminalClause`. -/
theorem negTerminalClause_eval_iff (G : Graph α β) [Fintype V(G)] (K : Set α)
    (X : E(G) → Bool) (S : V(G) → Bool) :
    (negTerminalClause G K).eval (Sum.elim X S) = true ↔
      ∃ k : V(G), k.1 ∈ K ∧ S k = false := by
  classical
  simp only [negTerminalClause, Clause.eval_eq_true_iff, List.mem_map, Finset.mem_toList,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, ⟨k, hk, rfl⟩, hS⟩
    exact ⟨k, hk, hS⟩
  · rintro ⟨k, hk, hS⟩
    exact ⟨(Sum.inr k, false), ⟨k, hk, rfl⟩, hS⟩

/-- The CNF matrix $\psi(X, S)$ of the $\Sigma_1^1$ formula
$F_{\mathcal{K}} = \exists S[\psi(X, S)]$ encoding `K`-terminal unreliability
(Eq. (5), `eq-relnet`, `main.tex:332`). -/
noncomputable def kRelNetCNF (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (K : Set α) :
    CNF (E(G) ⊕ V(G)) :=
  posTerminalClause G K :: negTerminalClause G K ::
    (Finset.univ : Finset E(G)).toList.flatMap (edgeConstraint G)

/-- Full semantic characterization of `kRelNetCNF G K` under `Sum.elim X S`. -/
theorem kRelNetCNF_eval_iff (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (K : Set α)
    (X : E(G) → Bool) (S : V(G) → Bool) :
    (kRelNetCNF G K).eval (Sum.elim X S) = true ↔
      (∃ j : V(G), j.1 ∈ K ∧ S j = true) ∧
      (∃ k : V(G), k.1 ∈ K ∧ S k = false) ∧
      (∀ (e : E(G)) (u v : V(G)),
        G.IsLink e.1 u.1 v.1 → X e = true → S u = true → S v = true) := by
  simp only [kRelNetCNF, CNF.eval_cons, Bool.and_eq_true, posTerminalClause_eval_iff,
    negTerminalClause_eval_iff, CNF.eval_flatMap_eq_true_iff, Finset.mem_toList, Finset.mem_univ,
    true_implies, edgeConstraint_eval_iff]

/-- Clause count of `kRelNetCNF G K`: two terminal clauses plus two clauses per edge. -/
theorem length_kRelNetCNF (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (K : Set α) :
    (kRelNetCNF G K).length = 2 + 2 * Fintype.card E(G) := by
  have hflat : ((Finset.univ : Finset E(G)).toList.flatMap (edgeConstraint G)).length =
      2 * Fintype.card E(G) := by
    rw [List.length_flatMap]
    have hmap : ((Finset.univ : Finset E(G)).toList.map fun e ↦ (edgeConstraint G e).length) =
        List.replicate (Finset.univ : Finset E(G)).toList.length 2 := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp [length_edgeConstraint]
    rw [hmap, List.sum_replicate, smul_eq_mul, Finset.length_toList, Finset.card_univ, mul_comm]
  simp only [kRelNetCNF, List.length_cons, hflat]
  omega

/-- Variable count of the domain `E(G) ⊕ V(G)` of `kRelNetCNF` (`main.tex:388`). -/
theorem card_kRelNetCNF_vars (G : Graph α β) [Fintype V(G)] [Fintype E(G)] :
    Fintype.card (E(G) ⊕ V(G)) = Fintype.card V(G) + Fintype.card E(G) := by
  rw [Fintype.card_sum, add_comm]

end ProjectedCNF

/-! ### 4. PAC and Multiplicative Approximation Guarantees -/

section PAC

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An estimator `est : Ω → ℝ` is an $(\epsilon, \delta)$-PAC approximation of `target` under
measure `μ` when $\Pr(|\text{est} - \text{target}| / \text{target} \ge \epsilon) \le \delta$
(Eq. (3), `eq:pac`, `main.tex:254`; Theorem 6, `theom:markov`, `main.tex:827`). -/
def IsPACApprox (μ : Measure Ω) (est : Ω → ℝ) (target ε δ : ℝ) : Prop :=
  μ.real {ω | ε ≤ |est ω - target| / target} ≤ δ

/-- Characterization of `IsPACApprox`. -/
theorem isPACApprox_iff (μ : Measure Ω) (est : Ω → ℝ) (target ε δ : ℝ) :
    IsPACApprox μ est target ε δ ↔ μ.real {ω | ε ≤ |est ω - target| / target} ≤ δ := by
  exact Iff.rfl

/-- An estimator `est : Ω → ℝ` satisfies the multiplicative $(\epsilon, \delta)$-approximation
guarantee for `target` when
$\Pr(\text{target} / (1 + \epsilon) \le \text{est} \le (1 + \epsilon) \cdot \text{target})
\ge 1 - \delta$ (`main.tex:388`). -/
def IsMultApprox (μ : Measure Ω) (est : Ω → ℝ) (target ε δ : ℝ) : Prop :=
  1 - δ ≤ μ.real {ω | target / (1 + ε) ≤ est ω ∧ est ω ≤ (1 + ε) * target}

/-- Characterization of `IsMultApprox`. -/
theorem isMultApprox_iff (μ : Measure Ω) (est : Ω → ℝ) (target ε δ : ℝ) :
    IsMultApprox μ est target ε δ ↔
      1 - δ ≤ μ.real {ω | target / (1 + ε) ≤ est ω ∧ est ω ≤ (1 + ε) * target} := by
  exact Iff.rfl

end PAC

end Papers.arxiv_1806_00917
