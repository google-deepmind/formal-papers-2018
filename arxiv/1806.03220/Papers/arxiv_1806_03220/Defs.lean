module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Subramanyam, Akang Wang,
   Chrysanthos E. Gounaris, "A Scenario Decomposition Algorithm for Strategic Time Window
   Assignment Vehicle Routing Problems", arXiv:1806.03220v2, https://arxiv.org/abs/1806.03220,
   DOI: https://doi.org/10.1016/j.trb.2018.09.008. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.List.Chain
public import Mathlib.Order.Interval.Basic

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.List
import Mathlib.Data.List.Dedup
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for the Time Window Assignment Vehicle Routing Problem

This module formalizes the foundational objects of Section 3 of Subramanyam, Wang, and Gounaris
(`arXiv:1806.03220v2`, *Transportation Research Part B: Methodological* 117:296–317, 2018):
directed routing networks with depot and customer nodes, continuous and discrete feasible time
window sets, vehicle routes and route sets, the arrival-time linear system, the deterministic
vehicle routing problem with time windows (`VRPTW`), and the deterministic equivalent of the
two-stage stochastic Time Window Assignment Vehicle Routing Problem (`TWAVRP`).

## Main declarations

- `RoutingNetwork`: deterministic operational realization on `Digraph (Option C)`.
- `TimeWindowSet`: continuous or strictly ordered discrete feasible time window set `TW_i`.
- `TwavrpProblem`: finite-scenario deterministic equivalent of the two-stage stochastic TWAVRP.
- `routeArcs`, `routeCost`, `routeSetCost`, `routeDemand`, `IsElementaryRoute`, `IsRouteSetFor`.
- `arrivalTimeSet`: arrival-time polytope `X(R, τ; θ)`.
- `feasibleRouteSets`: feasible route-set family `R(τ; θ)`.
- `vrptwOptVal`, `TwavrpProblem.optVal`, `TwavrpProblem.conceptualOptVal`: `EReal`-valued optimal
  objective values of `VRPTW` and `TWAVRP`.
- `finite_feasibleRouteSets`, `exists_optimal_routeSet`: finiteness and attainment of `VRPTW`.

## Source correspondence

- `paper.tex` (Section 3, Sections 3.1–3.2, Eqs. (1)–(4), and `VRPTW`).

## Formalization notes

None in this module; see `README.md` (`## Formalization Notes`) for statement notes in later
sections.
-/

@[expose] public section

namespace Papers.arxiv_1806_03220

/-- Deterministic operational realization for a single scenario on depot `none` and customers
`some i` (`i : C`), over a directed graph `Digraph (Option C)`. -/
@[ext]
structure RoutingNetwork (C : Type*) where
  /-- Underlying directed graph `G = (V, A)` on `V = {0} ∪ V_C`. -/
  graph : Digraph (Option C)
  /-- Depot operating time window `[e_0, ℓ_0]`. -/
  depotWindow : NonemptyInterval ℝ
  /-- Common vehicle capacity `Q ≥ 0`. -/
  capacity : ℝ
  /-- Nonnegativity of vehicle capacity. -/
  capacity_nonneg : 0 ≤ capacity
  /-- Arc transportation cost `c_{ij} ≥ 0`. -/
  cost : Option C → Option C → ℝ
  /-- Nonnegativity of arc costs. -/
  cost_nonneg : ∀ u v, 0 ≤ cost u v
  /-- Arc travel time `t_{ij} ≥ 0`. -/
  travelTime : Option C → Option C → ℝ
  /-- Nonnegativity of arc travel times. -/
  travelTime_nonneg : ∀ u v, 0 ≤ travelTime u v
  /-- Customer demand `q_i ≥ 0`. -/
  demand : C → ℝ
  /-- Nonnegativity of customer demands. -/
  demand_nonneg : ∀ i, 0 ≤ demand i
  /-- Customer service time `u_i ≥ 0`. -/
  serviceTime : C → ℝ
  /-- Nonnegativity of customer service times. -/
  serviceTime_nonneg : ∀ i, 0 ≤ serviceTime i

/-- Service time extended to all vertices `Option C`, with `u_0 = 0` at the depot. -/
def RoutingNetwork.serviceTimeExt {C : Type*} (θ : RoutingNetwork C) : Option C → ℝ
  | none => 0
  | some i => θ.serviceTime i

@[simp]
theorem RoutingNetwork.serviceTimeExt_none {C : Type*} (θ : RoutingNetwork C) :
    θ.serviceTimeExt none = 0 := rfl

@[simp]
theorem RoutingNetwork.serviceTimeExt_some {C : Type*} (θ : RoutingNetwork C) (i : C) :
    θ.serviceTimeExt (some i) = θ.serviceTime i := rfl

theorem RoutingNetwork.serviceTimeExt_nonneg {C : Type*} (θ : RoutingNetwork C) (v : Option C) :
    0 ≤ θ.serviceTimeExt v := by
  cases v with
  | none => simp
  | some i => exact θ.serviceTime_nonneg i

/-- Feasible endogenous time window set `TW_i` for a customer, either continuous (all subintervals
of an exogenous window `[e_i, ℓ_i]` of fixed width `w_i`) or discrete (a nonempty finite list of
candidate windows with strictly increasing lower and upper endpoints). -/
inductive TimeWindowSet where
  /-- Continuous time window set `{[y, y + w] | e ≤ y ≤ ℓ - w}` with `0 ≤ w ≤ ℓ - e`. -/
  | continuous (exog : NonemptyInterval ℝ) (width : ℝ)
      (width_nonneg : 0 ≤ width) (width_le : width ≤ exog.length)
  /-- Discrete time window set `{[y̲_1, ȳ_1], ..., [y̲_N, ȳ_N]}` with strictly increasing lower
  and upper endpoints (no candidate interval contained in another). -/
  | discrete (windows : List (NonemptyInterval ℝ))
      (nonempty : windows ≠ [])
      (fst_strictMono : windows.Pairwise (fun I J ↦ I.fst < J.fst))
      (snd_strictMono : windows.Pairwise (fun I J ↦ I.snd < J.snd))

namespace TimeWindowSet

/-- Predicate asserting that a customer's feasible time window set is continuous. -/
def IsContinuous : TimeWindowSet → Prop
  | continuous _ _ _ _ => True
  | discrete _ _ _ _ => False

/-- Predicate asserting that a customer's feasible time window set is discrete. -/
def IsDiscrete : TimeWindowSet → Prop
  | continuous _ _ _ _ => False
  | discrete _ _ _ _ => True

@[simp]
theorem isContinuous_continuous (exog : NonemptyInterval ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hle : w ≤ exog.length) : (continuous exog w hw hle).IsContinuous := trivial

@[simp]
theorem not_isContinuous_discrete (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst))
    (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)) :
    ¬ (discrete ws hne hf hs).IsContinuous := id

@[simp]
theorem isDiscrete_discrete (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst))
    (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)) :
    (discrete ws hne hf hs).IsDiscrete := trivial

@[simp]
theorem not_isDiscrete_continuous (exog : NonemptyInterval ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hle : w ≤ exog.length) : ¬ (continuous exog w hw hle).IsDiscrete := id

theorem isContinuous_or_isDiscrete (tw : TimeWindowSet) : tw.IsContinuous ∨ tw.IsDiscrete := by
  cases tw with
  | continuous _ _ _ _ => exact Or.inl trivial
  | discrete _ _ _ _ => exact Or.inr trivial

theorem not_isContinuous_and_isDiscrete (tw : TimeWindowSet) :
    ¬ (tw.IsContinuous ∧ tw.IsDiscrete) := by
  cases tw <;> simp

theorem head_fst_le_getLast_snd {ws : List (NonemptyInterval ℝ)} (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)) :
    (ws.head hne).fst ≤ (ws.getLast hne).snd := by
  cases ws with
  | nil => exact (hne rfl).elim
  | cons a tl =>
    cases tl with
    | nil => simpa using a.fst_le_snd
    | cons b rest =>
      have hmem : (b :: rest).getLast (List.cons_ne_nil _ _) ∈ b :: rest :=
        List.getLast_mem (List.cons_ne_nil _ _)
      have hlt : a.fst < ((b :: rest).getLast (List.cons_ne_nil _ _)).fst :=
        (List.pairwise_cons.mp hf).1 _ hmem
      have hle : ((b :: rest).getLast (List.cons_ne_nil _ _)).fst ≤
          ((b :: rest).getLast (List.cons_ne_nil _ _)).snd :=
        ((b :: rest).getLast (List.cons_ne_nil _ _)).fst_le_snd
      simpa using le_trans hlt.le hle

/-- Exogenous time window `[e_i, ℓ_i]` spanning a customer's feasible time window set. For a
discrete set this equals `[y̲_{i,1}, ȳ_{i,N_i}]`. -/
def exogWindow : TimeWindowSet → NonemptyInterval ℝ
  | continuous exog _ _ _ => exog
  | discrete ws hne hf _ =>
      ⟨((ws.head hne).fst, (ws.getLast hne).snd), head_fst_le_getLast_snd hne hf⟩

@[simp]
theorem exogWindow_continuous (exog : NonemptyInterval ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hle : w ≤ exog.length) : (continuous exog w hw hle).exogWindow = exog := rfl

@[simp]
theorem exogWindow_discrete_fst (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst))
    (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)) :
    (discrete ws hne hf hs).exogWindow.fst = (ws.head hne).fst := rfl

@[simp]
theorem exogWindow_discrete_snd (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst))
    (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)) :
    (discrete ws hne hf hs).exogWindow.snd = (ws.getLast hne).snd := rfl

/-- Membership predicate `τ_i ∈ TW_i` for a candidate endogenous time window. -/
def IsFeasible (tw : TimeWindowSet) (I : NonemptyInterval ℝ) : Prop :=
  match tw with
  | continuous exog w _ _ => I ≤ exog ∧ I.length = w
  | discrete ws _ _ _ => I ∈ ws

instance instMembership : Membership (NonemptyInterval ℝ) TimeWindowSet where
  mem tw I := tw.IsFeasible I

theorem mem_iff_isFeasible (tw : TimeWindowSet) (I : NonemptyInterval ℝ) :
    I ∈ tw ↔ tw.IsFeasible I := Iff.rfl

@[simp]
theorem mem_continuous_iff (exog : NonemptyInterval ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hle : w ≤ exog.length) (I : NonemptyInterval ℝ) :
    I ∈ continuous exog w hw hle ↔ I ≤ exog ∧ I.length = w := Iff.rfl

@[simp]
theorem mem_discrete_iff (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst))
    (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)) (I : NonemptyInterval ℝ) :
    I ∈ discrete ws hne hf hs ↔ I ∈ ws := Iff.rfl

/-- Characterization of continuous feasible windows in the endpoint form `[y, y + w]` with
`e ≤ y ≤ ℓ - w`. -/
theorem mem_continuous_iff_exists (exog : NonemptyInterval ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hle : w ≤ exog.length) (I : NonemptyInterval ℝ) :
    I ∈ continuous exog w hw hle ↔
      ∃ y : ℝ, exog.fst ≤ y ∧ y ≤ exog.snd - w ∧ I.fst = y ∧ I.snd = y + w := by
  constructor
  · rintro ⟨hI, hlen⟩
    have hle' : exog.fst ≤ I.fst ∧ I.snd ≤ exog.snd := NonemptyInterval.le_def.mp hI
    have hsub : I.snd - I.fst = w := hlen
    refine ⟨I.fst, hle'.1, by linarith, rfl, by linarith⟩
  · rintro ⟨y, h1, h2, hfst, hsnd⟩
    refine ⟨NonemptyInterval.le_def.mpr ⟨by linarith, by linarith⟩, ?_⟩
    change I.snd - I.fst = w
    linarith

private theorem head_fst_le_of_mem {ws : List (NonemptyInterval ℝ)} (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)) {I : NonemptyInterval ℝ} (hI : I ∈ ws) :
    (ws.head hne).fst ≤ I.fst := by
  cases ws with
  | nil => exact (hne rfl).elim
  | cons a tl =>
    rw [List.mem_cons] at hI
    rcases hI with rfl | hmem
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hf).1 I hmem).le

private theorem le_getLast_snd_of_mem {ws : List (NonemptyInterval ℝ)} (hne : ws ≠ [])
    (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)) {I : NonemptyInterval ℝ} (hI : I ∈ ws) :
    I.snd ≤ (ws.getLast hne).snd := by
  induction ws with
  | nil => exact (hne rfl).elim
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hI
      subst hI
      exact le_rfl
    | cons b rest =>
      have hne' : b :: rest ≠ [] := List.cons_ne_nil _ _
      rw [List.mem_cons] at hI
      rcases hI with rfl | hmem
      · have hlast : (b :: rest).getLast hne' ∈ b :: rest := List.getLast_mem hne'
        have hlt := (List.pairwise_cons.mp hs).1 _ hlast
        simpa using hlt.le
      · have h := ih hne' (List.pairwise_cons.mp hs).2 hmem
        simpa using h

/-- Every feasible endogenous window is contained in the customer's exogenous time window. -/
theorem le_exogWindow_of_mem {tw : TimeWindowSet} {I : NonemptyInterval ℝ} (hI : I ∈ tw) :
    I ≤ tw.exogWindow := by
  cases tw with
  | continuous exog w hw hle => exact hI.1
  | discrete ws hne hf hs =>
    exact NonemptyInterval.le_def.mpr
      ⟨head_fst_le_of_mem hne hf hI, le_getLast_snd_of_mem hne hs hI⟩

/-- Maximum width `w_k` of a customer's feasible time windows: `w` in the continuous setting and
`max_{b} (ȳ_{kb} - y̲_{kb})` in the discrete setting. -/
def maxWidth : TimeWindowSet → ℝ
  | continuous _ w _ _ => w
  | discrete ws _ _ _ => ws.foldr (fun I acc ↦ max I.length acc) 0

@[simp]
theorem maxWidth_continuous (exog : NonemptyInterval ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hle : w ≤ exog.length) : (continuous exog w hw hle).maxWidth = w := rfl

private theorem foldr_max_nonneg (ws : List (NonemptyInterval ℝ)) :
    0 ≤ ws.foldr (fun I acc ↦ max I.length acc) 0 := by
  induction ws with
  | nil => exact le_rfl
  | cons a tl ih => exact le_trans ih (le_max_right _ _)

private theorem length_le_foldr_max {ws : List (NonemptyInterval ℝ)} {I : NonemptyInterval ℝ}
    (hI : I ∈ ws) : I.length ≤ ws.foldr (fun J acc ↦ max J.length acc) 0 := by
  induction ws with
  | nil => cases hI
  | cons a tl ih =>
    rw [List.mem_cons] at hI
    rcases hI with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private theorem exists_length_eq_foldr_max {ws : List (NonemptyInterval ℝ)} (hne : ws ≠ []) :
    ∃ I ∈ ws, I.length = ws.foldr (fun J acc ↦ max J.length acc) 0 := by
  induction ws with
  | nil => exact (hne rfl).elim
  | cons a tl ih =>
    cases tl with
    | nil =>
      refine ⟨a, List.mem_singleton_self a, ?_⟩
      simp only [List.foldr_cons, List.foldr_nil]
      exact (max_eq_left a.length_nonneg).symm
    | cons b rest =>
      rcases ih (List.cons_ne_nil _ _) with ⟨J, hJ, hJeq⟩
      by_cases h : a.length ≤ (b :: rest).foldr (fun K acc ↦ max K.length acc) 0
      · refine ⟨J, List.mem_cons_of_mem a hJ, ?_⟩
        rw [List.foldr_cons, max_eq_right h, hJeq]
      · refine ⟨a, List.mem_cons_self, ?_⟩
        rw [List.foldr_cons, max_eq_left (le_of_not_ge h)]

theorem maxWidth_nonneg (tw : TimeWindowSet) : 0 ≤ tw.maxWidth := by
  cases tw with
  | continuous _ _ hw _ => exact hw
  | discrete ws _ _ _ => exact foldr_max_nonneg ws

theorem length_le_maxWidth {tw : TimeWindowSet} {I : NonemptyInterval ℝ} (hI : I ∈ tw) :
    I.length ≤ tw.maxWidth := by
  cases tw with
  | continuous _ _ _ _ => exact hI.2.le
  | discrete ws _ _ _ => exact length_le_foldr_max hI

/-- Every `TimeWindowSet` is inhabited by a feasible window attaining `maxWidth`. -/
theorem exists_mem_length_eq_maxWidth (tw : TimeWindowSet) :
    ∃ I : NonemptyInterval ℝ, I ∈ tw ∧ I.length = tw.maxWidth := by
  cases tw with
  | continuous exog w hw hle =>
    refine ⟨⟨(exog.fst, exog.fst + w), by linarith⟩, ?_, ?_⟩
    · refine ⟨NonemptyInterval.le_def.mpr ⟨le_rfl, ?_⟩, ?_⟩
      · have hlen : w ≤ exog.snd - exog.fst := hle
        linarith
      · change exog.fst + w - exog.fst = w
        ring
    · change exog.fst + w - exog.fst = w
      ring
  | discrete ws hne _ _ =>
    exact exists_length_eq_foldr_max hne

/-- Every `TimeWindowSet` contains at least one feasible endogenous window. -/
theorem nonempty_mem (tw : TimeWindowSet) : ∃ I : NonemptyInterval ℝ, I ∈ tw :=
  let ⟨I, hI, _⟩ := tw.exists_mem_length_eq_maxWidth
  ⟨I, hI⟩

end TimeWindowSet

/-- Sample-average deterministic equivalent of a two-stage stochastic TWAVRP instance with customer
set `C` and finite scenario index set `S`. -/
structure TwavrpProblem (C S : Type*) [Fintype S] where
  /-- Feasible endogenous time window set `TW_i` for each customer `i ∈ V_C`. -/
  windows : C → TimeWindowSet
  /-- Operational parameters `θ_s` for each scenario `s ∈ S`. -/
  scenarios : S → RoutingNetwork C
  /-- Positive scenario probabilities `p_s > 0`. -/
  prob : S → ℝ
  /-- Strict positivity of scenario probabilities. -/
  prob_pos : ∀ s, 0 < prob s
  /-- Scenario probabilities sum to one. -/
  sum_prob : ∑ s, prob s = 1

/-- Every TWAVRP instance has at least one scenario, since scenario probabilities sum to `1`. -/
theorem TwavrpProblem.nonempty_scenarios {C S : Type*} [Fintype S] (P : TwavrpProblem C S) :
    Nonempty S := by
  by_contra h
  have hempty : IsEmpty S := not_nonempty_iff.mp h
  have hsum : ∑ s : S, P.prob s = 1 := P.sum_prob
  rw [Finset.univ_eq_empty_iff.mpr hempty, Finset.sum_empty] at hsum
  linarith

/-- Vector of exogenous time windows `([e_1, ℓ_1], ..., [e_n, ℓ_n])` of a TWAVRP instance. -/
def TwavrpProblem.exogWindows {C S : Type*} [Fintype S] (P : TwavrpProblem C S) :
    C → NonemptyInterval ℝ :=
  fun i ↦ (P.windows i).exogWindow

@[simp]
theorem TwavrpProblem.exogWindows_apply {C S : Type*} [Fintype S] (P : TwavrpProblem C S) (i : C) :
    P.exogWindows i = (P.windows i).exogWindow := rfl

/-- Feasibility of an endogenous time window assignment `τ_i ∈ TW_i` for all `i ∈ V_C`. -/
def TwavrpProblem.IsFeasibleAssignment {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (τ : C → NonemptyInterval ℝ) : Prop :=
  ∀ i : C, τ i ∈ P.windows i

theorem TwavrpProblem.isFeasibleAssignment_iff {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (τ : C → NonemptyInterval ℝ) :
    P.IsFeasibleAssignment τ ↔ ∀ i : C, τ i ∈ P.windows i := Iff.rfl

theorem TwavrpProblem.le_exogWindows_of_feasible {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    {τ : C → NonemptyInterval ℝ} (hτ : P.IsFeasibleAssignment τ) :
    τ ≤ P.exogWindows :=
  fun i ↦ TimeWindowSet.le_exogWindow_of_mem (hτ i)

/-! ### Routes, Costs, Arrival-Time Polytope, and VRPTW -/

/-- Auxiliary arc list from a current customer `prev` through remaining customers `rest` and back
to the depot `none`. -/
def chainArcs {C : Type*} : C → List C → List (Option C × Option C)
  | prev, [] => [(some prev, none)]
  | prev, next :: rest => (some prev, some next) :: chainArcs next rest

theorem chainArcs_nil {C : Type*} (prev : C) :
    chainArcs prev [] = [(some prev, none)] := rfl

theorem chainArcs_cons {C : Type*} (prev next : C) (rest : List C) :
    chainArcs prev (next :: rest) = (some prev, some next) :: chainArcs next rest := rfl

/-- Directed arcs traversed by a vehicle route `r = (R_{k,1}, ..., R_{k,n_k})`, starting and
ending at the depot `none` (`R_{k,0} = R_{k,n_k+1} = 0`). -/
def routeArcs {C : Type*} : List C → List (Option C × Option C)
  | [] => []
  | c :: cs => (none, some c) :: chainArcs c cs

@[simp]
theorem routeArcs_nil {C : Type*} : routeArcs ([] : List C) = [] := rfl

theorem routeArcs_cons {C : Type*} (c : C) (cs : List C) :
    routeArcs (c :: cs) = (none, some c) :: chainArcs c cs := rfl

@[simp]
theorem routeArcs_singleton {C : Type*} (c : C) :
    routeArcs [c] = [(none, some c), (some c, none)] := rfl

/-- Transportation cost `c(R_k) = ∑_{l=0}^{n_k} c_{R_{k,l}, R_{k,l+1}}` of a single route. -/
def routeCost {C : Type*} (θ : RoutingNetwork C) (r : List C) : ℝ :=
  ((routeArcs r).map (fun e ↦ θ.cost e.1 e.2)).sum

theorem routeCost_def {C : Type*} (θ : RoutingNetwork C) (r : List C) :
    routeCost θ r = ((routeArcs r).map (fun e ↦ θ.cost e.1 e.2)).sum := rfl

@[simp]
theorem routeCost_nil {C : Type*} (θ : RoutingNetwork C) : routeCost θ [] = 0 := rfl

theorem routeCost_nonneg {C : Type*} (θ : RoutingNetwork C) (r : List C) :
    0 ≤ routeCost θ r := by
  unfold routeCost
  exact List.sum_nonneg (by
    intro x hx
    rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
    exact θ.cost_nonneg e.1 e.2)

/-- Total transportation cost `c(R) = ∑_{k=1}^m c(R_k)` of a route set. -/
def routeSetCost {C : Type*} (θ : RoutingNetwork C) (R : List (List C)) : ℝ :=
  (R.map (routeCost θ)).sum

@[simp]
theorem routeSetCost_nil {C : Type*} (θ : RoutingNetwork C) : routeSetCost θ [] = 0 := rfl

@[simp]
theorem routeSetCost_cons {C : Type*} (θ : RoutingNetwork C) (r : List C) (R : List (List C)) :
    routeSetCost θ (r :: R) = routeCost θ r + routeSetCost θ R := rfl

theorem routeSetCost_nonneg {C : Type*} (θ : RoutingNetwork C) (R : List (List C)) :
    0 ≤ routeSetCost θ R := by
  unfold routeSetCost
  exact List.sum_nonneg (by
    intro x hx
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
    exact routeCost_nonneg θ r)

/-- Total customer demand `∑_{i ∈ R_k} q_i` served by a route. -/
def routeDemand {C : Type*} (θ : RoutingNetwork C) (r : List C) : ℝ :=
  (r.map θ.demand).sum

@[simp]
theorem routeDemand_nil {C : Type*} (θ : RoutingNetwork C) : routeDemand θ [] = 0 := rfl

@[simp]
theorem routeDemand_cons {C : Type*} (θ : RoutingNetwork C) (c : C) (cs : List C) :
    routeDemand θ (c :: cs) = θ.demand c + routeDemand θ cs := rfl

theorem routeDemand_nonneg {C : Type*} (θ : RoutingNetwork C) (r : List C) :
    0 ≤ routeDemand θ r := by
  unfold routeDemand
  exact List.sum_nonneg (by
    intro x hx
    rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
    exact θ.demand_nonneg c)

/-- Predicate asserting that every arc traversed by route `r` exists in `θ.graph`. -/
def RouteUsesGraphArcs {C : Type*} (θ : RoutingNetwork C) (r : List C) : Prop :=
  ∀ e ∈ routeArcs r, θ.graph.Adj e.1 e.2

/-- Elementary capacity-feasible route in `θ.graph`: nonempty, visiting no customer twice, using
valid arcs, and obeying vehicle capacity `Q`. -/
def IsElementaryRoute {C : Type*} (θ : RoutingNetwork C) (r : List C) : Prop :=
  r ≠ [] ∧ r.Nodup ∧ RouteUsesGraphArcs θ r ∧ routeDemand θ r ≤ θ.capacity

/-- Valid route set `R = (R_1, ..., R_m)` for `θ`: each route is elementary and capacity-feasible,
routes are pairwise disjoint, and the visited customers are precisely those with positive demand. -/
def IsRouteSetFor {C : Type*} (θ : RoutingNetwork C) (R : List (List C)) : Prop :=
  (∀ r ∈ R, IsElementaryRoute θ r) ∧
  R.flatten.Nodup ∧
  (∀ i : C, i ∈ R.flatten ↔ 0 < θ.demand i)

private theorem nodup_of_nonempty_flatten_nodup {C : Type*} :
    ∀ {R : List (List C)}, (∀ r ∈ R, r ≠ []) → R.flatten.Nodup → R.Nodup
  | [], _, _ => List.nodup_nil
  | r :: tl, hne, hflat => by
    rw [List.nodup_cons]
    refine ⟨?_, nodup_of_nonempty_flatten_nodup
      (fun s hs ↦ hne s (List.mem_cons_of_mem r hs)) (List.nodup_append.mp hflat).2.1⟩
    intro hr_mem
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil r (hne r List.mem_cons_self)
    have hc_tl : c ∈ tl.flatten := List.mem_flatten.mpr ⟨r, hr_mem, hc⟩
    exact (List.nodup_append.mp hflat).2.2 c hc c hc_tl rfl

theorem IsRouteSetFor.nodup {C : Type*} {θ : RoutingNetwork C} {R : List (List C)}
    (hR : IsRouteSetFor θ R) : R.Nodup :=
  nodup_of_nonempty_flatten_nodup (fun r hr ↦ (hR.1 r hr).1) hR.2.1

theorem IsRouteSetFor.nonempty_of_exists_pos_demand {C : Type*} {θ : RoutingNetwork C}
    {R : List (List C)} (hR : IsRouteSetFor θ R) (hpos : ∃ i : C, 0 < θ.demand i) :
    R ≠ [] := by
  rcases hpos with ⟨i, hi⟩
  intro hnil
  subst hnil
  have := (hR.2.2 i).mpr hi
  simp at this

/-- Arrival-time feasibility constraints along a single route `r`:
1. `a_{R_{k,1}} ≥ e_0 + t_{0, R_{k,1}}`,
2. `a_{R_{k,l+1}} - a_{R_{k,l}} ≥ t_{R_{k,l}, R_{k,l+1}} + u_{R_{k,l}}`,
3. `a_{R_{k,n_k}} ≤ ℓ_0 - t_{R_{k,n_k}, 0} - u_{R_{k,n_k}}`. -/
def RouteArrivalFeasible {C : Type*} (θ : RoutingNetwork C) (r : List C) (a : C → ℝ) : Prop :=
  match r with
  | [] => True
  | c :: cs =>
    θ.depotWindow.fst + θ.travelTime none (some c) ≤ a c ∧
    (c :: cs).IsChain
      (fun u v ↦ a u + θ.travelTime (some u) (some v) + θ.serviceTime u ≤ a v) ∧
    a ((c :: cs).getLast (List.cons_ne_nil c cs)) ≤
      θ.depotWindow.snd - θ.travelTime (some ((c :: cs).getLast (List.cons_ne_nil c cs))) none -
        θ.serviceTime ((c :: cs).getLast (List.cons_ne_nil c cs))

@[simp]
theorem routeArrivalFeasible_nil {C : Type*} (θ : RoutingNetwork C) (a : C → ℝ) :
    RouteArrivalFeasible θ [] a := trivial

/-- Arrival-time feasible set `X(R, τ; θ)` of Eq. (2) in Section 3.1: nonnegative arrival times
`a ∈ ℝ_{≥ 0}^C` satisfying `a_i ∈ τ_i` for all `i ∈ C` and all route arrival inequalities. -/
def arrivalTimeSet {C : Type*} (θ : RoutingNetwork C) (R : List (List C))
    (τ : C → NonemptyInterval ℝ) : Set (C → ℝ) :=
  { a | (∀ i, 0 ≤ a i) ∧ (∀ i, a i ∈ τ i) ∧ (∀ r ∈ R, RouteArrivalFeasible θ r a) }

theorem mem_arrivalTimeSet_iff {C : Type*} {θ : RoutingNetwork C} {R : List (List C)}
    {τ : C → NonemptyInterval ℝ} {a : C → ℝ} :
    a ∈ arrivalTimeSet θ R τ ↔
      (∀ i, 0 ≤ a i) ∧ (∀ i, a i ∈ τ i) ∧ (∀ r ∈ R, RouteArrivalFeasible θ r a) := Iff.rfl

theorem arrivalTimeSet_mono {C : Type*} (θ : RoutingNetwork C) (R : List (List C))
    {τ₁ τ₂ : C → NonemptyInterval ℝ} (h : τ₁ ≤ τ₂) :
    arrivalTimeSet θ R τ₁ ⊆ arrivalTimeSet θ R τ₂ := by
  intro a ha
  refine ⟨ha.1, fun i ↦ ?_, ha.2.2⟩
  exact (NonemptyInterval.coe_subset_coe.mpr (h i)) (ha.2.1 i)

/-- Set `R(τ; θ)` of feasible route sets for time window vector `τ` and parameters `θ`. -/
def feasibleRouteSets {C : Type*} (θ : RoutingNetwork C) (τ : C → NonemptyInterval ℝ) :
    Set (List (List C)) :=
  { R | IsRouteSetFor θ R ∧ (arrivalTimeSet θ R τ).Nonempty }

theorem mem_feasibleRouteSets_iff {C : Type*} {θ : RoutingNetwork C}
    {τ : C → NonemptyInterval ℝ} {R : List (List C)} :
    R ∈ feasibleRouteSets θ τ ↔ IsRouteSetFor θ R ∧ (arrivalTimeSet θ R τ).Nonempty := Iff.rfl

theorem feasibleRouteSets_mono {C : Type*} (θ : RoutingNetwork C)
    {τ₁ τ₂ : C → NonemptyInterval ℝ} (h : τ₁ ≤ τ₂) :
    feasibleRouteSets θ τ₁ ⊆ feasibleRouteSets θ τ₂ :=
  fun R ⟨hR, hne⟩ ↦ ⟨hR, hne.mono (arrivalTimeSet_mono θ R h)⟩

/-- Optimal value `VRPTW(τ; θ)` in `EReal` (`⊤` when infeasible). -/
noncomputable def vrptwOptVal {C : Type*} (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) : EReal :=
  sInf ((fun R ↦ (routeSetCost θ R : EReal)) '' feasibleRouteSets θ τ)

theorem vrptwOptVal_le_of_mem {C : Type*} {θ : RoutingNetwork C} {τ : C → NonemptyInterval ℝ}
    {R : List (List C)} (hR : R ∈ feasibleRouteSets θ τ) :
    vrptwOptVal θ τ ≤ (routeSetCost θ R : EReal) :=
  sInf_le ⟨R, hR, rfl⟩

theorem vrptwOptVal_nonneg {C : Type*} (θ : RoutingNetwork C) (τ : C → NonemptyInterval ℝ) :
    0 ≤ vrptwOptVal θ τ := by
  apply le_sInf
  rintro _ ⟨R, _, rfl⟩
  exact EReal.coe_nonneg.mpr (routeSetCost_nonneg θ R)

theorem vrptwOptVal_anti {C : Type*} (θ : RoutingNetwork C)
    {τ₁ τ₂ : C → NonemptyInterval ℝ} (h : τ₁ ≤ τ₂) :
    vrptwOptVal θ τ₂ ≤ vrptwOptVal θ τ₁ :=
  sInf_le_sInf (Set.image_mono (feasibleRouteSets_mono θ h))

theorem vrptwOptVal_eq_top_of_empty {C : Type*} {θ : RoutingNetwork C}
    {τ : C → NonemptyInterval ℝ} (h : feasibleRouteSets θ τ = ∅) :
    vrptwOptVal θ τ = ⊤ := by
  simp [vrptwOptVal, h]

/-! ### Finiteness of Feasible Route Sets and Attainment of `VRPTW` -/

private theorem length_le_card_of_nodup {C : Type*} [Fintype C] {l : List C} (hl : l.Nodup) :
    l.length ≤ Fintype.card C := by
  classical
  have h1 : l.toFinset.card = l.length := List.toFinset_card_of_nodup hl
  rw [← h1]
  exact Finset.card_le_univ _

private theorem routeSet_length_le_card {C : Type*} [Fintype C] {R : List (List C)}
    (hne : ∀ r ∈ R, r ≠ []) (hflat : R.flatten.Nodup) :
    R.length ≤ Fintype.card C := by
  have hlen : R.length ≤ R.flatten.length := by
    induction R with
    | nil => simp
    | cons r tl ih =>
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      have hr : 1 ≤ r.length := List.length_pos_of_ne_nil (hne r List.mem_cons_self)
      have htl := ih (fun s hs ↦ hne s (List.mem_cons_of_mem r hs))
        (List.nodup_append.mp hflat).2.1
      omega
  exact le_trans hlen (length_le_card_of_nodup hflat)

/-- For finite customer set `C`, the family of all route sets of `θ` is finite. -/
theorem finite_isRouteSetFor {C : Type*} [Finite C] (θ : RoutingNetwork C) :
    { R : List (List C) | IsRouteSetFor θ R }.Finite := by
  have : Fintype C := Fintype.ofFinite C
  let S₁ : Set (List C) := { r : List C | r.length ≤ Fintype.card C }
  have hS₁ : S₁.Finite := by
    have : S₁ = ⋃ k ∈ Finset.range (Fintype.card C + 1),
        (fun v : Fin k → C ↦ List.ofFn v) '' Set.univ := by
      ext r
      simp only [S₁, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
        Set.mem_image, Set.mem_univ, true_and]
      constructor
      · intro hlen
        refine ⟨r.length, hlen, fun i ↦ r[i.1], ?_⟩
        ext j
        by_cases hj : j < r.length
        · simp [hj]
        · simp [hj]
      · rintro ⟨k, hk, v, rfl⟩
        simpa using hk
    rw [this]
    refine (Finset.finite_toSet _).biUnion fun k _ ↦ ?_
    exact Set.toFinite _
  let S₂ : Set (List (List C)) :=
    { R : List (List C) | R.length ≤ Fintype.card C ∧ ∀ r ∈ R, r ∈ S₁ }
  have hS₂ : S₂.Finite := by
    have : S₂ = ⋃ k ∈ Finset.range (Fintype.card C + 1),
        (fun v : Fin k → S₁ ↦ List.ofFn (fun i ↦ (v i).1)) '' Set.univ := by
      ext R
      simp only [S₂, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
        Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro ⟨hlen, hmem⟩
        refine ⟨R.length, hlen, fun i ↦ ⟨R[i.1], hmem _ (List.getElem_mem _)⟩, ?_⟩
        ext j
        by_cases hj : j < R.length
        · simp [hj]
        · simp [hj]
      · rintro ⟨k, hk, v, rfl⟩
        refine ⟨by simpa using hk, fun r hr ↦ ?_⟩
        rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩
        exact (v i).2
    rw [this]
    have : Finite S₁ := hS₁.to_subtype
    refine (Finset.finite_toSet _).biUnion fun k _ ↦ ?_
    exact Set.toFinite _
  refine hS₂.subset fun R hR ↦ ?_
  refine ⟨routeSet_length_le_card (fun r hr ↦ (hR.1 r hr).1) hR.2.1, fun r hr ↦ ?_⟩
  exact length_le_card_of_nodup (hR.1 r hr).2.1

/-- For finite customer set `C`, the set `R(τ; θ)` of feasible route sets is finite. -/
theorem finite_feasibleRouteSets {C : Type*} [Finite C] (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) :
    (feasibleRouteSets θ τ).Finite :=
  (finite_isRouteSetFor θ).subset fun _ hR ↦ hR.1

/-- Attainment of `VRPTW(τ; θ)`: whenever `R(τ; θ)` is nonempty, there exists an optimal route
set `R⋆ ∈ R(τ; θ)` whose cost equals `VRPTW(τ; θ)`. -/
theorem exists_optimal_routeSet {C : Type*} [Finite C] (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) (hne : (feasibleRouteSets θ τ).Nonempty) :
    ∃ R : List (List C), R ∈ feasibleRouteSets θ τ ∧
      vrptwOptVal θ τ = (routeSetCost θ R : EReal) := by
  have hfin : ((fun R ↦ (routeSetCost θ R : EReal)) '' feasibleRouteSets θ τ).Finite :=
    (finite_feasibleRouteSets θ τ).image _
  have himg_ne : ((fun R ↦ (routeSetCost θ R : EReal)) '' feasibleRouteSets θ τ).Nonempty :=
    hne.image _
  let s := hfin.toFinset
  have hs : s.Nonempty := hfin.toFinset_nonempty.mpr himg_ne
  have hv_mem : s.min' hs ∈ (fun R ↦ (routeSetCost θ R : EReal)) '' feasibleRouteSets θ τ :=
    hfin.mem_toFinset.mp (Finset.min'_mem s hs)
  rcases hv_mem with ⟨R, hR, hReq⟩
  refine ⟨R, hR, le_antisymm (vrptwOptVal_le_of_mem hR) ?_⟩
  apply le_sInf
  intro x hx
  exact hReq.le.trans (Finset.min'_le s x (hfin.mem_toFinset.mpr hx))

/-- Whenever `vrptwOptVal θ τ ≠ ⊤`, `R(τ; θ)` is nonempty and attains the optimum. -/
theorem vrptwOptVal_ne_top_iff {C : Type*} [Finite C] (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) :
    vrptwOptVal θ τ ≠ ⊤ ↔ (feasibleRouteSets θ τ).Nonempty := by
  constructor
  · intro hne
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hne (vrptwOptVal_eq_top_of_empty hempty)
  · intro hne
    obtain ⟨R, _, hEq⟩ := exists_optimal_routeSet θ τ hne
    rw [hEq]
    exact EReal.coe_ne_top _

/-! ### TWAVRP Feasibility and Optimal Value -/

/-- Expected routing cost `∑_{s ∈ S} p_s c(R_s)` of a scenario family of route sets. -/
def expectedRoutingCost {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (R : S → List (List C)) : ℝ :=
  ∑ s : S, P.prob s * routeSetCost (P.scenarios s) (R s)

theorem expectedRoutingCost_nonneg {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (R : S → List (List C)) :
    0 ≤ expectedRoutingCost P R :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (P.prob_pos s).le (routeSetCost_nonneg _ _)

/-- Feasibility of a joint TWAVRP solution `(τ, {R_s}_{s ∈ S})` for Eq. (4) in Section 3.2. -/
def TwavrpProblem.IsFeasibleSolution {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (τ : C → NonemptyInterval ℝ) (R : S → List (List C)) : Prop :=
  P.IsFeasibleAssignment τ ∧ ∀ s : S, R s ∈ feasibleRouteSets (P.scenarios s) τ

theorem TwavrpProblem.isFeasibleSolution_iff {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (τ : C → NonemptyInterval ℝ) (R : S → List (List C)) :
    P.IsFeasibleSolution τ R ↔
      P.IsFeasibleAssignment τ ∧ ∀ s : S, R s ∈ feasibleRouteSets (P.scenarios s) τ := Iff.rfl

/-- Optimal objective value of the joint deterministic-equivalent TWAVRP formulation Eq. (4),
in `EReal` (`⊤` if infeasible). -/
noncomputable def TwavrpProblem.optVal {C S : Type*} [Fintype S] (P : TwavrpProblem C S) : EReal :=
  sInf { v : EReal | ∃ τ R, P.IsFeasibleSolution τ R ∧ v = (expectedRoutingCost P R : EReal) }

theorem TwavrpProblem.optVal_le_of_feasible {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    {τ : C → NonemptyInterval ℝ} {R : S → List (List C)} (h : P.IsFeasibleSolution τ R) :
    P.optVal ≤ (expectedRoutingCost P R : EReal) :=
  sInf_le ⟨τ, R, h, rfl⟩

theorem TwavrpProblem.optVal_nonneg {C S : Type*} [Fintype S] (P : TwavrpProblem C S) :
    0 ≤ P.optVal := by
  apply le_sInf
  rintro _ ⟨τ, R, _, rfl⟩
  exact EReal.coe_nonneg.mpr (expectedRoutingCost_nonneg P R)

/-- Optimal objective value of the conceptual sample-average formulation Eq. (3) in Section 3.2:
`inf_{τ ∈ TW} ∑_{s ∈ S} p_s VRPTW(τ; θ_s)`. -/
noncomputable def TwavrpProblem.conceptualOptVal {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) : EReal :=
  sInf { v : EReal | ∃ τ, P.IsFeasibleAssignment τ ∧
    v = ∑ s : S, (P.prob s : EReal) * vrptwOptVal (P.scenarios s) τ }

end Papers.arxiv_1806_03220
