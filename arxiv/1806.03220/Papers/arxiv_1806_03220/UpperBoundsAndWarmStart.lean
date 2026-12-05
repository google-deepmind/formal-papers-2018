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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_1806_03220.Defs
public import Papers.arxiv_1806_03220.Formulation
public import Papers.arxiv_1806_03220.PathDisjunctions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.EReal.Operations
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounding, Warm Starting, and Repaired Cutoffs

This module formalizes Sections 4.3 and 5.2 of Subramanyam, Wang, and Gounaris
(`arXiv:1806.03220v2`, *Transportation Research Part B: Methodological* 117:296–317, 2018) under
standard Lean axioms:

1. **Template-based upper bounding (Section 4.3)**:
   - Printed earliest-arrival recursion `printedRouteEarliest` / `printedEarliestArrival` (which
     omits service times `u_{R_{k,l}}`) and a concrete two-customer metric VRPTW counterexample
     `erratum2Network` showing that it can produce an infeasible arrival-time vector.
   - Repaired earliest-arrival recursion `routeEarliest` / `earliestArrival`, proved feasible in
     `arrivalTimeSet`, componentwise minimal, and minimizing cumulative route-set waiting time
     via a telescoping waiting-time identity.
   - Point-to-interval distance `intervalDist` characterized as `sInf { |x - ω| | ω ∈ I }`,
     template time-window assignment `templateTimeWindow`, feasibility, continuous containment,
     discrete distance minimization, valid upper bounds for exact or heuristic solvers, and
     continuous self-feasibility.
2. **Branch-price-and-cut warm starting (Section 5.2)**:
   - Child-feasible column filtering `filterFeasibleColumns` and monotonicity.
   - Printed parallel and serial cutoffs (which omit scenario probabilities `p_s`) and a concrete
     two-scenario, two-customer metric TWAVRP counterexample `erratum3Problem` where both printed
     cutoffs falsely prune the child node containing the strictly improving global optimum.
   - Repaired probability-weighted parallel and serial cutoffs, valid child fathoming and
     non-pruning of improving children, serial-over-parallel dominance, and local-search
     upper-bound tightening.

## Source correspondence

- `paper.tex` (Section 4.3 and Section 5.2).
-/

@[expose] public section

namespace Papers.arxiv_1806_03220

private theorem routeArcs_pair {C : Type*} (u v : C) :
    routeArcs [u, v] = [(none, some u), (some u, some v), (some v, none)] := rfl

private theorem routeCost_singleton {C : Type*} (θ : RoutingNetwork C) (c : C) :
    routeCost θ [c] = θ.cost none (some c) + θ.cost (some c) none := by
  change θ.cost none (some c) + (θ.cost (some c) none + 0) = _
  ring

private theorem routeCost_pair {C : Type*} (θ : RoutingNetwork C) (u v : C) :
    routeCost θ [u, v] =
      θ.cost none (some u) + θ.cost (some u) (some v) + θ.cost (some v) none := by
  change θ.cost none (some u) + (θ.cost (some u) (some v) + (θ.cost (some v) none + 0)) = _
  ring

private theorem expectedRoutingCost_eq {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (R : S → List (List C)) :
    expectedRoutingCost P R = ∑ s : S, P.prob s * routeSetCost (P.scenarios s) (R s) := rfl

private theorem routeArrivalFeasible_singleton {C : Type*} {θ : RoutingNetwork C} {c : C}
    {a : C → ℝ}
    (h1 : θ.depotWindow.fst + θ.travelTime none (some c) ≤ a c)
    (h2 : a c ≤ θ.depotWindow.snd - θ.travelTime (some c) none - θ.serviceTime c) :
    RouteArrivalFeasible θ [c] a :=
  ⟨h1, List.isChain_singleton _, h2⟩

private theorem routeArrivalFeasible_pair {C : Type*} {θ : RoutingNetwork C} {u v : C}
    {a : C → ℝ}
    (h1 : θ.depotWindow.fst + θ.travelTime none (some u) ≤ a u)
    (h2 : a u + θ.travelTime (some u) (some v) + θ.serviceTime u ≤ a v)
    (h3 : a v ≤ θ.depotWindow.snd - θ.travelTime (some v) none - θ.serviceTime v) :
    RouteArrivalFeasible θ [u, v] a :=
  ⟨h1, by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact h2, h3⟩

/-! ### Earliest-Arrival Recursions and Waiting-Time Optimality -/

/-- Auxiliary lookup of the first arrival time assigned to customer `i` in an association list,
defaulting to `d i` when `i` is absent. -/
noncomputable def lookupArrival {C : Type*} (d : C → ℝ) : List (C × ℝ) → C → ℝ
  | [], i => d i
  | (c, v) :: rest, i => by
    classical exact if i = c then v else lookupArrival d rest i

private theorem lookupArrival_eq_default_of_not_mem {C : Type*} (d : C → ℝ) :
    ∀ {L : List (C × ℝ)} {i : C}, i ∉ L.map Prod.fst → lookupArrival d L i = d i
  | [], _, _ => rfl
  | (c, v) :: rest, i, hnot => by
    have hne : i ≠ c := fun h ↦ hnot (by simp [h])
    have hrest : i ∉ rest.map Prod.fst := fun h ↦ hnot (by simp [h])
    unfold lookupArrival; simp only [hne, ↓reduceIte]
    exact lookupArrival_eq_default_of_not_mem d hrest

private theorem lookupArrival_eq_of_mem_nodup {C : Type*} (d : C → ℝ) :
    ∀ {L : List (C × ℝ)} {c : C} {v : ℝ},
      (L.map Prod.fst).Nodup → (c, v) ∈ L → lookupArrival d L c = v
  | [], _, _, _, hmem => by cases hmem
  | (c', v') :: rest, c, v, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd; rw [List.mem_cons] at hmem
    unfold lookupArrival
    rcases hmem with heq | hrest
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
    · by_cases hc : c = c'
      · subst hc; exact False.elim (hnd.1 (List.mem_map.mpr ⟨(c, v), hrest, rfl⟩))
      · simp only [hc, ↓reduceIte]; exact lookupArrival_eq_of_mem_nodup d hnd.2 hrest

/-- Auxiliary recursion computing printed arrival times along route suffix `cs`, omitting customer
service times `u_{R_{k,l}}`. -/
def printedRouteEarliestAux {C : Type*} (θ : RoutingNetwork C) (τ : C → NonemptyInterval ℝ) :
    Option C → ℝ → List C → List (C × ℝ)
  | _, _, [] => []
  | prev, tPrev, c :: cs =>
    let ac := max (τ c).fst (tPrev + θ.travelTime prev (some c))
    (c, ac) :: printedRouteEarliestAux θ τ (some c) ac cs

/-- Printed earliest-arrival list along route `r`, departing depot at `e_0` without service
times. -/
def printedRouteEarliest {C : Type*} (θ : RoutingNetwork C) (τ : C → NonemptyInterval ℝ)
    (r : List C) : List (C × ℝ) :=
  printedRouteEarliestAux θ τ none θ.depotWindow.fst r

/-- Arrival-time vector produced by the printed recursion on route set `R`, setting unvisited
customers to `(τ i).fst`. -/
noncomputable def printedEarliestArrival {C : Type*} (θ : RoutingNetwork C)
    (R : List (List C)) (τ : C → NonemptyInterval ℝ) : C → ℝ :=
  lookupArrival (fun i ↦ (τ i).fst) (R.map (printedRouteEarliest θ τ)).flatten

/-- Auxiliary recursion computing repaired earliest arrival times along route suffix `cs` after
arriving at `prev` at time `tPrev`, including service time `θ.serviceTimeExt prev`. -/
def routeEarliestAux {C : Type*} (θ : RoutingNetwork C) (τ : C → NonemptyInterval ℝ) :
    Option C → ℝ → List C → List (C × ℝ)
  | _, _, [] => []
  | prev, tPrev, c :: cs =>
    let ac := max (τ c).fst (tPrev + θ.travelTime prev (some c) + θ.serviceTimeExt prev)
    (c, ac) :: routeEarliestAux θ τ (some c) ac cs

/-- Repaired earliest-arrival list along route `r`, departing depot at `e_0` (`u_0 = 0`). -/
def routeEarliest {C : Type*} (θ : RoutingNetwork C) (τ : C → NonemptyInterval ℝ)
    (r : List C) : List (C × ℝ) :=
  routeEarliestAux θ τ none θ.depotWindow.fst r

/-- Repaired earliest-arrival vector for route set `R` under time windows `τ`: recursively sets
`a_{R_{k,0}} = e_0`, `a_{R_{k,l+1}} = max (τ R_{k,l+1}).fst (a_{R_{k,l}} + t + u)` along every
route in `R`, and `a_i = (τ i).fst` for unvisited customers. -/
noncomputable def earliestArrival {C : Type*} (θ : RoutingNetwork C) (R : List (List C))
    (τ : C → NonemptyInterval ℝ) : C → ℝ :=
  lookupArrival (fun i ↦ (τ i).fst) (R.map (routeEarliest θ τ)).flatten

private theorem routeEarliestAux_map_fst {C : Type*} (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) :
    ∀ (prev : Option C) (tPrev : ℝ) (cs : List C),
      (routeEarliestAux θ τ prev tPrev cs).map Prod.fst = cs
  | _, _, [] => rfl
  | prev, tPrev, c :: cs => by simp [routeEarliestAux, routeEarliestAux_map_fst]

private theorem map_fst_flatten_routeEarliest {C : Type*} (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) (R : List (List C)) :
    ((R.map (routeEarliest θ τ)).flatten).map Prod.fst = R.flatten := by
  rw [List.map_flatten, List.map_map]
  have hfun : (List.map Prod.fst ∘ routeEarliest θ τ) = id :=
    funext fun r ↦ routeEarliestAux_map_fst θ τ none θ.depotWindow.fst r
  rw [hfun, List.map_id]

private theorem routeEarliestAux_fst_le {C : Type*} (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) :
    ∀ (prev : Option C) (tPrev : ℝ) (cs : List C) {c : C} {v : ℝ},
      (c, v) ∈ routeEarliestAux θ τ prev tPrev cs → (τ c).fst ≤ v
  | _, _, [], _, _, hmem => by cases hmem
  | prev, tPrev, x :: xs, c, v, hmem => by
    simp only [routeEarliestAux, List.mem_cons] at hmem
    rcases hmem with heq | hrest
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact le_max_left _ _
    · exact routeEarliestAux_fst_le θ τ (some x) _ xs hrest

private theorem routeEarliestAux_chain {C : Type*} (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) (a : C → ℝ) :
    ∀ (prev : Option C) (tPrev : ℝ) (cs : List C),
      (∀ p ∈ routeEarliestAux θ τ prev tPrev cs, a p.1 = p.2) →
      cs.IsChain (fun u v ↦
        a v = max (τ v).fst (a u + θ.travelTime (some u) (some v) + θ.serviceTime u))
  | _, _, [], _ => List.isChain_nil
  | _, _, [_], _ => List.isChain_singleton _
  | prev, tPrev, u :: v :: rest, h => by
    rw [List.isChain_cons_cons]
    have hu : a u = max (τ u).fst (tPrev + θ.travelTime prev (some u) + θ.serviceTimeExt prev) :=
      h (u, _) List.mem_cons_self
    have hv : a v = max (τ v).fst
        (max (τ u).fst (tPrev + θ.travelTime prev (some u) + θ.serviceTimeExt prev) +
          θ.travelTime (some u) (some v) + θ.serviceTime u) :=
      h (v, _) (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨by rw [← hu] at hv; exact hv,
      routeEarliestAux_chain θ τ a (some u) _ (v :: rest) fun p hp ↦
        h p (List.mem_cons_of_mem _ hp)⟩

theorem earliestArrival_eq_fst_of_not_mem {C : Type*} {θ : RoutingNetwork C}
    {R : List (List C)} {τ : C → NonemptyInterval ℝ} {i : C} (hi : i ∉ R.flatten) :
    earliestArrival θ R τ i = (τ i).fst := by
  unfold earliestArrival
  exact lookupArrival_eq_default_of_not_mem _ (by rw [map_fst_flatten_routeEarliest]; exact hi)

theorem earliestArrival_head_eq {C : Type*} {θ : RoutingNetwork C} {R : List (List C)}
    {τ : C → NonemptyInterval ℝ} (hnd : R.flatten.Nodup) {c : C} {cs : List C}
    (hr : c :: cs ∈ R) :
    earliestArrival θ R τ c = max (τ c).fst (θ.depotWindow.fst + θ.travelTime none (some c)) := by
  have hmem : (c, max (τ c).fst (θ.depotWindow.fst + θ.travelTime none (some c) + 0)) ∈
      (R.map (routeEarliest θ τ)).flatten :=
    List.mem_flatten.mpr ⟨routeEarliest θ τ (c :: cs), List.mem_map.mpr ⟨c :: cs, hr, rfl⟩,
      List.mem_cons_self⟩
  have hnd' : (((R.map (routeEarliest θ τ)).flatten).map Prod.fst).Nodup := by
    rw [map_fst_flatten_routeEarliest]; exact hnd
  simpa [earliestArrival] using lookupArrival_eq_of_mem_nodup (fun i ↦ (τ i).fst) hnd' hmem

theorem earliestArrival_chain {C : Type*} {θ : RoutingNetwork C} {R : List (List C)}
    {τ : C → NonemptyInterval ℝ} (hnd : R.flatten.Nodup) {r : List C} (hr : r ∈ R) :
    r.IsChain (fun u v ↦ earliestArrival θ R τ v =
      max (τ v).fst (earliestArrival θ R τ u + θ.travelTime (some u) (some v) +
        θ.serviceTime u)) := by
  have hnd' : (((R.map (routeEarliest θ τ)).flatten).map Prod.fst).Nodup := by
    rw [map_fst_flatten_routeEarliest]; exact hnd
  refine routeEarliestAux_chain θ τ (earliestArrival θ R τ) none θ.depotWindow.fst r fun p hp ↦ ?_
  exact lookupArrival_eq_of_mem_nodup (fun i ↦ (τ i).fst) hnd'
    (List.mem_flatten.mpr ⟨routeEarliest θ τ r, List.mem_map.mpr ⟨r, hr, rfl⟩, hp⟩)

theorem fst_le_earliestArrival {C : Type*} {θ : RoutingNetwork C} {R : List (List C)}
    {τ : C → NonemptyInterval ℝ} (hnd : R.flatten.Nodup) (i : C) :
    (τ i).fst ≤ earliestArrival θ R τ i := by
  by_cases hi : i ∈ R.flatten
  · rcases List.mem_flatten.mp hi with ⟨r, hr, hir⟩
    have hmap : i ∈ (routeEarliest θ τ r).map Prod.fst := by
      rw [routeEarliest, routeEarliestAux_map_fst]; exact hir
    rcases List.mem_map.mp hmap with ⟨⟨c, v⟩, hcv, rfl⟩
    have hnd' : (((R.map (routeEarliest θ τ)).flatten).map Prod.fst).Nodup := by
      rw [map_fst_flatten_routeEarliest]; exact hnd
    have hval : earliestArrival θ R τ c = v :=
      lookupArrival_eq_of_mem_nodup (fun j ↦ (τ j).fst) hnd'
        (List.mem_flatten.mpr ⟨routeEarliest θ τ r, List.mem_map.mpr ⟨r, hr, rfl⟩, hcv⟩)
    rw [hval]; exact routeEarliestAux_fst_le θ τ none θ.depotWindow.fst r hcv
  · rw [earliestArrival_eq_fst_of_not_mem hi]

private theorem earliestArrival_le_along_chain {C : Type*} {θ : RoutingNetwork C}
    {τ : C → NonemptyInterval ℝ} {a ea : C → ℝ} (haτ : ∀ i, a i ∈ τ i) :
    ∀ (c : C) (cs : List C),
      (c :: cs).IsChain (fun u v ↦ ea v =
        max (τ v).fst (ea u + θ.travelTime (some u) (some v) + θ.serviceTime u)) →
      (c :: cs).IsChain (fun u v ↦
        a u + θ.travelTime (some u) (some v) + θ.serviceTime u ≤ a v) →
      ea c ≤ a c → ∀ i ∈ c :: cs, ea i ≤ a i
  | c, [], _, _, hhead, i, hi => by
    simp only [List.mem_singleton] at hi; rw [hi]; exact hhead
  | u, v :: rest, hea, ha, hu, i, hi => by
    rw [List.isChain_cons_cons] at hea ha
    have hv : ea v ≤ a v := by rw [hea.1]; exact max_le (haτ v).1 (by linarith [ha.1])
    rw [List.mem_cons] at hi
    rcases hi with rfl | hi'
    · exact hu
    · exact earliestArrival_le_along_chain haτ v rest hea.2 ha.2 hv i hi'

/-- Componentwise minimality of `earliestArrival`: for every feasible route set `R` and every
feasible arrival-time vector `a ∈ X(R, τ; θ)`, `earliestArrival` lies coordinatewise at or below
`a`. -/
theorem earliestArrival_le_of_mem {C : Type*} {θ : RoutingNetwork C} {R : List (List C)}
    {τ : C → NonemptyInterval ℝ} (hR : R ∈ feasibleRouteSets θ τ)
    {a : C → ℝ} (ha : a ∈ arrivalTimeSet θ R τ) (i : C) :
    earliestArrival θ R τ i ≤ a i := by
  by_cases hi : i ∈ R.flatten
  · rcases List.mem_flatten.mp hi with ⟨r, hr, hir⟩
    cases r with
    | nil => cases hir
    | cons c cs =>
      have hraf := ha.2.2 (c :: cs) hr
      have hhead : earliestArrival θ R τ c ≤ a c := by
        rw [earliestArrival_head_eq hR.1.2.1 hr]; exact max_le (ha.2.1 c).1 hraf.1
      exact earliestArrival_le_along_chain ha.2.1 c cs
        (earliestArrival_chain hR.1.2.1 hr) hraf.2.1 hhead i hir
  · rw [earliestArrival_eq_fst_of_not_mem hi]; exact (ha.2.1 i).1

/-- Feasibility of the repaired earliest-arrival vector in `X(R, τ; θ)` whenever `R` is feasible
and all customer window lower bounds are nonnegative. -/
theorem earliestArrival_mem_arrivalTimeSet {C : Type*} {θ : RoutingNetwork C} {R : List (List C)}
    {τ : C → NonemptyInterval ℝ} (hR : R ∈ feasibleRouteSets θ τ)
    (hτ0 : ∀ i, 0 ≤ (τ i).fst) :
    earliestArrival θ R τ ∈ arrivalTimeSet θ R τ := by
  obtain ⟨a₀, ha₀⟩ := hR.2
  have hle : ∀ i, earliestArrival θ R τ i ≤ a₀ i := earliestArrival_le_of_mem hR ha₀
  refine ⟨fun i ↦ le_trans (hτ0 i) (fst_le_earliestArrival hR.1.2.1 i),
    fun i ↦ ⟨fst_le_earliestArrival hR.1.2.1 i, le_trans (hle i) (ha₀.2.1 i).2⟩, fun r hr ↦ ?_⟩
  cases r with
  | nil => exact trivial
  | cons c cs =>
    have hraf₀ := ha₀.2.2 (c :: cs) hr
    exact ⟨by rw [earliestArrival_head_eq hR.1.2.1 hr]; exact le_max_right _ _,
      (earliestArrival_chain hR.1.2.1 hr).imp fun {u v} heq ↦ by rw [heq]; exact le_max_right _ _,
      le_trans (hle _) hraf₀.2.2⟩

/-- Auxiliary sum of inter-customer waiting times along a route suffix. -/
def chainWaitingTime {C : Type*} (θ : RoutingNetwork C) (a : C → ℝ) : List C → ℝ
  | [] | [_] => 0
  | u :: v :: rest =>
    (a v - (a u + θ.travelTime (some u) (some v) + θ.serviceTime u)) +
      chainWaitingTime θ a (v :: rest)

/-- Cumulative waiting time along a single route `r` departing the depot at `e_0`. -/
def routeWaitingTime {C : Type*} (θ : RoutingNetwork C) (r : List C) (a : C → ℝ) : ℝ :=
  match r with
  | [] => 0
  | c :: cs => (a c - (θ.depotWindow.fst + θ.travelTime none (some c))) +
      chainWaitingTime θ a (c :: cs)

@[simp]
theorem routeWaitingTime_nil {C : Type*} (θ : RoutingNetwork C) (a : C → ℝ) :
    routeWaitingTime θ [] a = 0 := rfl

/-- Total cumulative waiting time across all routes in a route set `R`. -/
def routeSetWaitingTime {C : Type*} (θ : RoutingNetwork C) (R : List (List C))
    (a : C → ℝ) : ℝ :=
  (R.map (fun r ↦ routeWaitingTime θ r a)).sum

@[simp]
theorem routeSetWaitingTime_nil {C : Type*} (θ : RoutingNetwork C) (a : C → ℝ) :
    routeSetWaitingTime θ [] a = 0 := rfl

@[simp]
theorem routeSetWaitingTime_cons {C : Type*} (θ : RoutingNetwork C) (r : List C)
    (R : List (List C)) (a : C → ℝ) :
    routeSetWaitingTime θ (r :: R) a = routeWaitingTime θ r a + routeSetWaitingTime θ R a := rfl

private theorem chainWaitingTime_eq_last_sub {C : Type*} (θ : RoutingNetwork C) (a : C → ℝ) :
    ∀ (c : C) (cs : List C),
      chainWaitingTime θ a (c :: cs) =
        a ((c :: cs).getLast (List.cons_ne_nil c cs)) - a c - pathTravelTime θ (c :: cs)
  | c, [] => by simp [chainWaitingTime]
  | c, v :: rest => by
    rw [chainWaitingTime, chainWaitingTime_eq_last_sub θ a v rest, pathTravelTime_cons_cons]
    simp only [List.getLast_cons_cons]; ring

/-- Telescoping identity for route waiting time: for a nonempty route `c :: cs`, total waiting
time equals the final customer's arrival time minus the depot departure time, initial arc travel
time, and total internal path travel-plus-service time. -/
theorem routeWaitingTime_eq_last_sub {C : Type*} (θ : RoutingNetwork C) (c : C) (cs : List C)
    (a : C → ℝ) :
    routeWaitingTime θ (c :: cs) a =
      a ((c :: cs).getLast (List.cons_ne_nil c cs)) -
        (θ.depotWindow.fst + θ.travelTime none (some c) + pathTravelTime θ (c :: cs)) := by
  rw [routeWaitingTime, chainWaitingTime_eq_last_sub]; ring

private theorem routeSetWaitingTime_le_of_le {C : Type*} (θ : RoutingNetwork C)
    {a₁ a₂ : C → ℝ} (hle : ∀ i, a₁ i ≤ a₂ i) :
    ∀ R : List (List C), routeSetWaitingTime θ R a₁ ≤ routeSetWaitingTime θ R a₂
  | [] => le_rfl
  | r :: tl => by
    rw [routeSetWaitingTime_cons, routeSetWaitingTime_cons]
    refine add_le_add ?_ (routeSetWaitingTime_le_of_le θ hle tl)
    cases r with
    | nil => simp
    | cons c cs =>
      rw [routeWaitingTime_eq_last_sub, routeWaitingTime_eq_last_sub]
      linarith [hle ((c :: cs).getLast (List.cons_ne_nil c cs))]

/-- Waiting-time optimality of `earliestArrival`: among all feasible arrival-time vectors
`a ∈ X(R, τ; θ)`, `earliestArrival θ R τ` minimizes total cumulative waiting time across `R`. -/
theorem earliestArrival_min_waitingTime {C : Type*} {θ : RoutingNetwork C} {R : List (List C)}
    {τ : C → NonemptyInterval ℝ} (hR : R ∈ feasibleRouteSets θ τ)
    {a : C → ℝ} (ha : a ∈ arrivalTimeSet θ R τ) :
    routeSetWaitingTime θ R (earliestArrival θ R τ) ≤ routeSetWaitingTime θ R a :=
  routeSetWaitingTime_le_of_le θ (earliestArrival_le_of_mem hR ha) R

/-! ### Counterexample to the Printed Earliest-Arrival Recursion (Missing Service Time) -/

/-- Two-customer complete-graph metric VRPTW instance with positive service time `u_0 = 2`,
demonstrating that omitting service times in the earliest-arrival recursion can yield an
infeasible arrival-time vector. -/
noncomputable def erratum2Network : RoutingNetwork (Fin 2) where
  graph := { Adj := fun u v ↦ u ≠ v }
  depotWindow := ⟨(0, 10), by norm_num⟩
  capacity := 2
  capacity_nonneg := by norm_num
  cost := fun u v ↦ if u = v then 0 else 1
  cost_nonneg := fun u v ↦ by split_ifs <;> norm_num
  travelTime := fun u v ↦ if u = v then 0 else 1
  travelTime_nonneg := fun u v ↦ by split_ifs <;> norm_num
  demand := fun _ ↦ 1
  demand_nonneg := fun _ ↦ by norm_num
  serviceTime := fun | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0
  serviceTime_nonneg := fun i ↦ by fin_cases i <;> norm_num

/-- Exogenous time windows `[0, 10]` for both customers in `erratum2Network`. -/
def erratum2Exog : Fin 2 → NonemptyInterval ℝ :=
  fun _ ↦ ⟨(0, 10), by norm_num⟩

/-- Single-vehicle route set `[[0, 1]]` for `erratum2Network`. -/
def erratum2Routes : List (List (Fin 2)) := [[0, 1]]

/-- The cost and travel-time matrix of `erratum2Network` forms a genuine metric. -/
theorem erratum2Network_isMetric :
    (∀ u, erratum2Network.travelTime u u = 0) ∧
    (∀ u v, erratum2Network.travelTime u v = erratum2Network.travelTime v u) ∧
    (∀ u v w, erratum2Network.travelTime u w ≤
      erratum2Network.travelTime u v + erratum2Network.travelTime v w) := by
  refine ⟨fun u ↦ by simp [erratum2Network], fun u v ↦ ?_, fun u v w ↦ ?_⟩
  · simp only [erratum2Network]; by_cases h : u = v <;> simp [h, eq_comm]
  · simp only [erratum2Network]
    by_cases h1 : u = w
    · simp [h1]; split_ifs <;> norm_num
    · by_cases h2 : u = v
      · have h3 : v ≠ w := by rwa [← h2]
        simp [h2, h3]
      · simp [h1, h2]; split_ifs <;> norm_num

/-- The route set `[[0, 1]]` is VRPTW-feasible in `erratum2Network` under `erratum2Exog`,
witnessed by arrival times `a = (1, 4)`. -/
theorem erratum2_route_feasible :
    erratum2Routes ∈ feasibleRouteSets erratum2Network erratum2Exog := by
  let a : Fin 2 → ℝ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4
  refine ⟨⟨fun r hr ↦ ?_, by decide, fun i ↦ by
      fin_cases i <;> simp [erratum2Routes, erratum2Network]⟩, ⟨a, ?_⟩⟩
  · simp only [erratum2Routes, List.mem_singleton] at hr; subst hr
    refine ⟨by decide, by decide, fun e he ↦ ?_, ?_⟩
    · rw [routeArcs_pair] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [erratum2Network]
    · simp only [routeDemand_cons, routeDemand_nil, erratum2Network]; norm_num
  · refine ⟨fun i ↦ by fin_cases i <;> norm_num [a],
      fun i ↦ by fin_cases i <;> exact ⟨by norm_num [a, erratum2Exog],
        by norm_num [a, erratum2Exog]⟩, fun r hr ↦ ?_⟩
    simp only [erratum2Routes, List.mem_singleton] at hr; subst hr
    exact routeArrivalFeasible_pair
      (by simp only [erratum2Network, a]; norm_num)
      (by simp only [erratum2Network, a]; norm_num)
      (by simp only [erratum2Network, a]; norm_num)

/-- The printed earliest-arrival recursion (omitting service time `u_0 = 2`) yields `(1, 2)` on
`erratum2Routes`, violating `a 0 + t_{0,1} + u_0 ≤ a 1` and failing to lie in `arrivalTimeSet`. -/
theorem erratum2_printed_recursion_infeasible :
    printedEarliestArrival erratum2Network erratum2Routes erratum2Exog ∉
      arrivalTimeSet erratum2Network erratum2Routes erratum2Exog := by
  intro hmem
  have hchain := (hmem.2.2 [0, 1] (by simp [erratum2Routes])).2.1
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hchain
  have hlist : printedRouteEarliest erratum2Network erratum2Exog [0, 1] = [(0, 1), (1, 2)] := by
    simp [printedRouteEarliest, printedRouteEarliestAux, erratum2Network, erratum2Exog]
    norm_num
  have ha0 : printedEarliestArrival erratum2Network erratum2Routes erratum2Exog 0 = 1 := by
    simp [printedEarliestArrival, erratum2Routes, hlist, lookupArrival]
  have ha1 : printedEarliestArrival erratum2Network erratum2Routes erratum2Exog 1 = 2 := by
    simp [printedEarliestArrival, erratum2Routes, hlist, lookupArrival]
  rw [ha0, ha1] at hchain
  simp only [erratum2Network, Option.some.injEq] at hchain
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [h01, ↓reduceIte] at hchain; norm_num at hchain

/-! ### Interval Distance and Template Time-Window Assignment -/

/-- Point-to-interval distance `max 0 (max (I.fst - x) (x - I.snd))` between a real number `x` and
a nonempty closed interval `I`. -/
def intervalDist (x : ℝ) (I : NonemptyInterval ℝ) : ℝ :=
  max 0 (max (I.fst - x) (x - I.snd))

theorem intervalDist_nonneg (x : ℝ) (I : NonemptyInterval ℝ) : 0 ≤ intervalDist x I :=
  le_max_left _ _

@[simp]
theorem intervalDist_eq_zero_iff (x : ℝ) (I : NonemptyInterval ℝ) :
    intervalDist x I = 0 ↔ x ∈ I := by
  unfold intervalDist
  constructor
  · intro h
    have hle : max (I.fst - x) (x - I.snd) ≤ 0 := by
      linarith [le_max_right 0 (max (I.fst - x) (x - I.snd))]
    exact ⟨by linarith [le_max_left (I.fst - x) (x - I.snd)],
      by linarith [le_max_right (I.fst - x) (x - I.snd)]⟩
  · intro hx
    exact max_eq_left (max_le (by linarith [hx.1]) (by linarith [hx.2]))

/-- The point-to-interval distance `intervalDist x I` is attained by a point `ω ∈ I`. -/
theorem exists_mem_abs_sub_eq_intervalDist (x : ℝ) (I : NonemptyInterval ℝ) :
    ∃ ω ∈ I, |x - ω| = intervalDist x I := by
  by_cases h1 : x ≤ I.fst
  · refine ⟨I.fst, ⟨le_rfl, I.fst_le_snd⟩, ?_⟩
    have hm : max (I.fst - x) (x - I.snd) = I.fst - x :=
      max_eq_left (by linarith [I.fst_le_snd])
    rw [abs_of_nonpos (by linarith), intervalDist, hm, max_eq_right (by linarith)]; ring
  · by_cases h2 : I.snd ≤ x
    · refine ⟨I.snd, ⟨I.fst_le_snd, le_rfl⟩, ?_⟩
      have hm : max (I.fst - x) (x - I.snd) = x - I.snd :=
        max_eq_right (by linarith [I.fst_le_snd])
      rw [abs_of_nonneg (by linarith), intervalDist, hm, max_eq_right (by linarith)]
    · refine ⟨x, ⟨le_of_not_ge h1, le_of_not_ge h2⟩, ?_⟩
      rw [sub_self, abs_zero, Eq.comm, intervalDist_eq_zero_iff]
      exact ⟨le_of_not_ge h1, le_of_not_ge h2⟩

/-- Exact characterization of `intervalDist x I` as `sInf { |x - ω| | ω ∈ I }`. -/
theorem intervalDist_eq_sInf (x : ℝ) (I : NonemptyInterval ℝ) :
    intervalDist x I = sInf { d : ℝ | ∃ ω ∈ I, d = |x - ω| } := by
  have hne : { d : ℝ | ∃ ω ∈ I, d = |x - ω| }.Nonempty :=
    ⟨|x - I.fst|, I.fst, ⟨le_rfl, I.fst_le_snd⟩, rfl⟩
  have hbdd : BddBelow { d : ℝ | ∃ ω ∈ I, d = |x - ω| } :=
    ⟨0, by rintro _ ⟨ω, _, rfl⟩; exact abs_nonneg _⟩
  refine le_antisymm (le_csInf hne ?_) ?_
  · rintro _ ⟨ω, hω, rfl⟩
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact le_trans (by linarith [hω.1]) (neg_le_abs (x - ω))
    · exact le_trans (by linarith [hω.2]) (le_abs_self (x - ω))
  · obtain ⟨ω, hω, hωeq⟩ := exists_mem_abs_sub_eq_intervalDist x I
    exact csInf_le hbdd ⟨ω, hω, hωeq.symm⟩

/-- Selects a window from a nonempty list minimizing `intervalDist x I`. -/
noncomputable def argminIntervalDist (x : ℝ) :
    (ws : List (NonemptyInterval ℝ)) → ws ≠ [] → NonemptyInterval ℝ
  | [], hne => (hne rfl).elim
  | [I], _ => I
  | I :: J :: rest, _ =>
    let best := argminIntervalDist x (J :: rest) (List.cons_ne_nil J rest)
    if intervalDist x I ≤ intervalDist x best then I else best

theorem argminIntervalDist_mem (x : ℝ) :
    ∀ (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ []), argminIntervalDist x ws hne ∈ ws
  | [], hne => (hne rfl).elim
  | [I], _ => List.mem_singleton_self I
  | I :: J :: rest, _ => by
    unfold argminIntervalDist; dsimp only
    split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem I
        (argminIntervalDist_mem x (J :: rest) (List.cons_ne_nil J rest))

theorem argminIntervalDist_le (x : ℝ) :
    ∀ (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ []) {I : NonemptyInterval ℝ},
      I ∈ ws → intervalDist x (argminIntervalDist x ws hne) ≤ intervalDist x I
  | [], hne, _, _ => (hne rfl).elim
  | [J], _, I, hI => by simp only [List.mem_singleton] at hI; subst hI; exact le_rfl
  | J :: K :: rest, _, I, hI => by
    unfold argminIntervalDist; dsimp only
    have hih := fun {M : NonemptyInterval ℝ} (hM : M ∈ K :: rest) ↦
      argminIntervalDist_le x (K :: rest) (List.cons_ne_nil K rest) hM
    rw [List.mem_cons] at hI
    split_ifs with hle
    · rcases hI with rfl | hrest
      · exact le_rfl
      · exact le_trans hle (hih hrest)
    · rcases hI with rfl | hrest
      · exact le_of_not_ge hle
      · exact hih hrest

/-- Single-customer template time window induced by target arrival time `x`: centers a window of
width `w` around `x` clamped to `[e, ℓ]` in the continuous case, and selects a closest candidate
window in the discrete case. -/
noncomputable def TimeWindowSet.templateWindow (tw : TimeWindowSet) (x : ℝ) :
    NonemptyInterval ℝ :=
  match tw with
  | .continuous exog w hw _ =>
    let xi :=
      if x - w / 2 ≤ exog.fst then exog.fst
      else if exog.snd ≤ x + w / 2 then exog.snd - w
      else x - w / 2
    ⟨(xi, xi + w), by linarith⟩
  | .discrete ws hne _ _ => argminIntervalDist x ws hne

/-- Template time-window assignment `τ^h` constructed from arrival-time vector `a`. -/
noncomputable def templateTimeWindow {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (a : C → ℝ) : C → NonemptyInterval ℝ :=
  fun i ↦ (P.windows i).templateWindow (a i)

@[simp]
theorem templateTimeWindow_apply {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (a : C → ℝ) (i : C) :
    templateTimeWindow P a i = (P.windows i).templateWindow (a i) := rfl

/-- The template time-window assignment `templateTimeWindow P a` is always a feasible endogenous
time-window assignment for `P`. -/
theorem templateTimeWindow_feasible {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (a : C → ℝ) : P.IsFeasibleAssignment (templateTimeWindow P a) := by
  intro i; rw [templateTimeWindow_apply]
  cases hwi : P.windows i with
  | continuous exog w hw hle =>
    rw [TimeWindowSet.templateWindow, TimeWindowSet.mem_continuous_iff_exists]
    have hlen : w ≤ exog.snd - exog.fst := hle
    refine ⟨if a i - w / 2 ≤ exog.fst then exog.fst
      else if exog.snd ≤ a i + w / 2 then exog.snd - w else a i - w / 2, ?_, ?_, rfl, rfl⟩ <;>
    · split_ifs <;> linarith
  | discrete ws hne hf hs =>
    exact argminIntervalDist_mem (a i) ws hne

/-- For any continuous customer `i`, if `a i ∈ P.exogWindows i`, then
`a i ∈ templateTimeWindow P a i`. -/
theorem templateTimeWindow_cont_mem {C S : Type*} [Fintype S] {P : TwavrpProblem C S}
    {a : C → ℝ} {i : C} (hcont : (P.windows i).IsContinuous)
    (ha : a i ∈ P.exogWindows i) : a i ∈ templateTimeWindow P a i := by
  rw [templateTimeWindow_apply]
  cases hwi : P.windows i with
  | discrete ws hne hf hs => rw [hwi] at hcont; exact False.elim hcont
  | continuous exog w hw hle =>
    rw [TwavrpProblem.exogWindows_apply, hwi, TimeWindowSet.exogWindow_continuous] at ha
    rw [TimeWindowSet.templateWindow]
    change (if a i - w / 2 ≤ exog.fst then exog.fst
      else if exog.snd ≤ a i + w / 2 then exog.snd - w else a i - w / 2) ≤ a i ∧
      a i ≤ (if a i - w / 2 ≤ exog.fst then exog.fst
      else if exog.snd ≤ a i + w / 2 then exog.snd - w else a i - w / 2) + w
    split_ifs <;> exact ⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩

/-- For any discrete customer `i`, `templateTimeWindow P a i` minimizes `intervalDist (a i) I`
over all candidate windows `I ∈ P.windows i`. -/
theorem templateTimeWindow_disc_min_dist {C S : Type*} [Fintype S] {P : TwavrpProblem C S}
    {a : C → ℝ} {i : C} (hdisc : (P.windows i).IsDiscrete)
    {I : NonemptyInterval ℝ} (hI : I ∈ P.windows i) :
    intervalDist (a i) (templateTimeWindow P a i) ≤ intervalDist (a i) I := by
  rw [templateTimeWindow_apply]
  cases hwi : P.windows i with
  | continuous exog w hw hle => rw [hwi] at hdisc; exact False.elim hdisc
  | discrete ws hne hf hs => rw [hwi] at hI; exact argminIntervalDist_le (a i) ws hne hI

/-- Validity of template-generated upper bounds: for any (exact or heuristic/suboptimal) scenario
route-set family `R_h` feasible under `templateTimeWindow P a`, `(templateTimeWindow P a, R_h)` is
a feasible TWAVRP solution and its expected routing cost upper-bounds `P.optVal`. -/
theorem template_upperBound_valid {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (a : C → ℝ) (R_h : S → List (List C))
    (hR : ∀ s, R_h s ∈ feasibleRouteSets (P.scenarios s) (templateTimeWindow P a)) :
    P.IsFeasibleSolution (templateTimeWindow P a) R_h ∧
      P.optVal ≤ (expectedRoutingCost P R_h : EReal) :=
  let hsol : P.IsFeasibleSolution (templateTimeWindow P a) R_h :=
    ⟨templateTimeWindow_feasible P a, hR⟩
  ⟨hsol, P.optVal_le_of_feasible hsol⟩

/-- In the continuous setting, the template scenario's route set `R₀` remains feasible under the
template time window built from its own earliest-arrival vector `earliestArrival`. -/
theorem template_continuous_self_feasible {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (hcont : ∀ i, (P.windows i).IsContinuous) (s₀ : S) (R₀ : List (List C))
    (hR₀ : R₀ ∈ feasibleRouteSets (P.scenarios s₀) P.exogWindows)
    (hτ0 : ∀ i, 0 ≤ (P.exogWindows i).fst) :
    R₀ ∈ feasibleRouteSets (P.scenarios s₀)
      (templateTimeWindow P (earliestArrival (P.scenarios s₀) R₀ P.exogWindows)) := by
  have ha := earliestArrival_mem_arrivalTimeSet hR₀ hτ0
  exact ⟨hR₀.1, earliestArrival (P.scenarios s₀) R₀ P.exogWindows,
    ha.1, fun i ↦ templateTimeWindow_cont_mem (hcont i) (ha.2.1 i), ha.2.2⟩

/-! ### Warm Starting: Child-Feasible Column Filtering -/

/-- Predicate asserting that a single vehicle route `r` is a feasible column for the child
subproblem `(τ', F')`. -/
def IsChildFeasibleColumn {C : Type*} (θ : RoutingNetwork C)
    (τ' : C → NonemptyInterval ℝ) (F' : List (ForbiddenPath C)) (r : List C) : Prop :=
  IsElementaryRoute θ r ∧
  (∃ a : C → ℝ, (∀ i ∈ r, 0 ≤ a i ∧ a i ∈ τ' i) ∧ RouteArrivalFeasible θ r a) ∧
  SatisfiesForbiddenPaths θ F' [r]

/-- Every route belonging to a feasible route set of `VRPTWFP(τ', F'; θ)` is a child-feasible
column. -/
theorem isChildFeasibleColumn_of_mem_feasibleRouteSetsFP {C : Type*} {θ : RoutingNetwork C}
    {τ' : C → NonemptyInterval ℝ} {F' : List (ForbiddenPath C)} {R : List (List C)} {r : List C}
    (hR : R ∈ feasibleRouteSetsFP θ τ' F') (hr : r ∈ R) :
    IsChildFeasibleColumn θ τ' F' r := by
  obtain ⟨a, ha⟩ := hR.1.2
  refine ⟨hR.1.1.1 r hr, ⟨a, fun i _ ↦ ⟨ha.1 i, ha.2.1 i⟩, ha.2.2 r hr⟩, ?_⟩
  intro fp hfp π hπ ⟨r', hr', hinf⟩
  simp only [List.mem_singleton] at hr'; rw [hr'] at hinf
  exact hR.2 fp hfp π hπ ⟨r, hr, hinf⟩

/-- Filters a parent column pool `cols` to retain precisely the columns feasible for child
subproblem `(τ', F')`. -/
noncomputable def filterFeasibleColumns {C : Type*} (θ : RoutingNetwork C)
    (τ' : C → NonemptyInterval ℝ) (F' : List (ForbiddenPath C))
    (cols : Finset (List C)) : Finset (List C) := by
  classical exact cols.filter (IsChildFeasibleColumn θ τ' F')

@[simp]
theorem mem_filterFeasibleColumns_iff {C : Type*} {θ : RoutingNetwork C}
    {τ' : C → NonemptyInterval ℝ} {F' : List (ForbiddenPath C)}
    {cols : Finset (List C)} {r : List C} :
    r ∈ filterFeasibleColumns θ τ' F' cols ↔ r ∈ cols ∧ IsChildFeasibleColumn θ τ' F' r := by
  simp [filterFeasibleColumns]

/-- Monotonicity of filtered child-feasible columns with respect to widening time windows
(`τ₁ ≤ τ₂`) and shrinking forbidden-path lists (`F₂ ⊆ F₁`). -/
theorem filterFeasibleColumns_mono {C : Type*} (θ : RoutingNetwork C)
    {τ₁ τ₂ : C → NonemptyInterval ℝ} {F₁ F₂ : List (ForbiddenPath C)}
    (hτ : τ₁ ≤ τ₂) (hF : ∀ fp ∈ F₂, fp ∈ F₁) (cols : Finset (List C)) :
    filterFeasibleColumns θ τ₁ F₁ cols ⊆ filterFeasibleColumns θ τ₂ F₂ cols := by
  intro r hr
  rw [mem_filterFeasibleColumns_iff] at hr ⊢
  rcases hr with ⟨hcols, helem, ⟨a, ha_mem, ha_raf⟩, hfp⟩
  exact ⟨hcols, helem, ⟨a, fun i hi ↦ ⟨(ha_mem i hi).1,
    (NonemptyInterval.coe_subset_coe.mpr (hτ i)) (ha_mem i hi).2⟩, ha_raf⟩,
    fun fp hfp₂ ↦ hfp fp (hF fp hfp₂)⟩

/-! ### Printed Warm-Start Cutoffs and Counterexample (Missing Scenario Probabilities) -/

/-- Printed parallel warm-start cutoff formula omitting scenario probabilities `p_s`. -/
noncomputable def printedParallelCutoff {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) (UB : ℝ) (R : S → List (List C)) (s : S) : ℝ := by
  classical exact UB - ∑ s' ∈ Finset.univ.erase s, routeSetCost (P.scenarios s') (R s')

theorem printedParallelCutoff_eq_sub_sum {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) (UB : ℝ) (R : S → List (List C)) (s : S) :
    printedParallelCutoff P UB R s =
      UB - ((∑ s' : S, routeSetCost (P.scenarios s') (R s')) -
        routeSetCost (P.scenarios s) (R s)) := by
  classical
  unfold printedParallelCutoff
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ s)]

/-- Printed serial warm-start cutoff formula omitting scenario probabilities `p_s`. -/
noncomputable def printedSerialCutoff {C S : Type*} [Fintype S] [LinearOrder S]
    (P : TwavrpProblem C S) (UB : ℝ) (R R_child : S → List (List C)) (s : S) : ℝ := by
  classical
  exact UB - ∑ s' ∈ Finset.univ.filter (· < s), routeSetCost (P.scenarios s') (R_child s') -
    ∑ s' ∈ Finset.univ.filter (s < ·), routeSetCost (P.scenarios s') (R s')

/-- Symmetric distance function on `Option (Fin 2)` with depot-customer distance `a` and
inter-customer distance `b`. -/
def fin2Metric (a b : ℝ) : Option (Fin 2) → Option (Fin 2) → ℝ
  | none, none => 0
  | none, some _ => a
  | some _, none => a
  | some i, some j => if i = j then 0 else b

theorem fin2Metric_none_none (a b : ℝ) : fin2Metric a b none none = 0 := rfl
theorem fin2Metric_none_some (a b : ℝ) (i : Fin 2) : fin2Metric a b none (some i) = a := rfl
theorem fin2Metric_some_none (a b : ℝ) (i : Fin 2) : fin2Metric a b (some i) none = a := rfl
theorem fin2Metric_some_some (a b : ℝ) (i j : Fin 2) :
    fin2Metric a b (some i) (some j) = if i = j then 0 else b := rfl

theorem fin2Metric_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : Option (Fin 2)) :
    0 ≤ fin2Metric a b u v := by
  cases u <;> cases v <;> simp only [fin2Metric]
  · exact le_rfl
  · exact ha
  · exact ha
  · split_ifs <;> [exact le_rfl; exact hb]

theorem fin2Metric_isMetric {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (htri : b ≤ a + a) :
    (∀ u, fin2Metric a b u u = 0) ∧
    (∀ u v, fin2Metric a b u v = fin2Metric a b v u) ∧
    (∀ u v w, fin2Metric a b u w ≤ fin2Metric a b u v + fin2Metric a b v w) := by
  refine ⟨fun u ↦ by cases u <;> simp [fin2Metric], fun u v ↦ ?_, fun u v w ↦ ?_⟩
  · cases u <;> cases v <;> simp [fin2Metric, eq_comm]
  · cases u with
    | none =>
      cases v <;> cases w <;> simp only [fin2Metric] <;>
        first | linarith | (split_ifs <;> linarith)
    | some i =>
      cases v with
      | none => cases w <;> simp only [fin2Metric] <;> first | linarith | (split_ifs <;> linarith)
      | some j =>
        cases w with
        | none => simp only [fin2Metric]; split_ifs <;> linarith
        | some k =>
          simp only [fin2Metric]
          by_cases h1 : i = k
          · simp [h1]; split_ifs <;> linarith
          · by_cases h2 : i = j
            · have h3 : j ≠ k := by rwa [← h2]
              simp [h2, h3]
            · simp [h1, h2]; split_ifs <;> linarith

/-- Concrete two-scenario (`p = 1/2`), two-customer complete-graph metric TWAVRP instance
demonstrating that both printed warm-start cutoffs falsely prune a child node containing the
strictly improving global optimum. -/
noncomputable def erratum3Problem : TwavrpProblem (Fin 2) (Fin 2) where
  windows := fun _ ↦ .continuous ⟨(4, 20), by norm_num⟩ 1 (by norm_num)
    (by change (1 : ℝ) ≤ 20 - 4; norm_num)
  scenarios
    | ⟨0, _⟩ =>
      { graph := { Adj := fun u v ↦ u ≠ v }
        depotWindow := ⟨(0, 30), by norm_num⟩
        capacity := 2
        capacity_nonneg := by norm_num
        cost := fin2Metric (5 / 2) 3
        cost_nonneg := fin2Metric_nonneg (by norm_num) (by norm_num)
        travelTime := fin2Metric 4 6
        travelTime_nonneg := fin2Metric_nonneg (by norm_num) (by norm_num)
        demand := fun _ ↦ 1
        demand_nonneg := fun _ ↦ by norm_num
        serviceTime := fun _ ↦ 0
        serviceTime_nonneg := fun _ ↦ le_rfl }
    | ⟨1, _⟩ =>
      { graph := { Adj := fun u v ↦ u ≠ v }
        depotWindow := ⟨(0, 30), by norm_num⟩
        capacity := 2
        capacity_nonneg := by norm_num
        cost := fin2Metric 4 4
        cost_nonneg := fin2Metric_nonneg (by norm_num) (by norm_num)
        travelTime := fin2Metric 4 4
        travelTime_nonneg := fin2Metric_nonneg (by norm_num) (by norm_num)
        demand := fun _ ↦ 1
        demand_nonneg := fun _ ↦ by norm_num
        serviceTime := fun _ ↦ 0
        serviceTime_nonneg := fun _ ↦ le_rfl }
  prob := fun _ ↦ (1 : ℝ) / 2
  prob_pos := fun _ ↦ by norm_num
  sum_prob := by rw [Fin.sum_univ_two]; norm_num

theorem erratum3Problem_windows (i : Fin 2) :
    erratum3Problem.windows i =
      .continuous ⟨(4, 20), by norm_num⟩ 1 (by norm_num)
        (by change (1 : ℝ) ≤ 20 - 4; norm_num) := rfl

theorem erratum3Problem_exogWindows (i : Fin 2) :
    erratum3Problem.exogWindows i = ⟨(4, 20), by norm_num⟩ := rfl

theorem erratum3Problem_prob (s : Fin 2) : erratum3Problem.prob s = 1 / 2 := rfl

theorem erratum3Problem_scenarios_graph (s : Fin 2) :
    (erratum3Problem.scenarios s).graph = { Adj := fun u v ↦ u ≠ v } := by fin_cases s <;> rfl

theorem erratum3Problem_scenarios_depotWindow (s : Fin 2) :
    (erratum3Problem.scenarios s).depotWindow = ⟨(0, 30), by norm_num⟩ := by fin_cases s <;> rfl

theorem erratum3Problem_scenarios_capacity (s : Fin 2) :
    (erratum3Problem.scenarios s).capacity = 2 := by fin_cases s <;> rfl

theorem erratum3Problem_scenarios_cost_zero :
    (erratum3Problem.scenarios 0).cost = fin2Metric (5 / 2) 3 := rfl

theorem erratum3Problem_scenarios_cost_one :
    (erratum3Problem.scenarios 1).cost = fin2Metric 4 4 := rfl

theorem erratum3Problem_scenarios_travelTime_zero :
    (erratum3Problem.scenarios 0).travelTime = fin2Metric 4 6 := rfl

theorem erratum3Problem_scenarios_travelTime_one :
    (erratum3Problem.scenarios 1).travelTime = fin2Metric 4 4 := rfl

theorem erratum3Problem_scenarios_demand (s : Fin 2) (i : Fin 2) :
    (erratum3Problem.scenarios s).demand i = 1 := by fin_cases s <;> rfl

theorem erratum3Problem_scenarios_serviceTime (s : Fin 2) (i : Fin 2) :
    (erratum3Problem.scenarios s).serviceTime i = 0 := by fin_cases s <;> rfl

/-- Both cost and travel-time functions of every scenario in `erratum3Problem` are genuine
metrics. -/
theorem erratum3Problem_isMetric (s : Fin 2) :
    ((∀ u, (erratum3Problem.scenarios s).cost u u = 0) ∧
     (∀ u v, (erratum3Problem.scenarios s).cost u v = (erratum3Problem.scenarios s).cost v u) ∧
     (∀ u v w, (erratum3Problem.scenarios s).cost u w ≤
       (erratum3Problem.scenarios s).cost u v + (erratum3Problem.scenarios s).cost v w)) ∧
    ((∀ u, (erratum3Problem.scenarios s).travelTime u u = 0) ∧
     (∀ u v, (erratum3Problem.scenarios s).travelTime u v =
       (erratum3Problem.scenarios s).travelTime v u) ∧
     (∀ u v w, (erratum3Problem.scenarios s).travelTime u w ≤
       (erratum3Problem.scenarios s).travelTime u v +
         (erratum3Problem.scenarios s).travelTime v w)) := by
  match s with
  | ⟨0, _⟩ =>
    exact ⟨fin2Metric_isMetric (by norm_num) (by norm_num) (by norm_num),
      fin2Metric_isMetric (by norm_num) (by norm_num) (by norm_num)⟩
  | ⟨1, _⟩ =>
    exact ⟨fin2Metric_isMetric (by norm_num) (by norm_num) (by norm_num),
      fin2Metric_isMetric (by norm_num) (by norm_num) (by norm_num)⟩

/-- Parent optimal route sets `R_0 = [[0, 1]]` (`cost 8`) and `R_1 = [[1, 0]]` (`cost 12`). -/
def erratum3ParentRoutes : Fin 2 → List (List (Fin 2))
  | ⟨0, _⟩ => [[0, 1]]
  | ⟨1, _⟩ => [[1, 0]]

theorem erratum3ParentRoutes_zero : erratum3ParentRoutes 0 = [[0, 1]] := rfl
theorem erratum3ParentRoutes_one : erratum3ParentRoutes 1 = [[1, 0]] := rfl

/-- Child optimal route sets `R_0^h = R_1^h = [[0, 1]]` (`costs 8, 12`; expected cost `10`). -/
def erratum3ChildRoutes : Fin 2 → List (List (Fin 2)) := fun _ ↦ [[0, 1]]

/-- Child forbidden-path list forbidding the path `1 → 0` of travel time at least `4`. -/
def erratum3ChildForbidden : List (ForbiddenPath (Fin 2)) := [⟨1, 0, by decide, 4⟩]

/-- Incumbent feasible time-window assignment `τ_inc = ([4, 5], [8, 9])` achieving `UB = 11`. -/
def erratum3IncumbentWindow : Fin 2 → NonemptyInterval ℝ
  | ⟨0, _⟩ => ⟨(4, 5), by norm_num⟩
  | ⟨1, _⟩ => ⟨(8, 9), by norm_num⟩

/-- Incumbent feasible route sets `R_inc 0 = [[0], [1]]` (`cost 10`) and
`R_inc 1 = [[0, 1]]` (`cost 12`) achieving `UB = 11`. -/
def erratum3IncumbentRoutes : Fin 2 → List (List (Fin 2))
  | ⟨0, _⟩ => [[0], [1]]
  | ⟨1, _⟩ => [[0, 1]]

/-- Globally optimal time-window assignment `τ_opt = ([4, 5], [10, 11])` achieving `10 < 11`. -/
def erratum3OptWindow : Fin 2 → NonemptyInterval ℝ
  | ⟨0, _⟩ => ⟨(4, 5), by norm_num⟩
  | ⟨1, _⟩ => ⟨(10, 11), by norm_num⟩

theorem erratum3OptWindow_zero : erratum3OptWindow 0 = ⟨(4, 5), by norm_num⟩ := rfl
theorem erratum3OptWindow_one : erratum3OptWindow 1 = ⟨(10, 11), by norm_num⟩ := rfl

private theorem fin2_nodup_contains_both {l : List (Fin 2)} (hnd : l.Nodup)
    (h0 : (0 : Fin 2) ∈ l) (h1 : (1 : Fin 2) ∈ l) : l = [0, 1] ∨ l = [1, 0] := by
  match l with
  | [] => cases h0
  | [a] =>
    simp only [List.mem_singleton] at h0 h1
    exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (h0.trans h1.symm))
  | [a, b] =>
    rw [List.nodup_cons, List.mem_singleton] at hnd
    fin_cases a <;> fin_cases b
    · exact False.elim (hnd.1 rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hnd.1 rfl)
  | a :: b :: c :: rest =>
    exfalso; rw [List.nodup_cons, List.nodup_cons] at hnd
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hnd

private theorem fin2_isRouteSetFor_cases {θ : RoutingNetwork (Fin 2)}
    (hd0 : 0 < θ.demand 0) (hd1 : 0 < θ.demand 1) {R : List (List (Fin 2))}
    (hR : IsRouteSetFor θ R) :
    R = [[0, 1]] ∨ R = [[1, 0]] ∨ R = [[0], [1]] ∨ R = [[1], [0]] := by
  have hflat := fin2_nodup_contains_both hR.2.1 ((hR.2.2 0).mpr hd0) ((hR.2.2 1).mpr hd1)
  match R with
  | [] => simp at hflat
  | [r₁] =>
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hflat
    rcases hflat with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | [r₁, r₂] =>
    rcases List.exists_cons_of_ne_nil (hR.1 r₁ List.mem_cons_self).1 with ⟨a, ta, rfl⟩
    rcases List.exists_cons_of_ne_nil
      (hR.1 r₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1 with ⟨b, tb, rfl⟩
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append] at hflat
    rcases hflat with heq | heq <;>
    · have hlen := congrArg List.length heq
      simp only [List.length_cons, List.length_append, List.length_nil] at hlen
      have hta : ta = [] := List.eq_nil_of_length_eq_zero (by omega)
      have htb : tb = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hta; subst htb
      simp only [List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl, _⟩
      first | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
  | r₁ :: r₂ :: r₃ :: rest =>
    exfalso
    have h1 := List.length_pos_of_ne_nil (hR.1 r₁ List.mem_cons_self).1
    have h2 := List.length_pos_of_ne_nil (hR.1 r₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have h3 := List.length_pos_of_ne_nil
      (hR.1 r₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
    rcases hflat with heq | heq <;>
    · have hlen := congrArg List.length heq
      simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil] at hlen
      omega

private theorem erratum3_costs_s0 :
    routeSetCost (erratum3Problem.scenarios 0) [[0, 1]] = 8 ∧
    routeSetCost (erratum3Problem.scenarios 0) [[1, 0]] = 8 ∧
    routeSetCost (erratum3Problem.scenarios 0) [[0], [1]] = 10 ∧
    routeSetCost (erratum3Problem.scenarios 0) [[1], [0]] = 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [routeCost_pair, routeCost_singleton, erratum3Problem, fin2Metric]; norm_num

private theorem erratum3_costs_s1 :
    routeSetCost (erratum3Problem.scenarios 1) [[0, 1]] = 12 ∧
    routeSetCost (erratum3Problem.scenarios 1) [[1, 0]] = 12 ∧
    routeSetCost (erratum3Problem.scenarios 1) [[0], [1]] = 16 ∧
    routeSetCost (erratum3Problem.scenarios 1) [[1], [0]] = 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [routeCost_pair, routeCost_singleton, erratum3Problem, fin2Metric]; norm_num

private theorem erratum3_cost_ge (s : Fin 2) {R : List (List (Fin 2))}
    (hR : IsRouteSetFor (erratum3Problem.scenarios s) R) :
    (match s with | ⟨0, _⟩ => (8 : ℝ) | ⟨1, _⟩ => 12) ≤
      routeSetCost (erratum3Problem.scenarios s) R := by
  match s with
  | ⟨0, _⟩ =>
    change (8 : ℝ) ≤ routeSetCost (erratum3Problem.scenarios 0) R
    rcases fin2_isRouteSetFor_cases (by simp [erratum3Problem]) (by simp [erratum3Problem]) hR
      with rfl | rfl | rfl | rfl <;>
      linarith [erratum3_costs_s0.1, erratum3_costs_s0.2.1,
        erratum3_costs_s0.2.2.1, erratum3_costs_s0.2.2.2]
  | ⟨1, _⟩ =>
    change (12 : ℝ) ≤ routeSetCost (erratum3Problem.scenarios 1) R
    rcases fin2_isRouteSetFor_cases (by simp [erratum3Problem]) (by simp [erratum3Problem]) hR
      with rfl | rfl | rfl | rfl <;>
      linarith [erratum3_costs_s1.1, erratum3_costs_s1.2.1,
        erratum3_costs_s1.2.2.1, erratum3_costs_s1.2.2.2]

private theorem erratum3_isRouteSetFor_pair (s : Fin 2) (i j : Fin 2) (hij : i ≠ j) :
    IsRouteSetFor (erratum3Problem.scenarios s) [[i, j]] := by
  match s with
  | ⟨0, _⟩ | ⟨1, _⟩ =>
    refine ⟨fun r hr ↦ ?_, by simp [hij], fun k ↦ ?_⟩
    · simp only [List.mem_singleton] at hr; subst hr
      refine ⟨List.cons_ne_nil _ _, by simp [hij], fun e he ↦ ?_, ?_⟩
      · rw [routeArcs_pair] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> simp [erratum3Problem, hij]
      · simp only [routeDemand_cons, routeDemand_nil, erratum3Problem]; norm_num
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [erratum3Problem] at hij ⊢

private theorem erratum3_isRouteSetFor_split (s : Fin 2) :
    IsRouteSetFor (erratum3Problem.scenarios s) [[0], [1]] := by
  match s with
  | ⟨0, _⟩ | ⟨1, _⟩ =>
    refine ⟨fun r hr ↦ ?_, by decide, fun i ↦ by fin_cases i <;> simp [erratum3Problem]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
    · refine ⟨by decide, by decide, fun e he ↦ ?_, ?_⟩
      · rw [routeArcs_singleton] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp [erratum3Problem]
      · simp only [routeDemand_cons, routeDemand_nil, erratum3Problem]; norm_num

/-- The incumbent `(erratum3IncumbentWindow, erratum3IncumbentRoutes)` is a genuine feasible
TWAVRP solution of `erratum3Problem` achieving expected routing cost `UB = 11`. -/
theorem erratum3_incumbent_feasible :
    erratum3Problem.IsFeasibleSolution erratum3IncumbentWindow erratum3IncumbentRoutes ∧
      expectedRoutingCost erratum3Problem erratum3IncumbentRoutes = 11 := by
  refine ⟨⟨fun i ↦ ?_, fun s ↦ ?_⟩, ?_⟩
  · match i with
    | ⟨0, _⟩ =>
      rw [erratum3Problem, TimeWindowSet.mem_continuous_iff_exists]
      exact ⟨4, by norm_num, by norm_num, rfl, by norm_num [erratum3IncumbentWindow]⟩
    | ⟨1, _⟩ =>
      rw [erratum3Problem, TimeWindowSet.mem_continuous_iff_exists]
      exact ⟨8, by norm_num, by norm_num, rfl, by norm_num [erratum3IncumbentWindow]⟩
  · let a : Fin 2 → ℝ | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 8
    have ha_bd : (∀ i, 0 ≤ a i) ∧ (∀ i, a i ∈ erratum3IncumbentWindow i) :=
      ⟨fun i ↦ by fin_cases i <;> norm_num [a],
        fun i ↦ by fin_cases i <;> exact ⟨by norm_num [a, erratum3IncumbentWindow],
          by norm_num [a, erratum3IncumbentWindow]⟩⟩
    match s with
    | ⟨0, _⟩ =>
      refine ⟨erratum3_isRouteSetFor_split 0, ⟨a, ha_bd.1, ha_bd.2, fun r hr ↦ ?_⟩⟩
      simp only [erratum3IncumbentRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        exact routeArrivalFeasible_singleton
          (by simp only [erratum3Problem, fin2Metric, a]; norm_num)
          (by simp only [erratum3Problem, fin2Metric, a]; norm_num)
    | ⟨1, _⟩ =>
      refine ⟨erratum3_isRouteSetFor_pair 1 0 1 (by decide), ⟨a, ha_bd.1, ha_bd.2, fun r hr ↦ ?_⟩⟩
      simp only [erratum3IncumbentRoutes, List.mem_singleton] at hr; subst hr
      exact routeArrivalFeasible_pair
        (by simp only [erratum3Problem, fin2Metric, a]; norm_num)
        (by simp only [erratum3Problem, fin2Metric, a]; norm_num)
        (by simp only [erratum3Problem, fin2Metric, a]; norm_num)
  · rw [expectedRoutingCost_eq, Fin.sum_univ_two]
    change (1 / 2 : ℝ) * routeSetCost (erratum3Problem.scenarios 0) [[0], [1]] +
      (1 / 2 : ℝ) * routeSetCost (erratum3Problem.scenarios 1) [[0, 1]] = 11
    rw [erratum3_costs_s0.2.2.1, erratum3_costs_s1.1]; norm_num

/-- The child solution `(erratum3OptWindow, erratum3ChildRoutes)` is TWAVRP-feasible,
child-feasible for `erratum3ChildForbidden`, attains the global optimal value `10 < 11 = UB`, and
attains `vrptwfpOptVal` in both scenarios of the child node. -/
theorem erratum3_child_global_opt :
    erratum3Problem.IsFeasibleSolution erratum3OptWindow erratum3ChildRoutes ∧
    expectedRoutingCost erratum3Problem erratum3ChildRoutes = 10 ∧
    erratum3Problem.optVal = (10 : ℝ) ∧
    (∀ s : Fin 2, erratum3ChildRoutes s ∈
      feasibleRouteSetsFP (erratum3Problem.scenarios s)
        erratum3Problem.exogWindows erratum3ChildForbidden ∧
      vrptwfpOptVal (erratum3Problem.scenarios s)
        erratum3Problem.exogWindows erratum3ChildForbidden =
        (routeSetCost (erratum3Problem.scenarios s) (erratum3ChildRoutes s) : EReal)) := by
  have h01_sat : ∀ s : Fin 2,
      SatisfiesForbiddenPaths (erratum3Problem.scenarios s) erratum3ChildForbidden [[0, 1]] := by
    intro s fp hfp π hπ ⟨r, hr, hinf⟩
    simp only [erratum3ChildForbidden, List.mem_singleton] at hfp; subst hfp
    simp only [List.mem_singleton] at hr; subst hr
    have hlen : 2 ≤ π.length := hπ.1.1
    rcases hinf with ⟨l₁, l₂, heq⟩
    have hlen2 := congrArg List.length heq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen2
    have hl₁ : l₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hl₂ : l₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hl₁; subst hl₂; simp only [List.nil_append, List.append_nil] at heq
    have hh := hπ.2.1; rw [heq] at hh; simp at hh
  have hsol : erratum3Problem.IsFeasibleSolution erratum3OptWindow erratum3ChildRoutes := by
    refine ⟨fun i ↦ ?_, fun s ↦ ?_⟩
    · match i with
      | ⟨0, _⟩ =>
        rw [erratum3Problem, TimeWindowSet.mem_continuous_iff_exists]
        exact ⟨4, by norm_num, by norm_num, rfl, by norm_num [erratum3OptWindow]⟩
      | ⟨1, _⟩ =>
        rw [erratum3Problem, TimeWindowSet.mem_continuous_iff_exists]
        exact ⟨10, by norm_num, by norm_num, rfl, by norm_num [erratum3OptWindow]⟩
    · let a : Fin 2 → ℝ | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 10
      have ha_bd : (∀ i, 0 ≤ a i) ∧ (∀ i, a i ∈ erratum3OptWindow i) :=
        ⟨fun i ↦ by fin_cases i <;> norm_num [a],
          fun i ↦ by fin_cases i <;> exact ⟨by norm_num [a, erratum3OptWindow],
            by norm_num [a, erratum3OptWindow]⟩⟩
      match s with
      | ⟨0, _⟩ | ⟨1, _⟩ =>
        refine ⟨erratum3_isRouteSetFor_pair _ 0 1 (by decide),
          ⟨a, ha_bd.1, ha_bd.2, fun r hr ↦ ?_⟩⟩
        simp only [erratum3ChildRoutes, List.mem_singleton] at hr; subst hr
        exact routeArrivalFeasible_pair
          (by simp only [erratum3Problem, fin2Metric, a]; norm_num)
          (by simp only [erratum3Problem, fin2Metric, a]; norm_num)
          (by simp only [erratum3Problem, fin2Metric, a]; norm_num)
  have hcost : expectedRoutingCost erratum3Problem erratum3ChildRoutes = 10 := by
    rw [expectedRoutingCost_eq, Fin.sum_univ_two]
    change (1 / 2 : ℝ) * routeSetCost (erratum3Problem.scenarios 0) [[0, 1]] +
      (1 / 2 : ℝ) * routeSetCost (erratum3Problem.scenarios 1) [[0, 1]] = 10
    rw [erratum3_costs_s0.1, erratum3_costs_s1.1]; norm_num
  have hopt : erratum3Problem.optVal = (10 : ℝ) := by
    refine le_antisymm (by rw [← hcost]; exact erratum3Problem.optVal_le_of_feasible hsol)
      (le_sInf ?_)
    rintro _ ⟨τ, R, hR, rfl⟩
    rw [EReal.coe_le_coe_iff, expectedRoutingCost_eq, Fin.sum_univ_two]
    have h0 := erratum3_cost_ge 0 (hR.2 0).1
    have h1 := erratum3_cost_ge 1 (hR.2 1).1
    change (10 : ℝ) ≤ (1 / 2 : ℝ) * routeSetCost (erratum3Problem.scenarios 0) (R 0) +
      (1 / 2 : ℝ) * routeSetCost (erratum3Problem.scenarios 1) (R 1)
    linarith
  have hchild_mem : ∀ s : Fin 2, erratum3ChildRoutes s ∈
      feasibleRouteSetsFP (erratum3Problem.scenarios s)
        erratum3Problem.exogWindows erratum3ChildForbidden := fun s ↦
    ⟨feasibleRouteSets_mono _ (erratum3Problem.le_exogWindows_of_feasible hsol.1) (hsol.2 s),
      h01_sat s⟩
  refine ⟨hsol, hcost, hopt, fun s ↦ ⟨hchild_mem s, le_antisymm
    (vrptwfpOptVal_le_of_mem (hchild_mem s)) (le_sInf ?_)⟩⟩
  rintro _ ⟨R, hR, rfl⟩; rw [EReal.coe_le_coe_iff]
  match s with
  | ⟨0, _⟩ =>
    change routeSetCost (erratum3Problem.scenarios 0) [[0, 1]] ≤ _
    rw [erratum3_costs_s0.1]; exact erratum3_cost_ge 0 hR.1.1
  | ⟨1, _⟩ =>
    change routeSetCost (erratum3Problem.scenarios 1) [[0, 1]] ≤ _
    rw [erratum3_costs_s1.1]; exact erratum3_cost_ge 1 hR.1.1

/-- Parent optimal route sets `erratum3ParentRoutes` attain `vrptwOptVal` at the root node, are
not jointly TWAVRP-feasible, and have scenario `1` cut off by `erratum3ChildForbidden`. -/
theorem erratum3_parent_properties :
    (∀ s : Fin 2, erratum3ParentRoutes s ∈
      feasibleRouteSets (erratum3Problem.scenarios s) erratum3Problem.exogWindows ∧
      vrptwOptVal (erratum3Problem.scenarios s) erratum3Problem.exogWindows =
        (routeSetCost (erratum3Problem.scenarios s) (erratum3ParentRoutes s) : EReal)) ∧
    (¬ ∃ τ, erratum3Problem.IsFeasibleSolution τ erratum3ParentRoutes) ∧
    erratum3ParentRoutes 1 ∉ feasibleRouteSetsFP (erratum3Problem.scenarios 1)
      erratum3Problem.exogWindows erratum3ChildForbidden := by
  have hmem0 : erratum3ParentRoutes 0 ∈
      feasibleRouteSets (erratum3Problem.scenarios 0) erratum3Problem.exogWindows :=
    (erratum3_child_global_opt.2.2.2 0).1.1
  have hmem1 : erratum3ParentRoutes 1 ∈
      feasibleRouteSets (erratum3Problem.scenarios 1) erratum3Problem.exogWindows := by
    let a : Fin 2 → ℝ | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 4
    refine ⟨erratum3_isRouteSetFor_pair 1 1 0 (by decide),
      ⟨a, fun i ↦ by fin_cases i <;> norm_num [a],
        fun i ↦ by fin_cases i <;> exact ⟨by norm_num [a, erratum3Problem],
          by norm_num [a, erratum3Problem]⟩, fun r hr ↦ ?_⟩⟩
    simp only [erratum3ParentRoutes, List.mem_singleton] at hr; subst hr
    exact routeArrivalFeasible_pair
      (by simp only [erratum3Problem, fin2Metric, a]; norm_num)
      (by simp only [erratum3Problem, fin2Metric, a]; norm_num)
      (by simp only [erratum3Problem, fin2Metric, a]; norm_num)
  have hopt : ∀ s : Fin 2, erratum3ParentRoutes s ∈
      feasibleRouteSets (erratum3Problem.scenarios s) erratum3Problem.exogWindows ∧
      vrptwOptVal (erratum3Problem.scenarios s) erratum3Problem.exogWindows =
        (routeSetCost (erratum3Problem.scenarios s) (erratum3ParentRoutes s) : EReal) := by
    intro s
    match s with
    | ⟨0, _⟩ =>
      refine ⟨hmem0, le_antisymm (vrptwOptVal_le_of_mem hmem0) (le_sInf ?_)⟩
      rintro _ ⟨R, hR, rfl⟩; rw [EReal.coe_le_coe_iff]
      change routeSetCost (erratum3Problem.scenarios 0) [[0, 1]] ≤ _
      rw [erratum3_costs_s0.1]; exact erratum3_cost_ge 0 hR.1
    | ⟨1, _⟩ =>
      refine ⟨hmem1, le_antisymm (vrptwOptVal_le_of_mem hmem1) (le_sInf ?_)⟩
      rintro _ ⟨R, hR, rfl⟩; rw [EReal.coe_le_coe_iff]
      change routeSetCost (erratum3Problem.scenarios 1) [[1, 0]] ≤ _
      rw [erratum3_costs_s1.2.1]; exact erratum3_cost_ge 1 hR.1
  have hnot_twavrp : ¬ ∃ τ, erratum3Problem.IsFeasibleSolution τ erratum3ParentRoutes := by
    rintro ⟨τ, hτ, hR⟩
    obtain ⟨a₀, ha₀⟩ := (hR 0).2; obtain ⟨a₁, ha₁⟩ := (hR 1).2
    have hc₀ := (ha₀.2.2 [0, 1] (by simp [erratum3ParentRoutes])).2.1
    have hc₁ := (ha₁.2.2 [1, 0] (by simp [erratum3ParentRoutes])).2.1
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
      erratum3Problem, fin2Metric] at hc₀ hc₁
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h01, h10, ↓reduceIte] at hc₀ hc₁
    have hw0 : (τ 0).snd - (τ 0).fst ≤ 1 := TimeWindowSet.length_le_maxWidth (hτ 0)
    have hw1 : (τ 1).snd - (τ 1).fst ≤ 1 := TimeWindowSet.length_le_maxWidth (hτ 1)
    linarith [(ha₀.2.1 0).1, (ha₀.2.1 1).2, (ha₁.2.1 0).2, (ha₁.2.1 1).1]
  have hcut : erratum3ParentRoutes 1 ∉ feasibleRouteSetsFP (erratum3Problem.scenarios 1)
      erratum3Problem.exogWindows erratum3ChildForbidden := by
    intro hmem
    have hlt := hmem.2 ⟨1, 0, by decide, 4⟩ List.mem_cons_self [1, 0]
      ⟨⟨by decide, by decide, by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, erratum3Problem]
        decide⟩, rfl, rfl⟩
      ⟨[1, 0], List.mem_cons_self, List.infix_rfl⟩
    simp only [pathTravelTime_cons_cons, pathTravelTime_singleton, erratum3Problem, fin2Metric]
      at hlt
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte] at hlt; norm_num at hlt
  exact ⟨hopt, hnot_twavrp, hcut⟩

/-- The printed parallel cutoff at `UB = 11` falls strictly below the child optimal scenario cost
in both scenarios (`-1 < 8` for `s = 0` and `3 < 12` for `s = 1`), falsely pruning the child node
containing the global optimum. -/
theorem erratum3_printedParallelCutoff_prunes_opt :
    printedParallelCutoff erratum3Problem 11 erratum3ParentRoutes 0 = -1 ∧
    printedParallelCutoff erratum3Problem 11 erratum3ParentRoutes 1 = 3 ∧
    ∀ s : Fin 2, printedParallelCutoff erratum3Problem 11 erratum3ParentRoutes s <
      routeSetCost (erratum3Problem.scenarios s) (erratum3ChildRoutes s) := by
  have h0 : printedParallelCutoff erratum3Problem 11 erratum3ParentRoutes 0 = -1 := by
    rw [printedParallelCutoff_eq_sub_sum, Fin.sum_univ_two]
    change 11 - (routeSetCost (erratum3Problem.scenarios 0) [[0, 1]] +
      routeSetCost (erratum3Problem.scenarios 1) [[1, 0]] -
      routeSetCost (erratum3Problem.scenarios 0) [[0, 1]]) = -1
    rw [erratum3_costs_s0.1, erratum3_costs_s1.2.1]; norm_num
  have h1 : printedParallelCutoff erratum3Problem 11 erratum3ParentRoutes 1 = 3 := by
    rw [printedParallelCutoff_eq_sub_sum, Fin.sum_univ_two]
    change 11 - (routeSetCost (erratum3Problem.scenarios 0) [[0, 1]] +
      routeSetCost (erratum3Problem.scenarios 1) [[1, 0]] -
      routeSetCost (erratum3Problem.scenarios 1) [[1, 0]]) = 3
    rw [erratum3_costs_s0.1, erratum3_costs_s1.2.1]; norm_num
  refine ⟨h0, h1, fun s ↦ ?_⟩
  match s with
  | ⟨0, _⟩ =>
    change printedParallelCutoff erratum3Problem 11 erratum3ParentRoutes 0 <
      routeSetCost (erratum3Problem.scenarios 0) [[0, 1]]
    rw [h0, erratum3_costs_s0.1]; norm_num
  | ⟨1, _⟩ =>
    change printedParallelCutoff erratum3Problem 11 erratum3ParentRoutes 1 <
      routeSetCost (erratum3Problem.scenarios 1) [[0, 1]]
    rw [h1, erratum3_costs_s1.1]; norm_num

/-- The printed serial cutoff at `UB = 11` falls strictly below the child optimal scenario cost in
both scenarios (`-1 < 8` for `s = 0` and `3 < 12` for `s = 1`). -/
theorem erratum3_printedSerialCutoff_prunes_opt :
    printedSerialCutoff erratum3Problem 11 erratum3ParentRoutes erratum3ChildRoutes 0 = -1 ∧
    printedSerialCutoff erratum3Problem 11 erratum3ParentRoutes erratum3ChildRoutes 1 = 3 ∧
    ∀ s : Fin 2, printedSerialCutoff erratum3Problem 11
        erratum3ParentRoutes erratum3ChildRoutes s <
      routeSetCost (erratum3Problem.scenarios s) (erratum3ChildRoutes s) := by
  have h0 : printedSerialCutoff erratum3Problem 11 erratum3ParentRoutes erratum3ChildRoutes 0 =
      -1 := by
    unfold printedSerialCutoff
    have hlt0 : Finset.univ.filter (fun s' : Fin 2 ↦ s' < 0) = ∅ := by ext x; simp
    have hgt0 : Finset.univ.filter (fun s' : Fin 2 ↦ (0 : Fin 2) < s') = {1} := by
      ext x; fin_cases x <;> simp
    rw [hlt0, hgt0, Finset.sum_empty, Finset.sum_singleton]
    change 11 - 0 - routeSetCost (erratum3Problem.scenarios 1) [[1, 0]] = -1
    rw [erratum3_costs_s1.2.1]; norm_num
  have h1 : printedSerialCutoff erratum3Problem 11 erratum3ParentRoutes erratum3ChildRoutes 1 =
      3 := by
    unfold printedSerialCutoff
    have hlt1 : Finset.univ.filter (fun s' : Fin 2 ↦ s' < 1) = {0} := by
      ext x; fin_cases x <;> simp
    have hgt1 : Finset.univ.filter (fun s' : Fin 2 ↦ (1 : Fin 2) < s') = ∅ := by
      ext x; fin_cases x <;> simp
    rw [hlt1, hgt1, Finset.sum_singleton, Finset.sum_empty]
    change 11 - routeSetCost (erratum3Problem.scenarios 0) [[0, 1]] - 0 = 3
    rw [erratum3_costs_s0.1]; norm_num
  refine ⟨h0, h1, fun s ↦ ?_⟩
  match s with
  | ⟨0, _⟩ =>
    change printedSerialCutoff erratum3Problem 11 erratum3ParentRoutes erratum3ChildRoutes 0 <
      routeSetCost (erratum3Problem.scenarios 0) [[0, 1]]
    rw [h0, erratum3_costs_s0.1]; norm_num
  | ⟨1, _⟩ =>
    change printedSerialCutoff erratum3Problem 11 erratum3ParentRoutes erratum3ChildRoutes 1 <
      routeSetCost (erratum3Problem.scenarios 1) [[0, 1]]
    rw [h1, erratum3_costs_s1.1]; norm_num

/-! ### Repaired Probability-Weighted Warm-Start Cutoffs -/

/-- Repaired probability-weighted parallel cutoff upper bound for child scenario `s`. -/
noncomputable def repairedParallelCutoff {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) (UB : ℝ) (R : S → List (List C)) (s : S) : ℝ := by
  classical
  exact (UB - ∑ s' ∈ Finset.univ.erase s,
    P.prob s' * routeSetCost (P.scenarios s') (R s')) / P.prob s

theorem repairedParallelCutoff_eq_sub_sum {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) (UB : ℝ) (R : S → List (List C)) (s : S) :
    repairedParallelCutoff P UB R s =
      (UB - (expectedRoutingCost P R -
        P.prob s * routeSetCost (P.scenarios s) (R s))) / P.prob s := by
  classical
  rw [expectedRoutingCost_eq]
  unfold repairedParallelCutoff
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ s)]

/-- Repaired probability-weighted serial cutoff upper bound for child scenario `s`, incorporating
newly computed child optimal route sets `R_child s'` for `s' < s` and parent lower-bounding route
sets `R s'` for `s' > s`. -/
noncomputable def repairedSerialCutoff {C S : Type*} [Fintype S] [LinearOrder S]
    (P : TwavrpProblem C S) (UB : ℝ) (R R_child : S → List (List C)) (s : S) : ℝ := by
  classical
  exact (UB - ∑ s' ∈ Finset.univ.filter (· < s),
    P.prob s' * routeSetCost (P.scenarios s') (R_child s') -
    ∑ s' ∈ Finset.univ.filter (s < ·),
    P.prob s' * routeSetCost (P.scenarios s') (R s')) / P.prob s

/-- An optimal parent-node route set `R` always lower-bounds the child subproblem optimal value
`vrptwfpOptVal θ τ' F'` whenever `τ' ≤ τ` and `F ⊆ F'`. -/
theorem parent_opt_le_child_vrptwfpOptVal {C : Type*} {θ : RoutingNetwork C}
    {τ τ' : C → NonemptyInterval ℝ} {F F' : List (ForbiddenPath C)} {R : List (List C)}
    (hτ : τ' ≤ τ) (hF : ∀ fp ∈ F, fp ∈ F')
    (hopt : vrptwfpOptVal θ τ F = (routeSetCost θ R : EReal)) :
    (routeSetCost θ R : EReal) ≤ vrptwfpOptVal θ τ' F' := by
  rw [← hopt]
  exact le_trans (vrptwfpOptVal_anti_tau θ F hτ) (vrptwfpOptVal_mono_forbidden θ τ' hF)

private theorem finset_sum_erase_split_lt_gt {S : Type*} [Fintype S] [LinearOrder S]
    [DecidableEq S] (s : S) (f : S → ℝ) :
    ∑ s' ∈ (Finset.univ : Finset S).erase s, f s' =
      (∑ s' ∈ Finset.univ.filter (· < s), f s') +
      (∑ s' ∈ Finset.univ.filter (s < ·), f s') := by
  have hunion : (Finset.univ : Finset S).erase s =
      Finset.univ.filter (· < s) ∪ Finset.univ.filter (s < ·) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.univ.filter (· < s)) (Finset.univ.filter (s < ·)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  rw [hunion, Finset.sum_union hdisj]

private theorem finset_sum_univ_split_lt_gt {S : Type*} [Fintype S] [LinearOrder S]
    (s : S) (f : S → ℝ) :
    ∑ s' : S, f s' =
      f s + (∑ s' ∈ Finset.univ.filter (· < s), f s') +
      (∑ s' ∈ Finset.univ.filter (s < ·), f s') := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ s),
    finset_sum_erase_split_lt_gt s f, add_assoc]

private theorem sum_prob_cost_le {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (τ' : C → NonemptyInterval ℝ) (F' : List (ForbiddenPath C)) (t : Finset S)
    {R₁ R_c : S → List (List C)}
    (hlb : ∀ s' ∈ t, (routeSetCost (P.scenarios s') (R₁ s') : EReal) ≤
      vrptwfpOptVal (P.scenarios s') τ' F')
    (hRc : ∀ s', R_c s' ∈ feasibleRouteSetsFP (P.scenarios s') τ' F') :
    ∑ s' ∈ t, P.prob s' * routeSetCost (P.scenarios s') (R₁ s') ≤
      ∑ s' ∈ t, P.prob s' * routeSetCost (P.scenarios s') (R_c s') :=
  Finset.sum_le_sum fun s' hs' ↦
    mul_le_mul_of_nonneg_left
      (EReal.coe_le_coe_iff.mp (le_trans (hlb s' hs') (vrptwfpOptVal_le_of_mem (hRc s'))))
      (P.prob_pos s').le

/-- Validity of fathoming under the repaired parallel cutoff: if the parent route sets lower-bound
each child scenario and scenario `s`'s child optimal value meets or exceeds
`repairedParallelCutoff`, then every child-feasible route-set family has expected cost at least
`UB`. -/
theorem repairedParallelCutoff_valid_fathom {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) (UB : ℝ) (R : S → List (List C))
    (τ' : C → NonemptyInterval ℝ) (F' : List (ForbiddenPath C)) (s : S)
    (hlb : ∀ s', (routeSetCost (P.scenarios s') (R s') : EReal) ≤
      vrptwfpOptVal (P.scenarios s') τ' F')
    (hcut : (repairedParallelCutoff P UB R s : EReal) ≤
      vrptwfpOptVal (P.scenarios s) τ' F')
    (R_c : S → List (List C))
    (hRc : ∀ s', R_c s' ∈ feasibleRouteSetsFP (P.scenarios s') τ' F') :
    UB ≤ expectedRoutingCost P R_c := by
  classical
  have hsum := sum_prob_cost_le P τ' F' (Finset.univ.erase s) (fun s' _ ↦ hlb s') hRc
  have hle_s : repairedParallelCutoff P UB R s ≤ routeSetCost (P.scenarios s) (R_c s) :=
    EReal.coe_le_coe_iff.mp (le_trans hcut (vrptwfpOptVal_le_of_mem (hRc s)))
  rw [repairedParallelCutoff, div_le_iff₀ (P.prob_pos s)] at hle_s
  rw [expectedRoutingCost_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
  linarith

/-- Non-pruning guarantee of the repaired parallel cutoff: every strictly improving child-feasible
route-set family satisfies `c(R_c s) < repairedParallelCutoff P UB R s`. -/
theorem repairedParallelCutoff_strict_lt_of_improving {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) (UB : ℝ) (R : S → List (List C))
    (τ' : C → NonemptyInterval ℝ) (F' : List (ForbiddenPath C)) (s : S)
    (hlb : ∀ s', (routeSetCost (P.scenarios s') (R s') : EReal) ≤
      vrptwfpOptVal (P.scenarios s') τ' F')
    (R_c : S → List (List C))
    (hRc : ∀ s', R_c s' ∈ feasibleRouteSetsFP (P.scenarios s') τ' F')
    (himp : expectedRoutingCost P R_c < UB) :
    routeSetCost (P.scenarios s) (R_c s) < repairedParallelCutoff P UB R s := by
  classical
  have hsum := sum_prob_cost_le P τ' F' (Finset.univ.erase s) (fun s' _ ↦ hlb s') hRc
  rw [expectedRoutingCost_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)] at himp
  unfold repairedParallelCutoff
  rw [lt_div_iff₀ (P.prob_pos s)]
  linarith

/-- Validity of fathoming under the repaired serial cutoff: if `R_child s'` lower-bounds each
previously solved scenario `s' < s`, `R s'` lower-bounds each remaining scenario `s' > s`, and
scenario `s`'s child optimal value meets or exceeds `repairedSerialCutoff`, then every
child-feasible route-set family has expected cost at least `UB`. -/
theorem repairedSerialCutoff_valid_fathom {C S : Type*} [Fintype S] [LinearOrder S]
    (P : TwavrpProblem C S) (UB : ℝ) (R R_child : S → List (List C))
    (τ' : C → NonemptyInterval ℝ) (F' : List (ForbiddenPath C)) (s : S)
    (hlb_lt : ∀ s', s' < s → (routeSetCost (P.scenarios s') (R_child s') : EReal) ≤
      vrptwfpOptVal (P.scenarios s') τ' F')
    (hlb_gt : ∀ s', s < s' → (routeSetCost (P.scenarios s') (R s') : EReal) ≤
      vrptwfpOptVal (P.scenarios s') τ' F')
    (hcut : (repairedSerialCutoff P UB R R_child s : EReal) ≤
      vrptwfpOptVal (P.scenarios s) τ' F')
    (R_c : S → List (List C))
    (hRc : ∀ s', R_c s' ∈ feasibleRouteSetsFP (P.scenarios s') τ' F') :
    UB ≤ expectedRoutingCost P R_c := by
  classical
  have hlt := sum_prob_cost_le P τ' F' (Finset.univ.filter (· < s))
    (fun s' hs' ↦ hlb_lt s' (Finset.mem_filter.mp hs').2) hRc
  have hgt := sum_prob_cost_le P τ' F' (Finset.univ.filter (s < ·))
    (fun s' hs' ↦ hlb_gt s' (Finset.mem_filter.mp hs').2) hRc
  have hle_s : repairedSerialCutoff P UB R R_child s ≤ routeSetCost (P.scenarios s) (R_c s) :=
    EReal.coe_le_coe_iff.mp (le_trans hcut (vrptwfpOptVal_le_of_mem (hRc s)))
  rw [repairedSerialCutoff, div_le_iff₀ (P.prob_pos s)] at hle_s
  rw [expectedRoutingCost_eq, finset_sum_univ_split_lt_gt s]
  linarith

/-- Non-pruning guarantee of the repaired serial cutoff: every strictly improving child-feasible
route-set family satisfies `c(R_c s) < repairedSerialCutoff P UB R R_child s`. -/
theorem repairedSerialCutoff_strict_lt_of_improving {C S : Type*} [Fintype S] [LinearOrder S]
    (P : TwavrpProblem C S) (UB : ℝ) (R R_child : S → List (List C))
    (τ' : C → NonemptyInterval ℝ) (F' : List (ForbiddenPath C)) (s : S)
    (hlb_lt : ∀ s', s' < s → (routeSetCost (P.scenarios s') (R_child s') : EReal) ≤
      vrptwfpOptVal (P.scenarios s') τ' F')
    (hlb_gt : ∀ s', s < s' → (routeSetCost (P.scenarios s') (R s') : EReal) ≤
      vrptwfpOptVal (P.scenarios s') τ' F')
    (R_c : S → List (List C))
    (hRc : ∀ s', R_c s' ∈ feasibleRouteSetsFP (P.scenarios s') τ' F')
    (himp : expectedRoutingCost P R_c < UB) :
    routeSetCost (P.scenarios s) (R_c s) < repairedSerialCutoff P UB R R_child s := by
  classical
  have hlt := sum_prob_cost_le P τ' F' (Finset.univ.filter (· < s))
    (fun s' hs' ↦ hlb_lt s' (Finset.mem_filter.mp hs').2) hRc
  have hgt := sum_prob_cost_le P τ' F' (Finset.univ.filter (s < ·))
    (fun s' hs' ↦ hlb_gt s' (Finset.mem_filter.mp hs').2) hRc
  rw [expectedRoutingCost_eq, finset_sum_univ_split_lt_gt s] at himp
  unfold repairedSerialCutoff
  rw [lt_div_iff₀ (P.prob_pos s)]
  linarith

/-- Serial cutoff dominance: whenever previously solved child scenarios `s' < s` have cost at
least their parent-node cost, the repaired serial cutoff is at least as tight as the repaired
parallel cutoff. -/
theorem repairedSerialCutoff_le_parallel {C S : Type*} [Fintype S] [LinearOrder S]
    (P : TwavrpProblem C S) (UB : ℝ) (R R_child : S → List (List C)) (s : S)
    (hmono : ∀ s', s' < s →
      routeSetCost (P.scenarios s') (R s') ≤ routeSetCost (P.scenarios s') (R_child s')) :
    repairedSerialCutoff P UB R R_child s ≤ repairedParallelCutoff P UB R s := by
  classical
  rw [repairedParallelCutoff_eq_sub_sum, expectedRoutingCost_eq,
    finset_sum_univ_split_lt_gt s
      (fun s' ↦ P.prob s' * routeSetCost (P.scenarios s') (R s'))]
  unfold repairedSerialCutoff
  have hle : ∑ s' ∈ Finset.univ.filter (· < s),
        P.prob s' * routeSetCost (P.scenarios s') (R s') ≤
      ∑ s' ∈ Finset.univ.filter (· < s),
        P.prob s' * routeSetCost (P.scenarios s') (R_child s') :=
    Finset.sum_le_sum fun s' hs' ↦
      mul_le_mul_of_nonneg_left (hmono s' (Finset.mem_filter.mp hs').2) (P.prob_pos s').le
  exact div_le_div_of_nonneg_right (by linarith) (P.prob_pos s).le

/-- Validity of local-search upper-bound tightening: if a repaired route set `R'` is feasible for
child scenario `s` with `c(R') < ub_s`, then `c(R')` upper-bounds `vrptwfpOptVal` and tightening
the cutoff to `min ub_s c(R')` still never prunes any optimal scenario-`s` route set. -/
theorem warmStart_localSearch_update_valid {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) (τ' : C → NonemptyInterval ℝ) (F' : List (ForbiddenPath C))
    (s : S) (ub_s : ℝ) {R' : List (List C)}
    (hR' : R' ∈ feasibleRouteSetsFP (P.scenarios s) τ' F')
    (hlt : routeSetCost (P.scenarios s) R' < ub_s) :
    vrptwfpOptVal (P.scenarios s) τ' F' ≤ (routeSetCost (P.scenarios s) R' : EReal) ∧
    vrptwfpOptVal (P.scenarios s) τ' F' ≤
      ((min ub_s (routeSetCost (P.scenarios s) R') : ℝ) : EReal) ∧
    ∀ R_opt ∈ feasibleRouteSetsFP (P.scenarios s) τ' F',
      vrptwfpOptVal (P.scenarios s) τ' F' = (routeSetCost (P.scenarios s) R_opt : EReal) →
      routeSetCost (P.scenarios s) R_opt ≤ min ub_s (routeSetCost (P.scenarios s) R') := by
  have hle : vrptwfpOptVal (P.scenarios s) τ' F' ≤ (routeSetCost (P.scenarios s) R' : EReal) :=
    vrptwfpOptVal_le_of_mem hR'
  have hmin : min ub_s (routeSetCost (P.scenarios s) R') = routeSetCost (P.scenarios s) R' :=
    min_eq_right hlt.le
  refine ⟨hle, by rw [hmin]; exact hle, fun R_opt _ hopt ↦ ?_⟩
  rw [hmin]
  exact EReal.coe_le_coe_iff.mp (by rw [← hopt]; exact hle)

end Papers.arxiv_1806_03220
