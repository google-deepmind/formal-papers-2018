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
public import Mathlib.Logic.Relation
public import Papers.arxiv_1806_03220.BranchAndBound
public import Papers.arxiv_1806_03220.Defs
public import Papers.arxiv_1806_03220.PathDisjunctions
public import Papers.arxiv_1806_03220.TimeWindowDisjunctions
public import Papers.arxiv_1806_03220.UpperBoundsAndWarmStart

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Heuristic Modification of the Scenario Decomposition Algorithm

This module formalizes Section 4.4 of Subramanyam, Wang, and Gounaris (`arXiv:1806.03220v2`,
*Transportation Research Part B: Methodological* 117:296–317, 2018) under standard Lean axioms:

1. **Heuristic branch-and-bound transitions (`HeuristicBBStep`)**: replacing the exact VRPTW
   subproblem solver in Step 3 / 3' with any feasible (possibly suboptimal or incomplete) heuristic
   VRPTW solver.
2. **Feasibility preservation and finite termination**: every incumbent time window assignment
   `τ⋆` produced by `HeuristicBBStep` is guaranteed to be TWAVRP-feasible with `P.optVal ≤ st.ub`,
   and no infinite execution exists under arbitrary node selection.
3. **Suboptimal fathoming counterexample**: an explicit three-step execution of
   `HeuristicBBStep erratum3Problem false` starting from `bbInit erratum3Problem` in which Step 4
   (`fathomByBound`) falsely prunes the left child node covering the unique global optimum
   (`optVal = 10`), terminating with a feasible but strictly suboptimal incumbent (`ub = 13 > 10`).

## Source correspondence

- `paper.tex` (Section 4.4, lines 542–546).
-/

@[expose] public section

namespace Papers.arxiv_1806_03220

section HeuristicAlgorithm

variable {C S : Type*} [Fintype S]

/-- Global invariant maintained by the heuristic modification of Section 4.4: every queued node is
valid for `P`, and any recorded incumbent `τ⋆` is a genuine feasible TWAVRP time window assignment
attaining `st.ub`. -/
def HeuristicBBInvariant (P : TwavrpProblem C S) (st : BBSearch C) : Prop :=
  (∀ N ∈ st.queue, N.IsValidFor P) ∧
  match st.best with
  | none => st.ub = ⊤
  | some τStar => ∃ RStar, P.IsFeasibleSolution τStar RStar ∧
      (expectedRoutingCost P RStar : EReal) = st.ub

theorem heuristicBBInvariant_init (P : TwavrpProblem C S) :
    HeuristicBBInvariant P (bbInit P) :=
  ⟨fun N hN ↦ by
      simp only [bbInit_queue, List.mem_singleton] at hN; exact hN ▸ SearchNode.isValidFor_root P,
   rfl⟩

/-- Single transition of the heuristic branch-and-bound modification (Section 4.4), where Step 3
replaces the exact VRPTW solver with an arbitrary heuristic VRPTW solver returning feasible
(possibly suboptimal) route sets or failing to find a feasible solution. -/
inductive HeuristicBBStep [Fintype C] (P : TwavrpProblem C S) (usePaths : Bool) :
    BBSearch C → BBSearch C → Prop
  /-- Node pruned because the heuristic solver found no feasible route set in some scenario. -/
  | heuristicInfeasible {l₁ l₂ : List (SearchNode C)} {N : SearchNode C} {ub : EReal}
      {best : Option (C → NonemptyInterval ℝ)} :
      HeuristicBBStep P usePaths ⟨l₁ ++ N :: l₂, ub, best⟩ ⟨l₁ ++ l₂, ub, best⟩
  /-- Step 4: node fathomed because the heuristic route-set cost meets or exceeds `ub`. -/
  | fathomByBound {l₁ l₂ : List (SearchNode C)} {N : SearchNode C} {ub : EReal}
      {best : Option (C → NonemptyInterval ℝ)} (R : S → List (List C))
      (hR : ∀ s : S, R s ∈ feasibleRouteSetsFP (P.scenarios s) N.windows N.forbidden)
      (hfathom : ub ≤ (expectedRoutingCost P R : EReal)) :
      HeuristicBBStep P usePaths ⟨l₁ ++ N :: l₂, ub, best⟩ ⟨l₁ ++ l₂, ub, best⟩
  /-- Step 5: heuristic route sets satisfy `δ ≤ 0`, yielding a feasible incumbent assignment. -/
  | incumbentUpdate {l₁ l₂ : List (SearchNode C)} {N : SearchNode C} {ub : EReal}
      {best : Option (C → NonemptyInterval ℝ)} (R : S → List (List C))
      (hR : ∀ s : S, R s ∈ feasibleRouteSetsFP (P.scenarios s) N.windows N.forbidden)
      (hlt : (expectedRoutingCost P R : EReal) < ub) (pt : SeparationPoint P R N.windows)
      (hopt : @IsTightOptimal _ _ _ _ P.nonempty_scenarios P R N.windows pt)
      (hδ : pt.delta ≤ 0) :
      HeuristicBBStep P usePaths ⟨l₁ ++ N :: l₂, ub, best⟩
        ⟨l₁ ++ l₂, (expectedRoutingCost P R : EReal),
          some (@assignedTimeWindow _ _ _ P P.nonempty_scenarios pt.arrival)⟩
  /-- Step 6 / 6': heuristic route sets satisfy `δ > 0`, creating two valid children nodes. -/
  | branch {l₁ l₂ : List (SearchNode C)} {N cL cR : SearchNode C} {ub : EReal}
      {best : Option (C → NonemptyInterval ℝ)} (R : S → List (List C))
      (hR : ∀ s : S, R s ∈ feasibleRouteSetsFP (P.scenarios s) N.windows N.forbidden)
      (hlt : (expectedRoutingCost P R : EReal) < ub) (pt : SeparationPoint P R N.windows)
      (hopt : @IsTightOptimal _ _ _ _ P.nonempty_scenarios P R N.windows pt)
      (hδ : 0 < pt.delta)
      (hbp : @BranchPair _ _ _ _ P.nonempty_scenarios P usePaths N R pt cL cR) :
      HeuristicBBStep P usePaths ⟨l₁ ++ N :: l₂, ub, best⟩ ⟨cL :: cR :: (l₁ ++ l₂), ub, best⟩

theorem heuristicBBInvariant_of_step [Fintype C] {P : TwavrpProblem C S} {usePaths : Bool}
    {st st' : BBSearch C} (hinv : HeuristicBBInvariant P st)
    (hstep : HeuristicBBStep P usePaths st st') : HeuristicBBInvariant P st' := by
  have : Nonempty S := P.nonempty_scenarios
  rcases hinv with ⟨hval, hbest⟩
  cases hstep with
  | @heuristicInfeasible l₁ l₂ N _ _ | @fathomByBound l₁ l₂ N _ _ _ _ _ =>
    exact ⟨fun M hM ↦ hval M (by simp [List.mem_append] at hM ⊢; tauto), hbest⟩
  | @incumbentUpdate l₁ l₂ N _ _ R hR _ pt _ hδ =>
    exact ⟨fun M hM ↦ hval M (by simp [List.mem_append] at hM ⊢; tauto),
      ⟨R, assignedTimeWindow_feasible_of_separationPoint_delta_le_zero (hval N (by simp)).1
        (fun s ↦ (hR s).1.1) pt hδ, rfl⟩⟩
  | @branch l₁ l₂ N cL cR _ _ R _ _ pt hopt hδ hbp =>
    obtain ⟨hvcL, hvcR, _⟩ := branchPair_valid_and_isValidFor (hval N (by simp)) hopt hδ hbp
    refine ⟨fun M hM ↦ ?_, hbest⟩
    simp only [List.mem_cons, List.mem_append] at hM
    rcases hM with rfl | rfl | h1 | h2
    · exact hvcL
    · exact hvcR
    · exact hval M (by simp [h1])
    · exact hval M (by simp [h2])

theorem heuristicBBInvariant_of_steps [Fintype C] {P : TwavrpProblem C S} {usePaths : Bool}
    {st st' : BBSearch C} (hinv : HeuristicBBInvariant P st)
    (hsteps : Relation.ReflTransGen (HeuristicBBStep P usePaths) st st') :
    HeuristicBBInvariant P st' :=
  hsteps.rec hinv fun _ hstep ih ↦ heuristicBBInvariant_of_step ih hstep

/-- Feasibility guarantee of the heuristic modification (Section 4.4): any time window assignment
`τ⋆` recorded during or upon termination of a heuristic branch-and-bound run is guaranteed to be
TWAVRP-feasible and provides a valid upper bound `P.optVal ≤ st.ub`. -/
theorem heuristicBB_feasible_and_upperBound [Fintype C] {P : TwavrpProblem C S} {usePaths : Bool}
    {st : BBSearch C} (hreach : Relation.ReflTransGen (HeuristicBBStep P usePaths) (bbInit P) st)
    {τStar : C → NonemptyInterval ℝ} (hbest : st.best = some τStar) :
    (∃ RStar, P.IsFeasibleSolution τStar RStar ∧ (expectedRoutingCost P RStar : EReal) = st.ub) ∧
    P.optVal ≤ st.ub := by
  have hinv := (heuristicBBInvariant_of_steps (heuristicBBInvariant_init P) hreach).2
  rw [hbest] at hinv
  rcases hinv with ⟨RStar, hsol, hcost⟩
  exact ⟨⟨RStar, hsol, hcost⟩, hcost ▸ P.optVal_le_of_feasible hsol⟩

/-- Finite termination of the heuristic modification under arbitrary node selection: no infinite
execution of `HeuristicBBStep` exists from `bbInit P`. -/
theorem heuristicBB_no_infinite_execution [Fintype C] {P : TwavrpProblem C S} {usePaths : Bool} :
    ¬ ∃ f : ℕ → BBSearch C, f 0 = bbInit P ∧
      ∀ k, HeuristicBBStep P usePaths (f k) (f (k + 1)) := by
  rintro ⟨f, hf0, hstep⟩
  have hinv : ∀ k, HeuristicBBInvariant P (f k) := fun k ↦ by
    induction k with
    | zero => exact hf0 ▸ heuristicBBInvariant_init P
    | succ k ih => exact heuristicBBInvariant_of_step ih (hstep k)
  refine no_infinite_execution_of_queue_step (P := P) (usePaths := usePaths)
    (step := fun st st' ↦ HeuristicBBInvariant P st ∧ HeuristicBBStep P usePaths st st')
    (fun st st' ⟨hs_inv, hs⟩ ↦ ?_) ⟨f, fun k ↦ ⟨hinv k, hstep k⟩⟩
  cases hs with
  | @heuristicInfeasible l₁ l₂ N _ _ | @fathomByBound l₁ l₂ N _ _ _ _ _
  | @incumbentUpdate l₁ l₂ N _ _ _ _ _ _ _ _ =>
    exact ⟨l₁, l₂, N, rfl, Or.inl rfl⟩
  | @branch l₁ l₂ N cL cR _ _ R hR _ pt hopt hδ hbp =>
    exact ⟨l₁, l₂, N, rfl, Or.inr ⟨cL, cR, rfl,
      ⟨hs_inv.1 N (by simp), R, pt, cL, cR, hR, hopt, hδ, hbp, Or.inl rfl⟩,
      ⟨hs_inv.1 N (by simp), R, pt, cL, cR, hR, hopt, hδ, hbp, Or.inr rfl⟩⟩⟩

end HeuristicAlgorithm

/-! ### Suboptimal Fathoming Counterexample (Section 4.4) -/

section SuboptimalFathomExample

/-- Two-vehicle split route set `[[0], [1]]` in both scenarios of `erratum3Problem` (costs `10`
and `16`, expected cost `13`). -/
def heuristicSplitRoutes : Fin 2 → List (List (Fin 2)) := fun _ ↦ [[0], [1]]

private theorem heuristicSplitRoutes_isRouteSetFor (s : Fin 2) :
    IsRouteSetFor (erratum3Problem.scenarios s) (heuristicSplitRoutes s) := by
  refine ⟨fun r hr ↦ ?_,
    show ([[0], [1]] : List (List (Fin 2))).flatten.Nodup by decide,
    fun i ↦ by rw [erratum3Problem_scenarios_demand]; fin_cases i <;> simp [heuristicSplitRoutes]⟩
  simp only [heuristicSplitRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;>
    exact ⟨by decide, by decide, fun e he ↦ by
      simp only [routeArcs_singleton, List.mem_cons, List.not_mem_nil, or_false] at he
      rw [erratum3Problem_scenarios_graph]
      rcases he with rfl | rfl <;> decide,
      by simp only [routeDemand_cons, routeDemand_nil, erratum3Problem_scenarios_demand,
           erratum3Problem_scenarios_capacity]; norm_num⟩

private theorem heuristicSplitRoutes_arrival_mem (s : Fin 2) {τ : Fin 2 → NonemptyInterval ℝ}
    {x y : ℝ} (hx4 : 4 ≤ x) (hx26 : x ≤ 26) (hy4 : 4 ≤ y) (hy26 : y ≤ 26)
    (hxτ : x ∈ τ 0) (hyτ : y ∈ τ 1) :
    (fun | (0 : Fin 2) => x | (1 : Fin 2) => y) ∈
      arrivalTimeSet (erratum3Problem.scenarios s) (heuristicSplitRoutes s) τ := by
  refine mem_arrivalTimeSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> linarith,
    fun i ↦ by fin_cases i; exacts [hxτ, hyτ], fun r hr ↦ ?_⟩
  simp only [heuristicSplitRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;>
    (fin_cases s
     · exact ⟨by simp only [Fin.zero_eta, erratum3Problem_scenarios_depotWindow,
                   erratum3Problem_scenarios_travelTime_zero, fin2Metric_none_some]; norm_num
                 linarith,
         List.isChain_singleton _,
         by simp only [Fin.zero_eta, erratum3Problem_scenarios_depotWindow,
              erratum3Problem_scenarios_travelTime_zero, erratum3Problem_scenarios_serviceTime,
              fin2Metric_some_none]; norm_num; linarith⟩
     · exact ⟨by simp only [Fin.mk_one, erratum3Problem_scenarios_depotWindow,
                   erratum3Problem_scenarios_travelTime_one, fin2Metric_none_some]; norm_num
                 linarith,
         List.isChain_singleton _,
         by simp only [Fin.mk_one, erratum3Problem_scenarios_depotWindow,
              erratum3Problem_scenarios_travelTime_one, erratum3Problem_scenarios_serviceTime,
              fin2Metric_some_none]; norm_num; linarith⟩)

private theorem heuristicSplitRoutes_cost :
    expectedRoutingCost erratum3Problem heuristicSplitRoutes = 13 := by
  have hc0 : routeSetCost (erratum3Problem.scenarios 0) (heuristicSplitRoutes 0) = 10 := by
    change routeSetCost (erratum3Problem.scenarios 0) [[0], [1]] = 10
    simp only [routeSetCost_cons, routeSetCost_nil, routeCost_def, routeArcs_singleton,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      erratum3Problem_scenarios_cost_zero, fin2Metric_none_some, fin2Metric_some_none]
    norm_num
  have hc1 : routeSetCost (erratum3Problem.scenarios 1) (heuristicSplitRoutes 1) = 16 := by
    change routeSetCost (erratum3Problem.scenarios 1) [[0], [1]] = 16
    simp only [routeSetCost_cons, routeSetCost_nil, routeCost_def, routeArcs_singleton,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      erratum3Problem_scenarios_cost_one, fin2Metric_none_some, fin2Metric_some_none]
    norm_num
  change ∑ s : Fin 2, erratum3Problem.prob s *
    routeSetCost (erratum3Problem.scenarios s) (heuristicSplitRoutes s) = 13
  rw [Fin.sum_univ_two, hc0, hc1, erratum3Problem_prob, erratum3Problem_prob]
  norm_num

private theorem erratum3ParentRoutes_sep_eq_4 :
    ∃ pt : SeparationPoint erratum3Problem erratum3ParentRoutes erratum3Problem.exogWindows,
      IsTightOptimal pt ∧ pt.delta = 4 ∧
      (∀ s : Fin 2, pt.arrival s 0 = if s = 0 then 4 else 9) ∧
      (∀ s : Fin 2, pt.arrival s 1 = if s = 0 then 10 else 5) := by
  let a : Fin 2 → Fin 2 → ℝ
    | ⟨0, _⟩, ⟨0, _⟩ => 4
    | ⟨0, _⟩, ⟨1, _⟩ => 10
    | ⟨1, _⟩, ⟨0, _⟩ => 9
    | ⟨1, _⟩, ⟨1, _⟩ => 5
  let pt : SeparationPoint erratum3Problem erratum3ParentRoutes erratum3Problem.exogWindows :=
    { delta := 4
      arrival := a
      muBar := fun _ ↦ 0
      muUnder := fun _ ↦ 0
      zBin := fun _ _ ↦ 0
      delta_nonneg := by norm_num
      arrival_mem := fun s ↦ mem_arrivalTimeSet_iff.mpr
        ⟨fun i ↦ by fin_cases s <;> fin_cases i <;> norm_num [a],
         fun i ↦ by
           rw [erratum3Problem_exogWindows]
           fin_cases s <;> fin_cases i <;>
             exact NonemptyInterval.mem_def.mpr (by norm_num [a]),
         fun r hr ↦ by
           fin_cases s
           · simp only [Fin.zero_eta, erratum3ParentRoutes_zero, List.mem_singleton] at hr
             subst hr
             exact ⟨by simp only [Fin.zero_eta, erratum3Problem_scenarios_depotWindow,
                         erratum3Problem_scenarios_travelTime_zero, fin2Metric_none_some, a]
                       norm_num,
               by simp only [Fin.zero_eta, List.isChain_cons_cons, List.isChain_singleton, and_true,
                    erratum3Problem_scenarios_travelTime_zero,
                    erratum3Problem_scenarios_serviceTime, fin2Metric_some_some, a]
                  have h01 : (0 : Fin 2) ≠ 1 := by decide
                  simp only [h01, ↓reduceIte]; norm_num,
               by simp only [Fin.zero_eta, erratum3Problem_scenarios_depotWindow,
                    erratum3Problem_scenarios_travelTime_zero,
                    erratum3Problem_scenarios_serviceTime, fin2Metric_some_none, a]; norm_num⟩
           · simp only [Fin.mk_one, erratum3ParentRoutes_one, List.mem_singleton] at hr
             subst hr
             exact ⟨by simp only [Fin.mk_one, erratum3Problem_scenarios_depotWindow,
                         erratum3Problem_scenarios_travelTime_one, fin2Metric_none_some, a]
                       norm_num,
               by simp only [Fin.mk_one, List.isChain_cons_cons, List.isChain_singleton, and_true,
                    erratum3Problem_scenarios_travelTime_one,
                    erratum3Problem_scenarios_serviceTime, fin2Metric_some_some, a]
                  have h10 : (1 : Fin 2) ≠ 0 := by decide
                  simp only [h10, ↓reduceIte]; norm_num,
               by simp only [Fin.mk_one, erratum3Problem_scenarios_depotWindow,
                    erratum3Problem_scenarios_travelTime_one,
                    erratum3Problem_scenarios_serviceTime, fin2Metric_some_none, a]; norm_num⟩⟩
      muBar_nonneg := fun _ _ ↦ le_rfl
      muUnder_nonneg := fun _ _ ↦ le_rfl
      zBin_binary := fun i _ _ _ _ hwin _ _ ↦ by rw [erratum3Problem_windows] at hwin; cases hwin
      zBin_sum_eq_one := fun i _ _ _ _ hwin ↦ by rw [erratum3Problem_windows] at hwin; cases hwin
      muBar_ge := fun i _ _ _ _ hwin _ _ _ _ ↦ by rw [erratum3Problem_windows] at hwin; cases hwin
      muUnder_ge := fun i _ _ _ _ hwin _ _ _ _ ↦ by
        rw [erratum3Problem_windows] at hwin; cases hwin
      delta_ge_cont := fun i exog w hw hle hwin s₁ s₂ ↦ by
        cases hwin; fin_cases i <;> fin_cases s₁ <;> fin_cases s₂ <;> norm_num [a]
      delta_ge_disc := by
        have hdisc : discreteCustomers erratum3Problem = ∅ := by
          ext i; simp [mem_discreteCustomers_iff, erratum3Problem_windows]
        rw [hdisc, Finset.sum_empty]; norm_num }
  have hge4 : ∀ pt' : SeparationPoint erratum3Problem erratum3ParentRoutes
      erratum3Problem.exogWindows, 4 ≤ pt'.delta := by
    intro pt'
    have hc0 := ((mem_arrivalTimeSet_iff.mp (pt'.arrival_mem 0)).2.2 [0, 1]
      (by rw [erratum3ParentRoutes_zero]; exact List.mem_singleton_self _)).2.1
    have hc1 := ((mem_arrivalTimeSet_iff.mp (pt'.arrival_mem 1)).2.2 [1, 0]
      (by rw [erratum3ParentRoutes_one]; exact List.mem_singleton_self _)).2.1
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
      erratum3Problem_scenarios_travelTime_zero, erratum3Problem_scenarios_travelTime_one,
      erratum3Problem_scenarios_serviceTime, fin2Metric_some_some] at hc0 hc1
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h01, h10, ↓reduceIte] at hc0 hc1
    have hd0 := pt'.delta_ge_cont 0 ⟨(4, 20), by norm_num⟩ 1 (by norm_num)
      (by change (1 : ℝ) ≤ 20 - 4; norm_num) (erratum3Problem_windows 0) 1 0
    have hd1 := pt'.delta_ge_cont 1 ⟨(4, 20), by norm_num⟩ 1 (by norm_num)
      (by change (1 : ℝ) ≤ 20 - 4; norm_num) (erratum3Problem_windows 1) 0 1
    linarith
  have hopt_val : separationOptVal erratum3Problem erratum3ParentRoutes
      erratum3Problem.exogWindows = 4 :=
    le_antisymm (separationOptVal_le_of_point pt)
      (le_csInf ⟨4, pt, rfl⟩ fun _ ⟨pt', hEq⟩ ↦ hEq ▸ hge4 pt')
  refine ⟨pt, ⟨hopt_val.symm, fun i _ _ _ _ hwin ↦ (by
      rw [erratum3Problem_windows] at hwin; cases hwin), ?_⟩,
    rfl, fun s ↦ by fin_cases s <;> rfl, fun s ↦ by fin_cases s <;> rfl⟩
  have hcont : continuousCustomers erratum3Problem = Finset.univ := by
    ext i; simp [mem_continuousCustomers_iff, erratum3Problem_windows]
  have hcont_ne : (continuousCustomers erratum3Problem).Nonempty := ⟨0, by rw [hcont]; simp⟩
  have hdisc : discreteCustomers erratum3Problem = ∅ := by
    ext i; simp [mem_discreteCustomers_iff, erratum3Problem_windows]
  have hsup0 : Finset.univ.sup' Finset.univ_nonempty (fun s : Fin 2 ↦ a s 0) = 9 := by
    refine le_antisymm (Finset.sup'_le _ _ fun s _ ↦ by fin_cases s <;> norm_num [a])
      (le_trans (by norm_num [a]) (Finset.le_sup' (fun s : Fin 2 ↦ a s 0) (Finset.mem_univ 1)))
  have hinf0 : Finset.univ.inf' Finset.univ_nonempty (fun s : Fin 2 ↦ a s 0) = 4 := by
    refine le_antisymm (le_trans (Finset.inf'_le (fun s : Fin 2 ↦ a s 0) (Finset.mem_univ 0))
        (by norm_num [a])) (Finset.le_inf' _ _ fun s _ ↦ by fin_cases s <;> norm_num [a])
  have hsup1 : Finset.univ.sup' Finset.univ_nonempty (fun s : Fin 2 ↦ a s 1) = 10 := by
    refine le_antisymm (Finset.sup'_le _ _ fun s _ ↦ by fin_cases s <;> norm_num [a])
      (le_trans (by norm_num [a]) (Finset.le_sup' (fun s : Fin 2 ↦ a s 1) (Finset.mem_univ 0)))
  have hinf1 : Finset.univ.inf' Finset.univ_nonempty (fun s : Fin 2 ↦ a s 1) = 5 := by
    refine le_antisymm (le_trans (Finset.inf'_le (fun s : Fin 2 ↦ a s 1) (Finset.mem_univ 1))
        (by norm_num [a])) (Finset.le_inf' _ _ fun s _ ↦ by fin_cases s <;> norm_num [a])
  have hmax : maxContViolation erratum3Problem a = 4 := by
    rw [maxContViolation_def]; simp only [hcont_ne, ↓reduceDIte]
    refine le_antisymm (Finset.sup'_le hcont_ne _ fun i _ ↦ ?_) ?_
    · fin_cases i
      · change customerContViolation erratum3Problem a 0 ≤ 4
        rw [customerContViolation_def, erratum3Problem_windows, hsup0, hinf0]; norm_num
      · change customerContViolation erratum3Problem a 1 ≤ 4
        rw [customerContViolation_def, erratum3Problem_windows, hsup1, hinf1]; norm_num
    · have h0 : customerContViolation erratum3Problem a 0 = 4 := by
        rw [customerContViolation_def, erratum3Problem_windows, hsup0, hinf0]; norm_num
      have h0_mem : (0 : Fin 2) ∈ continuousCustomers erratum3Problem := by rw [hcont]; simp
      exact h0 ▸ Finset.le_sup' (customerContViolation erratum3Problem a) h0_mem
  change (4 : ℝ) = max (maxContViolation erratum3Problem a)
    (∑ i ∈ discreteCustomers erratum3Problem, (0 + 0))
  rw [hmax, hdisc, Finset.sum_empty]; norm_num

/-- Non-optimality of the heuristic modification via false fathoming (Section 4.4): there exists
a terminating three-step execution of `HeuristicBBStep erratum3Problem false` from
`bbInit erratum3Problem` in which Step 4 (`fathomByBound`) falsely prunes the child node covering
the unique global optimum (`optVal = 10`), yielding a feasible incumbent of strictly worse cost
`13 > 10`. -/
theorem heuristicBB_suboptimal_fathom_example :
    ∃ (cL : SearchNode (Fin 2)) (st : BBSearch (Fin 2)) (τSub : Fin 2 → NonemptyInterval ℝ),
      cL.Covers erratum3Problem erratum3OptWindow erratum3ChildRoutes ∧
      Relation.ReflTransGen (HeuristicBBStep erratum3Problem false)
        (bbInit erratum3Problem) st ∧
      st.queue = [] ∧ st.best = some τSub ∧
      (∃ RSub, erratum3Problem.IsFeasibleSolution τSub RSub) ∧
      erratum3Problem.optVal < st.ub := by
  obtain ⟨pt0, hopt0, hδ0, ha0, _⟩ := erratum3ParentRoutes_sep_eq_4
  have hsup0 : Finset.univ.sup' Finset.univ_nonempty (fun s : Fin 2 ↦ pt0.arrival s 0) = 9 := by
    refine le_antisymm (Finset.sup'_le _ _ fun s _ ↦ by rw [ha0 s]; fin_cases s <;> norm_num)
      (le_trans (by rw [ha0 1]; norm_num)
        (Finset.le_sup' (fun s : Fin 2 ↦ pt0.arrival s 0) (Finset.mem_univ 1)))
  have hinf0 : Finset.univ.inf' Finset.univ_nonempty (fun s : Fin 2 ↦ pt0.arrival s 0) = 4 := by
    refine le_antisymm (le_trans (Finset.inf'_le (fun s : Fin 2 ↦ pt0.arrival s 0)
        (Finset.mem_univ 0)) (by rw [ha0 0]; norm_num))
      (Finset.le_inf' _ _ fun s _ ↦ by rw [ha0 s]; fin_cases s <;> norm_num)
  have hmid0 : contBranchMidpoint pt0.arrival 0 = 13 / 2 := by
    rw [contBranchMidpoint_def, hsup0, hinf0]; norm_num
  have hL_bd : ((SearchNode.root erratum3Problem).windows 0).fst ≤
      contBranchMidpoint pt0.arrival 0 + 1 / 2 := by
    rw [hmid0]; change (4 : ℝ) ≤ 13 / 2 + 1 / 2; norm_num
  have hR_bd : contBranchMidpoint pt0.arrival 0 - 1 / 2 ≤
      ((SearchNode.root erratum3Problem).windows 0).snd := by
    rw [hmid0]; change (13 : ℝ) / 2 - 1 / 2 ≤ 20; norm_num
  let cL := contBranchLeft (SearchNode.root erratum3Problem) 0 (contBranchMidpoint pt0.arrival 0) 1
    hL_bd
  let cR := contBranchRight (SearchNode.root erratum3Problem) 0 (contBranchMidpoint pt0.arrival 0) 1
    hR_bd
  have hcont : continuousCustomers erratum3Problem = Finset.univ := by
    ext i; simp [mem_continuousCustomers_iff, erratum3Problem_windows]
  have hcont_ne : (continuousCustomers erratum3Problem).Nonempty := ⟨0, by rw [hcont]; simp⟩
  have hdisc_empty : discreteCustomers erratum3Problem = ∅ := by
    ext i; simp [mem_discreteCustomers_iff, erratum3Problem_windows]
  have hbp : BranchPair erratum3Problem false (SearchNode.root erratum3Problem)
      erratum3ParentRoutes pt0 cL cR :=
    BranchPair.cont (fun h ↦ by cases h)
      (by rw [hdisc_empty, Finset.sum_empty, hδ0]; norm_num)
      0 ⟨(4, 20), by norm_num⟩ 1 (by norm_num) (by change (1 : ℝ) ≤ 20 - 4; norm_num)
      (erratum3Problem_windows 0) (by rw [hδ0, hsup0, hinf0]; norm_num) hL_bd hR_bd
  have hstep1 : HeuristicBBStep erratum3Problem false (bbInit erratum3Problem)
      ⟨[cL, cR], ⊤, none⟩ :=
    HeuristicBBStep.branch (l₁ := []) (l₂ := []) erratum3ParentRoutes
      (fun s ↦ mem_feasibleRouteSetsFP_iff.mpr
        ⟨(erratum3_parent_properties.1 s).1, satisfiesForbiddenPaths_nil _ _⟩)
      (EReal.coe_lt_top _) pt0 hopt0 (by rw [hδ0]; norm_num) hbp
  have h6_cR0 : (6 : ℝ) ∈ cR.windows 0 := by
    simp only [cR, contBranchRight_windows, updateWindow_same, hmid0]
    exact NonemptyInterval.mem_def.mpr
      (by simp only [SearchNode.root_windows, erratum3Problem_exogWindows]; norm_num)
  have h4_cR1 : (4 : ℝ) ∈ cR.windows 1 := by
    simp only [cR, contBranchRight_windows, updateWindow_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]
    exact NonemptyInterval.mem_def.mpr
      (by simp only [SearchNode.root_windows, erratum3Problem_exogWindows]; norm_num)
  have hsplit_cR : ∀ s : Fin 2, heuristicSplitRoutes s ∈
      feasibleRouteSetsFP (erratum3Problem.scenarios s) cR.windows cR.forbidden := fun s ↦
    mem_feasibleRouteSetsFP_iff.mpr
      ⟨mem_feasibleRouteSets_iff.mpr ⟨heuristicSplitRoutes_isRouteSetFor s,
        fun | (0 : Fin 2) => 6 | (1 : Fin 2) => 4,
        heuristicSplitRoutes_arrival_mem s (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          h6_cR0 h4_cR1⟩, satisfiesForbiddenPaths_nil _ _⟩
  let aR : Fin 2 → Fin 2 → ℝ := fun _ ↦ fun | (0 : Fin 2) => 6 | (1 : Fin 2) => 4
  let ptR : SeparationPoint erratum3Problem heuristicSplitRoutes cR.windows :=
    { delta := 0
      arrival := aR
      muBar := fun _ ↦ 0
      muUnder := fun _ ↦ 0
      zBin := fun _ _ ↦ 0
      delta_nonneg := le_rfl
      arrival_mem := fun s ↦ heuristicSplitRoutes_arrival_mem s (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) h6_cR0 h4_cR1
      muBar_nonneg := fun _ _ ↦ le_rfl
      muUnder_nonneg := fun _ _ ↦ le_rfl
      zBin_binary := fun i _ _ _ _ hwin _ _ ↦ by rw [erratum3Problem_windows] at hwin; cases hwin
      zBin_sum_eq_one := fun i _ _ _ _ hwin ↦ by rw [erratum3Problem_windows] at hwin; cases hwin
      muBar_ge := fun i _ _ _ _ hwin _ _ _ _ ↦ by rw [erratum3Problem_windows] at hwin; cases hwin
      muUnder_ge := fun i _ _ _ _ hwin _ _ _ _ ↦ by
        rw [erratum3Problem_windows] at hwin; cases hwin
      delta_ge_cont := fun i exog w hw hle hwin s₁ s₂ ↦ by
        cases hwin; fin_cases i <;> norm_num [aR]
      delta_ge_disc := by rw [hdisc_empty, Finset.sum_empty] }
  have hoptR : IsTightOptimal ptR := by
    have hval0 : separationOptVal erratum3Problem heuristicSplitRoutes cR.windows = 0 :=
      le_antisymm (separationOptVal_le_of_point ptR)
        (separationOptVal_nonneg erratum3Problem heuristicSplitRoutes cR.windows)
    refine ⟨hval0.symm, fun i _ _ _ _ hwin ↦ (by
      rw [erratum3Problem_windows] at hwin; cases hwin), ?_⟩
    have hmax0 : maxContViolation erratum3Problem aR = 0 := by
      refine le_antisymm ?_ (maxContViolation_nonneg erratum3Problem aR)
      rw [maxContViolation_def]; simp only [hcont_ne, ↓reduceDIte]
      refine Finset.sup'_le hcont_ne _ fun i _ ↦ ?_
      have hsup : Finset.univ.sup' Finset.univ_nonempty (fun s : Fin 2 ↦ aR s i) = aR 0 i :=
        le_antisymm (Finset.sup'_le _ _ fun s _ ↦ by rfl)
          (Finset.le_sup' (fun s : Fin 2 ↦ aR s i) (Finset.mem_univ 0))
      have hinf : Finset.univ.inf' Finset.univ_nonempty (fun s : Fin 2 ↦ aR s i) = aR 0 i :=
        le_antisymm (Finset.inf'_le (fun s : Fin 2 ↦ aR s i) (Finset.mem_univ 0))
          (Finset.le_inf' _ _ fun s _ ↦ by rfl)
      fin_cases i <;>
        (rw [customerContViolation_def, erratum3Problem_windows, hsup, hinf]; norm_num [aR])
    change (0 : ℝ) = max (maxContViolation erratum3Problem aR)
      (∑ i ∈ discreteCustomers erratum3Problem, (0 + 0))
    rw [hmax0, hdisc_empty, Finset.sum_empty]; norm_num
  let τSub := @assignedTimeWindow _ _ _ erratum3Problem erratum3Problem.nonempty_scenarios aR
  have hstep2 : HeuristicBBStep erratum3Problem false ⟨[cL, cR], ⊤, none⟩
      ⟨[cL], (expectedRoutingCost erratum3Problem heuristicSplitRoutes : EReal), some τSub⟩ :=
    HeuristicBBStep.incumbentUpdate (l₁ := [cL]) (l₂ := []) heuristicSplitRoutes hsplit_cR
      (EReal.coe_lt_top _) ptR hoptR le_rfl
  have hsplit_cL : ∀ s : Fin 2, heuristicSplitRoutes s ∈
      feasibleRouteSetsFP (erratum3Problem.scenarios s) cL.windows cL.forbidden := fun s ↦
    mem_feasibleRouteSetsFP_iff.mpr
      ⟨mem_feasibleRouteSets_iff.mpr ⟨heuristicSplitRoutes_isRouteSetFor s,
        fun | (0 : Fin 2) => 4 | (1 : Fin 2) => 4,
        heuristicSplitRoutes_arrival_mem s (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by simp only [cL, contBranchLeft_windows, updateWindow_same, hmid0]
              exact NonemptyInterval.mem_def.mpr
                (by simp only [SearchNode.root_windows, erratum3Problem_exogWindows]; norm_num))
          (by simp only [cL, contBranchLeft_windows,
                updateWindow_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]
              exact NonemptyInterval.mem_def.mpr
                (by simp only [SearchNode.root_windows, erratum3Problem_exogWindows]; norm_num))⟩,
       satisfiesForbiddenPaths_nil _ _⟩
  let stFinal : BBSearch (Fin 2) :=
    ⟨[], (expectedRoutingCost erratum3Problem heuristicSplitRoutes : EReal), some τSub⟩
  have hstep3 : HeuristicBBStep erratum3Problem false
      ⟨[cL], (expectedRoutingCost erratum3Problem heuristicSplitRoutes : EReal), some τSub⟩
      stFinal :=
    HeuristicBBStep.fathomByBound (l₁ := []) (l₂ := []) heuristicSplitRoutes hsplit_cL le_rfl
  have hreach : Relation.ReflTransGen (HeuristicBBStep erratum3Problem false)
      (bbInit erratum3Problem) stFinal :=
    Relation.ReflTransGen.head hstep1
      (Relation.ReflTransGen.head hstep2 (Relation.ReflTransGen.single hstep3))
  have hcL_cov : cL.Covers erratum3Problem erratum3OptWindow erratum3ChildRoutes := by
    have hsol := erratum3_child_global_opt.1
    have hle : erratum3OptWindow ≤ cL.windows := fun i ↦ by
      fin_cases i
      · change erratum3OptWindow 0 ≤ cL.windows 0
        simp only [cL, contBranchLeft_windows, updateWindow_same, hmid0, erratum3OptWindow_zero]
        exact NonemptyInterval.le_def.mpr
          (by simp only [SearchNode.root_windows, erratum3Problem_exogWindows]; norm_num)
      · change erratum3OptWindow 1 ≤ cL.windows 1
        simp only [cL, contBranchLeft_windows, updateWindow_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]
        exact erratum3Problem.le_exogWindows_of_feasible hsol.1 1
    choose a ha using fun s : Fin 2 ↦ (mem_feasibleRouteSets_iff.mp (hsol.2 s)).2
    exact ⟨fun _ ↦ satisfiesForbiddenPaths_nil _ _, a,
      fun s ↦ arrivalTimeSet_mono _ _ hle (ha s),
      fun s i ↦ (mem_arrivalTimeSet_iff.mp (ha s)).2.1 i⟩
  obtain ⟨⟨RSub, hsolSub, _⟩, _⟩ := heuristicBB_feasible_and_upperBound hreach rfl
  refine ⟨cL, stFinal, τSub, hcL_cov, hreach, rfl, rfl, ⟨RSub, hsolSub⟩, ?_⟩
  rw [erratum3_child_global_opt.2.2.1]
  change ((10 : ℝ) : EReal) < (expectedRoutingCost erratum3Problem heuristicSplitRoutes : EReal)
  rw [heuristicSplitRoutes_cost, EReal.coe_lt_coe_iff]
  norm_num

end SuboptimalFathomExample

end Papers.arxiv_1806_03220
