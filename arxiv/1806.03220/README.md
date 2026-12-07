# Lean 4 Formalization of `arXiv:1806.03220v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, and illustrative examples in Subramanyam, Wang, and Gounaris (2018), *A Scenario Decomposition Algorithm for Strategic Time Window Assignment Vehicle Routing Problems* (`arXiv:1806.03220v2`).

## Formalization Notes

The notes below record three localized statement discrepancies identified in the compiled LaTeX source `paper.tex` of:

> Anirudh Subramanyam, Akang Wang, and Chrysanthos E. Gounaris,
> *A Scenario Decomposition Algorithm for Strategic Time Window Assignment Vehicle Routing Problems*,
> `arXiv:1806.03220v2` (submitted 2018-06-08, revised 2018-10-09), *Transportation Research Part B: Methodological* 117:296–317, 2018, DOI `10.1016/j.trb.2018.09.008`.

For each item, the formalization proves a compiling counterexample on a concrete TWAVRP instance satisfying all standing assumptions of the paper (complete digraph, symmetric metric costs and travel times, nonnegative demands/service times, positive probabilities summing to 1, non-dominated strictly ordered discrete windows) and proves the corresponding amended theorem under standard Lean axioms.

---

### 1. Parent-to-Child VRPTW Transfer Count under Non-Overlapping Discrete Branching

- **Source location**: `paper.tex`, lines 375–378 (Section 4.1, *Overview of Exact Algorithm*).
- **Source statement**: After branching in Step 6, the text remarks that *"at most $S$ (out of a total of $2S$) VRPTW subproblems have to be solved across the two children nodes"*, arguing that any optimal arrival-time vector for a scenario $s$ cannot simultaneously violate both disjuncts of the applied branching disjunction (Eq. (5a) or Eq. (5b)).
- **Note**: The argument holds whenever the two disjunct intervals cover the full real line — namely for continuous branching Step 6a (`a_i ≤ β + w_i/2` or `a_i ≥ β - w_i/2`), for path branching Step 6'c, and for discrete branching Step 6b when the two adjacent candidate windows overlap (`y̲_{i,b⋆+1} ≤ ȳ_{i,b⋆}`). However, in discrete branching Step 6b (`paper.tex:342–347`), if two adjacent non-dominated candidate windows `[y̲_{i,b⋆}, ȳ_{i,b⋆}]` and `[y̲_{i,b⋆+1}, ȳ_{i,b⋆+1}]` are strictly disjoint (`ȳ_{i,b⋆} < y̲_{i,b⋆+1}`), then an arrival time `a_{si}` can lie strictly inside the gap `(ȳ_{i,b⋆}, y̲_{i,b⋆+1})`, violating **both** child bounds simultaneously in every scenario. In that situation, the parent-optimal route set can become infeasible in both children for all `|S|` scenarios, requiring `2|S|` child VRPTW solves instead of at most `|S|`.
- **Verified counterexample** (`Papers/arxiv_1806_03220/BranchTransfer.lean`):
  - `erratum1Problem`: 3-customer, 2-scenario TWAVRP instance with symmetric metric distances/costs (`erratum1Dist_isMetric`), uniform probabilities `1/2`, discrete customer `0` with disjoint candidate windows `[8, 10]` and `[14, 16]`, and continuous customers `1, 2`.
  - `erratum1RootRoutes_unique_opt`: in both scenarios, `[[1, 0, 2]]` is the unique optimal root VRPTW route set (`cost = 16`), and every feasible arrival vector forces `a_0 ∈ [11, 13] ⊂ (10, 14)`.
  - `erratum1_separation_and_step6b`: verifies the exact tight-optimal separation solution (`δ = 1`) and that Step 6b selects `b⋆ = 0`, producing `erratum1LeftChild` (`[8, 10]`) and `erratum1RightChild` (`[14, 16]`).
  - `erratum1_all_2S_children_infeasible`: proves `erratum1RootRoutes s` is infeasible in **both** children for **both** scenarios `s : Fin 2`, so `(childResolvesNeeded ...).card = 2 * |S| = 4 > 2 = |S|`.
  - `erratum1_children_vrptwOptVal_eq_24` and `erratum1Problem_optVal_eq_24`: confirm that the instance is TWAVRP-feasible with `optVal = 24` and that all four child VRPTW optimal values strictly increase from `16` to `24`.
- **Amended theorems** (`Papers/arxiv_1806_03220/BranchTransfer.lean`):
  - `parent_route_optimal_in_child_of_feasible`: parent optimality transfers whenever a scenario's parent-optimal route set remains child-feasible.
  - `contBranch_card_resolves_le`: at most `|S|` child VRPTW solves are needed after Step 6a continuous branching.
  - `discBranch_overlapping_card_resolves_le`: at most `|S|` child VRPTW solves are needed after Step 6b discrete branching under the overlap hypothesis `y̲_{i,b⋆+1} ≤ ȳ_{i,b⋆}`.
  - `pathBranch_card_resolves_le`: at most `|S|` child VRPTW solves are needed after Step 6'c path branching.

---

### 2. Earliest-Arrival Recursion for Template Upper Bounding Omits Service Times and `l = 0`

- **Source location**: `paper.tex`, line 519 (Section 4.3, *Generating Upper Bounds*, Step 1).
- **Source statement**: To initialize minimum-waiting-time arrival times $\bm{a} \in \mathcal{X}(\mathbf{R}, [e, \ell]; \theta)$, the text defines
  $$a_{R_{k,0}} = e_0, \qquad a_{R_{k,l+1}} = \max\{e_{R_{k,l+1}},\, a_{R_{k,l}} + t_{R_{k,l}, R_{k,l+1}}\} \quad \forall l \in \{1, \dots, n_k - 1\}.$$
- **Note**: Two details are omitted from the displayed recursion compared with the route arrival constraints in Eq. (2) (Section 3.1, `paper.tex:195–204`): (i) the customer service time $+ u_{R_{k,l}}$ on the transition from customer $R_{k,l}$ to $R_{k,l+1}$, and (ii) the index $l = 0$ defining $a_{R_{k,1}} = \max\{e_{R_{k,1}},\, e_0 + t_{0, R_{k,1}}\}$. Whenever a non-final customer on a route has positive service time $u_{R_{k,l}} > 0$ and the successor's earliest start time $e_{R_{k,l+1}}$ does not absorb the service duration, the displayed recursion produces an arrival vector outside $\mathcal{X}(\mathbf{R}, [e, \ell]; \theta)$.
- **Verified counterexample** (`Papers/arxiv_1806_03220/UpperBoundsAndWarmStart.lean`):
  - `erratum2Network`: 2-customer complete-graph network with symmetric metric travel times (`erratum2Network_isMetric`) and service time `u_0 = 2`.
  - `erratum2_route_feasible`: proves route `[0, 1]` has a feasible arrival-time vector in `arrivalTimeSet`.
  - `erratum2_printed_recursion_infeasible`: proves that `printedEarliestArrival` (omitting `+ u_{R_{k,l}}`) does not lie in `arrivalTimeSet`.
- **Amended theorems** (`Papers/arxiv_1806_03220/UpperBoundsAndWarmStart.lean`):
  - `earliestArrival`: recursive definition starting from `a_{R_{k,1}} = max(e_{R_{k,1}}, e_0 + t_{0, R_{k,1}})` and advancing by `a_{R_{k,l+1}} = max(e_{R_{k,l+1}}, a_{R_{k,l}} + u_{R_{k,l}} + t_{R_{k,l}, R_{k,l+1}})`.
  - `earliestArrival_le_of_mem`, `earliestArrival_mem_arrivalTimeSet`, `earliestArrival_min_waitingTime`: prove that `earliestArrival` is componentwise minimal over `arrivalTimeSet`, belongs to `arrivalTimeSet` whenever the route set is feasible, and minimizes cumulative waiting time.
  - `template_upperBound_valid`: verifies validity of the complete Section 4.3 template upper-bounding procedure using the repaired arrival times.

---

### 3. Warm-Starting Child VRPTW Cutoff Upper Bounds Omit Scenario Probabilities

- **Source location**: `paper.tex`, lines 625 and 646 (Section 5.2, *Warm Starting*, Step 1 and the following unnumbered display).
- **Source statement**: When warm starting the child node's scenario-$s$ VRPTW subproblem, the text initializes the cutoff upper bound $ub_s^h$ as
  $$ub_s^h \gets UB - \sum_{s' \in \mathcal{S} \setminus \{s\}} c(\mathbf{R}_{s'}) \qquad (\text{parallel, line 625})$$
  and
  $$ub_s^h \gets UB - \sum_{s' < s} c(\mathbf{R}_{s'}^h) - \sum_{s' > s} c(\mathbf{R}_{s'}) \qquad (\text{serial, line 646}).$$
- **Note**: In the TWAVRP objective (Eqs. (3)–(4), Section 3.2), $UB$ is an expected routing cost $\sum_{s' \in \mathcal{S}} p_{s'} c(\mathbf{R}_{s'})$, whereas the subtracted terms omit the scenario probabilities $p_{s'}$ and the division by $p_s$. Consequently, for $|\mathcal{S}| \ge 2$, the unweighted differences can lie strictly below the true child VRPTW optimal value $c(\mathbf{R}_s^h)$ of a strictly improving global optimum, causing a child node containing the global optimum to be pruned prematurely.
- **Verified counterexample** (`Papers/arxiv_1806_03220/UpperBoundsAndWarmStart.lean`):
  - `erratum3Problem`: 2-customer, 2-scenario (`p_0 = p_1 = 1/2`) complete-graph TWAVRP instance with symmetric metric costs and travel times (`erratum3Problem_isMetric`).
  - `erratum3_incumbent_feasible`: establishes a feasible incumbent with `UB = 11`.
  - `erratum3_parent_properties`: establishes parent VRPTW optimal route sets with `c(R_0) = 8` and `c(R_1) = 12`.
  - `erratum3_child_global_opt`: establishes a child node covering the unique global TWAVRP optimum of expected cost `10 < 11`, with child scenario optimal costs `c(R_0^h) = 8` and `c(R_1^h) = 12`.
  - `erratum3_printedParallelCutoff_prunes_opt`: shows `printedParallelCutoff` evaluates to `-1 < 8` in scenario `0` and `3 < 12` in scenario `1`.
  - `erratum3_printedSerialCutoff_prunes_opt`: shows `printedSerialCutoff` evaluates to `3 < 12` in scenario `1` even after solving scenario `0` exactly.
- **Amended theorems** (`Papers/arxiv_1806_03220/UpperBoundsAndWarmStart.lean`):
  - `repairedParallelCutoff`: `(UB - ∑_{s' ≠ s} p_{s'} c(R_{s'})) / p_s`.
  - `repairedSerialCutoff`: `(UB - ∑_{s' < s} p_{s'} c(R_{s'}^h) - ∑_{s' > s} p_{s'} c(R_{s'})) / p_s`.
  - `repairedParallelCutoff_valid_fathom`, `repairedSerialCutoff_valid_fathom`: whenever `repairedParallelCutoff ≤ c(R_s^h)` or `repairedSerialCutoff ≤ c(R_s^h)`, the child node's expected cost is at least `UB`, so fathoming is sound.
  - `repairedParallelCutoff_strict_lt_of_improving`, `repairedSerialCutoff_strict_lt_of_improving`: any child solution strictly improving upon `UB` has scenario-$s$ cost strictly below both repaired cutoffs.
  - `repairedSerialCutoff_le_parallel`: the serial bound dominates (is at least as tight as) the parallel bound.
  - `warmStart_localSearch_update_valid`: Step 3 local-search incumbent updates (`min ub_s^h c(R')`) preserve valid upper bounds on `vrptwfpOptVal`.

## Source & Attribution

- **Title**: *A Scenario Decomposition Algorithm for Strategic Time Window Assignment Vehicle Routing Problems*
- **Author(s)**: Anirudh Subramanyam, Akang Wang, Chrysanthos E. Gounaris
- **Copyright**: Copyright © 2018 Anirudh Subramanyam, Akang Wang, Chrysanthos E. Gounaris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1806.03220 (`arXiv:1806.03220v2`, submitted 2018-06-08, revised 2018-10-09); DOI: https://doi.org/10.1016/j.trb.2018.09.008; *Transportation Research Part B: Methodological*, 117:296–317, 2018
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live inside `namespace Papers.arxiv_1806_03220` under `Papers/arxiv_1806_03220/`.
- **Mathematical scope**: Covers all formalizable definitions, formulations, equivalences, valid disjunctions, separation subproblems, exact and heuristic branch-and-bound convergence and optimality theorems, parent-to-child route transfer bounds, upper-bounding and warm-starting validity theorems, set-partitioning/tournament/non-elementary/route-enumeration theory, and the paper's illustrative instance (Sections 1–5, Figures 3, 4, 6, and 7; Section 2 is a narrative literature review). Section 6 (*Computational Results*) reports empirical C++/CPLEX computational benchmarks and Section 7 (*Conclusions*) summarizes the paper; both are outside the theorem scope.
- **Statement notes**: Three localized statement discrepancies identified during formalization (`paper.tex:375–378`, `paper.tex:519`, and `paper.tex:625, 646`) are documented together with verified counterexamples and amended theorems in `## Formalization Notes`.

## Module Overview

| Module | Paper correspondence | Key formalized results |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_1806_03220/Defs.lean) | Sec. 3 (Eqs. (1)–(4), `VRPTW`) | `RoutingNetwork`, `TimeWindowSet`, `TwavrpProblem`, `arrivalTimeSet`, `feasibleRouteSets`, `vrptwOptVal`, `finite_feasibleRouteSets`, `exists_optimal_routeSet`, `TwavrpProblem.optVal`, `TwavrpProblem.conceptualOptVal`. |
| [`Formulation.lean`](Papers/arxiv_1806_03220/Formulation.lean) | Secs. 1, 3–4 (Footnotes 1–2, Eqs. (3)–(4), ConVRP) | Discrete dominance preprocessing (`removeDominated`, `TwavrpProblem.rawOptVal_eq_optVal`), exogenous-window clipping (`exists_clipped_feasible_iff_exog_inter`), conceptual vs. joint TWAVRP equivalence (`TwavrpProblem.conceptualOptVal_eq_optVal`, `exists_optimal_solution_of_feasible`), and continuous TWAVRP ↔ arrival-time ConVRP equivalence (`TwavrpProblem.optVal_eq_convrpOptVal`). |
| [`TimeWindowDisjunctions.lean`](Papers/arxiv_1806_03220/TimeWindowDisjunctions.lean) | Sec. 4.1 (Eqs. (5a)–(5b), (6), (7)) | Necessity and sufficiency of time-window disjunctions (`satisfiesTimeWindowDisjunctions_of_feasible`, `assignedTimeWindow_feasible_of_disjunctions`), compactness of `arrivalTimeSet` (`isCompact_arrivalTimeSet`), separation MILP tight-optimal attainment (`exists_tightOptimal_separationPoint`), exact separation (`separationOptVal_le_zero_iff`), and uniform minimum positive violation (`exists_pos_min_separationOptVal`). |
| [`PathDisjunctions.lean`](Papers/arxiv_1806_03220/PathDisjunctions.lean) | Sec. 4.2 (Eq. (8), `VRPTWFP`, Fig. 6, Step 6'c) | Sub-path uniqueness (`unique_pathBetween_of_routeSet`), necessity of path disjunctions (`satisfiesPathDisjunctions_of_feasible`), Figure 6 counterexample to sufficiency (`pathCounterexampleProblem`), `VRPTWFP` (`feasibleRouteSetsFP`, `vrptwfpOptVal`), path separation (`violatingPairs`, `violatingPairCount`, `minViolatingSum`), and Step 6'c validity and cut-off (`step6c_valid`, `step6c_cuts_off_parent`). |
| [`BranchAndBound.lean`](Papers/arxiv_1806_03220/BranchAndBound.lean) | Secs. 4.1–4.2 (Steps 1–6 & 1'–6') | `SearchNode`, continuous/discrete/path branching children (`contBranch*`, `discBranch*`, `pathBranchNode*`), `BranchPair`, `BBSearch`, `BBInvariant`, `BBStep`, well-foundedness of the branch tree (`wf_nodeBranchChild`), exact optimality (`bb_exact_optimality`), finite termination under arbitrary node selection (`bb_no_infinite_execution`), and combined convergence (`bb_terminates_and_optimal`). |
| [`BranchTransfer.lean`](Papers/arxiv_1806_03220/BranchTransfer.lean) | Sec. 4.1 (`paper.tex:375–380`) | Parent-to-child route optimality transfer (`parent_route_optimal_in_child_of_feasible`), `≤ |S|` child-resolve bounds for continuous branching (`contBranch_card_resolves_le`), overlapping discrete branching (`discBranch_overlapping_card_resolves_le`), and path branching (`pathBranch_card_resolves_le`), plus the non-overlapping discrete counterexample (`erratum1_all_2S_children_infeasible`, `erratum1_children_vrptwOptVal_eq_24`). |
| [`HeuristicMode.lean`](Papers/arxiv_1806_03220/HeuristicMode.lean) | Sec. 4.4 | Heuristic VRPTW substitution (`HeuristicBBStep`, `HeuristicBBInvariant`), feasibility and valid upper-bound guarantee (`heuristicBB_feasible_and_upperBound`), finite termination (`heuristicBB_no_infinite_execution`), and an explicit three-step suboptimal fathoming execution (`heuristicBB_suboptimal_fathom_example`). |
| [`UpperBoundsAndWarmStart.lean`](Papers/arxiv_1806_03220/UpperBoundsAndWarmStart.lean) | Sec. 4.3 & Sec. 5.2 | Earliest-arrival recursion counterexample (`erratum2_printed_recursion_infeasible`) and repaired service-time recursion (`earliestArrival_le_of_mem`, `earliestArrival_mem_arrivalTimeSet`, `earliestArrival_min_waitingTime`), template upper bound validity (`template_upperBound_valid`), column filtering (`filterFeasibleColumns`), printed warm-start cutoff counterexamples (`erratum3_printedParallelCutoff_prunes_opt`, `erratum3_printedSerialCutoff_prunes_opt`), and repaired probability-weighted cutoffs (`repairedParallelCutoff_valid_fathom`, `repairedSerialCutoff_valid_fathom`, `repairedSerialCutoff_le_parallel`). |
| [`SetPartitioning.lean`](Papers/arxiv_1806_03220/SetPartitioning.lean) | Sec. 5.1 (Eq. (9), tournament cuts, `ng`-routes, route enumeration) | Arc reduction from forbidden paths, set-partitioning formulation (`SetPartitioningFeasible`, `spOptVal`) in standard and tournament forms, exact equivalence with `VRPTWFP`, strict LP dominance of tournament inequalities, `ng`-route relaxation, and Baldacci–Christofides–Mingozzi reduced-cost route enumeration (`routeEnumeration_contains_all_optimal`, `reducedSetPartitioning_preserves_optVal`). |
| [`IllustrativeExample.lean`](Papers/arxiv_1806_03220/IllustrativeExample.lean) | Secs. 4.1–4.2 (Figs. 3, 4, 7; `paper.tex:389`) | Full metric verification of the paper's 4-customer, 2-scenario example (`exampleProblem`, `exampleDist_triangle`), root VRPTW optima `26` and `25` (average `25.5`), exact global optimum `26` (`exampleProblem_optVal_eq_26`), Figure 7 path-branching cut-off, and the waiting-time non-cut-off phenomenon when customer 2's window is widened to `[0, 21]` (`exampleWidened_rightChild_keeps_rootRoutes`). |
