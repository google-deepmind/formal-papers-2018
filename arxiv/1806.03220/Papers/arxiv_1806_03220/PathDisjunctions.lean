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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Papers.arxiv_1806_03220.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Infix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Path-Based Disjunctions, Counterexample to Sufficiency, and VRPTWFP

This module formalizes Section 4.2 of Subramanyam, Wang, and Gounaris (`arXiv:1806.03220v2`,
*Transportation Research Part B: Methodological* 117:296–317, 2018) under standard Lean axioms:
simple open directed customer paths, travel times, and route-set containment; necessity of the
path-based disjunctions Eq. (8); the 4-customer, 2-scenario Figure 6 counterexample to
sufficiency; the forbidden-path subproblem `VRPTWFP(τ, F; θ)`; exact separation via
`(S_{ij}, d_{ij}^s, ν_{ij}, Δ_{ij})`; and the validity and parent-cutoff guarantees of Step 6'c.

## Main declarations

- `IsSimplePath`, `IsPathBetween`, `pathTravelTime`, `RouteContainsPath`, `RouteSetContainsPath`,
  `arrival_sub_ge_pathTravelTime`, `unique_pathBetween_of_routeSet`.
- `SatisfiesPathDisjunctions`, `satisfiesPathDisjunctions_of_feasible`.
- `pathCounterexampleProblem`, `pathCounterexampleRoutes`, and the four Figure 6 theorems.
- `ForbiddenPath`, `SatisfiesForbiddenPaths`, `feasibleRouteSetsFP`, `vrptwfpOptVal`.
- `HasPathBetween`, `scenariosWithPath`, `scenarioPathTime`, `violatingPairs`,
  `violatingPairCount`, `minViolatingSum`,
  `satisfiesPathDisjunctions_iff_violatingPairCount_eq_zero`.
- `pathBranchLeft`, `pathBranchRight`, `step6cThresholds`, `step6c_valid`,
  `step6c_cuts_off_parent`.

## Source correspondence

- `paper.tex` (Section 4.2, Eq. (8), Figure 6, `VRPTWFP`, Step 6'c).
- `tikz/path_counterexample.tikz.tex`.
-/

@[expose] public section

namespace Papers.arxiv_1806_03220

/-! ### Simple Open Directed Paths, Travel Time, and Containment -/

/-- An open simple directed customer path `(v_1, ..., v_p)` in `θ.graph`, with `p ≥ 2`, distinct
vertices, and every consecutive pair `(some v_k, some v_{k+1})` an arc of `θ.graph`. -/
def IsSimplePath {C : Type*} (θ : RoutingNetwork C) (π : List C) : Prop :=
  2 ≤ π.length ∧ π.Nodup ∧ π.IsChain (fun u v ↦ θ.graph.Adj (some u) (some v))

/-- Predicate asserting that `π` is a simple open directed path from customer `i` to customer `j`
in `θ.graph`. -/
def IsPathBetween {C : Type*} (θ : RoutingNetwork C) (i j : C) (π : List C) : Prop :=
  IsSimplePath θ π ∧ π.head? = some i ∧ π.getLast? = some j

theorem IsPathBetween.ne {C : Type*} {θ : RoutingNetwork C} {i j : C} {π : List C}
    (hπ : IsPathBetween θ i j π) : i ≠ j := by
  rcases hπ with ⟨⟨hlen, hnodup, _⟩, hhead, hlast⟩
  match π with
  | [] | [_] => simp at hlen
  | u :: v :: rest =>
    simp only [List.head?_cons, List.getLast?_cons_cons, Option.some.injEq] at hhead hlast
    intro hij
    apply (List.nodup_cons.mp hnodup).1
    rw [hhead, hij]
    exact List.mem_of_getLast? hlast

/-- Travel time `t(π) = ∑_{k=1}^{p-1} (t_{v_k, v_{k+1}} + u_{v_k})` along a directed customer path
`π = (v_1, ..., v_p)`, excluding any waiting time at intermediate vertices. -/
def pathTravelTime {C : Type*} (θ : RoutingNetwork C) : List C → ℝ
  | [] | [_] => 0
  | u :: v :: rest =>
      (θ.travelTime (some u) (some v) + θ.serviceTime u) + pathTravelTime θ (v :: rest)

@[simp] theorem pathTravelTime_nil {C : Type*} (θ : RoutingNetwork C) :
    pathTravelTime θ [] = 0 := rfl

@[simp] theorem pathTravelTime_singleton {C : Type*} (θ : RoutingNetwork C) (u : C) :
    pathTravelTime θ [u] = 0 := rfl

@[simp] theorem pathTravelTime_cons_cons {C : Type*} (θ : RoutingNetwork C) (u v : C)
    (rest : List C) : pathTravelTime θ (u :: v :: rest) =
      (θ.travelTime (some u) (some v) + θ.serviceTime u) + pathTravelTime θ (v :: rest) := rfl

theorem pathTravelTime_nonneg {C : Type*} (θ : RoutingNetwork C) :
    ∀ π : List C, 0 ≤ pathTravelTime θ π
  | [] | [_] => le_rfl
  | u :: v :: rest =>
      add_nonneg (add_nonneg (θ.travelTime_nonneg (some u) (some v)) (θ.serviceTime_nonneg u))
        (pathTravelTime_nonneg θ (v :: rest))

/-- Predicate asserting that vehicle route `r` contains `π` as a contiguous sub-path. -/
def RouteContainsPath {C : Type*} (r π : List C) : Prop := π <:+: r

/-- Predicate asserting that some route in the route set `R` contains `π` as a contiguous
sub-path. -/
def RouteSetContainsPath {C : Type*} (R : List (List C)) (π : List C) : Prop :=
  ∃ r ∈ R, RouteContainsPath r π

private theorem isChain_of_infix {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (hchain : l₂.IsChain R) (hinf : l₁ <:+: l₂) : l₁.IsChain R := by
  rcases hinf with ⟨s, t, rfl⟩
  exact (List.isChain_append.mp (List.isChain_append.mp hchain).1).2.1

private theorem pathTravelTime_le_sub_of_chain {C : Type*} {θ : RoutingNetwork C} {a : C → ℝ} :
    ∀ {π : List C} {i j : C},
      π.IsChain (fun u v ↦ a u + θ.travelTime (some u) (some v) + θ.serviceTime u ≤ a v) →
      π.head? = some i → π.getLast? = some j → pathTravelTime θ π ≤ a j - a i
  | [], _, _, _, hhead, _ => by simp at hhead
  | [u], i, j, _, hhead, hlast => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
    subst hhead; subst hlast; simp
  | u :: v :: rest, i, j, hchain, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rw [List.isChain_cons_cons] at hchain
    have hih := pathTravelTime_le_sub_of_chain hchain.2 rfl (by simpa using hlast)
    rw [pathTravelTime_cons_cons]; linarith [hchain.1]

/-- For any feasible arrival-time vector `a ∈ X(R, τ; θ)` and any simple `i`–`j` path `π`
contained in `R`, the arrival-time difference `a j - a i` is at least `pathTravelTime θ π`. -/
theorem arrival_sub_ge_pathTravelTime {C : Type*} {θ : RoutingNetwork C}
    {R : List (List C)} {τ : C → NonemptyInterval ℝ} {a : C → ℝ} {i j : C} {π : List C}
    (ha : a ∈ arrivalTimeSet θ R τ) (hcont : RouteSetContainsPath R π)
    (hπ : IsPathBetween θ i j π) : pathTravelTime θ π ≤ a j - a i := by
  rcases hcont with ⟨r, hrR, hinf⟩
  have hraf := ha.2.2 r hrR
  cases r with
  | nil => have hle : π.length ≤ 0 := hinf.length_le; have h2 := hπ.1.1; omega
  | cons c cs =>
    exact pathTravelTime_le_sub_of_chain (isChain_of_infix hraf.2.1 hinf) hπ.2.1 hπ.2.2

private theorem eq_of_mem_of_flatten_nodup {C : Type*} :
    ∀ {R : List (List C)}, R.flatten.Nodup →
      ∀ {r₁ r₂ : List C}, r₁ ∈ R → r₂ ∈ R → ∀ {c : C}, c ∈ r₁ → c ∈ r₂ → r₁ = r₂
  | [], _, _, _, hr₁, _, _, _, _ => by cases hr₁
  | r :: tl, hflat, r₁, r₂, hr₁, hr₂, c, hc₁, hc₂ => by
    rw [List.flatten_cons, List.nodup_append] at hflat
    rcases List.mem_cons.mp hr₁ with rfl | hr₁' <;>
    rcases List.mem_cons.mp hr₂ with rfl | hr₂'
    · rfl
    · exact (hflat.2.2 c hc₁ c (List.mem_flatten.mpr ⟨r₂, hr₂', hc₂⟩) rfl).elim
    · exact (hflat.2.2 c hc₂ c (List.mem_flatten.mpr ⟨r₁, hr₁', hc₁⟩) rfl).elim
    · exact eq_of_mem_of_flatten_nodup hflat.2.1 hr₁' hr₂' hc₁ hc₂

private theorem nodup_append_cons_eq {C : Type*} {x : C} :
    ∀ {s₁ s₂ u₁ u₂ : List C}, (s₁ ++ x :: u₁).Nodup →
      s₁ ++ x :: u₁ = s₂ ++ x :: u₂ → u₁ = u₂
  | [], [], _, _, _, heq => by simpa using heq
  | [], a :: s₂', _, _, hnd, heq => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
    rcases heq with ⟨rfl, hu₁⟩
    exact ((List.nodup_cons.mp hnd).1 (hu₁ ▸ List.mem_append_right s₂' List.mem_cons_self)).elim
  | a :: s₁', [], _, _, hnd, heq => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    rcases heq with ⟨rfl, _⟩
    exact ((List.nodup_cons.mp hnd).1 (List.mem_append_right s₁' List.mem_cons_self)).elim
  | a :: s₁', b :: s₂', _, _, hnd, heq => by
    simp only [List.cons_append, List.cons.injEq] at heq
    exact nodup_append_cons_eq (List.nodup_cons.mp hnd).2 heq.2

private theorem eq_of_infix_of_nodup {C : Type*} {r π₁ π₂ : List C} {i j : C}
    (hr : r.Nodup) (h1 : π₁ <:+: r) (h2 : π₂ <:+: r)
    (hh1 : π₁.head? = some i) (hl1 : π₁.getLast? = some j)
    (hh2 : π₂.head? = some i) (hl2 : π₂.getLast? = some j) : π₁ = π₂ := by
  rcases h1 with ⟨s₁, t₁, hr1⟩; rcases h2 with ⟨s₂, t₂, hr2⟩
  rcases π₁ with _ | ⟨a₁, u₁⟩; · simp at hh1
  rcases π₂ with _ | ⟨a₂, u₂⟩; · simp at hh2
  simp only [List.head?_cons, Option.some.injEq] at hh1 hh2; subst a₁; subst a₂
  have hnd1 : (s₁ ++ i :: (u₁ ++ t₁)).Nodup := by
    rw [← hr1] at hr; simpa [List.append_assoc] using hr
  have hmid : (i :: u₁) ++ t₁ = (i :: u₂) ++ t₂ := by
    have heq : s₁ ++ i :: (u₁ ++ t₁) = s₂ ++ i :: (u₂ ++ t₂) := by
      simpa [List.append_assoc] using hr1.trans hr2.symm
    simpa [List.cons_append] using congrArg (i :: ·) (nodup_append_cons_eq hnd1 heq)
  have hrev_eq : t₁.reverse ++ (i :: u₁).reverse = t₂.reverse ++ (i :: u₂).reverse := by
    simpa [List.reverse_append] using congrArg List.reverse hmid
  have hnd_rev : (t₁.reverse ++ (i :: u₁).reverse).Nodup := by
    simpa [List.reverse_append] using List.nodup_reverse.mpr (List.nodup_append.mp hnd1).2.1
  rcases hq1 : (i :: u₁).reverse with _ | ⟨b₁, v₁⟩
  · simp [← List.head?_reverse, hq1] at hl1
  rcases hq2 : (i :: u₂).reverse with _ | ⟨b₂, v₂⟩
  · simp [← List.head?_reverse, hq2] at hl2
  have hb1 : b₁ = j := by simpa [← List.head?_reverse, hq1] using hl1
  have hb2 : b₂ = j := by simpa [← List.head?_reverse, hq2] using hl2
  subst hb1; subst hb2
  rw [hq1, hq2] at hrev_eq; rw [hq1] at hnd_rev
  exact List.reverse_injective (by rw [hq1, hq2, nodup_append_cons_eq hnd_rev hrev_eq])

/-- In any valid route set `R` for `θ`, there is at most one contiguous `i`–`j` path contained
in `R`. -/
theorem unique_pathBetween_of_routeSet {C : Type*} {θ : RoutingNetwork C}
    {R : List (List C)} {i j : C} {π₁ π₂ : List C}
    (hR : IsRouteSetFor θ R)
    (h1 : RouteSetContainsPath R π₁) (h2 : RouteSetContainsPath R π₂)
    (hp1 : IsPathBetween θ i j π₁) (hp2 : IsPathBetween θ i j π₂) : π₁ = π₂ := by
  rcases h1 with ⟨r₁, hr₁, hinf₁⟩; rcases h2 with ⟨r₂, hr₂, hinf₂⟩
  have hr_eq : r₁ = r₂ := eq_of_mem_of_flatten_nodup hR.2.1 hr₁ hr₂
    (hinf₁.subset (List.mem_of_head? hp1.2.1)) (hinf₂.subset (List.mem_of_head? hp2.2.1))
  subst hr_eq
  exact eq_of_infix_of_nodup (hR.1 r₁ hr₁).2.1 hinf₁ hinf₂
    hp1.2.1 hp1.2.2 hp2.2.1 hp2.2.2

/-! ### Necessity of Path-Based Disjunctions -/

/-- Path-based disjunctions for a TWAVRP instance: for every pair of distinct customers `i ≠ j`
and every threshold pair `(d₁, d₂)` with `w_i + w_j < d₁ + d₂`, either no scenario route set
contains an `i`–`j` path of travel time `≥ d₁`, or no scenario route set contains a `j`–`i` path
of travel time `≥ d₂`. -/
def SatisfiesPathDisjunctions {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (R : S → List (List C)) : Prop :=
  ∀ i j : C, i ≠ j → ∀ d₁ d₂ : ℝ,
    (P.windows i).maxWidth + (P.windows j).maxWidth < d₁ + d₂ →
    (∀ s π, IsPathBetween (P.scenarios s) i j π → RouteSetContainsPath (R s) π →
        pathTravelTime (P.scenarios s) π < d₁) ∨
    (∀ s π, IsPathBetween (P.scenarios s) j i π → RouteSetContainsPath (R s) π →
        pathTravelTime (P.scenarios s) π < d₂)

/-- Every feasible TWAVRP solution `(τ, R)` satisfies all path-based disjunctions. -/
theorem satisfiesPathDisjunctions_of_feasible {C S : Type*} [Fintype S]
    {P : TwavrpProblem C S} {τ : C → NonemptyInterval ℝ} {R : S → List (List C)}
    (hfeas : P.IsFeasibleSolution τ R) : SatisfiesPathDisjunctions P R := by
  intro i j _ d₁ d₂ hsum
  by_contra h; push Not at h
  rcases h with ⟨⟨s₁, π₁, hp₁, hcont₁, hd₁⟩, ⟨s₂, π₂, hp₂, hcont₂, hd₂⟩⟩
  obtain ⟨a₁, ha₁⟩ := (hfeas.2 s₁).2
  obtain ⟨a₂, ha₂⟩ := (hfeas.2 s₂).2
  have hpath₁ := arrival_sub_ge_pathTravelTime ha₁ hcont₁ hp₁
  have hpath₂ := arrival_sub_ge_pathTravelTime ha₂ hcont₂ hp₂
  have hwi : (τ i).snd - (τ i).fst ≤ (P.windows i).maxWidth :=
    TimeWindowSet.length_le_maxWidth (hfeas.1 i)
  have hwj : (τ j).snd - (τ j).fst ≤ (P.windows j).maxWidth :=
    TimeWindowSet.length_le_maxWidth (hfeas.1 j)
  linarith [(ha₁.2.1 i).1, (ha₂.2.1 i).2, (ha₁.2.1 j).2, (ha₂.2.1 j).1]

/-! ### Counterexample to Sufficiency of Path-Based Disjunctions -/

/-- Four-customer, two-scenario TWAVRP instance demonstrating that path-based disjunctions are
necessary but not sufficient for TWAVRP feasibility. -/
noncomputable def pathCounterexampleProblem : TwavrpProblem (Fin 4) (Fin 2) where
  windows
    | ⟨0, _⟩ => .continuous ⟨(0, 6), by norm_num⟩ 1 (by norm_num)
        (by change (1 : ℝ) ≤ 6 - 0; norm_num)
    | ⟨1, _⟩ => .continuous ⟨(0, 6), by norm_num⟩ 1 (by norm_num)
        (by change (1 : ℝ) ≤ 6 - 0; norm_num)
    | ⟨2, _⟩ => .continuous ⟨(3, 4), by norm_num⟩ 1 (by norm_num)
        (by change (1 : ℝ) ≤ 4 - 3; norm_num)
    | ⟨3, _⟩ => .continuous ⟨(4, 5), by norm_num⟩ 1 (by norm_num)
        (by change (1 : ℝ) ≤ 5 - 4; norm_num)
  scenarios s :=
    { graph := ⊤
      depotWindow := ⟨(0, 10), by norm_num⟩
      capacity := 3
      capacity_nonneg := by norm_num
      cost := fun _ _ ↦ 1
      cost_nonneg := fun _ _ ↦ by norm_num
      travelTime := fun _ _ ↦ 1
      travelTime_nonneg := fun _ _ ↦ by norm_num
      demand := match s with
        | ⟨0, _⟩ => fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 3
        | ⟨1, _⟩ => fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 1
      demand_nonneg := fun i ↦ by fin_cases s <;> fin_cases i <;> norm_num
      serviceTime := fun _ ↦ 0
      serviceTime_nonneg := fun _ ↦ le_rfl }
  prob := fun _ ↦ (1 : ℝ) / 2
  prob_pos := fun _ ↦ by norm_num
  sum_prob := by rw [Fin.sum_univ_two]; norm_num

/-- Scenario route sets `R_0 = [[0, 1, 2], [3]]` and `R_1 = [[3, 1, 0], [2]]` for the
path-disjunction counterexample. -/
def pathCounterexampleRoutes : Fin 2 → List (List (Fin 4))
  | ⟨0, _⟩ => [[0, 1, 2], [3]]
  | ⟨1, _⟩ => [[3, 1, 0], [2]]

private theorem counterexample_exog_bounds {a : Fin 4 → ℝ}
    (h0 : 0 ≤ a 0 ∧ a 0 ≤ 6) (h1 : 0 ≤ a 1 ∧ a 1 ≤ 6)
    (h2 : 3 ≤ a 2 ∧ a 2 ≤ 4) (h3 : 4 ≤ a 3 ∧ a 3 ≤ 5) :
    (∀ i, 0 ≤ a i) ∧ (∀ i, a i ∈ pathCounterexampleProblem.exogWindows i) :=
  ⟨fun i ↦ match i with
      | ⟨0, _⟩ => h0.1 | ⟨1, _⟩ => h1.1
      | ⟨2, _⟩ => le_trans (by norm_num) h2.1 | ⟨3, _⟩ => le_trans (by norm_num) h3.1,
   fun i ↦ match i with
      | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3⟩

/-- Both scenario route sets in the counterexample are VRPTW-feasible under the exogenous time
windows. -/
theorem pathCounterexampleRoutes_feasible_exog :
    ∀ s : Fin 2, pathCounterexampleRoutes s ∈
      feasibleRouteSets (pathCounterexampleProblem.scenarios s)
        pathCounterexampleProblem.exogWindows := by
  intro s; fin_cases s
  · let a₀ : Fin 4 → ℝ | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 4
    refine ⟨⟨fun r hr ↦ ?_, by decide, fun i ↦ by
        fin_cases i <;> simp [pathCounterexampleRoutes, pathCounterexampleProblem]⟩, ⟨a₀, ?_⟩⟩
    · simp only [pathCounterexampleRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        exact ⟨by decide, by decide, fun _ _ ↦ Digraph.top_adj _ _, by
          simp only [routeDemand_cons, routeDemand_nil, pathCounterexampleProblem]; norm_num⟩
    · have hex := counterexample_exog_bounds (a := a₀)
        (by norm_num [a₀]) (by norm_num [a₀]) (by norm_num [a₀]) (by norm_num [a₀])
      refine ⟨hex.1, hex.2, fun r hr ↦ ?_⟩
      simp only [pathCounterexampleRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨by simp only [pathCounterexampleProblem, a₀]; norm_num,
          by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
            pathCounterexampleProblem, a₀]; norm_num,
          by simp only [pathCounterexampleProblem, List.getLast_cons_cons,
            List.getLast_singleton, a₀]; norm_num⟩
      · exact ⟨by simp only [pathCounterexampleProblem, a₀]; norm_num, by simp,
          by simp only [pathCounterexampleProblem, List.getLast_singleton, a₀]; norm_num⟩
  · let a₁ : Fin 4 → ℝ | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 4
    refine ⟨⟨fun r hr ↦ ?_, by decide, fun i ↦ by
        fin_cases i <;> simp [pathCounterexampleRoutes, pathCounterexampleProblem]⟩, ⟨a₁, ?_⟩⟩
    · simp only [pathCounterexampleRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        exact ⟨by decide, by decide, fun _ _ ↦ Digraph.top_adj _ _, by
          simp only [routeDemand_cons, routeDemand_nil, pathCounterexampleProblem]; norm_num⟩
    · have hex := counterexample_exog_bounds (a := a₁)
        (by norm_num [a₁]) (by norm_num [a₁]) (by norm_num [a₁]) (by norm_num [a₁])
      refine ⟨hex.1, hex.2, fun r hr ↦ ?_⟩
      simp only [pathCounterexampleRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨by simp only [pathCounterexampleProblem, a₁]; norm_num,
          by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
            pathCounterexampleProblem, a₁]; norm_num,
          by simp only [pathCounterexampleProblem, List.getLast_cons_cons,
            List.getLast_singleton, a₁]; norm_num⟩
      · exact ⟨by simp only [pathCounterexampleProblem, a₁]; norm_num, by simp,
          by simp only [pathCounterexampleProblem, List.getLast_singleton, a₁]; norm_num⟩

private theorem infix_triple_of_two_le_length {α : Type*} {a b c : α} {π : List α}
    (hinf : π <:+: [a, b, c]) (hlen : 2 ≤ π.length) :
    π = [a, b] ∨ π = [b, c] ∨ π = [a, b, c] := by
  rcases hinf with ⟨l₁, l₂, heq⟩
  rcases l₁ with _ | ⟨_, _ | ⟨_, _⟩⟩
  · rcases π with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl, _⟩; exact Or.inl rfl
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, _⟩; exact Or.inr (Or.inr rfl)
    · have := congrArg List.length heq; simp at this
  · rcases π with _ | ⟨_, _ | ⟨_, _ | _⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨_, rfl, rfl, _⟩; exact Or.inr (Or.inl rfl)
    · have := congrArg List.length heq; simp at this
  · have := congrArg List.length heq; simp at this; omega

private theorem counterexample_path_cases {s : Fin 2} {i j : Fin 4} {π : List (Fin 4)}
    (hp : IsPathBetween (pathCounterexampleProblem.scenarios s) i j π)
    (hcont : RouteSetContainsPath (pathCounterexampleRoutes s) π) :
    (i = 0 ∧ j = 1 ∧ pathTravelTime (pathCounterexampleProblem.scenarios s) π = 1) ∨
    (i = 1 ∧ j = 2 ∧ pathTravelTime (pathCounterexampleProblem.scenarios s) π = 1) ∨
    (i = 0 ∧ j = 2 ∧ pathTravelTime (pathCounterexampleProblem.scenarios s) π = 2) ∨
    (i = 3 ∧ j = 1 ∧ pathTravelTime (pathCounterexampleProblem.scenarios s) π = 1) ∨
    (i = 1 ∧ j = 0 ∧ pathTravelTime (pathCounterexampleProblem.scenarios s) π = 1) ∨
    (i = 3 ∧ j = 0 ∧ pathTravelTime (pathCounterexampleProblem.scenarios s) π = 2) := by
  rcases hcont with ⟨r, hr, hinf⟩
  have hlen : 2 ≤ π.length := hp.1.1
  fin_cases s <;>
  · simp only [pathCounterexampleRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rcases infix_triple_of_two_le_length hinf hlen with rfl | rfl | rfl <;>
      · have hi := hp.2.1; have hj := hp.2.2
        simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
          Option.some.injEq] at hi hj
        subst hi; subst hj
        simp [pathCounterexampleProblem, one_add_one_eq_two]
    · have hle : π.length ≤ 1 := hinf.length_le; omega

private theorem counterexample_maxWidth (i : Fin 4) :
    (pathCounterexampleProblem.windows i).maxWidth = 1 := by
  fin_cases i <;> rfl

/-- The counterexample route sets satisfy all path-based disjunctions. -/
theorem pathCounterexampleRoutes_satisfiesPathDisjunctions :
    SatisfiesPathDisjunctions pathCounterexampleProblem pathCounterexampleRoutes := by
  intro i j _ d₁ d₂ hsum
  rw [counterexample_maxWidth i, counterexample_maxWidth j] at hsum
  by_contra h; push Not at h
  rcases h with ⟨⟨s₁, π₁, hp₁, hcont₁, hd₁⟩, ⟨s₂, π₂, hp₂, hcont₂, hd₂⟩⟩
  have hc₁ := counterexample_path_cases hp₁ hcont₁
  have hc₂ := counterexample_path_cases hp₂ hcont₂
  rcases hc₁ with ⟨rfl, rfl, ht₁⟩ | ⟨rfl, rfl, ht₁⟩ | ⟨rfl, rfl, ht₁⟩ |
    ⟨rfl, rfl, ht₁⟩ | ⟨rfl, rfl, ht₁⟩ | ⟨rfl, rfl, ht₁⟩ <;>
  rcases hc₂ with ⟨h1, h2, ht₂⟩ | ⟨h1, h2, ht₂⟩ | ⟨h1, h2, ht₂⟩ |
    ⟨h1, h2, ht₂⟩ | ⟨h1, h2, ht₂⟩ | ⟨h1, h2, ht₂⟩ <;>
  first | linarith | (exfalso; revert h1 h2; decide)

private theorem counterexample_arrival_bounds {a : Fin 2 → Fin 4 → ℝ}
    (ha : ∀ s, a s ∈ arrivalTimeSet (pathCounterexampleProblem.scenarios s)
      (pathCounterexampleRoutes s) pathCounterexampleProblem.exogWindows) :
    a 0 0 ≤ 2 ∧ a 0 1 ≤ 3 ∧ 5 ≤ a 1 1 ∧ 6 ≤ a 1 0 := by
  have hc0 := ((ha 0).2.2 [0, 1, 2] (by simp [pathCounterexampleRoutes])).2.1
  have hc1 := ((ha 1).2.2 [3, 1, 0] (by simp [pathCounterexampleRoutes])).2.1
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
    pathCounterexampleProblem] at hc0 hc1
  have h2_upper : a 0 2 ≤ 4 := ((ha 0).2.1 2).2
  have h3_lower : 4 ≤ a 1 3 := ((ha 1).2.1 3).1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- No endogenous time-window assignment makes the counterexample route sets TWAVRP-feasible. -/
theorem pathCounterexampleRoutes_not_twavrp_feasible :
    ¬ ∃ τ, pathCounterexampleProblem.IsFeasibleSolution τ pathCounterexampleRoutes := by
  rintro ⟨τ, hτ, hR⟩
  have hle := pathCounterexampleProblem.le_exogWindows_of_feasible hτ
  obtain ⟨a₀, ha₀⟩ := (hR 0).2; obtain ⟨a₁, ha₁⟩ := (hR 1).2
  let a : Fin 2 → Fin 4 → ℝ | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁
  have hb := counterexample_arrival_bounds (a := a) fun s ↦ by
    fin_cases s
    · exact arrivalTimeSet_mono _ _ hle ha₀
    · exact arrivalTimeSet_mono _ _ hle ha₁
  have hw0 : (τ 0).snd - (τ 0).fst ≤ 1 := by
    have h := TimeWindowSet.length_le_maxWidth (hτ 0)
    rw [counterexample_maxWidth 0] at h; exact h
  linarith [hb.1, hb.2.2.2, (ha₀.2.1 0).1, (ha₁.2.1 0).2]

/-- For every choice of exogenous-feasible arrival-time vectors for the counterexample route sets,
both customer `0` and customer `1` violate the continuous time-window disjunction at `β = 4`. -/
theorem pathCounterexampleRoutes_violates_tw_disjunction_1_and_2
    {a : Fin 2 → Fin 4 → ℝ}
    (ha : ∀ s, a s ∈ arrivalTimeSet (pathCounterexampleProblem.scenarios s)
      (pathCounterexampleRoutes s) pathCounterexampleProblem.exogWindows) :
    (¬ (∀ s, a s 0 ≤ 4 + 1 / 2) ∧ ¬ (∀ s, 4 - 1 / 2 ≤ a s 0)) ∧
    (¬ (∀ s, a s 1 ≤ 4 + 1 / 2) ∧ ¬ (∀ s, 4 - 1 / 2 ≤ a s 1)) := by
  obtain ⟨h00, h01, h11, h10⟩ := counterexample_arrival_bounds ha
  exact ⟨⟨fun h ↦ by linarith [h 1], fun h ↦ by linarith [h 0]⟩,
    ⟨fun h ↦ by linarith [h 1], fun h ↦ by linarith [h 0]⟩⟩

/-! ### VRPTWFP Subproblem and Path Separation Algorithm -/

/-- A forbidden-path triple `(i, j, d)` with `i ≠ j`, forbidding every simple `i`–`j` path of
travel time at least `d`. -/
@[ext]
structure ForbiddenPath (C : Type*) where
  /-- Source customer `i`. -/
  source : C
  /-- Target customer `j`. -/
  target : C
  /-- Distinctness of source and target customers. -/
  ne : source ≠ target
  /-- Minimum travel-time threshold `d` for forbidden `i`–`j` paths. -/
  threshold : ℝ

/-- Predicate asserting that route set `R` contains no forbidden path from `F` in `θ`. -/
def SatisfiesForbiddenPaths {C : Type*} (θ : RoutingNetwork C)
    (F : List (ForbiddenPath C)) (R : List (List C)) : Prop :=
  ∀ fp ∈ F, ∀ π, IsPathBetween θ fp.source fp.target π →
    RouteSetContainsPath R π → pathTravelTime θ π < fp.threshold

@[simp] theorem satisfiesForbiddenPaths_nil {C : Type*} (θ : RoutingNetwork C)
    (R : List (List C)) : SatisfiesForbiddenPaths θ [] R :=
  fun _ hfp ↦ (List.not_mem_nil hfp).elim

@[simp] theorem satisfiesForbiddenPaths_cons {C : Type*} (θ : RoutingNetwork C)
    (fp : ForbiddenPath C) (F : List (ForbiddenPath C)) (R : List (List C)) :
    SatisfiesForbiddenPaths θ (fp :: F) R ↔
      (∀ π, IsPathBetween θ fp.source fp.target π →
        RouteSetContainsPath R π → pathTravelTime θ π < fp.threshold) ∧
      SatisfiesForbiddenPaths θ F R := by
  constructor
  · intro h; exact ⟨h fp List.mem_cons_self, fun g hg ↦ h g (List.mem_cons_of_mem fp hg)⟩
  · rintro ⟨hh, ht⟩ g hg
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact hh
    · exact ht g hg'

/-- Feasible route sets of `VRPTWFP(τ, F; θ)`: VRPTW-feasible route sets satisfying all path
elimination constraints in `F`. -/
def feasibleRouteSetsFP {C : Type*} (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) (F : List (ForbiddenPath C)) : Set (List (List C)) :=
  { R | R ∈ feasibleRouteSets θ τ ∧ SatisfiesForbiddenPaths θ F R }

theorem mem_feasibleRouteSetsFP_iff {C : Type*} {θ : RoutingNetwork C}
    {τ : C → NonemptyInterval ℝ} {F : List (ForbiddenPath C)} {R : List (List C)} :
    R ∈ feasibleRouteSetsFP θ τ F ↔
      R ∈ feasibleRouteSets θ τ ∧ SatisfiesForbiddenPaths θ F R := Iff.rfl

@[simp] theorem feasibleRouteSetsFP_nil {C : Type*} (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) : feasibleRouteSetsFP θ τ [] = feasibleRouteSets θ τ := by
  ext R; simp [feasibleRouteSetsFP]

/-- `feasibleRouteSetsFP` is monotone in the time windows `τ` and antitone in the forbidden-path
list `F`. -/
theorem feasibleRouteSetsFP_mono {C : Type*} (θ : RoutingNetwork C)
    {τ₁ τ₂ : C → NonemptyInterval ℝ} {F₁ F₂ : List (ForbiddenPath C)}
    (hτ : τ₁ ≤ τ₂) (hF : ∀ fp ∈ F₁, fp ∈ F₂) :
    feasibleRouteSetsFP θ τ₁ F₂ ⊆ feasibleRouteSetsFP θ τ₂ F₁ :=
  fun _ ⟨hR, hsat⟩ ↦ ⟨feasibleRouteSets_mono θ hτ hR, fun fp hfp ↦ hsat fp (hF fp hfp)⟩

/-- Optimal value `VRPTWFP(τ, F; θ)` in `EReal` (`⊤` when infeasible). -/
noncomputable def vrptwfpOptVal {C : Type*} (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) (F : List (ForbiddenPath C)) : EReal :=
  sInf ((fun R ↦ (routeSetCost θ R : EReal)) '' feasibleRouteSetsFP θ τ F)

@[simp] theorem vrptwfpOptVal_nil {C : Type*} (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) : vrptwfpOptVal θ τ [] = vrptwOptVal θ τ := by
  rw [vrptwfpOptVal, feasibleRouteSetsFP_nil]; rfl

theorem vrptwfpOptVal_le_of_mem {C : Type*} {θ : RoutingNetwork C}
    {τ : C → NonemptyInterval ℝ} {F : List (ForbiddenPath C)} {R : List (List C)}
    (hR : R ∈ feasibleRouteSetsFP θ τ F) :
    vrptwfpOptVal θ τ F ≤ (routeSetCost θ R : EReal) :=
  sInf_le ⟨R, hR, rfl⟩

theorem vrptwfpOptVal_anti_tau {C : Type*} (θ : RoutingNetwork C)
    {τ₁ τ₂ : C → NonemptyInterval ℝ} (F : List (ForbiddenPath C)) (hτ : τ₁ ≤ τ₂) :
    vrptwfpOptVal θ τ₂ F ≤ vrptwfpOptVal θ τ₁ F :=
  sInf_le_sInf (Set.image_mono (feasibleRouteSetsFP_mono θ hτ fun _ h ↦ h))

theorem vrptwfpOptVal_mono_forbidden {C : Type*} (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) {F₁ F₂ : List (ForbiddenPath C)}
    (hF : ∀ fp ∈ F₁, fp ∈ F₂) : vrptwfpOptVal θ τ F₁ ≤ vrptwfpOptVal θ τ F₂ :=
  sInf_le_sInf (Set.image_mono (feasibleRouteSetsFP_mono θ le_rfl hF))

theorem finite_feasibleRouteSetsFP {C : Type*} [Finite C] (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) (F : List (ForbiddenPath C)) :
    (feasibleRouteSetsFP θ τ F).Finite :=
  (finite_feasibleRouteSets θ τ).subset fun _ hR ↦ hR.1

/-- Whenever `feasibleRouteSetsFP θ τ F` is nonempty on a finite customer set, there exists an
optimal route set attaining `vrptwfpOptVal θ τ F`. -/
theorem exists_optimal_routeSetFP {C : Type*} [Finite C] (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) (F : List (ForbiddenPath C))
    (hne : (feasibleRouteSetsFP θ τ F).Nonempty) :
    ∃ R : List (List C), R ∈ feasibleRouteSetsFP θ τ F ∧
      vrptwfpOptVal θ τ F = (routeSetCost θ R : EReal) := by
  have hfin : ((fun R ↦ (routeSetCost θ R : EReal)) '' feasibleRouteSetsFP θ τ F).Finite :=
    (finite_feasibleRouteSetsFP θ τ F).image _
  let s := hfin.toFinset
  have hs : s.Nonempty := hfin.toFinset_nonempty.mpr (hne.image _)
  rcases hfin.mem_toFinset.mp (Finset.min'_mem s hs) with ⟨R, hR, hReq⟩
  refine ⟨R, hR, le_antisymm (vrptwfpOptVal_le_of_mem hR) (le_sInf fun x hx ↦ ?_)⟩
  exact hReq.le.trans (Finset.min'_le s x (hfin.mem_toFinset.mpr hx))

theorem vrptwfpOptVal_ne_top_iff {C : Type*} [Finite C] (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) (F : List (ForbiddenPath C)) :
    vrptwfpOptVal θ τ F ≠ ⊤ ↔ (feasibleRouteSetsFP θ τ F).Nonempty := by
  constructor
  · intro hne; by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hne (by simp [vrptwfpOptVal, hempty])
  · intro hne
    obtain ⟨R, _, hEq⟩ := exists_optimal_routeSetFP θ τ F hne
    rw [hEq]; exact EReal.coe_ne_top _

/-! ### Path Separation Quantities and Exact Separation Theorem -/

/-- Predicate asserting that route set `R` contains a simple `i`–`j` path in `θ`. -/
def HasPathBetween {C : Type*} (θ : RoutingNetwork C) (R : List (List C)) (i j : C) : Prop :=
  ∃ π, IsPathBetween θ i j π ∧ RouteSetContainsPath R π

/-- Set `S_{ij}` of scenarios whose route set contains a simple `i`–`j` path. -/
noncomputable def scenariosWithPath {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (R : S → List (List C)) (i j : C) : Finset S := by
  classical exact Finset.univ.filter fun s ↦ HasPathBetween (P.scenarios s) (R s) i j

@[simp] theorem mem_scenariosWithPath_iff {C S : Type*} [Fintype S] {P : TwavrpProblem C S}
    {R : S → List (List C)} {i j : C} {s : S} :
    s ∈ scenariosWithPath P R i j ↔ HasPathBetween (P.scenarios s) (R s) i j := by
  simp [scenariosWithPath]

/-- Travel time `d_{ij}^s` of the unique `i`–`j` path in `R` when one exists, and `0` otherwise. -/
noncomputable def scenarioPathTime {C : Type*} (θ : RoutingNetwork C)
    (R : List (List C)) (i j : C) : ℝ := by
  classical exact if h : HasPathBetween θ R i j then pathTravelTime θ h.choose else 0

theorem scenarioPathTime_eq_of_mem {C : Type*} {θ : RoutingNetwork C} {R : List (List C)}
    {i j : C} {π : List C} (hR : IsRouteSetFor θ R)
    (hπ : IsPathBetween θ i j π) (hcont : RouteSetContainsPath R π) :
    scenarioPathTime θ R i j = pathTravelTime θ π := by
  have hhas : HasPathBetween θ R i j := ⟨π, hπ, hcont⟩
  unfold scenarioPathTime; simp only [hhas, ↓reduceDIte]
  exact congrArg (pathTravelTime θ)
    (unique_pathBetween_of_routeSet hR hhas.choose_spec.2 hcont hhas.choose_spec.1 hπ)

theorem scenarioPathTime_nonneg {C : Type*} (θ : RoutingNetwork C)
    (R : List (List C)) (i j : C) : 0 ≤ scenarioPathTime θ R i j := by
  unfold scenarioPathTime; split_ifs with h
  · exact pathTravelTime_nonneg θ h.choose
  · exact le_rfl

/-- Finset of violating scenario pairs `(s₁, s₂) ∈ S_{ij} × S_{ji}` with
`d_{ij}^{s₁} + d_{ji}^{s₂} > w_i + w_j`. -/
noncomputable def violatingPairs {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (R : S → List (List C)) (i j : C) : Finset (S × S) := by
  classical
  exact (scenariosWithPath P R i j ×ˢ scenariosWithPath P R j i).filter fun p ↦
    (P.windows i).maxWidth + (P.windows j).maxWidth <
      scenarioPathTime (P.scenarios p.1) (R p.1) i j +
        scenarioPathTime (P.scenarios p.2) (R p.2) j i

@[simp] theorem mem_violatingPairs_iff {C S : Type*} [Fintype S] {P : TwavrpProblem C S}
    {R : S → List (List C)} {i j : C} {p : S × S} :
    p ∈ violatingPairs P R i j ↔
      HasPathBetween (P.scenarios p.1) (R p.1) i j ∧
      HasPathBetween (P.scenarios p.2) (R p.2) j i ∧
      (P.windows i).maxWidth + (P.windows j).maxWidth <
        scenarioPathTime (P.scenarios p.1) (R p.1) i j +
          scenarioPathTime (P.scenarios p.2) (R p.2) j i := by
  simp [violatingPairs, and_assoc]

/-- Number `ν_{ij}` of violating scenario pairs for customer pair `(i, j)`. -/
noncomputable def violatingPairCount {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (R : S → List (List C)) (i j : C) : ℕ :=
  (violatingPairs P R i j).card

/-- Minimum sum `Δ_{ij}` of opposing path travel times across violating scenario pairs for
`(i, j)` in `EReal` (`⊤` if there are no violating pairs). -/
noncomputable def minViolatingSum {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (R : S → List (List C)) (i j : C) : EReal :=
  sInf ((fun p : S × S ↦
    ((scenarioPathTime (P.scenarios p.1) (R p.1) i j +
      scenarioPathTime (P.scenarios p.2) (R p.2) j i : ℝ) : EReal)) ''
      (violatingPairs P R i j : Set (S × S)))

/-- Whenever a customer pair `(i, j)` has at least one violating scenario pair, some pair in
`violatingPairs P R i j` attains `minViolatingSum P R i j`. -/
theorem exists_argmin_violatingPairs {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (R : S → List (List C)) (i j : C) (hne : (violatingPairs P R i j).Nonempty) :
    ∃ p ∈ violatingPairs P R i j, minViolatingSum P R i j =
      ((scenarioPathTime (P.scenarios p.1) (R p.1) i j +
        scenarioPathTime (P.scenarios p.2) (R p.2) j i : ℝ) : EReal) := by
  classical
  let f : S × S → EReal := fun p ↦
    ((scenarioPathTime (P.scenarios p.1) (R p.1) i j +
      scenarioPathTime (P.scenarios p.2) (R p.2) j i : ℝ) : EReal)
  let imgs : Finset EReal := (violatingPairs P R i j).image f
  obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem imgs (hne.image f))
  refine ⟨p, hp, le_antisymm (sInf_le ⟨p, hp, rfl⟩) (le_sInf ?_)⟩
  rintro x ⟨q, hq, rfl⟩
  change f p ≤ f q; rw [hpeq]
  exact Finset.min'_le imgs (f q) (Finset.mem_image_of_mem f hq)

/-- Exact separation theorem for path-based disjunctions: a family of valid scenario route sets
satisfies all path-based disjunctions if and only if `ν_{ij} = 0` for every distinct pair
`i ≠ j`. -/
theorem satisfiesPathDisjunctions_iff_violatingPairCount_eq_zero {C S : Type*} [Fintype S]
    {P : TwavrpProblem C S} {R : S → List (List C)}
    (hR : ∀ s, IsRouteSetFor (P.scenarios s) (R s)) :
    SatisfiesPathDisjunctions P R ↔ ∀ i j : C, i ≠ j → violatingPairCount P R i j = 0 := by
  constructor
  · intro hsat i j hij
    rw [violatingPairCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp; rw [mem_violatingPairs_iff] at hp
    rcases hp with ⟨⟨π₁, hp₁, hcont₁⟩, ⟨π₂, hp₂, hcont₂⟩, hgt⟩
    rw [scenarioPathTime_eq_of_mem (hR p.1) hp₁ hcont₁,
      scenarioPathTime_eq_of_mem (hR p.2) hp₂ hcont₂] at hgt
    rcases hsat i j hij _ _ hgt with hleft | hright
    · exact lt_irrefl _ (hleft p.1 π₁ hp₁ hcont₁)
    · exact lt_irrefl _ (hright p.2 π₂ hp₂ hcont₂)
  · intro hzero i j hij d₁ d₂ hsum
    by_contra h; push Not at h
    rcases h with ⟨⟨s₁, π₁, hp₁, hcont₁, hd₁⟩, ⟨s₂, π₂, hp₂, hcont₂, hd₂⟩⟩
    have hmem : (s₁, s₂) ∈ violatingPairs P R i j := by
      rw [mem_violatingPairs_iff]
      refine ⟨⟨π₁, hp₁, hcont₁⟩, ⟨π₂, hp₂, hcont₂⟩, ?_⟩
      rw [scenarioPathTime_eq_of_mem (hR s₁) hp₁ hcont₁,
        scenarioPathTime_eq_of_mem (hR s₂) hp₂ hcont₂]; linarith
    have hpos : 0 < violatingPairCount P R i j := Finset.card_pos.mpr ⟨(s₁, s₂), hmem⟩
    have h0 := hzero i j hij; omega

/-! ### Path-Based Branching Rule -/

/-- Left child forbidden-path list adding `(i, j, d₁)` to `F`. -/
def pathBranchLeft {C : Type*} (F : List (ForbiddenPath C)) (i j : C) (hij : i ≠ j)
    (d₁ : ℝ) : List (ForbiddenPath C) := ⟨i, j, hij, d₁⟩ :: F

/-- Right child forbidden-path list adding `(j, i, d₂)` to `F`. -/
def pathBranchRight {C : Type*} (F : List (ForbiddenPath C)) (i j : C) (hij : i ≠ j)
    (d₂ : ℝ) : List (ForbiddenPath C) := ⟨j, i, hij.symm, d₂⟩ :: F

/-- Threshold pair `(d₁⋆, d₂⋆)` selected by the path-based branching rule from a violating pair
`(s₁, s₂)` and parameter `ε`. -/
noncomputable def step6cThresholds {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (R : S → List (List C)) (i j : C) (s₁ s₂ : S) (ε : ℝ) : ℝ × ℝ :=
  if scenarioPathTime (P.scenarios s₁) (R s₁) i j ≤
      scenarioPathTime (P.scenarios s₂) (R s₂) j i then
    (scenarioPathTime (P.scenarios s₁) (R s₁) i j,
      (P.windows i).maxWidth + (P.windows j).maxWidth -
        scenarioPathTime (P.scenarios s₁) (R s₁) i j + ε)
  else
    ((P.windows i).maxWidth + (P.windows j).maxWidth -
        scenarioPathTime (P.scenarios s₂) (R s₂) j i + ε,
      scenarioPathTime (P.scenarios s₂) (R s₂) j i)

theorem step6cThresholds_add {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (R : S → List (List C)) (i j : C) (s₁ s₂ : S) (ε : ℝ) :
    (step6cThresholds P R i j s₁ s₂ ε).1 + (step6cThresholds P R i j s₁ s₂ ε).2 =
      (P.windows i).maxWidth + (P.windows j).maxWidth + ε := by
  unfold step6cThresholds; split_ifs <;> ring

/-- Validity of path-based branching: for any `ε > 0`, every feasible TWAVRP solution `(τ, R')`
satisfying `F` satisfies either the left child forbidden-path list `F^L` or the right child
forbidden-path list `F^R` across all scenarios. -/
theorem step6c_valid {C S : Type*} [Fintype S] {P : TwavrpProblem C S}
    {R R' : S → List (List C)} {F : List (ForbiddenPath C)}
    {i j : C} (hij : i ≠ j) {s₁ s₂ : S} {ε : ℝ} (hε : 0 < ε)
    {τ : C → NonemptyInterval ℝ} (hfeas : P.IsFeasibleSolution τ R')
    (hF : ∀ s, SatisfiesForbiddenPaths (P.scenarios s) F (R' s)) :
    let d := step6cThresholds P R i j s₁ s₂ ε
    (∀ s, SatisfiesForbiddenPaths (P.scenarios s) (pathBranchLeft F i j hij d.1) (R' s)) ∨
    (∀ s, SatisfiesForbiddenPaths (P.scenarios s) (pathBranchRight F i j hij d.2) (R' s)) := by
  dsimp only
  have hsum : (P.windows i).maxWidth + (P.windows j).maxWidth <
      (step6cThresholds P R i j s₁ s₂ ε).1 + (step6cThresholds P R i j s₁ s₂ ε).2 := by
    rw [step6cThresholds_add]; linarith
  rcases satisfiesPathDisjunctions_of_feasible hfeas i j hij _ _ hsum with hleft | hright
  · exact Or.inl fun s ↦ (satisfiesForbiddenPaths_cons _ _ _ _).mpr ⟨hleft s, hF s⟩
  · exact Or.inr fun s ↦ (satisfiesForbiddenPaths_cons _ _ _ _).mpr ⟨hright s, hF s⟩

/-- Parent cut-off guarantee of path-based branching: for any violating scenario pair `(s₁, s₂)`
and any `ε` not exceeding the violation gap `d_{ij}^{s₁} + d_{ji}^{s₂} - (w_i + w_j)`, the left
child cuts off `R s₁` and the right child cuts off `R s₂`. -/
theorem step6c_cuts_off_parent {C S : Type*} [Fintype S] {P : TwavrpProblem C S}
    {R : S → List (List C)} {F : List (ForbiddenPath C)} {τ : C → NonemptyInterval ℝ}
    {i j : C} (hij : i ≠ j) {s₁ s₂ : S} {ε : ℝ}
    (hR : ∀ s, IsRouteSetFor (P.scenarios s) (R s))
    (hviol : (s₁, s₂) ∈ violatingPairs P R i j)
    (hε : ε ≤ scenarioPathTime (P.scenarios s₁) (R s₁) i j +
      scenarioPathTime (P.scenarios s₂) (R s₂) j i -
      ((P.windows i).maxWidth + (P.windows j).maxWidth)) :
    let d := step6cThresholds P R i j s₁ s₂ ε
    R s₁ ∉ feasibleRouteSetsFP (P.scenarios s₁) τ (pathBranchLeft F i j hij d.1) ∧
    R s₂ ∉ feasibleRouteSetsFP (P.scenarios s₂) τ (pathBranchRight F i j hij d.2) := by
  dsimp only; rw [mem_violatingPairs_iff] at hviol
  rcases hviol with ⟨⟨π₁, hp₁, hcont₁⟩, ⟨π₂, hp₂, hcont₂⟩, _⟩
  have hd₁ := scenarioPathTime_eq_of_mem (hR s₁) hp₁ hcont₁
  have hd₂ := scenarioPathTime_eq_of_mem (hR s₂) hp₂ hcont₂
  have hle : (step6cThresholds P R i j s₁ s₂ ε).1 ≤
        scenarioPathTime (P.scenarios s₁) (R s₁) i j ∧
      (step6cThresholds P R i j s₁ s₂ ε).2 ≤
        scenarioPathTime (P.scenarios s₂) (R s₂) j i := by
    unfold step6cThresholds; split_ifs <;> exact ⟨by linarith, by linarith⟩
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · have hlt := ((satisfiesForbiddenPaths_cons _ _ _ _).mp hmem.2).1 π₁ hp₁ hcont₁
    linarith [hd₁, hle.1]
  · have hlt := ((satisfiesForbiddenPaths_cons _ _ _ _).mp hmem.2).1 π₂ hp₂ hcont₂
    linarith [hd₂, hle.2]

end Papers.arxiv_1806_03220
