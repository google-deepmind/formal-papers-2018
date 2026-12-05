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
public import Papers.arxiv_1806_03220.Defs
public import Papers.arxiv_1806_03220.TimeWindowDisjunctions
public import Papers.arxiv_1806_03220.PathDisjunctions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Infix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Illustrative Four-Customer TWAVRP Example and Waiting-Time Non-Cut-Off

This module formalizes the four-customer, two-scenario illustrative example of Subramanyam, Wang,
and Gounaris (`arXiv:1806.03220v2`, *Transportation Research Part B: Methodological* 117:296–317,
2018) under standard Lean axioms, verifying Figures 3, 4, and 7 together with the waiting-time
non-cut-off phenomenon described in Section 4.2.

Throughout this module, the depot is represented by `none : Option (Fin 4)` (paper node `0`),
customers `0, 1, 2, 3 : Fin 4` correspond to paper customers `1, 2, 3, 4` respectively, and
scenarios `0, 1 : Fin 2` correspond to paper scenarios `s = 1, 2` respectively.

## Main declarations

- `exampleDist`, `exampleDist_symm`, `exampleDist_nonneg`, `exampleDist_triangle`,
  `exampleProblem`: the Figure 3 TWAVRP instance (`n = 4`, `S = 2`, `Q = 3`, mixed continuous and
  discrete time windows) with metric travel times and costs.
- `exampleRootRoutes`, `exampleRootRoutes_cost`, `exampleRootRoutes_feasible_exog`,
  `example_s0_cost_ge_26_and_lt_27_has_path`, `example_s1_cost_ge_25_and_lt_26_has_path`,
  `example_root_vrptwOptVal_0`, `example_root_vrptwOptVal_1`,
  `exampleRootRoutes_not_twavrp_feasible`, `exampleRootRoutes_separationOptVal_pos`: root-node VRPTW
  optimality (`26`, `25`, expected cost `25.5`) and TWAVRP infeasibility.
- `exampleLeftOptTau`, `exampleLeftOptRoutes`, `exampleRightOptTau`, `exampleRightOptRoutes`,
  `exampleLeftOpt_feasible`, `exampleRightOpt_feasible`, `exampleProblem_optVal_eq_26`: both
  globally optimal TWAVRP solutions and the exact global optimum `optVal = 26`.
- `exampleLeftFP`, `exampleRightFP`, `exampleRootRoutes_violatingPairs_3_2`,
  `exampleRootRoutes_step6cThresholds`, `exampleLeftChild_vrptwfpOptVal`,
  `exampleRightChild_vrptwfpOptVal`: Figure 7 path-based branching verification.
- `exampleProblemWidened`, `exampleRightChildWindows`, `example_rightChild_cuts_off_root_1`,
  `exampleWidened_rightChild_keeps_rootRoutes`: waiting-time non-cut-off phenomenon when the
  exogenous upper bound of paper customer 2 (Lean customer `1`) is increased from `20` to `21`.

## Source correspondence

- `paper.tex` (Sections 4.1–4.2, Figures 3, 4, and 7).
- `tikz/example_instance.tikz.tex`, `tikz/example_algorithm.tikz.tex`,
  `tikz/path_algorithm.tikz.tex`.
-/

@[expose] public section

namespace Papers.arxiv_1806_03220

/-! ### Instance Definition -/

/-- Natural-number travel time and transportation cost matrix for the illustrative example.
Nodes `none`, `some 0`, `some 1`, `some 2`, `some 3` correspond to paper nodes `0` (depot) and
customers `1, 2, 3, 4` respectively. -/
def exampleDistNat : Option (Fin 4) → Option (Fin 4) → ℕ
  | none, none => 0
  | none, some ⟨0, _⟩ => 2
  | none, some ⟨1, _⟩ => 4
  | none, some ⟨2, _⟩ => 4
  | none, some ⟨3, _⟩ => 4
  | some ⟨0, _⟩, none => 2
  | some ⟨0, _⟩, some ⟨0, _⟩ => 0
  | some ⟨0, _⟩, some ⟨1, _⟩ => 2
  | some ⟨0, _⟩, some ⟨2, _⟩ => 6
  | some ⟨0, _⟩, some ⟨3, _⟩ => 5
  | some ⟨1, _⟩, none => 4
  | some ⟨1, _⟩, some ⟨0, _⟩ => 2
  | some ⟨1, _⟩, some ⟨1, _⟩ => 0
  | some ⟨1, _⟩, some ⟨2, _⟩ => 8
  | some ⟨1, _⟩, some ⟨3, _⟩ => 6
  | some ⟨2, _⟩, none => 4
  | some ⟨2, _⟩, some ⟨0, _⟩ => 6
  | some ⟨2, _⟩, some ⟨1, _⟩ => 8
  | some ⟨2, _⟩, some ⟨2, _⟩ => 0
  | some ⟨2, _⟩, some ⟨3, _⟩ => 7
  | some ⟨3, _⟩, none => 4
  | some ⟨3, _⟩, some ⟨0, _⟩ => 5
  | some ⟨3, _⟩, some ⟨1, _⟩ => 6
  | some ⟨3, _⟩, some ⟨2, _⟩ => 7
  | some ⟨3, _⟩, some ⟨3, _⟩ => 0

/-- Real-valued symmetric travel time and cost function for the illustrative example. -/
def exampleDist (u v : Option (Fin 4)) : ℝ :=
  (exampleDistNat u v : ℝ)

@[simp]
theorem exampleDist_apply (u v : Option (Fin 4)) :
    exampleDist u v = (exampleDistNat u v : ℝ) := rfl

/-- Travel times and costs in the illustrative example are nonnegative. -/
theorem exampleDist_nonneg (u v : Option (Fin 4)) : 0 ≤ exampleDist u v :=
  Nat.cast_nonneg _

/-- Travel times and costs in the illustrative example vanish on the diagonal. -/
theorem exampleDist_self (u : Option (Fin 4)) : exampleDist u u = 0 := by
  have h : exampleDistNat u u = 0 := by revert u; decide
  rw [exampleDist_apply]; exact_mod_cast h

/-- Travel times and costs in the illustrative example are symmetric. -/
theorem exampleDist_symm (u v : Option (Fin 4)) : exampleDist u v = exampleDist v u := by
  have h : exampleDistNat u v = exampleDistNat v u := by revert u v; decide
  simp only [exampleDist_apply]; exact_mod_cast h

/-- Travel times and costs in the illustrative example satisfy the triangle inequality on all
vertex triples. -/
theorem exampleDist_triangle (u v w : Option (Fin 4)) :
    exampleDist u w ≤ exampleDist u v + exampleDist v w := by
  have h : exampleDistNat u w ≤ exampleDistNat u v + exampleDistNat v w := by
    revert u v w; decide
  simp only [exampleDist_apply]; exact_mod_cast h

/-- First candidate discrete time window `[0, 7]` for customer `3` (paper customer `4`). -/
def exampleDiscWin0 : NonemptyInterval ℝ := ⟨(0, 7), by norm_num⟩

/-- Second candidate discrete time window `[14, 22]` for customer `3` (paper customer `4`). -/
def exampleDiscWin1 : NonemptyInterval ℝ := ⟨(14, 22), by norm_num⟩

/-- Shared routing-network template for both scenarios of the illustrative example (`Q = 3`,
depot window `[0, 30]`, complete graph `⊤`, zero service times, and `exampleDist` for costs and
travel times). -/
def exampleScenario (s : Fin 2) : RoutingNetwork (Fin 4) where
  graph := ⊤
  depotWindow := ⟨(0, 30), by norm_num⟩
  capacity := 3
  capacity_nonneg := by norm_num
  cost := exampleDist
  cost_nonneg := exampleDist_nonneg
  travelTime := exampleDist
  travelTime_nonneg := exampleDist_nonneg
  demand := match s with
    | ⟨0, _⟩ => fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1
    | ⟨1, _⟩ => fun | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1
  demand_nonneg := fun i ↦ by fin_cases s <;> fin_cases i <;> norm_num
  serviceTime := fun _ ↦ 0
  serviceTime_nonneg := fun _ ↦ le_rfl

/-- Four-customer, two-scenario TWAVRP instance of the illustrative example. Customers
`0, 1, 2, 3 : Fin 4` correspond to paper customers `1, 2, 3, 4` (`0, 1, 2` continuous with width
`3` and exogenous windows `[0, 10]`, `[0, 20]`, `[0, 15]`; `3` discrete with candidate windows
`[0, 7]` and `[14, 22]`), and scenarios `0, 1 : Fin 2` correspond to paper scenarios `s = 1, 2`
with equal probability `1 / 2` and demands `(1, 3, 1, 1)` and `(3, 1, 1, 1)`. -/
noncomputable def exampleProblem : TwavrpProblem (Fin 4) (Fin 2) where
  windows
    | ⟨0, _⟩ => .continuous ⟨(0, 10), by norm_num⟩ 3 (by norm_num)
        (by change (3 : ℝ) ≤ 10 - 0; norm_num)
    | ⟨1, _⟩ => .continuous ⟨(0, 20), by norm_num⟩ 3 (by norm_num)
        (by change (3 : ℝ) ≤ 20 - 0; norm_num)
    | ⟨2, _⟩ => .continuous ⟨(0, 15), by norm_num⟩ 3 (by norm_num)
        (by change (3 : ℝ) ≤ 15 - 0; norm_num)
    | ⟨3, _⟩ => .discrete [exampleDiscWin0, exampleDiscWin1] (by decide)
        (by simp [exampleDiscWin0, exampleDiscWin1])
        (by simp [exampleDiscWin0, exampleDiscWin1]; norm_num)
  scenarios := exampleScenario
  prob := fun _ ↦ (1 : ℝ) / 2
  prob_pos := fun _ ↦ by norm_num
  sum_prob := by rw [Fin.sum_univ_two]; norm_num

private theorem exampleProblem_maxWidth_2 : (exampleProblem.windows 2).maxWidth = 3 := rfl

private theorem exampleProblem_maxWidth_3 : (exampleProblem.windows 3).maxWidth = 8 := by
  change max ((7 : ℝ) - 0) (max ((22 : ℝ) - 14) 0) = 8
  norm_num

/-! ### Private Helpers for Route Costs, Arrival Feasibility, Partitions, and Infixes -/

private theorem exampleRouteCost_singleton (s : Fin 2) (a : Fin 4) :
    routeCost (exampleScenario s) [a] =
      ((exampleDistNat none (some a) + exampleDistNat (some a) none : ℕ) : ℝ) := by
  change exampleDist none (some a) + (exampleDist (some a) none + 0) = _
  simp only [exampleDist_apply, Nat.cast_add]; ring

private theorem exampleRouteCost_pair (s : Fin 2) (a b : Fin 4) :
    routeCost (exampleScenario s) [a, b] =
      ((exampleDistNat none (some a) + exampleDistNat (some a) (some b) +
        exampleDistNat (some b) none : ℕ) : ℝ) := by
  change exampleDist none (some a) +
    (exampleDist (some a) (some b) + (exampleDist (some b) none + 0)) = _
  simp only [exampleDist_apply, Nat.cast_add]; ring

private theorem exampleRouteCost_triple (s : Fin 2) (a b c : Fin 4) :
    routeCost (exampleScenario s) [a, b, c] =
      ((exampleDistNat none (some a) + exampleDistNat (some a) (some b) +
        exampleDistNat (some b) (some c) + exampleDistNat (some c) none : ℕ) : ℝ) := by
  change exampleDist none (some a) + (exampleDist (some a) (some b) +
    (exampleDist (some b) (some c) + (exampleDist (some c) none + 0))) = _
  simp only [exampleDist_apply, Nat.cast_add]; ring

private theorem raf_singleton {s : Fin 2} {c : Fin 4} {a : Fin 4 → ℝ}
    (h1 : exampleDist none (some c) ≤ a c) (h2 : a c ≤ 30 - exampleDist (some c) none) :
    RouteArrivalFeasible (exampleScenario s) [c] a :=
  ⟨by simpa [exampleScenario] using h1, List.isChain_singleton c,
   by simpa [exampleScenario] using h2⟩

private theorem raf_pair {s : Fin 2} {c₁ c₂ : Fin 4} {a : Fin 4 → ℝ}
    (h1 : exampleDist none (some c₁) ≤ a c₁)
    (h12 : a c₁ + exampleDist (some c₁) (some c₂) ≤ a c₂)
    (h2 : a c₂ ≤ 30 - exampleDist (some c₂) none) :
    RouteArrivalFeasible (exampleScenario s) [c₁, c₂] a :=
  ⟨by simpa [exampleScenario] using h1,
   List.isChain_cons_cons.mpr ⟨by simpa [exampleScenario] using h12, List.isChain_singleton c₂⟩,
   by simpa [exampleScenario] using h2⟩

private theorem raf_triple {s : Fin 2} {c₁ c₂ c₃ : Fin 4} {a : Fin 4 → ℝ}
    (h1 : exampleDist none (some c₁) ≤ a c₁)
    (h12 : a c₁ + exampleDist (some c₁) (some c₂) ≤ a c₂)
    (h23 : a c₂ + exampleDist (some c₂) (some c₃) ≤ a c₃)
    (h3 : a c₃ ≤ 30 - exampleDist (some c₃) none) :
    RouteArrivalFeasible (exampleScenario s) [c₁, c₂, c₃] a :=
  ⟨by simpa [exampleScenario] using h1,
   List.isChain_cons_cons.mpr ⟨by simpa [exampleScenario] using h12,
     List.isChain_cons_cons.mpr ⟨by simpa [exampleScenario] using h23, List.isChain_singleton c₃⟩⟩,
   by simpa [exampleScenario] using h3⟩

private theorem demand_le_routeDemand_of_mem {C : Type*} {θ : RoutingNetwork C} {x : C} :
    ∀ {r : List C}, x ∈ r → θ.demand x ≤ routeDemand θ r
  | [], hx => (List.not_mem_nil hx).elim
  | a :: rest, hx => by
    rw [routeDemand_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · linarith [routeDemand_nonneg θ rest]
    · linarith [demand_le_routeDemand_of_mem (θ := θ) hmem, θ.demand_nonneg a]

private theorem eq_singleton_of_mem_demand_three {θ : RoutingNetwork (Fin 4)} {c₀ : Fin 4}
    {r : List (Fin 4)} (hcap : routeDemand θ r ≤ 3) (hc₀ : c₀ ∈ r)
    (hd0 : θ.demand c₀ = 3) (hd1 : ∀ i, 1 ≤ θ.demand i) : r = [c₀] := by
  match r with
  | [] => exact (List.not_mem_nil hc₀).elim
  | [a] => rw [List.mem_singleton] at hc₀; rw [hc₀]
  | a :: b :: rest =>
    exfalso
    have hsum : θ.demand a + θ.demand b + routeDemand θ rest ≤ 3 := by
      rw [routeDemand_cons, routeDemand_cons] at hcap; linarith
    rcases List.mem_cons.mp hc₀ with rfl | htail
    · linarith [hd1 b, routeDemand_nonneg θ rest]
    · rcases List.mem_cons.mp htail with rfl | hrest
      · linarith [hd1 a, routeDemand_nonneg θ rest]
      · linarith [demand_le_routeDemand_of_mem (θ := θ) hrest, hd1 a, hd1 b]

private theorem routeSetCost_append {C : Type*} (θ : RoutingNetwork C)
    (L₁ L₂ : List (List C)) :
    routeSetCost θ (L₁ ++ L₂) = routeSetCost θ L₁ + routeSetCost θ L₂ := by
  induction L₁ with
  | nil => simp
  | cons r tl ih => simp [ih, add_assoc]

private theorem partition_three_cases {α : Type*} {R : List (List α)}
    (hne : ∀ r ∈ R, r ≠ []) (hlen : R.flatten.length = 3) :
    (∃ a b c, R = [[a, b, c]]) ∨
    (∃ a b c, R = [[a, b], [c]]) ∨
    (∃ a b c, R = [[a], [b, c]]) ∨
    (∃ a b c, R = [[a], [b], [c]]) := by
  match R with
  | [] => simp at hlen
  | [r₁] =>
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hlen
    match r₁ with
    | [a, b, c] => exact Or.inl ⟨a, b, c, rfl⟩
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen
  | [r₁, r₂] =>
    have h1 := hne r₁ List.mem_cons_self
    have h2 := hne r₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append] at hlen
    match r₁, r₂ with
    | [a, b], [c] => exact Or.inr (Or.inl ⟨a, b, c, rfl⟩)
    | [a], [b, c] => exact Or.inr (Or.inr (Or.inl ⟨a, b, c, rfl⟩))
    | [], _ => exact (h1 rfl).elim
    | _, [] => exact (h2 rfl).elim
    | [_], [_] => simp at hlen
    | [_], _ :: _ :: _ :: _ | [_, _], _ :: _ :: _ | _ :: _ :: _ :: _, _ :: _ =>
      simp at hlen; omega
  | [r₁, r₂, r₃] =>
    have h1 := hne r₁ List.mem_cons_self
    have h2 := hne r₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 := hne r₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append] at hlen
    match r₁, r₂, r₃ with
    | [a], [b], [c] => exact Or.inr (Or.inr (Or.inr ⟨a, b, c, rfl⟩))
    | [], _, _ => exact (h1 rfl).elim
    | _, [], _ => exact (h2 rfl).elim
    | _, _, [] => exact (h3 rfl).elim
    | _ :: _ :: _, _ :: _, _ :: _ | _ :: _, _ :: _ :: _, _ :: _ | _ :: _, _ :: _, _ :: _ :: _ =>
      simp at hlen; omega
  | r₁ :: r₂ :: r₃ :: r₄ :: rest =>
    exfalso
    have h1 := List.length_pos_of_ne_nil (hne r₁ List.mem_cons_self)
    have h2 := List.length_pos_of_ne_nil (hne r₂ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h3 := List.length_pos_of_ne_nil
      (hne r₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have h4 := List.length_pos_of_ne_nil
      (hne r₄ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
    simp only [List.flatten_cons, List.length_append] at hlen; omega

private theorem extract_singleton_route {θ : RoutingNetwork (Fin 4)} (c₀ : Fin 4)
    {R : List (List (Fin 4))} (hR : IsRouteSetFor θ R)
    (hcap : θ.capacity = 3) (hd0 : θ.demand c₀ = 3) (hd1 : ∀ i, 1 ≤ θ.demand i) :
    ∃ R' : List (List (Fin 4)),
      routeSetCost θ R = routeCost θ [c₀] + routeSetCost θ R' ∧
      (∀ r ∈ R', r ∈ R) ∧ (∀ r ∈ R', r ≠ []) ∧
      R'.flatten.Nodup ∧ R'.flatten.length = 3 ∧ ∀ i ∈ R'.flatten, i ≠ c₀ := by
  rcases List.mem_flatten.mp ((hR.2.2 c₀).mpr (by linarith)) with ⟨r₀, hr₀R, hc₀r₀⟩
  have hr₀_eq : r₀ = [c₀] :=
    eq_singleton_of_mem_demand_three (hcap ▸ (hR.1 r₀ hr₀R).2.2.2) hc₀r₀ hd0 hd1
  subst hr₀_eq
  rcases List.append_of_mem hr₀R with ⟨L₁, L₂, rfl⟩
  have hflat : (L₁.flatten ++ c₀ :: L₂.flatten).Nodup := by
    simpa [List.flatten_append, List.flatten_cons] using hR.2.1
  refine ⟨L₁ ++ L₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [routeSetCost_append, routeSetCost_cons, routeSetCost_append]; ring
  · intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
  · intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact (hR.1 r (List.mem_append_left _ h1)).1
    · exact (hR.1 r (List.mem_append_right _ (List.mem_cons_of_mem _ h2))).1
  · rw [List.flatten_append]
    exact hflat.sublist ((List.Sublist.refl L₁.flatten).append (List.sublist_cons_self c₀ _))
  · have hlen4 : (L₁ ++ [c₀] :: L₂).flatten.length = 4 := by
      have hfin : (L₁ ++ [c₀] :: L₂).flatten.toFinset = Finset.univ := by
        ext i; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
        exact (hR.2.2 i).mpr (by linarith [hd1 i])
      have hcard := List.toFinset_card_of_nodup hR.2.1
      rw [hfin, Finset.card_univ, Fintype.card_fin] at hcard; exact hcard.symm
    rw [List.flatten_append, List.flatten_cons, List.singleton_append,
      List.length_append, List.length_cons] at hlen4
    rw [List.flatten_append, List.length_append]; omega
  · intro i hi hic; rw [hic, List.flatten_append, List.mem_append] at hi
    rcases hi with h1 | h2
    · exact (List.nodup_append.mp hflat).2.2 c₀ h1 c₀ List.mem_cons_self rfl
    · exact (List.nodup_cons.mp (List.nodup_append.mp hflat).2.1).1 h2

private theorem distinct_of_flatten_triple {α : Type*} {a b c : α} {R : List (List α)}
    (hflat : R.flatten = [a, b, c]) (hnd : R.flatten.Nodup) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rw [hflat] at hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  exact ⟨hnd.1.1, hnd.1.2, hnd.2.1⟩

private theorem isPathBetween_pair (s : Fin 2) {u v : Fin 4} (huv : u ≠ v) :
    IsPathBetween (exampleProblem.scenarios s) u v [u, v] :=
  ⟨⟨le_rfl, List.nodup_cons.mpr ⟨by simp [huv], List.nodup_singleton v⟩,
    List.isChain_cons_cons.mpr ⟨Digraph.top_adj _ _, List.isChain_singleton _⟩⟩, rfl, rfl⟩

private theorem infix_triple_cases {α : Type*} {a b c : α} {π : List α}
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

private theorem infix_pair_eq {α : Type*} {a b : α} {π : List α}
    (hinf : π <:+: [a, b]) (hlen : 2 ≤ π.length) : π = [a, b] := by
  rcases hinf with ⟨l₁, l₂, heq⟩
  rcases l₁ with _ | ⟨_, _⟩
  · rcases π with _ | ⟨_, _ | ⟨_, _ | _⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl, _⟩; rfl
    · have := congrArg List.length heq; simp at this
  · have := congrArg List.length heq; simp at this; omega

private theorem nat_partition_ge_s0 (a b c : Fin 4) (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    19 ≤ (exampleDistNat none (some a) + exampleDistNat (some a) (some b) +
        exampleDistNat (some b) none) +
      (exampleDistNat none (some c) + exampleDistNat (some c) none) ∧
    19 ≤ (exampleDistNat none (some a) + exampleDistNat (some a) none) +
      (exampleDistNat none (some b) + exampleDistNat (some b) (some c) +
        exampleDistNat (some c) none) ∧
    19 ≤ (exampleDistNat none (some a) + exampleDistNat (some a) none) +
      (exampleDistNat none (some b) + exampleDistNat (some b) none) +
      (exampleDistNat none (some c) + exampleDistNat (some c) none) := by
  revert a b c ha hb hc hab hac hbc; decide

private theorem nat_partition_ge_s1 (a b c : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    22 ≤ (exampleDistNat none (some a) + exampleDistNat (some a) (some b) +
        exampleDistNat (some b) none) +
      (exampleDistNat none (some c) + exampleDistNat (some c) none) ∧
    22 ≤ (exampleDistNat none (some a) + exampleDistNat (some a) none) +
      (exampleDistNat none (some b) + exampleDistNat (some b) (some c) +
        exampleDistNat (some c) none) ∧
    22 ≤ (exampleDistNat none (some a) + exampleDistNat (some a) none) +
      (exampleDistNat none (some b) + exampleDistNat (some b) none) +
      (exampleDistNat none (some c) + exampleDistNat (some c) none) := by
  revert a b c ha hb hc hab hac hbc; decide

/-! ### Root Node Analysis (Figures 4 & 7) -/

/-- Root-node optimal scenario route sets: `R_0 = [[0, 3, 2], [1]]` (paper `(1, 4, 3), (2)`) in
scenario `0`, and `R_1 = [[0], [2, 3, 1]]` (paper `(1), (3, 4, 2)`) in scenario `1`. -/
def exampleRootRoutes : Fin 2 → List (List (Fin 4))
  | ⟨0, _⟩ => [[0, 3, 2], [1]]
  | ⟨1, _⟩ => [[0], [2, 3, 1]]

/-- Root-node scenario routing costs are `26` and `25`, yielding expected cost `25.5`. -/
theorem exampleRootRoutes_cost :
    routeSetCost (exampleProblem.scenarios 0) (exampleRootRoutes 0) = 26 ∧
    routeSetCost (exampleProblem.scenarios 1) (exampleRootRoutes 1) = 25 ∧
    expectedRoutingCost exampleProblem exampleRootRoutes = 25.5 := by
  have h0 : routeSetCost (exampleProblem.scenarios 0) (exampleRootRoutes 0) = 26 := by
    change routeSetCost (exampleScenario 0) [[0, 3, 2], [1]] = 26
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_nil,
      exampleRouteCost_triple, exampleRouteCost_singleton]
    norm_num [exampleDistNat]
  have h1 : routeSetCost (exampleProblem.scenarios 1) (exampleRootRoutes 1) = 25 := by
    change routeSetCost (exampleScenario 1) [[0], [2, 3, 1]] = 25
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_nil,
      exampleRouteCost_singleton, exampleRouteCost_triple]
    norm_num [exampleDistNat]
  refine ⟨h0, h1, ?_⟩
  change ∑ s : Fin 2, exampleProblem.prob s *
    routeSetCost (exampleProblem.scenarios s) (exampleRootRoutes s) = 25.5
  rw [Fin.sum_univ_two, h0, h1]
  change (1 / 2 : ℝ) * 26 + (1 / 2 : ℝ) * 25 = 25.5
  norm_num

private theorem exampleRootRoutes_isRouteSetFor :
    ∀ s : Fin 2, IsRouteSetFor (exampleProblem.scenarios s) (exampleRootRoutes s) := by
  intro s; fin_cases s <;>
  · refine ⟨fun r hr ↦ ?_, by decide, fun i ↦ by
      fin_cases i <;> simp [exampleRootRoutes, exampleProblem, exampleScenario]⟩
    simp only [exampleRootRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      exact ⟨by decide, by decide, fun _ _ ↦ Digraph.top_adj _ _, by
        simp only [routeDemand_cons, routeDemand_nil, exampleProblem, exampleScenario]; norm_num⟩

private theorem exampleRootRoutes0_feasible_of {τ : Fin 4 → NonemptyInterval ℝ}
    (h0 : (2 : ℝ) ∈ τ 0) (h1 : (18 : ℝ) ∈ τ 1) (h2 : (14 : ℝ) ∈ τ 2) (h3 : (7 : ℝ) ∈ τ 3) :
    exampleRootRoutes 0 ∈ feasibleRouteSets (exampleScenario 0) τ := by
  let a₀ : Fin 4 → ℝ | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 18 | ⟨2, _⟩ => 14 | ⟨3, _⟩ => 7
  refine mem_feasibleRouteSets_iff.mpr ⟨exampleRootRoutes_isRouteSetFor 0, a₀,
    mem_arrivalTimeSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [a₀],
      fun i ↦ by fin_cases i; exacts [h0, h1, h2, h3], fun r hr ↦ ?_⟩⟩
  simp only [exampleRootRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact raf_triple (by norm_num [exampleDistNat, a₀]) (by norm_num [exampleDistNat, a₀])
      (by norm_num [exampleDistNat, a₀]) (by norm_num [exampleDistNat, a₀])
  · exact raf_singleton (by norm_num [exampleDistNat, a₀]) (by norm_num [exampleDistNat, a₀])

/-- Both root-node scenario route sets are VRPTW-feasible under the exogenous time windows. -/
theorem exampleRootRoutes_feasible_exog :
    ∀ s : Fin 2, exampleRootRoutes s ∈
      feasibleRouteSets (exampleProblem.scenarios s) exampleProblem.exogWindows := by
  intro s; fin_cases s
  · exact exampleRootRoutes0_feasible_of
      (NonemptyInterval.mem_def.mpr (by simp [exampleProblem]; norm_num))
      (NonemptyInterval.mem_def.mpr (by simp [exampleProblem]; norm_num))
      (NonemptyInterval.mem_def.mpr (by simp [exampleProblem]; norm_num))
      (NonemptyInterval.mem_def.mpr
        (by simp [exampleProblem, exampleDiscWin0, exampleDiscWin1]; norm_num))
  · let a₁ : Fin 4 → ℝ | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 18 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 12
    refine mem_feasibleRouteSets_iff.mpr ⟨exampleRootRoutes_isRouteSetFor 1, a₁,
      mem_arrivalTimeSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [a₁],
        fun i ↦ by fin_cases i <;>
          exact NonemptyInterval.mem_def.mpr (by
            simp [exampleProblem, exampleDiscWin0, exampleDiscWin1, a₁]; norm_num),
        fun r hr ↦ ?_⟩⟩
    simp only [exampleRootRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact raf_singleton (by norm_num [exampleDistNat, a₁]) (by norm_num [exampleDistNat, a₁])
    · exact raf_triple (by norm_num [exampleDistNat, a₁]) (by norm_num [exampleDistNat, a₁])
        (by norm_num [exampleDistNat, a₁]) (by norm_num [exampleDistNat, a₁])

private theorem nat_triple_s0 (a b c : Fin 4) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    18 ≤ exampleDistNat none (some a) + exampleDistNat (some a) (some b) +
      exampleDistNat (some b) (some c) + exampleDistNat (some c) none ∧
    (exampleDistNat none (some a) + exampleDistNat (some a) (some b) +
      exampleDistNat (some b) (some c) + exampleDistNat (some c) none < 19 →
      (a = 0 ∧ b = 3 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 0)) := by
  revert a b c ha1 hb1 hc1 hab hac hbc; decide

private theorem nat_triple_s1 (a b c : Fin 4) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    21 ≤ exampleDistNat none (some a) + exampleDistNat (some a) (some b) +
      exampleDistNat (some b) (some c) + exampleDistNat (some c) none ∧
    (exampleDistNat none (some a) + exampleDistNat (some a) (some b) +
      exampleDistNat (some b) (some c) + exampleDistNat (some c) none < 22 →
      (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 1 ∧ b = 3 ∧ c = 2)) := by
  revert a b c ha0 hb0 hc0 hab hac hbc; decide

private theorem example_s0_not_mem_230 {τ : Fin 4 → NonemptyInterval ℝ} (hτ0 : (τ 0).snd ≤ 10)
    {R : List (List (Fin 4))} (hR : R ∈ feasibleRouteSets (exampleScenario 0) τ) :
    [2, 3, 0] ∉ R := by
  intro hmem
  rcases (mem_feasibleRouteSets_iff.mp hR).2 with ⟨a, ha⟩
  have hraf := (mem_arrivalTimeSet_iff.mp ha).2.2 [2, 3, 0] hmem
  have hstart : (4 : ℝ) ≤ a 2 := by
    have := hraf.1; simp only [exampleScenario, exampleDist_apply, exampleDistNat] at this
    norm_num at this; exact this
  have hchain := hraf.2.1
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, exampleScenario,
    exampleDist_apply, exampleDistNat, Nat.cast_ofNat] at hchain
  have h0_ub : a 0 ≤ (τ 0).snd :=
    (NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp ha).2.1 0)).2
  linarith [hchain.1, hchain.2]

private theorem example_s0_cost_ge_26_and_lt_27_has_route {τ : Fin 4 → NonemptyInterval ℝ}
    (hτ0 : (τ 0).snd ≤ 10) {R : List (List (Fin 4))}
    (hR : R ∈ feasibleRouteSets (exampleScenario 0) τ) :
    26 ≤ routeSetCost (exampleScenario 0) R ∧
    (routeSetCost (exampleScenario 0) R < 27 → [0, 3, 2] ∈ R) := by
  have hd1 : ∀ i : Fin 4, 1 ≤ (exampleScenario 0).demand i := fun i ↦ by
    fin_cases i <;> simp [exampleScenario]
  obtain ⟨R', hcost, hsub, hne, hnd, hlen, hne1⟩ :=
    extract_singleton_route 1 (mem_feasibleRouteSets_iff.mp hR).1 rfl rfl hd1
  have hc1 : routeCost (exampleScenario 0) [1] = 8 := by
    rw [exampleRouteCost_singleton]; norm_num [exampleDistNat]
  rw [hcost, hc1]
  rcases partition_three_cases hne hlen with
    ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩
  · obtain ⟨hab, hac, hbc⟩ := distinct_of_flatten_triple rfl hnd
    have htri := nat_triple_s0 a b c (hne1 a (by simp)) (hne1 b (by simp))
      (hne1 c (by simp)) hab hac hbc
    rw [routeSetCost_cons, routeSetCost_nil, add_zero, exampleRouteCost_triple]
    have hge18R : (18 : ℝ) ≤ ((exampleDistNat none (some a) + exampleDistNat (some a) (some b) +
        exampleDistNat (some b) (some c) + exampleDistNat (some c) none : ℕ) : ℝ) := by
      exact_mod_cast htri.1
    refine ⟨by linarith, fun hlt ↦ ?_⟩
    have hlt19 : exampleDistNat none (some a) + exampleDistNat (some a) (some b) +
        exampleDistNat (some b) (some c) + exampleDistNat (some c) none < 19 := by
      have : ((exampleDistNat none (some a) + exampleDistNat (some a) (some b) +
          exampleDistNat (some b) (some c) + exampleDistNat (some c) none : ℕ) : ℝ) < 19 := by
        linarith
      exact_mod_cast this
    rcases htri.2 hlt19 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hsub [0, 3, 2] List.mem_cons_self
    · exact (example_s0_not_mem_230 hτ0 hR (hsub [2, 3, 0] List.mem_cons_self)).elim
  · obtain ⟨hab, hac, hbc⟩ := distinct_of_flatten_triple rfl hnd
    have hge := (nat_partition_ge_s0 a b c (hne1 a (by simp)) (hne1 b (by simp))
      (hne1 c (by simp)) hab hac hbc).1
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_nil, add_zero,
      exampleRouteCost_pair, exampleRouteCost_singleton]
    have hgeR : (19 : ℝ) ≤
        ((exampleDistNat none (some a) + exampleDistNat (some a) (some b) +
          exampleDistNat (some b) none : ℕ) : ℝ) +
        ((exampleDistNat none (some c) + exampleDistNat (some c) none : ℕ) : ℝ) := by
      exact_mod_cast hge
    exact ⟨by linarith, fun hlt ↦ by linarith⟩
  · obtain ⟨hab, hac, hbc⟩ := distinct_of_flatten_triple rfl hnd
    have hge := (nat_partition_ge_s0 a b c (hne1 a (by simp)) (hne1 b (by simp))
      (hne1 c (by simp)) hab hac hbc).2.1
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_nil, add_zero,
      exampleRouteCost_singleton, exampleRouteCost_pair]
    have hgeR : (19 : ℝ) ≤
        ((exampleDistNat none (some a) + exampleDistNat (some a) none : ℕ) : ℝ) +
        ((exampleDistNat none (some b) + exampleDistNat (some b) (some c) +
          exampleDistNat (some c) none : ℕ) : ℝ) := by
      exact_mod_cast hge
    exact ⟨by linarith, fun hlt ↦ by linarith⟩
  · obtain ⟨hab, hac, hbc⟩ := distinct_of_flatten_triple rfl hnd
    have hge := (nat_partition_ge_s0 a b c (hne1 a (by simp)) (hne1 b (by simp))
      (hne1 c (by simp)) hab hac hbc).2.2
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_cons, routeSetCost_nil, add_zero,
      exampleRouteCost_singleton, exampleRouteCost_singleton, exampleRouteCost_singleton]
    have hgeR : (19 : ℝ) ≤
        ((exampleDistNat none (some a) + exampleDistNat (some a) none : ℕ) : ℝ) +
        ((exampleDistNat none (some b) + exampleDistNat (some b) none : ℕ) : ℝ) +
        ((exampleDistNat none (some c) + exampleDistNat (some c) none : ℕ) : ℝ) := by
      exact_mod_cast hge
    exact ⟨by linarith, fun hlt ↦ by linarith⟩

/-- Exhaustive lower-bound classification for scenario `0` under the exogenous windows: every
feasible route set has cost at least `26`, and any feasible route set of cost strictly less than
`27` contains the `3`–`2` path `[3, 2]` (via route `[0, 3, 2]`). -/
theorem example_s0_cost_ge_26_and_lt_27_has_path {R : List (List (Fin 4))}
    (hR : R ∈ feasibleRouteSets (exampleProblem.scenarios 0) exampleProblem.exogWindows) :
    26 ≤ routeSetCost (exampleProblem.scenarios 0) R ∧
    (routeSetCost (exampleProblem.scenarios 0) R < 27 → RouteSetContainsPath R [3, 2]) := by
  obtain ⟨hge, hlt⟩ := example_s0_cost_ge_26_and_lt_27_has_route (le_refl (10 : ℝ)) hR
  exact ⟨hge, fun h ↦ ⟨[0, 3, 2], hlt h, ⟨[0], [], rfl⟩⟩⟩

private theorem example_s1_not_mem_132 {τ : Fin 4 → NonemptyInterval ℝ} (hτ2 : (τ 2).snd ≤ 15)
    {R : List (List (Fin 4))} (hR : R ∈ feasibleRouteSets (exampleScenario 1) τ) :
    [1, 3, 2] ∉ R := by
  intro hmem
  rcases (mem_feasibleRouteSets_iff.mp hR).2 with ⟨a, ha⟩
  have hraf := (mem_arrivalTimeSet_iff.mp ha).2.2 [1, 3, 2] hmem
  have hstart : (4 : ℝ) ≤ a 1 := by
    have := hraf.1; simp only [exampleScenario, exampleDist_apply, exampleDistNat] at this
    norm_num at this; exact this
  have hchain := hraf.2.1
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, exampleScenario,
    exampleDist_apply, exampleDistNat, Nat.cast_ofNat] at hchain
  have h2_ub : a 2 ≤ (τ 2).snd :=
    (NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp ha).2.1 2)).2
  linarith [hchain.1, hchain.2]

private theorem example_s1_cost_ge_25_and_lt_26_has_route {τ : Fin 4 → NonemptyInterval ℝ}
    (hτ2 : (τ 2).snd ≤ 15) {R : List (List (Fin 4))}
    (hR : R ∈ feasibleRouteSets (exampleScenario 1) τ) :
    25 ≤ routeSetCost (exampleScenario 1) R ∧
    (routeSetCost (exampleScenario 1) R < 26 → [2, 3, 1] ∈ R) := by
  have hd1 : ∀ i : Fin 4, 1 ≤ (exampleScenario 1).demand i := fun i ↦ by
    fin_cases i <;> simp [exampleScenario]
  obtain ⟨R', hcost, hsub, hne, hnd, hlen, hne0⟩ :=
    extract_singleton_route 0 (mem_feasibleRouteSets_iff.mp hR).1 rfl rfl hd1
  have hc0 : routeCost (exampleScenario 1) [0] = 4 := by
    rw [exampleRouteCost_singleton]; norm_num [exampleDistNat]
  rw [hcost, hc0]
  rcases partition_three_cases hne hlen with
    ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩
  · obtain ⟨hab, hac, hbc⟩ := distinct_of_flatten_triple rfl hnd
    have htri := nat_triple_s1 a b c (hne0 a (by simp)) (hne0 b (by simp))
      (hne0 c (by simp)) hab hac hbc
    rw [routeSetCost_cons, routeSetCost_nil, add_zero, exampleRouteCost_triple]
    have hge21R : (21 : ℝ) ≤ ((exampleDistNat none (some a) + exampleDistNat (some a) (some b) +
        exampleDistNat (some b) (some c) + exampleDistNat (some c) none : ℕ) : ℝ) := by
      exact_mod_cast htri.1
    refine ⟨by linarith, fun hlt ↦ ?_⟩
    have hlt22 : exampleDistNat none (some a) + exampleDistNat (some a) (some b) +
        exampleDistNat (some b) (some c) + exampleDistNat (some c) none < 22 := by
      have : ((exampleDistNat none (some a) + exampleDistNat (some a) (some b) +
          exampleDistNat (some b) (some c) + exampleDistNat (some c) none : ℕ) : ℝ) < 22 := by
        linarith
      exact_mod_cast this
    rcases htri.2 hlt22 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hsub [2, 3, 1] List.mem_cons_self
    · exact (example_s1_not_mem_132 hτ2 hR (hsub [1, 3, 2] List.mem_cons_self)).elim
  · obtain ⟨hab, hac, hbc⟩ := distinct_of_flatten_triple rfl hnd
    have hge := (nat_partition_ge_s1 a b c (hne0 a (by simp)) (hne0 b (by simp))
      (hne0 c (by simp)) hab hac hbc).1
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_nil, add_zero,
      exampleRouteCost_pair, exampleRouteCost_singleton]
    have hgeR : (22 : ℝ) ≤
        ((exampleDistNat none (some a) + exampleDistNat (some a) (some b) +
          exampleDistNat (some b) none : ℕ) : ℝ) +
        ((exampleDistNat none (some c) + exampleDistNat (some c) none : ℕ) : ℝ) := by
      exact_mod_cast hge
    exact ⟨by linarith, fun hlt ↦ by linarith⟩
  · obtain ⟨hab, hac, hbc⟩ := distinct_of_flatten_triple rfl hnd
    have hge := (nat_partition_ge_s1 a b c (hne0 a (by simp)) (hne0 b (by simp))
      (hne0 c (by simp)) hab hac hbc).2.1
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_nil, add_zero,
      exampleRouteCost_singleton, exampleRouteCost_pair]
    have hgeR : (22 : ℝ) ≤
        ((exampleDistNat none (some a) + exampleDistNat (some a) none : ℕ) : ℝ) +
        ((exampleDistNat none (some b) + exampleDistNat (some b) (some c) +
          exampleDistNat (some c) none : ℕ) : ℝ) := by
      exact_mod_cast hge
    exact ⟨by linarith, fun hlt ↦ by linarith⟩
  · obtain ⟨hab, hac, hbc⟩ := distinct_of_flatten_triple rfl hnd
    have hge := (nat_partition_ge_s1 a b c (hne0 a (by simp)) (hne0 b (by simp))
      (hne0 c (by simp)) hab hac hbc).2.2
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_cons, routeSetCost_nil, add_zero,
      exampleRouteCost_singleton, exampleRouteCost_singleton, exampleRouteCost_singleton]
    have hgeR : (22 : ℝ) ≤
        ((exampleDistNat none (some a) + exampleDistNat (some a) none : ℕ) : ℝ) +
        ((exampleDistNat none (some b) + exampleDistNat (some b) none : ℕ) : ℝ) +
        ((exampleDistNat none (some c) + exampleDistNat (some c) none : ℕ) : ℝ) := by
      exact_mod_cast hge
    exact ⟨by linarith, fun hlt ↦ by linarith⟩

/-- Exhaustive lower-bound classification for scenario `1` under the exogenous windows: every
feasible route set has cost at least `25`, and any feasible route set of cost strictly less than
`26` contains the `2`–`3` path `[2, 3]` (via route `[2, 3, 1]`). -/
theorem example_s1_cost_ge_25_and_lt_26_has_path {R : List (List (Fin 4))}
    (hR : R ∈ feasibleRouteSets (exampleProblem.scenarios 1) exampleProblem.exogWindows) :
    25 ≤ routeSetCost (exampleProblem.scenarios 1) R ∧
    (routeSetCost (exampleProblem.scenarios 1) R < 26 → RouteSetContainsPath R [2, 3]) := by
  obtain ⟨hge, hlt⟩ := example_s1_cost_ge_25_and_lt_26_has_route (le_refl (15 : ℝ)) hR
  exact ⟨hge, fun h ↦ ⟨[2, 3, 1], hlt h, ⟨[], [1], rfl⟩⟩⟩

/-- At the root node, scenario `0` has exact VRPTW optimal value `26`. -/
theorem example_root_vrptwOptVal_0 :
    vrptwOptVal (exampleProblem.scenarios 0) exampleProblem.exogWindows = (26 : EReal) := by
  refine le_antisymm ?_ (le_sInf ?_)
  · exact (vrptwOptVal_le_of_mem (exampleRootRoutes_feasible_exog 0)).trans
      (by rw [exampleRootRoutes_cost.1]; norm_cast)
  · rintro _ ⟨R, hR, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (example_s0_cost_ge_26_and_lt_27_has_path hR).1

/-- At the root node, scenario `1` has exact VRPTW optimal value `25`. -/
theorem example_root_vrptwOptVal_1 :
    vrptwOptVal (exampleProblem.scenarios 1) exampleProblem.exogWindows = (25 : EReal) := by
  refine le_antisymm ?_ (le_sInf ?_)
  · exact (vrptwOptVal_le_of_mem (exampleRootRoutes_feasible_exog 1)).trans
      (by rw [exampleRootRoutes_cost.2.1]; norm_cast)
  · rintro _ ⟨R, hR, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (example_s1_cost_ge_25_and_lt_26_has_path hR).1

private theorem examplePath_3_2_time (s : Fin 2) :
    pathTravelTime (exampleProblem.scenarios s) [3, 2] = 7 := by
  rw [pathTravelTime_cons_cons, pathTravelTime_singleton]
  simp [exampleProblem, exampleScenario, exampleDistNat]

private theorem examplePath_2_3_time (s : Fin 2) :
    pathTravelTime (exampleProblem.scenarios s) [2, 3] = 7 := by
  rw [pathTravelTime_cons_cons, pathTravelTime_singleton]
  simp [exampleProblem, exampleScenario, exampleDistNat]

/-- No endogenous time window assignment makes the root-node route sets TWAVRP-feasible, since
scenario `0` contains the `3`–`2` path `[3, 2]` (time `7`) and scenario `1` contains the reverse
`2`–`3` path `[2, 3]` (time `7`), violating the path-based disjunction for `w_3 + w_2 = 11 < 14`. -/
theorem exampleRootRoutes_not_twavrp_feasible :
    ¬ ∃ τ, exampleProblem.IsFeasibleSolution τ exampleRootRoutes := by
  rintro ⟨τ, hfeas⟩
  have hsum : (exampleProblem.windows 3).maxWidth + (exampleProblem.windows 2).maxWidth <
      (7 : ℝ) + 7 := by
    rw [exampleProblem_maxWidth_3, exampleProblem_maxWidth_2]; norm_num
  rcases satisfiesPathDisjunctions_of_feasible hfeas 3 2 (by decide) 7 7 hsum with hL | hR
  · have hlt := hL 0 [3, 2] (isPathBetween_pair 0 (by decide))
      ⟨[0, 3, 2], List.mem_cons_self, ⟨[0], [], rfl⟩⟩
    linarith [examplePath_3_2_time 0]
  · have hlt := hR 1 [2, 3] (isPathBetween_pair 1 (by decide))
      ⟨[2, 3, 1], List.mem_cons_of_mem _ List.mem_cons_self, ⟨[], [1], rfl⟩⟩
    linarith [examplePath_2_3_time 1]

/-- The separation MILP at the root node has strictly positive optimal objective value. -/
theorem exampleRootRoutes_separationOptVal_pos :
    0 < separationOptVal exampleProblem exampleRootRoutes exampleProblem.exogWindows := by
  by_contra hle; push Not at hle
  exact exampleRootRoutes_not_twavrp_feasible
    ((separationOptVal_exog_le_zero_iff_exists_feasibleSolution exampleProblem exampleRootRoutes
      exampleRootRoutes_feasible_exog).mp hle)

/-! ### Global TWAVRP Optimality and Both Optimal Solutions (Figures 4 & 7) -/

/-- Optimal endogenous time window assignment for the left-child optimal solution:
`([7, 10], [17, 20], [4, 7], [14, 22])`. -/
def exampleLeftOptTau : Fin 4 → NonemptyInterval ℝ
  | ⟨0, _⟩ => ⟨(7, 10), by norm_num⟩
  | ⟨1, _⟩ => ⟨(17, 20), by norm_num⟩
  | ⟨2, _⟩ => ⟨(4, 7), by norm_num⟩
  | ⟨3, _⟩ => exampleDiscWin1

/-- Scenario route sets of the left-child optimal solution: `R_0 = [[2, 0, 3], [1]]` (paper
`(3, 1, 4), (2)`) and `R_1 = [[0], [2, 3, 1]]` (paper `(1), (3, 4, 2)`). -/
def exampleLeftOptRoutes : Fin 2 → List (List (Fin 4))
  | ⟨0, _⟩ => [[2, 0, 3], [1]]
  | ⟨1, _⟩ => [[0], [2, 3, 1]]

/-- Optimal endogenous time window assignment for the right-child optimal solution:
`([2, 5], [17, 20], [12, 15], [0, 7])`. -/
def exampleRightOptTau : Fin 4 → NonemptyInterval ℝ
  | ⟨0, _⟩ => ⟨(2, 5), by norm_num⟩
  | ⟨1, _⟩ => ⟨(17, 20), by norm_num⟩
  | ⟨2, _⟩ => ⟨(12, 15), by norm_num⟩
  | ⟨3, _⟩ => exampleDiscWin0

/-- Scenario route sets of the right-child optimal solution: `R_0 = [[0, 3, 2], [1]]` (paper
`(1, 4, 3), (2)`) and `R_1 = [[0], [3, 1], [2]]` (paper `(1), (4, 2), (3)`). -/
def exampleRightOptRoutes : Fin 2 → List (List (Fin 4))
  | ⟨0, _⟩ => [[0, 3, 2], [1]]
  | ⟨1, _⟩ => [[0], [3, 1], [2]]

/-- The left-child solution `(exampleLeftOptTau, exampleLeftOptRoutes)` is TWAVRP-feasible with
expected routing cost `26` (scenario costs `27` and `25`). -/
theorem exampleLeftOpt_feasible :
    exampleProblem.IsFeasibleSolution exampleLeftOptTau exampleLeftOptRoutes ∧
    expectedRoutingCost exampleProblem exampleLeftOptRoutes = 26 := by
  have hτ : exampleProblem.IsFeasibleAssignment exampleLeftOptTau := by
    rw [exampleProblem.isFeasibleAssignment_iff]
    intro i; fin_cases i
    · exact ⟨NonemptyInterval.le_def.mpr ⟨by norm_num [exampleLeftOptTau],
        by norm_num [exampleLeftOptTau]⟩, by change (10 : ℝ) - 7 = 3; norm_num⟩
    · exact ⟨NonemptyInterval.le_def.mpr ⟨by norm_num [exampleLeftOptTau],
        by norm_num [exampleLeftOptTau]⟩, by change (20 : ℝ) - 17 = 3; norm_num⟩
    · exact ⟨NonemptyInterval.le_def.mpr ⟨by norm_num [exampleLeftOptTau],
        by norm_num [exampleLeftOptTau]⟩, by change (7 : ℝ) - 4 = 3; norm_num⟩
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  have hR : ∀ s : Fin 2, exampleLeftOptRoutes s ∈
      feasibleRouteSets (exampleProblem.scenarios s) exampleLeftOptTau := by
    intro s; fin_cases s
    · let a₀ : Fin 4 → ℝ | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 20 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 15
      refine mem_feasibleRouteSets_iff.mpr ⟨⟨fun r hr ↦ ?_, by decide, fun i ↦ by
        fin_cases i <;> simp [exampleLeftOptRoutes, exampleProblem, exampleScenario]⟩, a₀,
        mem_arrivalTimeSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [a₀],
          fun i ↦ by fin_cases i <;>
            exact NonemptyInterval.mem_def.mpr (by
              simp [exampleLeftOptTau, exampleDiscWin1, a₀]; norm_num),
          fun r hr ↦ ?_⟩⟩
      · simp only [exampleLeftOptRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
          exact ⟨by decide, by decide, fun _ _ ↦ Digraph.top_adj _ _, by
            simp only [routeDemand_cons, routeDemand_nil, exampleProblem, exampleScenario]
            norm_num⟩
      · simp only [exampleLeftOptRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact raf_triple (by norm_num [exampleDistNat, a₀]) (by norm_num [exampleDistNat, a₀])
            (by norm_num [exampleDistNat, a₀]) (by norm_num [exampleDistNat, a₀])
        · exact raf_singleton (by norm_num [exampleDistNat, a₀])
            (by norm_num [exampleDistNat, a₀])
    · let a₁ : Fin 4 → ℝ | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 20 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 14
      refine mem_feasibleRouteSets_iff.mpr ⟨exampleRootRoutes_isRouteSetFor 1, a₁,
        mem_arrivalTimeSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [a₁],
          fun i ↦ by fin_cases i <;>
            exact NonemptyInterval.mem_def.mpr (by
              simp [exampleLeftOptTau, exampleDiscWin1, a₁]; norm_num),
          fun r hr ↦ ?_⟩⟩
      simp only [exampleLeftOptRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact raf_singleton (by norm_num [exampleDistNat, a₁]) (by norm_num [exampleDistNat, a₁])
      · exact raf_triple (by norm_num [exampleDistNat, a₁]) (by norm_num [exampleDistNat, a₁])
          (by norm_num [exampleDistNat, a₁]) (by norm_num [exampleDistNat, a₁])
  refine ⟨(exampleProblem.isFeasibleSolution_iff _ _).mpr ⟨hτ, hR⟩, ?_⟩
  have h0 : routeSetCost (exampleProblem.scenarios 0) (exampleLeftOptRoutes 0) = 27 := by
    change routeSetCost (exampleScenario 0) [[2, 0, 3], [1]] = 27
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_nil,
      exampleRouteCost_triple, exampleRouteCost_singleton]
    norm_num [exampleDistNat]
  have h1 : routeSetCost (exampleProblem.scenarios 1) (exampleLeftOptRoutes 1) = 25 :=
    exampleRootRoutes_cost.2.1
  change ∑ s : Fin 2, exampleProblem.prob s *
    routeSetCost (exampleProblem.scenarios s) (exampleLeftOptRoutes s) = 26
  rw [Fin.sum_univ_two, h0, h1]
  change (1 / 2 : ℝ) * 27 + (1 / 2 : ℝ) * 25 = 26; norm_num

/-- The right-child solution `(exampleRightOptTau, exampleRightOptRoutes)` is TWAVRP-feasible with
expected routing cost `26` (scenario costs `26` and `26`). -/
theorem exampleRightOpt_feasible :
    exampleProblem.IsFeasibleSolution exampleRightOptTau exampleRightOptRoutes ∧
    expectedRoutingCost exampleProblem exampleRightOptRoutes = 26 := by
  have hτ : exampleProblem.IsFeasibleAssignment exampleRightOptTau := by
    rw [exampleProblem.isFeasibleAssignment_iff]
    intro i; fin_cases i
    · exact ⟨NonemptyInterval.le_def.mpr ⟨by norm_num [exampleRightOptTau],
        by norm_num [exampleRightOptTau]⟩, by change (5 : ℝ) - 2 = 3; norm_num⟩
    · exact ⟨NonemptyInterval.le_def.mpr ⟨by norm_num [exampleRightOptTau],
        by norm_num [exampleRightOptTau]⟩, by change (20 : ℝ) - 17 = 3; norm_num⟩
    · exact ⟨NonemptyInterval.le_def.mpr ⟨by norm_num [exampleRightOptTau],
        by norm_num [exampleRightOptTau]⟩, by change (15 : ℝ) - 12 = 3; norm_num⟩
    · exact List.mem_cons_self
  have hR : ∀ s : Fin 2, exampleRightOptRoutes s ∈
      feasibleRouteSets (exampleProblem.scenarios s) exampleRightOptTau := by
    intro s; fin_cases s
    · exact exampleRootRoutes0_feasible_of
        (NonemptyInterval.mem_def.mpr (by simp [exampleRightOptTau]; norm_num))
        (NonemptyInterval.mem_def.mpr (by simp [exampleRightOptTau]; norm_num))
        (NonemptyInterval.mem_def.mpr (by simp [exampleRightOptTau]; norm_num))
        (NonemptyInterval.mem_def.mpr (by simp [exampleRightOptTau, exampleDiscWin0]))
    · let a₁ : Fin 4 → ℝ | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 18 | ⟨2, _⟩ => 14 | ⟨3, _⟩ => 7
      refine mem_feasibleRouteSets_iff.mpr ⟨⟨fun r hr ↦ ?_, by decide, fun i ↦ by
        fin_cases i <;> simp [exampleRightOptRoutes, exampleProblem, exampleScenario]⟩, a₁,
        mem_arrivalTimeSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [a₁],
          fun i ↦ by fin_cases i <;>
            exact NonemptyInterval.mem_def.mpr (by
              simp only [exampleRightOptTau, exampleDiscWin0, a₁]; norm_num),
          fun r hr ↦ ?_⟩⟩
      · simp only [exampleRightOptRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;>
          exact ⟨by decide, by decide, fun _ _ ↦ Digraph.top_adj _ _, by
            simp only [routeDemand_cons, routeDemand_nil, exampleProblem, exampleScenario]
            norm_num⟩
      · simp only [exampleRightOptRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact raf_singleton (by norm_num [exampleDistNat, a₁])
            (by norm_num [exampleDistNat, a₁])
        · exact raf_pair (by norm_num [exampleDistNat, a₁]) (by norm_num [exampleDistNat, a₁])
            (by norm_num [exampleDistNat, a₁])
        · exact raf_singleton (by norm_num [exampleDistNat, a₁])
            (by norm_num [exampleDistNat, a₁])
  refine ⟨(exampleProblem.isFeasibleSolution_iff _ _).mpr ⟨hτ, hR⟩, ?_⟩
  have h0 : routeSetCost (exampleProblem.scenarios 0) (exampleRightOptRoutes 0) = 26 :=
    exampleRootRoutes_cost.1
  have h1 : routeSetCost (exampleProblem.scenarios 1) (exampleRightOptRoutes 1) = 26 := by
    change routeSetCost (exampleScenario 1) [[0], [3, 1], [2]] = 26
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_cons, routeSetCost_nil,
      exampleRouteCost_singleton, exampleRouteCost_pair, exampleRouteCost_singleton]
    norm_num [exampleDistNat]
  change ∑ s : Fin 2, exampleProblem.prob s *
    routeSetCost (exampleProblem.scenarios s) (exampleRightOptRoutes s) = 26
  rw [Fin.sum_univ_two, h0, h1]
  change (1 / 2 : ℝ) * 26 + (1 / 2 : ℝ) * 26 = 26; norm_num

/-- Exact global TWAVRP optimal value of the illustrative example: `exampleProblem.optVal = 26`,
attained by both `exampleLeftOptRoutes` and `exampleRightOptRoutes`. -/
theorem exampleProblem_optVal_eq_26 : exampleProblem.optVal = (26 : EReal) := by
  refine le_antisymm ?_ (le_sInf ?_)
  · exact (exampleProblem.optVal_le_of_feasible exampleLeftOpt_feasible.1).trans
      (by rw [exampleLeftOpt_feasible.2]; norm_cast)
  · rintro _ ⟨τ, R, hfeas, rfl⟩
    refine EReal.coe_le_coe_iff.mpr ?_
    have hτ_le := exampleProblem.le_exogWindows_of_feasible
      ((exampleProblem.isFeasibleSolution_iff τ R).mp hfeas).1
    have hR0 : R 0 ∈ feasibleRouteSets (exampleProblem.scenarios 0) exampleProblem.exogWindows :=
      feasibleRouteSets_mono _ hτ_le (((exampleProblem.isFeasibleSolution_iff τ R).mp hfeas).2 0)
    have hR1 : R 1 ∈ feasibleRouteSets (exampleProblem.scenarios 1) exampleProblem.exogWindows :=
      feasibleRouteSets_mono _ hτ_le (((exampleProblem.isFeasibleSolution_iff τ R).mp hfeas).2 1)
    obtain ⟨hc0_ge, hc0_lt⟩ := example_s0_cost_ge_26_and_lt_27_has_path hR0
    obtain ⟨hc1_ge, hc1_lt⟩ := example_s1_cost_ge_25_and_lt_26_has_path hR1
    have hor : 27 ≤ routeSetCost (exampleProblem.scenarios 0) (R 0) ∨
        26 ≤ routeSetCost (exampleProblem.scenarios 1) (R 1) := by
      by_contra hboth; push Not at hboth
      have hsum : (exampleProblem.windows 3).maxWidth + (exampleProblem.windows 2).maxWidth <
          (7 : ℝ) + 7 := by
        rw [exampleProblem_maxWidth_3, exampleProblem_maxWidth_2]; norm_num
      rcases satisfiesPathDisjunctions_of_feasible hfeas 3 2 (by decide) 7 7 hsum with hL | hR
      · linarith [hL 0 [3, 2] (isPathBetween_pair 0 (by decide)) (hc0_lt hboth.1),
          examplePath_3_2_time 0]
      · linarith [hR 1 [2, 3] (isPathBetween_pair 1 (by decide)) (hc1_lt hboth.2),
          examplePath_2_3_time 1]
    change (26 : ℝ) ≤ ∑ s : Fin 2, exampleProblem.prob s *
      routeSetCost (exampleProblem.scenarios s) (R s)
    rw [Fin.sum_univ_two]
    change (26 : ℝ) ≤ (1 / 2 : ℝ) * routeSetCost (exampleProblem.scenarios 0) (R 0) +
      (1 / 2 : ℝ) * routeSetCost (exampleProblem.scenarios 1) (R 1)
    rcases hor with h27 | h26 <;> linarith

/-! ### Path-Based Branching Verification (Figure 7) -/

/-- Scenario path travel time along the `3`–`2` path in `exampleRootRoutes 0` equals `7`. -/
theorem exampleRootRoutes_scenarioPathTime_3_2 :
    scenarioPathTime (exampleProblem.scenarios 0) (exampleRootRoutes 0) 3 2 = 7 := by
  rw [scenarioPathTime_eq_of_mem (exampleRootRoutes_isRouteSetFor 0)
    (isPathBetween_pair 0 (by decide)) ⟨[0, 3, 2], List.mem_cons_self, ⟨[0], [], rfl⟩⟩]
  exact examplePath_3_2_time 0

/-- Scenario path travel time along the `2`–`3` path in `exampleRootRoutes 1` equals `7`. -/
theorem exampleRootRoutes_scenarioPathTime_2_3 :
    scenarioPathTime (exampleProblem.scenarios 1) (exampleRootRoutes 1) 2 3 = 7 := by
  rw [scenarioPathTime_eq_of_mem (exampleRootRoutes_isRouteSetFor 1)
    (isPathBetween_pair 1 (by decide))
    ⟨[2, 3, 1], List.mem_cons_of_mem _ List.mem_cons_self, ⟨[], [1], rfl⟩⟩]
  exact examplePath_2_3_time 1

/-- The scenario pair `(0, 1)` violates the path-based disjunction for customer pair `(3, 2)`
(paper pair `(4, 3)`) at the root node. -/
theorem exampleRootRoutes_violatingPairs_3_2 :
    (0, 1) ∈ violatingPairs exampleProblem exampleRootRoutes 3 2 := by
  rw [mem_violatingPairs_iff]
  refine ⟨⟨[3, 2], isPathBetween_pair 0 (by decide),
      ⟨[0, 3, 2], List.mem_cons_self, ⟨[0], [], rfl⟩⟩⟩,
    ⟨[2, 3], isPathBetween_pair 1 (by decide),
      ⟨[2, 3, 1], List.mem_cons_of_mem _ List.mem_cons_self, ⟨[], [1], rfl⟩⟩⟩, ?_⟩
  rw [exampleProblem_maxWidth_3, exampleProblem_maxWidth_2,
    exampleRootRoutes_scenarioPathTime_3_2, exampleRootRoutes_scenarioPathTime_2_3]
  norm_num

/-- With `ε = 1`, Step 6'c produces thresholds `(d₁⋆, d₂⋆) = (7, 5)` for customer pair `(3, 2)`
(paper `(4, 3)`), matching Figure 7: forbid `4`–`3` paths of time `≥ 7` in the left child and
`3`–`4` paths of time `≥ 5` in the right child. -/
theorem exampleRootRoutes_step6cThresholds :
    step6cThresholds exampleProblem exampleRootRoutes 3 2 0 1 1 = (7, 5) := by
  change (if scenarioPathTime (exampleProblem.scenarios 0) (exampleRootRoutes 0) 3 2 ≤
      scenarioPathTime (exampleProblem.scenarios 1) (exampleRootRoutes 1) 2 3 then
    (scenarioPathTime (exampleProblem.scenarios 0) (exampleRootRoutes 0) 3 2,
      (exampleProblem.windows 3).maxWidth + (exampleProblem.windows 2).maxWidth -
        scenarioPathTime (exampleProblem.scenarios 0) (exampleRootRoutes 0) 3 2 + 1)
  else
    ((exampleProblem.windows 3).maxWidth + (exampleProblem.windows 2).maxWidth -
        scenarioPathTime (exampleProblem.scenarios 1) (exampleRootRoutes 1) 2 3 + 1,
      scenarioPathTime (exampleProblem.scenarios 1) (exampleRootRoutes 1) 2 3)) = (7, 5)
  rw [exampleRootRoutes_scenarioPathTime_3_2, exampleRootRoutes_scenarioPathTime_2_3,
    exampleProblem_maxWidth_3, exampleProblem_maxWidth_2]
  norm_num

/-- Left-child forbidden-path constraint of Figure 7: no `3`–`2` (paper `4`–`3`) path of travel
time `≥ 7`. -/
def exampleLeftFP : List (ForbiddenPath (Fin 4)) :=
  [⟨3, 2, by decide, 7⟩]

/-- Right-child forbidden-path constraint of Figure 7: no `2`–`3` (paper `3`–`4`) path of travel
time `≥ 5`. -/
def exampleRightFP : List (ForbiddenPath (Fin 4)) :=
  [⟨2, 3, by decide, 5⟩]

private theorem exampleLeftOptRoutes_sat_leftFP :
    ∀ s : Fin 2, SatisfiesForbiddenPaths (exampleProblem.scenarios s) exampleLeftFP
      (exampleLeftOptRoutes s) := by
  intro s; rw [exampleLeftFP, satisfiesForbiddenPaths_cons]
  refine ⟨fun π hp hcont ↦ ?_, satisfiesForbiddenPaths_nil _ _⟩
  exfalso; rcases hcont with ⟨r, hr, hinf⟩; have hlen := hp.1.1
  fin_cases s
  · simp only [exampleLeftOptRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rcases infix_triple_cases hinf hlen with rfl | rfl | rfl <;>
        exact absurd hp.2.1 (by decide)
    · have := hinf.length_le; simp at this; omega
  · simp only [exampleLeftOptRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have := hinf.length_le; simp at this; omega
    · rcases infix_triple_cases hinf hlen with rfl | rfl | rfl
      · exact absurd hp.2.1 (by decide)
      · exact absurd hp.2.2 (by decide)
      · exact absurd hp.2.1 (by decide)

private theorem exampleRightOptRoutes_sat_rightFP :
    ∀ s : Fin 2, SatisfiesForbiddenPaths (exampleProblem.scenarios s) exampleRightFP
      (exampleRightOptRoutes s) := by
  intro s; rw [exampleRightFP, satisfiesForbiddenPaths_cons]
  refine ⟨fun π hp hcont ↦ ?_, satisfiesForbiddenPaths_nil _ _⟩
  exfalso; rcases hcont with ⟨r, hr, hinf⟩; have hlen := hp.1.1
  fin_cases s
  · simp only [exampleRightOptRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rcases infix_triple_cases hinf hlen with rfl | rfl | rfl <;>
        exact absurd hp.2.1 (by decide)
    · have := hinf.length_le; simp at this; omega
  · simp only [exampleRightOptRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · have := hinf.length_le; simp at this; omega
    · rw [infix_pair_eq hinf hlen] at hp; exact absurd hp.2.1 (by decide)
    · have := hinf.length_le; simp at this; omega

/-- Figure 7 left child (`F = {(3, 2, 7)}`): cuts off the root route set in scenario `0`, has exact
`VRPTWFP` optimal values `27` and `25` attained by `exampleLeftOptRoutes`, and yields a globally
optimal TWAVRP solution of expected cost `26`. -/
theorem exampleLeftChild_vrptwfpOptVal :
    exampleRootRoutes 0 ∉
      feasibleRouteSetsFP (exampleProblem.scenarios 0) exampleProblem.exogWindows exampleLeftFP ∧
    (∀ s : Fin 2, exampleLeftOptRoutes s ∈
      feasibleRouteSetsFP (exampleProblem.scenarios s) exampleProblem.exogWindows exampleLeftFP) ∧
    vrptwfpOptVal (exampleProblem.scenarios 0) exampleProblem.exogWindows exampleLeftFP =
      (27 : EReal) ∧
    vrptwfpOptVal (exampleProblem.scenarios 1) exampleProblem.exogWindows exampleLeftFP =
      (25 : EReal) := by
  have hcut : exampleRootRoutes 0 ∉
      feasibleRouteSetsFP (exampleProblem.scenarios 0)
        exampleProblem.exogWindows exampleLeftFP := by
    intro hmem
    have hlt := ((satisfiesForbiddenPaths_cons _ _ _ _).mp
      (mem_feasibleRouteSetsFP_iff.mp hmem).2).1 [3, 2]
      (isPathBetween_pair 0 (by decide)) ⟨[0, 3, 2], List.mem_cons_self, ⟨[0], [], rfl⟩⟩
    dsimp only at hlt; linarith [examplePath_3_2_time 0]
  have hτ_le := exampleProblem.le_exogWindows_of_feasible
    ((exampleProblem.isFeasibleSolution_iff _ _).mp exampleLeftOpt_feasible.1).1
  have hmem : ∀ s : Fin 2, exampleLeftOptRoutes s ∈
      feasibleRouteSetsFP (exampleProblem.scenarios s) exampleProblem.exogWindows exampleLeftFP :=
    fun s ↦ mem_feasibleRouteSetsFP_iff.mpr
      ⟨feasibleRouteSets_mono _ hτ_le
        (((exampleProblem.isFeasibleSolution_iff _ _).mp exampleLeftOpt_feasible.1).2 s),
       exampleLeftOptRoutes_sat_leftFP s⟩
  have hc0 : routeSetCost (exampleProblem.scenarios 0) (exampleLeftOptRoutes 0) = 27 := by
    change routeSetCost (exampleScenario 0) [[2, 0, 3], [1]] = 27
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_nil,
      exampleRouteCost_triple, exampleRouteCost_singleton]
    norm_num [exampleDistNat]
  have hc1 : routeSetCost (exampleProblem.scenarios 1) (exampleLeftOptRoutes 1) = 25 :=
    exampleRootRoutes_cost.2.1
  have hopt0 : vrptwfpOptVal (exampleProblem.scenarios 0) exampleProblem.exogWindows
      exampleLeftFP = (27 : EReal) := by
    refine le_antisymm ?_ (le_sInf ?_)
    · exact (vrptwfpOptVal_le_of_mem (hmem 0)).trans (by rw [hc0]; norm_cast)
    · rintro _ ⟨R, hR, rfl⟩
      refine EReal.coe_le_coe_iff.mpr ?_
      by_contra hlt; push Not at hlt
      have hcont := (example_s0_cost_ge_26_and_lt_27_has_path
        (mem_feasibleRouteSetsFP_iff.mp hR).1).2 hlt
      have hpath := ((satisfiesForbiddenPaths_cons _ _ _ _).mp
        (mem_feasibleRouteSetsFP_iff.mp hR).2).1 [3, 2]
        (isPathBetween_pair 0 (by decide)) hcont
      dsimp only at hpath; linarith [examplePath_3_2_time 0]
  have hopt1 : vrptwfpOptVal (exampleProblem.scenarios 1) exampleProblem.exogWindows
      exampleLeftFP = (25 : EReal) := by
    refine le_antisymm ?_ ?_
    · exact (vrptwfpOptVal_le_of_mem (hmem 1)).trans (by rw [hc1]; norm_cast)
    · rw [← example_root_vrptwOptVal_1, ← vrptwfpOptVal_nil]
      exact vrptwfpOptVal_mono_forbidden _ _ fun _ h ↦ (List.not_mem_nil h).elim
  exact ⟨hcut, hmem, hopt0, hopt1⟩

/-- Figure 7 right child (`F = {(2, 3, 5)}`): cuts off the root route set in scenario `1`, has
exact `VRPTWFP` optimal values `26` and `26` attained by `exampleRightOptRoutes`, and yields a
globally optimal TWAVRP solution of expected cost `26`. -/
theorem exampleRightChild_vrptwfpOptVal :
    exampleRootRoutes 1 ∉
      feasibleRouteSetsFP (exampleProblem.scenarios 1) exampleProblem.exogWindows exampleRightFP ∧
    (∀ s : Fin 2, exampleRightOptRoutes s ∈
      feasibleRouteSetsFP (exampleProblem.scenarios s) exampleProblem.exogWindows exampleRightFP) ∧
    vrptwfpOptVal (exampleProblem.scenarios 0) exampleProblem.exogWindows exampleRightFP =
      (26 : EReal) ∧
    vrptwfpOptVal (exampleProblem.scenarios 1) exampleProblem.exogWindows exampleRightFP =
      (26 : EReal) := by
  have hcut : exampleRootRoutes 1 ∉
      feasibleRouteSetsFP (exampleProblem.scenarios 1) exampleProblem.exogWindows
        exampleRightFP := by
    intro hmem
    have hlt := ((satisfiesForbiddenPaths_cons _ _ _ _).mp
      (mem_feasibleRouteSetsFP_iff.mp hmem).2).1 [2, 3]
      (isPathBetween_pair 1 (by decide))
      ⟨[2, 3, 1], List.mem_cons_of_mem _ List.mem_cons_self, ⟨[], [1], rfl⟩⟩
    dsimp only at hlt; linarith [examplePath_2_3_time 1]
  have hτ_le := exampleProblem.le_exogWindows_of_feasible
    ((exampleProblem.isFeasibleSolution_iff _ _).mp exampleRightOpt_feasible.1).1
  have hmem : ∀ s : Fin 2, exampleRightOptRoutes s ∈
      feasibleRouteSetsFP (exampleProblem.scenarios s) exampleProblem.exogWindows exampleRightFP :=
    fun s ↦ mem_feasibleRouteSetsFP_iff.mpr
      ⟨feasibleRouteSets_mono _ hτ_le
        (((exampleProblem.isFeasibleSolution_iff _ _).mp exampleRightOpt_feasible.1).2 s),
       exampleRightOptRoutes_sat_rightFP s⟩
  have hc0 : routeSetCost (exampleProblem.scenarios 0) (exampleRightOptRoutes 0) = 26 :=
    exampleRootRoutes_cost.1
  have hc1 : routeSetCost (exampleProblem.scenarios 1) (exampleRightOptRoutes 1) = 26 := by
    change routeSetCost (exampleScenario 1) [[0], [3, 1], [2]] = 26
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_cons, routeSetCost_nil,
      exampleRouteCost_singleton, exampleRouteCost_pair, exampleRouteCost_singleton]
    norm_num [exampleDistNat]
  have hopt0 : vrptwfpOptVal (exampleProblem.scenarios 0) exampleProblem.exogWindows
      exampleRightFP = (26 : EReal) := by
    refine le_antisymm ?_ ?_
    · exact (vrptwfpOptVal_le_of_mem (hmem 0)).trans (by rw [hc0]; norm_cast)
    · rw [← example_root_vrptwOptVal_0, ← vrptwfpOptVal_nil]
      exact vrptwfpOptVal_mono_forbidden _ _ fun _ h ↦ (List.not_mem_nil h).elim
  have hopt1 : vrptwfpOptVal (exampleProblem.scenarios 1) exampleProblem.exogWindows
      exampleRightFP = (26 : EReal) := by
    refine le_antisymm ?_ (le_sInf ?_)
    · exact (vrptwfpOptVal_le_of_mem (hmem 1)).trans (by rw [hc1]; norm_cast)
    · rintro _ ⟨R, hR, rfl⟩
      refine EReal.coe_le_coe_iff.mpr ?_
      by_contra hlt; push Not at hlt
      have hcont := (example_s1_cost_ge_25_and_lt_26_has_path
        (mem_feasibleRouteSetsFP_iff.mp hR).1).2 hlt
      have hpath := ((satisfiesForbiddenPaths_cons _ _ _ _).mp
        (mem_feasibleRouteSetsFP_iff.mp hR).2).1 [2, 3]
        (isPathBetween_pair 1 (by decide)) hcont
      dsimp only at hpath; linarith [examplePath_2_3_time 1]
  exact ⟨hcut, hmem, hopt0, hopt1⟩

/-! ### Waiting-Time Non-Cut-Off Phenomenon (Section 4.2) -/

/-- Perturbed illustrative instance obtained by increasing the exogenous time-window upper bound
of customer `1` (paper customer `2`) by one unit from `[0, 20]` to `[0, 21]`. -/
noncomputable def exampleProblemWidened : TwavrpProblem (Fin 4) (Fin 2) where
  windows
    | ⟨0, _⟩ => .continuous ⟨(0, 10), by norm_num⟩ 3 (by norm_num)
        (by change (3 : ℝ) ≤ 10 - 0; norm_num)
    | ⟨1, _⟩ => .continuous ⟨(0, 21), by norm_num⟩ 3 (by norm_num)
        (by change (3 : ℝ) ≤ 21 - 0; norm_num)
    | ⟨2, _⟩ => .continuous ⟨(0, 15), by norm_num⟩ 3 (by norm_num)
        (by change (3 : ℝ) ≤ 15 - 0; norm_num)
    | ⟨3, _⟩ => .discrete [exampleDiscWin0, exampleDiscWin1] (by decide)
        (by simp [exampleDiscWin0, exampleDiscWin1])
        (by simp [exampleDiscWin0, exampleDiscWin1]; norm_num)
  scenarios := exampleScenario
  prob := fun _ ↦ (1 : ℝ) / 2
  prob_pos := fun _ ↦ by norm_num
  sum_prob := by rw [Fin.sum_univ_two]; norm_num

/-- Right-child time windows for the original instance under continuous branching on customer `2`
(paper customer `3`) at `β⋆ = 9.5, w_3 = 3`: `([0, 10], [0, 20], [8, 15], [0, 22])`. -/
def exampleOrigRightChildWindows : Fin 4 → NonemptyInterval ℝ
  | ⟨0, _⟩ => ⟨(0, 10), by norm_num⟩
  | ⟨1, _⟩ => ⟨(0, 20), by norm_num⟩
  | ⟨2, _⟩ => ⟨(8, 15), by norm_num⟩
  | ⟨3, _⟩ => ⟨(0, 22), by norm_num⟩

/-- Right-child time windows for `exampleProblemWidened` under continuous branching on customer `2`
(paper customer `3`) at `β⋆ = 9.5, w_3 = 3`: `([0, 10], [0, 21], [8, 15], [0, 22])`. -/
def exampleRightChildWindows : Fin 4 → NonemptyInterval ℝ
  | ⟨0, _⟩ => ⟨(0, 10), by norm_num⟩
  | ⟨1, _⟩ => ⟨(0, 21), by norm_num⟩
  | ⟨2, _⟩ => ⟨(8, 15), by norm_num⟩
  | ⟨3, _⟩ => ⟨(0, 22), by norm_num⟩

/-- In the original instance (`ℓ_2 = 20`), tightening customer `2` (paper customer `3`) to `[8, 15]`
cuts off the root route set in scenario `1` (forcing `a 1 ≥ 8 + 7 + 6 = 21 > 20`) and raises the
scenario `1` VRPTW optimal value from `25` to `26`. -/
theorem example_rightChild_cuts_off_root_1 :
    exampleRootRoutes 1 ∉
      feasibleRouteSets (exampleProblem.scenarios 1) exampleOrigRightChildWindows ∧
    vrptwOptVal (exampleProblem.scenarios 1) exampleOrigRightChildWindows = (26 : EReal) := by
  have hno231 : ∀ R ∈ feasibleRouteSets (exampleProblem.scenarios 1) exampleOrigRightChildWindows,
      [2, 3, 1] ∉ R := by
    intro R hR hmem
    rcases (mem_feasibleRouteSets_iff.mp hR).2 with ⟨a, ha⟩
    have hraf := (mem_arrivalTimeSet_iff.mp ha).2.2 [2, 3, 1] hmem
    have hchain := hraf.2.1
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, exampleProblem,
      exampleScenario, exampleDist_apply, exampleDistNat, Nat.cast_ofNat] at hchain
    have h2_lb : (8 : ℝ) ≤ a 2 :=
      (NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp ha).2.1 2)).1
    have h1_ub : a 1 ≤ (20 : ℝ) :=
      (NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp ha).2.1 1)).2
    linarith [hchain.1, hchain.2]
  have hcut : exampleRootRoutes 1 ∉
      feasibleRouteSets (exampleProblem.scenarios 1) exampleOrigRightChildWindows :=
    fun hmem ↦ hno231 _ hmem (List.mem_cons_of_mem _ List.mem_cons_self)
  have hle_orig : exampleRightOptTau ≤ exampleOrigRightChildWindows := fun i ↦ by
    fin_cases i <;>
      exact NonemptyInterval.le_def.mpr (by
        simp only [exampleRightOptTau, exampleOrigRightChildWindows, exampleDiscWin0]; norm_num)
  have hfeas : exampleRightOptRoutes 1 ∈
      feasibleRouteSets (exampleProblem.scenarios 1) exampleOrigRightChildWindows :=
    feasibleRouteSets_mono _ hle_orig
      (((exampleProblem.isFeasibleSolution_iff _ _).mp exampleRightOpt_feasible.1).2 1)
  have hc1 : routeSetCost (exampleProblem.scenarios 1) (exampleRightOptRoutes 1) = 26 := by
    change routeSetCost (exampleScenario 1) [[0], [3, 1], [2]] = 26
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_cons, routeSetCost_nil,
      exampleRouteCost_singleton, exampleRouteCost_pair, exampleRouteCost_singleton]
    norm_num [exampleDistNat]
  refine ⟨hcut, le_antisymm ?_ (le_sInf ?_)⟩
  · exact (vrptwOptVal_le_of_mem hfeas).trans (by rw [hc1]; norm_cast)
  · rintro _ ⟨R, hR, rfl⟩
    refine EReal.coe_le_coe_iff.mpr ?_
    by_contra hlt; push Not at hlt
    exact hno231 R hR ((example_s1_cost_ge_25_and_lt_26_has_route (le_refl (15 : ℝ)) hR).2 hlt)

/-- Waiting-time non-cut-off phenomenon: when customer `1` (paper customer `2`) has exogenous
window `[0, 21]`, tightening customer `2` (paper customer `3`) to `[8, 15]` in the right child
fails to cut off either root route set (the vehicle in scenario `1` waits at customer `2` until
`a 2 = 8`, reaching customer `3` at `15` and customer `1` at `21 ∈ [0, 21]`). Consequently, both
root route sets remain VRPTW-optimal in the right child, leaving the lower bound unchanged at
`25.5`. -/
theorem exampleWidened_rightChild_keeps_rootRoutes :
    exampleRightChildWindows ≤ exampleProblemWidened.exogWindows ∧
    (∀ s : Fin 2, exampleRootRoutes s ∈
      feasibleRouteSets (exampleProblemWidened.scenarios s) exampleRightChildWindows) ∧
    vrptwOptVal (exampleProblemWidened.scenarios 0) exampleRightChildWindows = (26 : EReal) ∧
    vrptwOptVal (exampleProblemWidened.scenarios 1) exampleRightChildWindows = (25 : EReal) ∧
    vrptwOptVal (exampleProblemWidened.scenarios 0) exampleProblemWidened.exogWindows =
      (26 : EReal) ∧
    vrptwOptVal (exampleProblemWidened.scenarios 1) exampleProblemWidened.exogWindows =
      (25 : EReal) ∧
    expectedRoutingCost exampleProblemWidened exampleRootRoutes = 25.5 := by
  have hle : exampleRightChildWindows ≤ exampleProblemWidened.exogWindows := fun i ↦ by
    fin_cases i <;>
      exact NonemptyInterval.le_def.mpr (by
        simp [exampleRightChildWindows, exampleProblemWidened, exampleDiscWin0, exampleDiscWin1])
  have hfeas : ∀ s : Fin 2, exampleRootRoutes s ∈
      feasibleRouteSets (exampleProblemWidened.scenarios s) exampleRightChildWindows := by
    intro s; fin_cases s
    · exact exampleRootRoutes0_feasible_of
        (NonemptyInterval.mem_def.mpr (by simp only [exampleRightChildWindows]; norm_num))
        (NonemptyInterval.mem_def.mpr (by simp only [exampleRightChildWindows]; norm_num))
        (NonemptyInterval.mem_def.mpr (by simp only [exampleRightChildWindows]; norm_num))
        (NonemptyInterval.mem_def.mpr (by simp only [exampleRightChildWindows]; norm_num))
    · let a₁ : Fin 4 → ℝ | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 21 | ⟨2, _⟩ => 8 | ⟨3, _⟩ => 15
      refine mem_feasibleRouteSets_iff.mpr ⟨exampleRootRoutes_isRouteSetFor 1, a₁,
        mem_arrivalTimeSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [a₁],
          fun i ↦ by fin_cases i <;>
            exact NonemptyInterval.mem_def.mpr (by
              simp only [exampleRightChildWindows, a₁]; norm_num),
          fun r hr ↦ ?_⟩⟩
      simp only [exampleRootRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact raf_singleton (by norm_num [exampleDistNat, a₁]) (by norm_num [exampleDistNat, a₁])
      · exact raf_triple (by norm_num [exampleDistNat, a₁]) (by norm_num [exampleDistNat, a₁])
          (by norm_num [exampleDistNat, a₁]) (by norm_num [exampleDistNat, a₁])
  have hc0 : routeSetCost (exampleProblemWidened.scenarios 0) (exampleRootRoutes 0) = 26 :=
    exampleRootRoutes_cost.1
  have hc1 : routeSetCost (exampleProblemWidened.scenarios 1) (exampleRootRoutes 1) = 25 :=
    exampleRootRoutes_cost.2.1
  have hrc0 : vrptwOptVal (exampleProblemWidened.scenarios 0) exampleRightChildWindows =
      (26 : EReal) := by
    refine le_antisymm ((vrptwOptVal_le_of_mem (hfeas 0)).trans (by rw [hc0]; norm_cast))
      (le_sInf ?_)
    rintro _ ⟨R, hR, rfl⟩
    exact EReal.coe_le_coe_iff.mpr
      (example_s0_cost_ge_26_and_lt_27_has_route (le_refl (10 : ℝ)) hR).1
  have hrc1 : vrptwOptVal (exampleProblemWidened.scenarios 1) exampleRightChildWindows =
      (25 : EReal) := by
    refine le_antisymm ((vrptwOptVal_le_of_mem (hfeas 1)).trans (by rw [hc1]; norm_cast))
      (le_sInf ?_)
    rintro _ ⟨R, hR, rfl⟩
    exact EReal.coe_le_coe_iff.mpr
      (example_s1_cost_ge_25_and_lt_26_has_route (le_refl (15 : ℝ)) hR).1
  have hrt0 : vrptwOptVal (exampleProblemWidened.scenarios 0) exampleProblemWidened.exogWindows =
      (26 : EReal) := by
    refine le_antisymm ((vrptwOptVal_anti _ hle).trans hrc0.le) (le_sInf ?_)
    rintro _ ⟨R, hR, rfl⟩
    exact EReal.coe_le_coe_iff.mpr
      (example_s0_cost_ge_26_and_lt_27_has_route (le_refl (10 : ℝ)) hR).1
  have hrt1 : vrptwOptVal (exampleProblemWidened.scenarios 1) exampleProblemWidened.exogWindows =
      (25 : EReal) := by
    refine le_antisymm ((vrptwOptVal_anti _ hle).trans hrc1.le) (le_sInf ?_)
    rintro _ ⟨R, hR, rfl⟩
    exact EReal.coe_le_coe_iff.mpr
      (example_s1_cost_ge_25_and_lt_26_has_route (le_refl (15 : ℝ)) hR).1
  exact ⟨hle, hfeas, hrc0, hrc1, hrt0, hrt1, exampleRootRoutes_cost.2.2⟩

end Papers.arxiv_1806_03220
