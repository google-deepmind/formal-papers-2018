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
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_1806_03220.BranchAndBound
public import Papers.arxiv_1806_03220.Defs
public import Papers.arxiv_1806_03220.PathDisjunctions
public import Papers.arxiv_1806_03220.TimeWindowDisjunctions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Infix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parent-to-Child Route Transfer and Non-Overlapping Discrete Counterexample

This module formalizes the parent-to-child route transfer property at the end of Section 4.1 of
Subramanyam, Wang, and Gounaris (`arXiv:1806.03220v2`, *Transportation Research Part B:
Methodological* 117:296–317, 2018), together with the precise validity boundary and a concrete
counterexample for non-overlapping discrete candidate time windows (all under standard Lean
axioms):

1. **General transfer optimality**: whenever a parent optimal route set `R_s` remains feasible in
   a tighter child node `(τ', F')`, it remains optimal for that child's `VRPTWFP` subproblem.
2. **At-most-`|S|` re-solve bounds**: across the two children `(cL, cR)`, every scenario's parent
   optimal route set transfers to at least one child (so at most `|S|` of the `2|S|` child
   subproblems require re-solving) under:
   - continuous branching Step 6a (`w ≥ 0`),
   - overlapping discrete branching Step 6b (`y̲_{i, b+1} ≤ ȳ_{i, b}`), and
   - path-based branching Step 6'c (`R_s.flatten.Nodup`).
3. **Counterexample for non-overlapping discrete branching**: a three-customer, two-scenario
   `C_4`-metric TWAVRP instance `erratum1Problem` whose unique root optimal route set `[[1, 0, 2]]`
   forces `a_0 ∈ [11, 13]` strictly inside the gap `(10, 14)` between the discrete candidate
   windows `[8, 10]` and `[14, 16]` of customer `0`. After Step 6b branches on `(0, 0)`, all
   `2|S| = 4` child VRPTW subproblems fail transfer and exhibit a strict cost increase from `16` to
   `24`.

## Source correspondence

- `paper.tex` (Section 4.1, lines 375–380).

## Formalization notes

- See `README.md` (`## Formalization Notes`, Note 1) for the parent-to-child route transfer
  boundary at `paper.tex:375–378`.
-/

@[expose] public section

namespace Papers.arxiv_1806_03220

/-! ### General Parent-to-Child Transfer and Re-Solve Bounds -/

section TransferBounds

variable {C S : Type*} [Fintype S]

/-- Optimality transfer: if `R` is optimal for `VRPTWFP` at parent node `N`, child node `child`
tightens `N` (`child.windows ≤ N.windows` and `N.forbidden ⊆ child.forbidden`), and `R` remains
feasible at `child`, then `R` is automatically optimal at `child`. -/
theorem parent_route_optimal_in_child_of_feasible {θ : RoutingNetwork C} {N child : SearchNode C}
    {R : List (List C)} (hwin : child.windows ≤ N.windows)
    (hforb : ∀ fp ∈ N.forbidden, fp ∈ child.forbidden)
    (hopt : vrptwfpOptVal θ N.windows N.forbidden = (routeSetCost θ R : EReal))
    (hfeas : R ∈ feasibleRouteSetsFP θ child.windows child.forbidden) :
    vrptwfpOptVal θ child.windows child.forbidden = (routeSetCost θ R : EReal) := by
  refine le_antisymm (vrptwfpOptVal_le_of_mem hfeas) ?_
  rw [← hopt]
  exact le_trans (vrptwfpOptVal_anti_tau θ N.forbidden hwin)
    (vrptwfpOptVal_mono_forbidden θ child.windows hforb)

/-- Finite set of `(isRight, s)` child-scenario pairs (`false` for left child `cL`, `true` for
right child `cR`) for which the parent route set `R s` is infeasible in that child and must
therefore be re-solved. -/
noncomputable def childResolvesNeeded (P : TwavrpProblem C S) (cL cR : SearchNode C)
    (R : S → List (List C)) : Finset (Bool × S) := by
  classical
  exact Finset.univ.filter fun p ↦
    R p.2 ∉ feasibleRouteSetsFP (P.scenarios p.2)
      (if p.1 then cR.windows else cL.windows) (if p.1 then cR.forbidden else cL.forbidden)

theorem mem_childResolvesNeeded_iff (P : TwavrpProblem C S) (cL cR : SearchNode C)
    (R : S → List (List C)) (p : Bool × S) :
    p ∈ childResolvesNeeded P cL cR R ↔
      R p.2 ∉ feasibleRouteSetsFP (P.scenarios p.2)
        (if p.1 then cR.windows else cL.windows)
        (if p.1 then cR.forbidden else cL.forbidden) := by
  classical
  simp [childResolvesNeeded]

/-- Counting lemma: if every scenario's parent route set `R s` remains feasible in at least one of
`cL` or `cR`, then at most `|S|` of the `2|S|` child subproblems require re-solving. -/
theorem card_childResolvesNeeded_le_of_forall_or (P : TwavrpProblem C S) (cL cR : SearchNode C)
    (R : S → List (List C))
    (h : ∀ s : S, R s ∈ feasibleRouteSetsFP (P.scenarios s) cL.windows cL.forbidden ∨
      R s ∈ feasibleRouteSetsFP (P.scenarios s) cR.windows cR.forbidden) :
    (childResolvesNeeded P cL cR R).card ≤ Fintype.card S := by
  classical
  have hinj : Set.InjOn Prod.snd (childResolvesNeeded P cL cR R : Set (Bool × S)) := by
    intro ⟨b₁, s₁⟩ h₁ ⟨b₂, s₂⟩ h₂ hs
    simp only at hs; subst hs
    rw [Finset.mem_coe, mem_childResolvesNeeded_iff] at h₁ h₂
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd (h s₁) (by simp only [Bool.false_eq_true, ↓reduceIte] at h₁ h₂; tauto)
    · exact absurd (h s₁) (by simp only [Bool.false_eq_true, ↓reduceIte] at h₁ h₂; tauto)
    · rfl
  calc (childResolvesNeeded P cL cR R).card
      = ((childResolvesNeeded P cL cR R).image Prod.snd).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset S).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card S := Finset.card_univ

private theorem feasible_updateWindow_of_mem {θ : RoutingNetwork C} {N : SearchNode C}
    {R : List (List C)} {i : C} {I : NonemptyInterval ℝ}
    (hR : R ∈ feasibleRouteSetsFP θ N.windows N.forbidden)
    {a : C → ℝ} (ha : a ∈ arrivalTimeSet θ R N.windows) (haI : a i ∈ I) :
    R ∈ feasibleRouteSetsFP θ (updateWindow N.windows i I) N.forbidden := by
  refine mem_feasibleRouteSetsFP_iff.mpr ⟨mem_feasibleRouteSets_iff.mpr
    ⟨(mem_feasibleRouteSets_iff.mp (mem_feasibleRouteSetsFP_iff.mp hR).1).1, a, ?_⟩,
    (mem_feasibleRouteSetsFP_iff.mp hR).2⟩
  have has := mem_arrivalTimeSet_iff.mp ha
  refine mem_arrivalTimeSet_iff.mpr ⟨has.1, fun j ↦ ?_, has.2.2⟩
  by_cases hji : j = i
  · subst hji; simpa using haI
  · simp [hji, has.2.1 j]

/-- Continuous branching Step 6a transfers every scenario to at least one child: because
`β - w / 2 ≤ β + w / 2` for `w ≥ 0`, any parent-feasible arrival vector satisfies at least one
branching disjunct. -/
theorem contBranch_transfers_every_scenario {P : TwavrpProblem C S} {N : SearchNode C}
    {R : S → List (List C)} {i : C} {β w : ℝ} (hw : 0 ≤ w)
    (hL : (N.windows i).fst ≤ β + w / 2) (hR' : β - w / 2 ≤ (N.windows i).snd)
    (hfeas : ∀ s : S, R s ∈ feasibleRouteSetsFP (P.scenarios s) N.windows N.forbidden) (s : S) :
    R s ∈ feasibleRouteSetsFP (P.scenarios s)
        (contBranchLeft N i β w hL).windows (contBranchLeft N i β w hL).forbidden ∨
      R s ∈ feasibleRouteSetsFP (P.scenarios s)
        (contBranchRight N i β w hR').windows (contBranchRight N i β w hR').forbidden := by
  obtain ⟨a, ha⟩ := (mem_feasibleRouteSets_iff.mp (mem_feasibleRouteSetsFP_iff.mp (hfeas s)).1).2
  have hai := NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp ha).2.1 i)
  by_cases hle : a i ≤ β + w / 2
  · exact Or.inl (feasible_updateWindow_of_mem (hfeas s) ha
      (NonemptyInterval.mem_def.mpr ⟨hai.1, hle⟩))
  · exact Or.inr (feasible_updateWindow_of_mem (hfeas s) ha
      (NonemptyInterval.mem_def.mpr ⟨by linarith, hai.2⟩))

/-- At-most-`|S|` child re-solve bound for continuous branching Step 6a. -/
theorem contBranch_card_resolves_le {P : TwavrpProblem C S} {N : SearchNode C}
    {R : S → List (List C)} {i : C} {β w : ℝ} (hw : 0 ≤ w)
    (hL : (N.windows i).fst ≤ β + w / 2) (hR' : β - w / 2 ≤ (N.windows i).snd)
    (hfeas : ∀ s : S, R s ∈ feasibleRouteSetsFP (P.scenarios s) N.windows N.forbidden) :
    (childResolvesNeeded P (contBranchLeft N i β w hL) (contBranchRight N i β w hR') R).card ≤
      Fintype.card S :=
  card_childResolvesNeeded_le_of_forall_or P _ _ R
    (contBranch_transfers_every_scenario hw hL hR' hfeas)

/-- Overlapping discrete branching Step 6b transfers every scenario to at least one child whenever
consecutive candidate windows overlap (`(ws[b + 1]).fst ≤ (ws[b]).snd`). -/
theorem discBranch_overlapping_transfers_every_scenario {P : TwavrpProblem C S} {N : SearchNode C}
    {R : S → List (List C)} {i : C} {ws : List (NonemptyInterval ℝ)} {b : ℕ}
    (hbL : b < ws.length) (hbR : b + 1 < ws.length)
    (hL : (N.windows i).fst ≤ (ws[b]'hbL).snd)
    (hR' : (ws[b + 1]'hbR).fst ≤ (N.windows i).snd)
    (hoverlap : (ws[b + 1]'hbR).fst ≤ (ws[b]'hbL).snd)
    (hfeas : ∀ s : S, R s ∈ feasibleRouteSetsFP (P.scenarios s) N.windows N.forbidden) (s : S) :
    R s ∈ feasibleRouteSetsFP (P.scenarios s)
        (discBranchLeft N i ws b hbL hL).windows (discBranchLeft N i ws b hbL hL).forbidden ∨
      R s ∈ feasibleRouteSetsFP (P.scenarios s)
        (discBranchRight N i ws b hbR hR').windows
        (discBranchRight N i ws b hbR hR').forbidden := by
  obtain ⟨a, ha⟩ := (mem_feasibleRouteSets_iff.mp (mem_feasibleRouteSetsFP_iff.mp (hfeas s)).1).2
  have hai := NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp ha).2.1 i)
  by_cases hle : a i ≤ (ws[b]'hbL).snd
  · exact Or.inl (feasible_updateWindow_of_mem (hfeas s) ha
      (NonemptyInterval.mem_def.mpr ⟨hai.1, hle⟩))
  · exact Or.inr (feasible_updateWindow_of_mem (hfeas s) ha
      (NonemptyInterval.mem_def.mpr ⟨by linarith, hai.2⟩))

/-- At-most-`|S|` child re-solve bound for overlapping discrete branching Step 6b. -/
theorem discBranch_overlapping_card_resolves_le {P : TwavrpProblem C S} {N : SearchNode C}
    {R : S → List (List C)} {i : C} {ws : List (NonemptyInterval ℝ)} {b : ℕ}
    (hbL : b < ws.length) (hbR : b + 1 < ws.length)
    (hL : (N.windows i).fst ≤ (ws[b]'hbL).snd)
    (hR' : (ws[b + 1]'hbR).fst ≤ (N.windows i).snd)
    (hoverlap : (ws[b + 1]'hbR).fst ≤ (ws[b]'hbL).snd)
    (hfeas : ∀ s : S, R s ∈ feasibleRouteSetsFP (P.scenarios s) N.windows N.forbidden) :
    (childResolvesNeeded P (discBranchLeft N i ws b hbL hL)
      (discBranchRight N i ws b hbR hR') R).card ≤ Fintype.card S :=
  card_childResolvesNeeded_le_of_forall_or P _ _ R
    (discBranch_overlapping_transfers_every_scenario hbL hbR hL hR' hoverlap hfeas)

private theorem nodup_precedes_asymm {α : Type*} :
    ∀ {l : List α} {x y : α}, l.Nodup →
      (∃ a b c, l = a ++ x :: b ++ y :: c) →
      (∃ a' b' c', l = a' ++ y :: b' ++ x :: c') → False
  | [], _, _, _, ⟨a, _, _, h⟩, _ => by cases a <;> simp at h
  | h :: t, x, y, hnd, ⟨a, b, c, hab⟩, ⟨a', b', c', hab'⟩ => by
    rw [List.nodup_cons] at hnd
    match a, a' with
    | [], [] =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hab hab'
      have hxy : x = y := hab.1.symm.trans hab'.1
      have hymem : y ∈ t := by rw [hab.2]; simp
      exact hnd.1 (hab.1 ▸ hxy ▸ hymem)
    | [], _ :: a'' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hab hab'
      have hxmem : x ∈ t := by rw [hab'.2]; simp
      exact hnd.1 (hab.1 ▸ hxmem)
    | _ :: a'', [] =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hab hab'
      have hymem : y ∈ t := by rw [hab.2]; simp
      exact hnd.1 (hab'.1 ▸ hymem)
    | _ :: a'', _ :: a''' =>
      simp only [List.cons_append, List.cons.injEq] at hab hab'
      exact nodup_precedes_asymm hnd.2 ⟨a'', b, c, hab.2⟩ ⟨a''', b', c', hab'.2⟩

private theorem precedes_in_flatten_of_path {θ : RoutingNetwork C} {R : List (List C)}
    {i j : C} {π : List C} (hπ : IsPathBetween θ i j π) (hcont : RouteSetContainsPath R π) :
    ∃ a b c, R.flatten = a ++ i :: b ++ j :: c := by
  rcases hcont with ⟨r, hr, ⟨p, q, hr_eq⟩⟩
  obtain ⟨R₁, R₂, hR_eq⟩ := List.append_of_mem hr
  have hflat : R.flatten = (R₁.flatten ++ p) ++ π ++ (q ++ R₂.flatten) := by
    rw [hR_eq, List.flatten_append, List.flatten_cons, ← hr_eq]; simp [List.append_assoc]
  rcases hπ with ⟨⟨hlen, _, _⟩, hhead, hlast⟩
  match π with
  | [] | [_] => simp at hlen
  | u :: v :: rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hj : j ∈ v :: rest := List.mem_of_getLast? (by simpa using hlast)
    obtain ⟨b, d, hbd⟩ := List.append_of_mem hj
    refine ⟨R₁.flatten ++ p, b, d ++ q ++ R₂.flatten, ?_⟩
    rw [hflat, hbd]; simp [List.append_assoc]

/-- Path-based branching Step 6'c also transfers every scenario to at least one child: because a
route set visits each customer at most once (`R.flatten.Nodup`), no single route set can contain
both an `i`-to-`j` path and a `j`-to-`i` path. -/
theorem pathBranch_transfers_every_scenario {P : TwavrpProblem C S} {N : SearchNode C}
    {R R_ref : S → List (List C)} {i j : C} (hij : i ≠ j) {s₁ s₂ : S} {ε : ℝ}
    (hfeas : ∀ s : S, R s ∈ feasibleRouteSetsFP (P.scenarios s) N.windows N.forbidden) (s : S) :
    R s ∈ feasibleRouteSetsFP (P.scenarios s)
        (pathBranchNodeLeft P N R_ref i j hij s₁ s₂ ε).windows
        (pathBranchNodeLeft P N R_ref i j hij s₁ s₂ ε).forbidden ∨
      R s ∈ feasibleRouteSetsFP (P.scenarios s)
        (pathBranchNodeRight P N R_ref i j hij s₁ s₂ ε).windows
        (pathBranchNodeRight P N R_ref i j hij s₁ s₂ ε).forbidden := by
  by_contra hboth; push Not at hboth
  have hbase := mem_feasibleRouteSetsFP_iff.mp (hfeas s)
  have hnd : (R s).flatten.Nodup := (mem_feasibleRouteSets_iff.mp hbase.1).1.2.1
  have hL : ∃ π₁, IsPathBetween (P.scenarios s) i j π₁ ∧ RouteSetContainsPath (R s) π₁ := by
    by_contra hnone; push Not at hnone
    apply hboth.1
    refine mem_feasibleRouteSetsFP_iff.mpr ⟨hbase.1, ?_⟩
    exact (satisfiesForbiddenPaths_cons _ _ _ _).mpr
      ⟨fun π hπ hcont ↦ (hnone π hπ hcont).elim, hbase.2⟩
  have hR : ∃ π₂, IsPathBetween (P.scenarios s) j i π₂ ∧ RouteSetContainsPath (R s) π₂ := by
    by_contra hnone; push Not at hnone
    apply hboth.2
    refine mem_feasibleRouteSetsFP_iff.mpr ⟨hbase.1, ?_⟩
    exact (satisfiesForbiddenPaths_cons _ _ _ _).mpr
      ⟨fun π hπ hcont ↦ (hnone π hπ hcont).elim, hbase.2⟩
  rcases hL with ⟨π₁, hπ₁, hc₁⟩
  rcases hR with ⟨π₂, hπ₂, hc₂⟩
  exact nodup_precedes_asymm hnd (precedes_in_flatten_of_path hπ₁ hc₁)
    (precedes_in_flatten_of_path hπ₂ hc₂)

/-- At-most-`|S|` child re-solve bound for path-based branching Step 6'c. -/
theorem pathBranch_card_resolves_le {P : TwavrpProblem C S} {N : SearchNode C}
    {R R_ref : S → List (List C)} {i j : C} (hij : i ≠ j) {s₁ s₂ : S} {ε : ℝ}
    (hfeas : ∀ s : S, R s ∈ feasibleRouteSetsFP (P.scenarios s) N.windows N.forbidden) :
    (childResolvesNeeded P (pathBranchNodeLeft P N R_ref i j hij s₁ s₂ ε)
      (pathBranchNodeRight P N R_ref i j hij s₁ s₂ ε) R).card ≤ Fintype.card S :=
  card_childResolvesNeeded_le_of_forall_or P _ _ R
    (pathBranch_transfers_every_scenario hij hfeas)

end TransferBounds

/-! ### Counterexample for Non-Overlapping Discrete Branching (Erratum 1) -/

section Erratum1Counterexample

/-- Shortest-path distance on the four-cycle `none — some 1 — some 0 — some 2 — none` with cycle
edge weight `4` and opposite-diagonal distance `8`. -/
def erratum1DistNat : Option (Fin 3) → Option (Fin 3) → ℕ
  | none, none => 0
  | none, some ⟨0, _⟩ => 8
  | none, some ⟨1, _⟩ => 4
  | none, some ⟨2, _⟩ => 4
  | some ⟨0, _⟩, none => 8
  | some ⟨0, _⟩, some ⟨0, _⟩ => 0
  | some ⟨0, _⟩, some ⟨1, _⟩ => 4
  | some ⟨0, _⟩, some ⟨2, _⟩ => 4
  | some ⟨1, _⟩, none => 4
  | some ⟨1, _⟩, some ⟨0, _⟩ => 4
  | some ⟨1, _⟩, some ⟨1, _⟩ => 0
  | some ⟨1, _⟩, some ⟨2, _⟩ => 8
  | some ⟨2, _⟩, none => 4
  | some ⟨2, _⟩, some ⟨0, _⟩ => 4
  | some ⟨2, _⟩, some ⟨1, _⟩ => 8
  | some ⟨2, _⟩, some ⟨2, _⟩ => 0

/-- Real-valued `C_4` metric travel time and transportation cost function for the Erratum 1
counterexample. -/
def erratum1Dist (u v : Option (Fin 3)) : ℝ := (erratum1DistNat u v : ℝ)

@[simp]
theorem erratum1Dist_apply (u v : Option (Fin 3)) :
    erratum1Dist u v = (erratum1DistNat u v : ℝ) := rfl

/-- The `C_4` distance function `erratum1Dist` forms a genuine finite metric space (zero diagonal,
symmetry, and triangle inequality). -/
theorem erratum1Dist_isMetric :
    (∀ u, erratum1Dist u u = 0) ∧
    (∀ u v, erratum1Dist u v = erratum1Dist v u) ∧
    (∀ u v w, erratum1Dist u w ≤ erratum1Dist u v + erratum1Dist v w) := by
  have h0 : ∀ u, erratum1DistNat u u = 0 := by decide
  have hs : ∀ u v, erratum1DistNat u v = erratum1DistNat v u := by decide
  have ht : ∀ u v w, erratum1DistNat u w ≤ erratum1DistNat u v + erratum1DistNat v w := by decide
  exact ⟨fun u ↦ by rw [erratum1Dist_apply]; exact_mod_cast h0 u,
    fun u v ↦ by rw [erratum1Dist_apply, erratum1Dist_apply]; exact_mod_cast hs u v,
    fun u v w ↦ by rw [erratum1Dist_apply, erratum1Dist_apply, erratum1Dist_apply]
                   exact_mod_cast ht u v w⟩

/-- First non-overlapping discrete candidate window `[8, 10]` for customer `0`. -/
def erratum1DiscWin0 : NonemptyInterval ℝ := ⟨(8, 10), by norm_num⟩

/-- Second non-overlapping discrete candidate window `[14, 16]` for customer `0`. -/
def erratum1DiscWin1 : NonemptyInterval ℝ := ⟨(14, 16), by norm_num⟩

/-- Three-customer, two-scenario complete-graph `C_4`-metric TWAVRP instance with non-overlapping
discrete windows `[8, 10]` and `[14, 16]` for customer `0` and continuous windows `[7, 9]` /
`[15, 17]` (width `1`) for customers `1` and `2`. -/
noncomputable def erratum1Problem : TwavrpProblem (Fin 3) (Fin 2) where
  windows
    | ⟨0, _⟩ => .discrete [erratum1DiscWin0, erratum1DiscWin1] (by simp)
        (by simp [erratum1DiscWin0, erratum1DiscWin1]; norm_num)
        (by simp [erratum1DiscWin0, erratum1DiscWin1]; norm_num)
    | ⟨1, _⟩ => .continuous ⟨(7, 9), by norm_num⟩ 1 (by norm_num)
        (by change (1 : ℝ) ≤ 9 - 7; norm_num)
    | ⟨2, _⟩ => .continuous ⟨(15, 17), by norm_num⟩ 1 (by norm_num)
        (by change (1 : ℝ) ≤ 17 - 15; norm_num)
  scenarios
    | ⟨0, _⟩ =>
      { graph := ⊤
        depotWindow := ⟨(0, 30), by norm_num⟩
        capacity := 4
        capacity_nonneg := by norm_num
        cost := erratum1Dist
        cost_nonneg := fun u v ↦ Nat.cast_nonneg _
        travelTime := erratum1Dist
        travelTime_nonneg := fun u v ↦ Nat.cast_nonneg _
        demand := fun _ ↦ 1
        demand_nonneg := fun _ ↦ by norm_num
        serviceTime := fun _ ↦ 0
        serviceTime_nonneg := fun _ ↦ le_rfl }
    | ⟨1, _⟩ =>
      { graph := ⊤
        depotWindow := ⟨(0, 30), by norm_num⟩
        capacity := 4
        capacity_nonneg := by norm_num
        cost := erratum1Dist
        cost_nonneg := fun u v ↦ Nat.cast_nonneg _
        travelTime := erratum1Dist
        travelTime_nonneg := fun u v ↦ Nat.cast_nonneg _
        demand := fun | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1
        demand_nonneg := fun i ↦ by fin_cases i <;> norm_num
        serviceTime := fun _ ↦ 0
        serviceTime_nonneg := fun _ ↦ le_rfl }
  prob := fun _ ↦ (1 : ℝ) / 2
  prob_pos := fun _ ↦ by norm_num
  sum_prob := by rw [Fin.sum_univ_two]; norm_num

/-- Root optimal route sets `[[1, 0, 2]]` in both scenarios of `erratum1Problem` (cost `16`). -/
def erratum1RootRoutes : Fin 2 → List (List (Fin 3)) := fun _ ↦ [[1, 0, 2]]

/-- Globally optimal TWAVRP route sets `[[0, 2], [1]]` in both scenarios (cost `24`). -/
def erratum1OptRoutes : Fin 2 → List (List (Fin 3)) := fun _ ↦ [[0, 2], [1]]

/-- Globally optimal TWAVRP time window assignment `([8, 10], [7, 8], [15, 16])`. -/
def erratum1OptTau : Fin 3 → NonemptyInterval ℝ
  | ⟨0, _⟩ => erratum1DiscWin0
  | ⟨1, _⟩ => ⟨(7, 8), by norm_num⟩
  | ⟨2, _⟩ => ⟨(15, 16), by norm_num⟩

private theorem erratum1_routeCost_singleton (s : Fin 2) (a : Fin 3) :
    routeCost (erratum1Problem.scenarios s) [a] =
      ((erratum1DistNat none (some a) + erratum1DistNat (some a) none : ℕ) : ℝ) := by
  fin_cases s <;>
    simp [routeCost_def, routeArcs_singleton, erratum1Problem, erratum1Dist_apply]

private theorem erratum1_routeCost_pair (s : Fin 2) (a b : Fin 3) :
    routeCost (erratum1Problem.scenarios s) [a, b] =
      ((erratum1DistNat none (some a) + erratum1DistNat (some a) (some b) +
        erratum1DistNat (some b) none : ℕ) : ℝ) := by
  fin_cases s <;>
    (simp [routeCost_def, routeArcs_cons, chainArcs_cons, chainArcs_nil,
      erratum1Problem, erratum1Dist_apply]; ring)

private theorem erratum1_routeCost_triple (s : Fin 2) (a b c : Fin 3) :
    routeCost (erratum1Problem.scenarios s) [a, b, c] =
      ((erratum1DistNat none (some a) + erratum1DistNat (some a) (some b) +
        erratum1DistNat (some b) (some c) + erratum1DistNat (some c) none : ℕ) : ℝ) := by
  fin_cases s <;>
    (simp [routeCost_def, routeArcs_cons, chainArcs_cons, chainArcs_nil,
      erratum1Problem, erratum1Dist_apply]; ring)

private theorem erratum1_partition_three {R : List (List (Fin 3))}
    (hne : ∀ r ∈ R, r ≠ []) (hlen : R.flatten.length = 3) :
    (∃ a b c, R = [[a, b, c]]) ∨ (∃ a b c, R = [[a, b], [c]]) ∨
    (∃ a b c, R = [[a], [b, c]]) ∨ (∃ a b c, R = [[a], [b], [c]]) := by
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
    have h4 := List.length_pos_of_ne_nil (hne r₄ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    simp only [List.flatten_cons, List.length_append] at hlen; omega

private theorem erratum1_nat_costs (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (16 ≤ erratum1DistNat none (some a) + erratum1DistNat (some a) (some b) +
      erratum1DistNat (some b) (some c) + erratum1DistNat (some c) none) ∧
    (erratum1DistNat none (some a) + erratum1DistNat (some a) (some b) +
      erratum1DistNat (some b) (some c) + erratum1DistNat (some c) none < 24 →
      (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 0 ∧ c = 1)) ∧
    (24 ≤ (erratum1DistNat none (some a) + erratum1DistNat (some a) (some b) +
      erratum1DistNat (some b) none) +
      (erratum1DistNat none (some c) + erratum1DistNat (some c) none)) ∧
    (24 ≤ (erratum1DistNat none (some a) + erratum1DistNat (some a) none) +
      (erratum1DistNat none (some b) + erratum1DistNat (some b) (some c) +
      erratum1DistNat (some c) none)) ∧
    (24 ≤ (erratum1DistNat none (some a) + erratum1DistNat (some a) none) +
      (erratum1DistNat none (some b) + erratum1DistNat (some b) none) +
      (erratum1DistNat none (some c) + erratum1DistNat (some c) none)) := by
  revert a b c hab hac hbc; decide

private theorem erratum1_route_arrival_bounds (s : Fin 2) {τ : Fin 3 → NonemptyInterval ℝ}
    (hτ : τ ≤ erratum1Problem.exogWindows) {a : Fin 3 → ℝ}
    (ha : a ∈ arrivalTimeSet (erratum1Problem.scenarios s) [[1, 0, 2]] τ) :
    11 ≤ a 0 ∧ a 0 ≤ 13 := by
  have has := mem_arrivalTimeSet_iff.mp ha
  have h1 : 7 ≤ a 1 := le_trans (by
    change (7 : ℝ) ≤ (erratum1Problem.exogWindows 1).fst; simp [erratum1Problem])
    (le_trans (NonemptyInterval.le_def.mp (hτ 1)).1 (NonemptyInterval.mem_def.mp (has.2.1 1)).1)
  have h2 : a 2 ≤ 17 := le_trans (NonemptyInterval.mem_def.mp (has.2.1 2)).2
    (le_trans (NonemptyInterval.le_def.mp (hτ 2)).2 (by
      change (erratum1Problem.exogWindows 2).snd ≤ 17; simp [erratum1Problem]))
  have hch := (has.2.2 [1, 0, 2] List.mem_cons_self).2.1
  fin_cases s <;>
    (simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, erratum1Problem,
       erratum1Dist_apply, erratum1DistNat, Nat.cast_ofNat] at hch
     exact ⟨by linarith [hch.1], by linarith [hch.2]⟩)

private theorem erratum1_not_feasible_201 (s : Fin 2) {τ : Fin 3 → NonemptyInterval ℝ}
    (hτ : τ ≤ erratum1Problem.exogWindows) :
    [[2, 0, 1]] ∉ feasibleRouteSets (erratum1Problem.scenarios s) τ := by
  intro hmem
  rcases (mem_feasibleRouteSets_iff.mp hmem).2 with ⟨a, ha⟩
  have has := mem_arrivalTimeSet_iff.mp ha
  have h2 : 15 ≤ a 2 := le_trans (by
    change (15 : ℝ) ≤ (erratum1Problem.exogWindows 2).fst; simp [erratum1Problem])
    (le_trans (NonemptyInterval.le_def.mp (hτ 2)).1 (NonemptyInterval.mem_def.mp (has.2.1 2)).1)
  have h1 : a 1 ≤ 9 := le_trans (NonemptyInterval.mem_def.mp (has.2.1 1)).2
    (le_trans (NonemptyInterval.le_def.mp (hτ 1)).2 (by
      change (erratum1Problem.exogWindows 1).snd ≤ 9; simp [erratum1Problem]))
  have hch := (has.2.2 [2, 0, 1] List.mem_cons_self).2.1
  fin_cases s <;>
    (simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, erratum1Problem,
       erratum1Dist_apply, erratum1DistNat, Nat.cast_ofNat] at hch
     linarith [hch.1, hch.2])

private theorem erratum1_cost_classification (s : Fin 2) {τ : Fin 3 → NonemptyInterval ℝ}
    (hτ : τ ≤ erratum1Problem.exogWindows) {R : List (List (Fin 3))}
    (hR : R ∈ feasibleRouteSets (erratum1Problem.scenarios s) τ) :
    16 ≤ routeSetCost (erratum1Problem.scenarios s) R ∧
    (routeSetCost (erratum1Problem.scenarios s) R < 24 → R = [[1, 0, 2]]) := by
  have hrf := (mem_feasibleRouteSets_iff.mp hR).1
  have hne : ∀ r ∈ R, r ≠ [] := fun r hr ↦ (hrf.1 r hr).1
  have hcov : ∀ i : Fin 3, i ∈ R.flatten := fun i ↦ by
    have hd : 0 < (erratum1Problem.scenarios s).demand i := by
      fin_cases s <;> fin_cases i <;> simp [erratum1Problem]
    exact (hrf.2.2 i).mpr hd
  have hlen : R.flatten.length = 3 := by
    have hsub₁ : R.flatten.toFinset = Finset.univ := by
      ext i; simp [hcov i]
    have := List.toFinset_card_of_nodup hrf.2.1
    rw [hsub₁, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have hnd := hrf.2.1
  rcases erratum1_partition_three hne hlen with
    ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hnc := erratum1_nat_costs a b c hnd.1.1 hnd.1.2 hnd.2.1
    rw [routeSetCost_cons, routeSetCost_nil, add_zero, erratum1_routeCost_triple]
    have h16 : (16 : ℝ) ≤ ((erratum1DistNat none (some a) + erratum1DistNat (some a) (some b) +
        erratum1DistNat (some b) (some c) + erratum1DistNat (some c) none : ℕ) : ℝ) := by
      exact_mod_cast hnc.1
    refine ⟨h16, fun hlt ↦ ?_⟩
    have hlt24 : erratum1DistNat none (some a) + erratum1DistNat (some a) (some b) +
        erratum1DistNat (some b) (some c) + erratum1DistNat (some c) none < 24 := by
      exact_mod_cast hlt
    rcases hnc.2.1 hlt24 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rfl
    · exact (erratum1_not_feasible_201 s hτ hR).elim
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
      List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have h24 : (24 : ℝ) ≤
        ((erratum1DistNat none (some a) + erratum1DistNat (some a) (some b) +
          erratum1DistNat (some b) none : ℕ) : ℝ) +
        ((erratum1DistNat none (some c) + erratum1DistNat (some c) none : ℕ) : ℝ) := by
      exact_mod_cast (erratum1_nat_costs a b c hnd.1.1 hnd.1.2 hnd.2.1).2.2.1
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_nil, add_zero,
      erratum1_routeCost_pair, erratum1_routeCost_singleton]
    exact ⟨by linarith, fun hlt ↦ by linarith⟩
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
      List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have h24 : (24 : ℝ) ≤
        ((erratum1DistNat none (some a) + erratum1DistNat (some a) none : ℕ) : ℝ) +
        ((erratum1DistNat none (some b) + erratum1DistNat (some b) (some c) +
          erratum1DistNat (some c) none : ℕ) : ℝ) := by
      exact_mod_cast (erratum1_nat_costs a b c hnd.1.1 hnd.1.2 hnd.2.1).2.2.2.1
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_nil, add_zero,
      erratum1_routeCost_singleton, erratum1_routeCost_pair]
    exact ⟨by linarith, fun hlt ↦ by linarith⟩
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
      List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have h24 : (24 : ℝ) ≤
        ((erratum1DistNat none (some a) + erratum1DistNat (some a) none : ℕ) : ℝ) +
        ((erratum1DistNat none (some b) + erratum1DistNat (some b) none : ℕ) : ℝ) +
        ((erratum1DistNat none (some c) + erratum1DistNat (some c) none : ℕ) : ℝ) := by
      exact_mod_cast (erratum1_nat_costs a b c hnd.1.1 hnd.1.2 hnd.2.1).2.2.2.2
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_cons, routeSetCost_nil, add_zero,
      erratum1_routeCost_singleton, erratum1_routeCost_singleton, erratum1_routeCost_singleton]
    exact ⟨by linarith, fun hlt ↦ by linarith⟩

/-- Root VRPTW optimality in `erratum1Problem`: `erratum1RootRoutes s = [[1, 0, 2]]` is feasible
and uniquely optimal at the root node with cost `16` in both scenarios. -/
theorem erratum1RootRoutes_unique_opt (s : Fin 2) :
    erratum1RootRoutes s ∈
      feasibleRouteSets (erratum1Problem.scenarios s) erratum1Problem.exogWindows ∧
    routeSetCost (erratum1Problem.scenarios s) (erratum1RootRoutes s) = 16 ∧
    vrptwOptVal (erratum1Problem.scenarios s) erratum1Problem.exogWindows = (16 : EReal) ∧
    ∀ R ∈ feasibleRouteSets (erratum1Problem.scenarios s) erratum1Problem.exogWindows,
      routeSetCost (erratum1Problem.scenarios s) R < 24 → R = erratum1RootRoutes s := by
  have hfeas : erratum1RootRoutes s ∈
      feasibleRouteSets (erratum1Problem.scenarios s) erratum1Problem.exogWindows := by
    let a : Fin 3 → ℝ | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 15
    refine mem_feasibleRouteSets_iff.mpr ⟨⟨fun r hr ↦ ?_,
      show ([[1, 0, 2]] : List (List (Fin 3))).flatten.Nodup by decide, fun i ↦ by
      fin_cases s <;> fin_cases i <;> simp [erratum1RootRoutes, erratum1Problem]⟩, a,
      mem_arrivalTimeSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [a],
        fun i ↦ by fin_cases i <;>
          exact NonemptyInterval.mem_def.mpr (by
            simp [erratum1Problem, erratum1DiscWin0, erratum1DiscWin1, a]; norm_num),
        fun r hr ↦ ?_⟩⟩
    · simp only [erratum1RootRoutes, List.mem_singleton] at hr; subst hr
      refine ⟨by decide, by decide, fun _ _ ↦ by fin_cases s <;> exact Digraph.top_adj _ _, ?_⟩
      fin_cases s <;>
        (simp only [routeDemand_cons, routeDemand_nil, erratum1Problem]; norm_num)
    · simp only [erratum1RootRoutes, List.mem_singleton] at hr; subst hr
      fin_cases s <;>
        exact ⟨by simp only [erratum1Problem, erratum1Dist_apply, erratum1DistNat, a]; norm_num,
          by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
               erratum1Problem, erratum1Dist_apply, erratum1DistNat, a]; norm_num,
          by simp only [erratum1Problem, erratum1Dist_apply, erratum1DistNat, a]; norm_num⟩
  have hcost : routeSetCost (erratum1Problem.scenarios s) (erratum1RootRoutes s) = 16 := by
    change routeSetCost (erratum1Problem.scenarios s) [[1, 0, 2]] = 16
    rw [routeSetCost_cons, routeSetCost_nil, add_zero, erratum1_routeCost_triple]
    norm_num [erratum1DistNat]
  refine ⟨hfeas, hcost, le_antisymm ((vrptwOptVal_le_of_mem hfeas).trans (by rw [hcost]; norm_cast))
    (le_sInf fun _ ⟨R, hR, hEq⟩ ↦ hEq ▸ EReal.coe_le_coe_iff.mpr
      (erratum1_cost_classification s le_rfl hR).1),
    fun R hR hlt ↦ (erratum1_cost_classification s le_rfl hR).2 hlt⟩

/-- Left Step 6b child of `SearchNode.root erratum1Problem` (`τ 0 = [8, 10]`). -/
noncomputable def erratum1LeftChild : SearchNode (Fin 3) :=
  discBranchLeft (SearchNode.root erratum1Problem) 0 [erratum1DiscWin0, erratum1DiscWin1] 0
    (by simp) (by
      change (erratum1Problem.exogWindows 0).fst ≤ erratum1DiscWin0.snd
      simp [erratum1Problem, erratum1DiscWin0]; norm_num)

/-- Right Step 6b child of `SearchNode.root erratum1Problem` (`τ 0 = [14, 16]`). -/
noncomputable def erratum1RightChild : SearchNode (Fin 3) :=
  discBranchRight (SearchNode.root erratum1Problem) 0 [erratum1DiscWin0, erratum1DiscWin1] 0
    (by simp) (by
      change erratum1DiscWin1.fst ≤ (erratum1Problem.exogWindows 0).snd
      simp [erratum1Problem, erratum1DiscWin1]; norm_num)

/-- At the root node of `erratum1Problem`, the separation MILP optimal value is `1 > 0`, and
every tight-optimal separation point forces Step 6b to branch on customer `0` with index `b⋆ = 0`,
producing `erratum1LeftChild` and `erratum1RightChild`. -/
theorem erratum1_separation_and_step6b :
    separationOptVal erratum1Problem erratum1RootRoutes erratum1Problem.exogWindows = 1 ∧
    ∃ pt : SeparationPoint erratum1Problem erratum1RootRoutes erratum1Problem.exogWindows,
      IsTightOptimal pt ∧ pt.delta = 1 ∧
      BranchPair erratum1Problem false (SearchNode.root erratum1Problem) erratum1RootRoutes pt
        erratum1LeftChild erratum1RightChild := by
  have hfeas : ∀ s : Fin 2, erratum1RootRoutes s ∈
      feasibleRouteSets (erratum1Problem.scenarios s) erratum1Problem.exogWindows :=
    fun s ↦ (erratum1RootRoutes_unique_opt s).1
  obtain ⟨pt, hopt⟩ := exists_tightOptimal_separationPoint erratum1Problem erratum1RootRoutes
    erratum1Problem.exogWindows hfeas
  have hwin0 : erratum1Problem.windows 0 = .discrete [erratum1DiscWin0, erratum1DiscWin1] (by simp)
      (by simp [erratum1DiscWin0, erratum1DiscWin1]; norm_num)
      (by simp [erratum1DiscWin0, erratum1DiscWin1]; norm_num) := rfl
  obtain ⟨b₀, ⟨hb₀, hzb₀⟩, _⟩ := pt.existsUnique_zBin_eq_one hwin0
  have hsum_ge1 : 1 ≤ pt.muBar 0 + pt.muUnder 0 := by
    have h0 := erratum1_route_arrival_bounds 0 le_rfl (pt.arrival_mem 0)
    have hnn1 := pt.muBar_nonneg 0 (by simp [erratum1Problem])
    have hnn2 := pt.muUnder_nonneg 0 (by simp [erratum1Problem])
    match b₀ with
    | 0 =>
      have hbar := pt.muBar_ge 0 _ _ _ _ hwin0 0 0 (by simp) hzb₀
      simp only [List.getElem_cons_zero, erratum1DiscWin0] at hbar; linarith
    | 1 =>
      have hund := pt.muUnder_ge 0 _ _ _ _ hwin0 0 1 (by simp) hzb₀
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, erratum1DiscWin1] at hund; linarith
    | _ + 2 => simp at hb₀
  have hge1 : 1 ≤ pt.delta := by
    have h0_mem : (0 : Fin 3) ∈ discreteCustomers erratum1Problem := by
      rw [mem_discreteCustomers_iff]; simp [erratum1Problem]
    have hsum := Finset.single_le_sum (s := discreteCustomers erratum1Problem)
      (f := fun k ↦ pt.muBar k + pt.muUnder k)
      (fun k hk ↦ add_nonneg (pt.muBar_nonneg k ((mem_discreteCustomers_iff _ k).mp hk))
        (pt.muUnder_nonneg k ((mem_discreteCustomers_iff _ k).mp hk))) h0_mem
    linarith [pt.delta_ge_disc]
  have hle1 : pt.delta ≤ 1 := by
    let a : Fin 2 → Fin 3 → ℝ := fun _ ↦ fun | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 15
    let pt1 : SeparationPoint erratum1Problem erratum1RootRoutes erratum1Problem.exogWindows :=
      { delta := 1
        arrival := a
        muBar := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0
        muUnder := fun _ ↦ 0
        zBin := fun _ b ↦ if b = 0 then 1 else 0
        delta_nonneg := by norm_num
        arrival_mem := fun s ↦ mem_arrivalTimeSet_iff.mpr
          ⟨fun i ↦ by fin_cases i <;> norm_num [a],
           fun i ↦ by
             fin_cases i <;>
               exact NonemptyInterval.mem_def.mpr
                 (by simp [erratum1Problem, erratum1DiscWin0, erratum1DiscWin1, a]; norm_num),
           fun r hr ↦ by
             simp only [erratum1RootRoutes, List.mem_singleton] at hr; subst hr
             fin_cases s <;>
               exact ⟨by simp only [erratum1Problem, erratum1Dist_apply, erratum1DistNat, a]
                         norm_num,
                 by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
                      erratum1Problem, erratum1Dist_apply, erratum1DistNat, a]; norm_num,
                 by simp only [erratum1Problem, erratum1Dist_apply, erratum1DistNat, a]
                    norm_num⟩⟩
        muBar_nonneg := fun i _ ↦ by fin_cases i <;> norm_num
        muUnder_nonneg := fun _ _ ↦ le_rfl
        zBin_binary := fun _ _ _ _ _ _ b _ ↦ by split_ifs <;> simp
        zBin_sum_eq_one := fun i ws hne hf hs hwin ↦ by
          fin_cases i
          · cases hwin; simp
          · simp [erratum1Problem] at hwin
          · simp [erratum1Problem] at hwin
        muBar_ge := fun i ws hne hf hs hwin s b hb hzb ↦ by
          fin_cases i
          · cases hwin
            have hb0 : b = 0 := by by_contra h; simp [h] at hzb
            subst hb0; simp [erratum1DiscWin0, a]; norm_num
          · simp [erratum1Problem] at hwin
          · simp [erratum1Problem] at hwin
        muUnder_ge := fun i ws hne hf hs hwin s b hb hzb ↦ by
          fin_cases i
          · cases hwin
            have hb0 : b = 0 := by by_contra h; simp [h] at hzb
            subst hb0; simp [erratum1DiscWin0, a]; norm_num
          · simp [erratum1Problem] at hwin
          · simp [erratum1Problem] at hwin
        delta_ge_cont := fun i exog w hw hle hwin s₁ s₂ ↦ by
          fin_cases i
          · simp [erratum1Problem] at hwin
          · cases hwin; norm_num [a]
          · cases hwin; norm_num [a]
        delta_ge_disc := by
          have hdisc : discreteCustomers erratum1Problem = {0} := by
            ext i; fin_cases i <;> simp [mem_discreteCustomers_iff, erratum1Problem]
          rw [hdisc, Finset.sum_singleton]; norm_num }
    rw [hopt.1]
    exact separationOptVal_le_of_point pt1
  have hδ1 : pt.delta = 1 := le_antisymm hle1 hge1
  have hdisc_set : discreteCustomers erratum1Problem = {0} := by
    ext i; fin_cases i <;> simp [mem_discreteCustomers_iff, erratum1Problem]
  have hb_eq : discBranchIndex (pt.muBar 0) (pt.muUnder 0) b₀ = 0 := by
    have hvalid := SearchNode.isValidFor_root erratum1Problem
    obtain ⟨kL, kU, hkLU, hkU, hfst, hsnd⟩ := hvalid.2 0 _ _ _ _ hwin0
    have hbnds := discBranch_index_bounds hopt hwin0 hkLU hkU hfst hsnd hb₀ hzb₀ (by linarith)
    have : discBranchIndex (pt.muBar 0) (pt.muUnder 0) b₀ + 1 < 2 := by
      have := hbnds.2.2.2.1; simp at hkU; omega
    omega
  refine ⟨hopt.1.symm.trans hδ1, pt, hopt, hδ1, ?_⟩
  exact BranchPair.disc (fun h ↦ by cases h) (by rw [hdisc_set, Finset.sum_singleton]; linarith)
    0 (by rw [hdisc_set]; simp)
    (fun j hj ↦ by rw [hdisc_set, Finset.mem_singleton] at hj; subst hj; exact le_rfl)
    (by linarith) [erratum1DiscWin0, erratum1DiscWin1] (by simp)
    (by simp [erratum1DiscWin0, erratum1DiscWin1]; norm_num)
    (by simp [erratum1DiscWin0, erratum1DiscWin1]; norm_num)
    hwin0 b₀ hb₀ hzb₀ 0 hb_eq.symm (by simp) (by simp) _ _

private theorem erratum1LeftChild_windows_le :
    erratum1LeftChild.windows ≤ erratum1Problem.exogWindows := fun i ↦ by
  fin_cases i
  · change erratum1LeftChild.windows 0 ≤ erratum1Problem.exogWindows 0
    exact NonemptyInterval.le_def.mpr
      (by simp [erratum1LeftChild, discBranchLeft_windows, erratum1Problem, erratum1DiscWin0,
        erratum1DiscWin1]; norm_num)
  · change erratum1LeftChild.windows 1 ≤ erratum1Problem.exogWindows 1
    simp only [erratum1LeftChild, discBranchLeft_windows,
      updateWindow_ne _ _ (by decide : (1 : Fin 3) ≠ 0)]
    exact le_rfl
  · change erratum1LeftChild.windows 2 ≤ erratum1Problem.exogWindows 2
    simp only [erratum1LeftChild, discBranchLeft_windows,
      updateWindow_ne _ _ (by decide : (2 : Fin 3) ≠ 0)]
    exact le_rfl

private theorem erratum1RightChild_windows_le :
    erratum1RightChild.windows ≤ erratum1Problem.exogWindows := fun i ↦ by
  fin_cases i
  · change erratum1RightChild.windows 0 ≤ erratum1Problem.exogWindows 0
    exact NonemptyInterval.le_def.mpr
      (by simp [erratum1RightChild, discBranchRight_windows, erratum1Problem, erratum1DiscWin0,
        erratum1DiscWin1]; norm_num)
  · change erratum1RightChild.windows 1 ≤ erratum1Problem.exogWindows 1
    simp only [erratum1RightChild, discBranchRight_windows,
      updateWindow_ne _ _ (by decide : (1 : Fin 3) ≠ 0)]
    exact le_rfl
  · change erratum1RightChild.windows 2 ≤ erratum1Problem.exogWindows 2
    simp only [erratum1RightChild, discBranchRight_windows,
      updateWindow_ne _ _ (by decide : (2 : Fin 3) ≠ 0)]
    exact le_rfl

/-- Erratum 1 main disproof: after Step 6b branches on the non-overlapping discrete customer `0`
of `erratum1Problem`, the parent optimal route set `erratum1RootRoutes s = [[1, 0, 2]]` is
infeasible in BOTH `erratum1LeftChild` and `erratum1RightChild` for EVERY scenario `s : Fin 2`.
Consequently all `2 * |S| = 4 > 2 = |S|` child VRPTW subproblems fail transfer and must be
re-solved. -/
theorem erratum1_all_2S_children_infeasible :
    (∀ s : Fin 2,
      erratum1RootRoutes s ∉ feasibleRouteSetsFP (erratum1Problem.scenarios s)
        erratum1LeftChild.windows erratum1LeftChild.forbidden ∧
      erratum1RootRoutes s ∉ feasibleRouteSetsFP (erratum1Problem.scenarios s)
        erratum1RightChild.windows erratum1RightChild.forbidden) ∧
    (childResolvesNeeded erratum1Problem erratum1LeftChild erratum1RightChild
      erratum1RootRoutes).card = 2 * Fintype.card (Fin 2) ∧
    Fintype.card (Fin 2) <
      (childResolvesNeeded erratum1Problem erratum1LeftChild erratum1RightChild
        erratum1RootRoutes).card := by
  have hinfeas : ∀ s : Fin 2,
      erratum1RootRoutes s ∉ feasibleRouteSetsFP (erratum1Problem.scenarios s)
        erratum1LeftChild.windows erratum1LeftChild.forbidden ∧
      erratum1RootRoutes s ∉ feasibleRouteSetsFP (erratum1Problem.scenarios s)
        erratum1RightChild.windows erratum1RightChild.forbidden := by
    intro s
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · rcases (mem_feasibleRouteSets_iff.mp (mem_feasibleRouteSetsFP_iff.mp hm).1).2 with ⟨a, ha⟩
      have hbd := erratum1_route_arrival_bounds s erratum1LeftChild_windows_le ha
      have h0 := (NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp ha).2.1 0)).2
      simp only [erratum1LeftChild, discBranchLeft_windows, updateWindow_same,
        List.getElem_cons_zero, erratum1DiscWin0] at h0
      linarith
    · rcases (mem_feasibleRouteSets_iff.mp (mem_feasibleRouteSetsFP_iff.mp hm).1).2 with ⟨a, ha⟩
      have hbd := erratum1_route_arrival_bounds s erratum1RightChild_windows_le ha
      have h0 := (NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp ha).2.1 0)).1
      simp only [erratum1RightChild, discBranchRight_windows, updateWindow_same,
        List.getElem_cons_succ, List.getElem_cons_zero, erratum1DiscWin1] at h0
      linarith
  have hall : childResolvesNeeded erratum1Problem erratum1LeftChild erratum1RightChild
      erratum1RootRoutes = Finset.univ := by
    ext ⟨b, s⟩
    simp only [mem_childResolvesNeeded_iff, Finset.mem_univ, iff_true]
    cases b
    · exact (hinfeas s).1
    · exact (hinfeas s).2
  have hcard : (childResolvesNeeded erratum1Problem erratum1LeftChild erratum1RightChild
      erratum1RootRoutes).card = 2 * Fintype.card (Fin 2) := by
    rw [hall, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
  exact ⟨hinfeas, hcard, by rw [hcard]; simp⟩

/-- Intended-domain non-vacuity and exact global optimality of `erratum1Problem`: the instance is
TWAVRP-feasible with `erratum1Problem.optVal = 24`, attained by `(erratum1OptTau,
erratum1OptRoutes)`. -/
theorem erratum1Problem_optVal_eq_24 :
    erratum1Problem.IsFeasibleSolution erratum1OptTau erratum1OptRoutes ∧
    expectedRoutingCost erratum1Problem erratum1OptRoutes = 24 ∧
    erratum1Problem.optVal = (24 : EReal) := by
  have hτ : erratum1Problem.IsFeasibleAssignment erratum1OptTau := by
    rw [erratum1Problem.isFeasibleAssignment_iff]
    intro i; fin_cases i
    · exact List.mem_cons_self
    · exact ⟨NonemptyInterval.le_def.mpr ⟨by norm_num [erratum1OptTau],
        by norm_num [erratum1OptTau]⟩, by change (8 : ℝ) - 7 = 1; norm_num⟩
    · exact ⟨NonemptyInterval.le_def.mpr ⟨by norm_num [erratum1OptTau],
        by norm_num [erratum1OptTau]⟩, by change (16 : ℝ) - 15 = 1; norm_num⟩
  have hR : ∀ s : Fin 2, erratum1OptRoutes s ∈
      feasibleRouteSets (erratum1Problem.scenarios s) erratum1OptTau := by
    intro s
    let a : Fin 3 → ℝ | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 15
    refine mem_feasibleRouteSets_iff.mpr ⟨⟨fun r hr ↦ ?_,
      show ([[0, 2], [1]] : List (List (Fin 3))).flatten.Nodup by decide, fun i ↦ by
      fin_cases s <;> fin_cases i <;> simp [erratum1OptRoutes, erratum1Problem]⟩, a,
      mem_arrivalTimeSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [a],
        fun i ↦ by fin_cases i <;>
          exact NonemptyInterval.mem_def.mpr (by
            simp [erratum1OptTau, erratum1DiscWin0, a]; norm_num),
        fun r hr ↦ ?_⟩⟩
    · simp only [erratum1OptRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        exact ⟨by decide, by decide, fun _ _ ↦ by fin_cases s <;> exact Digraph.top_adj _ _, by
          fin_cases s <;>
            (simp only [routeDemand_cons, routeDemand_nil, erratum1Problem]; norm_num)⟩
    · simp only [erratum1OptRoutes, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · fin_cases s <;>
          exact ⟨by simp only [erratum1Problem, erratum1Dist_apply, erratum1DistNat, a]; norm_num,
            by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
                 erratum1Problem, erratum1Dist_apply, erratum1DistNat, a]; norm_num,
            by simp only [erratum1Problem, erratum1Dist_apply, erratum1DistNat, a]; norm_num⟩
      · fin_cases s <;>
          exact ⟨by simp only [erratum1Problem, erratum1Dist_apply, erratum1DistNat, a]; norm_num,
            List.isChain_singleton _,
            by simp only [erratum1Problem, erratum1Dist_apply, erratum1DistNat, a]; norm_num⟩
  have hsol : erratum1Problem.IsFeasibleSolution erratum1OptTau erratum1OptRoutes :=
    (erratum1Problem.isFeasibleSolution_iff _ _).mpr ⟨hτ, hR⟩
  have hc : ∀ s : Fin 2, routeSetCost (erratum1Problem.scenarios s) (erratum1OptRoutes s) = 24 := by
    intro s
    change routeSetCost (erratum1Problem.scenarios s) [[0, 2], [1]] = 24
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_nil, add_zero,
      erratum1_routeCost_pair, erratum1_routeCost_singleton]
    norm_num [erratum1DistNat]
  have hexp : expectedRoutingCost erratum1Problem erratum1OptRoutes = 24 := by
    change ∑ s : Fin 2, erratum1Problem.prob s *
      routeSetCost (erratum1Problem.scenarios s) (erratum1OptRoutes s) = 24
    rw [Fin.sum_univ_two, hc 0, hc 1]
    change (1 / 2 : ℝ) * 24 + (1 / 2 : ℝ) * 24 = 24; norm_num
  refine ⟨hsol, hexp, le_antisymm
    ((erratum1Problem.optVal_le_of_feasible hsol).trans (by rw [hexp]; norm_cast))
    (le_sInf fun _ ⟨τ', R', hsol', hEq⟩ ↦ hEq ▸ EReal.coe_le_coe_iff.mpr ?_)⟩
  have hge : ∀ s : Fin 2, 24 ≤ routeSetCost (erratum1Problem.scenarios s) (R' s) := by
    intro s
    by_contra hlt; push Not at hlt
    have hτ' := erratum1Problem.le_exogWindows_of_feasible hsol'.1
    have hRs := feasibleRouteSets_mono _ hτ' (hsol'.2 s)
    have hEqR : R' s = [[1, 0, 2]] := (erratum1_cost_classification s le_rfl hRs).2 hlt
    rcases (mem_feasibleRouteSets_iff.mp (hsol'.2 s)).2 with ⟨a, ha⟩
    rw [hEqR] at ha
    have hbd := erratum1_route_arrival_bounds s hτ' ha
    have hmem0 := hsol'.1 0
    simp only [erratum1Problem, TimeWindowSet.mem_discrete_iff, List.mem_cons,
      List.not_mem_nil, or_false] at hmem0
    have ha0 := NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp ha).2.1 0)
    rcases hmem0 with h0 | h0 <;> rw [h0] at ha0 <;>
      simp only [erratum1DiscWin0, erratum1DiscWin1] at ha0 <;> linarith
  change (24 : ℝ) ≤ ∑ s : Fin 2, erratum1Problem.prob s *
    routeSetCost (erratum1Problem.scenarios s) (R' s)
  rw [Fin.sum_univ_two]
  change (24 : ℝ) ≤ (1 / 2 : ℝ) * routeSetCost (erratum1Problem.scenarios 0) (R' 0) +
    (1 / 2 : ℝ) * routeSetCost (erratum1Problem.scenarios 1) (R' 1)
  linarith [hge 0, hge 1]

/-- Strict optimal-value jump across all four child VRPTW subproblems of `erratum1Problem`: in
both scenarios `s : Fin 2`, both `erratum1LeftChild` and `erratum1RightChild` have exact VRPTW
optimal value `24 > 16`. -/
theorem erratum1_children_vrptwOptVal_eq_24 (s : Fin 2) :
    vrptwOptVal (erratum1Problem.scenarios s) erratum1LeftChild.windows = (24 : EReal) ∧
    vrptwOptVal (erratum1Problem.scenarios s) erratum1RightChild.windows = (24 : EReal) := by
  have hopt_le_L : erratum1OptTau ≤ erratum1LeftChild.windows := fun i ↦ by
    fin_cases i
    · change erratum1OptTau 0 ≤ erratum1LeftChild.windows 0
      exact NonemptyInterval.le_def.mpr
        (by simp [erratum1OptTau, erratum1LeftChild, discBranchLeft_windows, erratum1Problem,
          erratum1DiscWin0, erratum1DiscWin1])
    · change erratum1OptTau 1 ≤ erratum1LeftChild.windows 1
      simp only [erratum1LeftChild, discBranchLeft_windows,
        updateWindow_ne _ _ (by decide : (1 : Fin 3) ≠ 0)]
      exact erratum1Problem.le_exogWindows_of_feasible erratum1Problem_optVal_eq_24.1.1 1
    · change erratum1OptTau 2 ≤ erratum1LeftChild.windows 2
      simp only [erratum1LeftChild, discBranchLeft_windows,
        updateWindow_ne _ _ (by decide : (2 : Fin 3) ≠ 0)]
      exact erratum1Problem.le_exogWindows_of_feasible erratum1Problem_optVal_eq_24.1.1 2
  have hfeasL : erratum1OptRoutes s ∈
      feasibleRouteSets (erratum1Problem.scenarios s) erratum1LeftChild.windows :=
    feasibleRouteSets_mono _ hopt_le_L (erratum1Problem_optVal_eq_24.1.2 s)
  have hcostL : routeSetCost (erratum1Problem.scenarios s) (erratum1OptRoutes s) = 24 := by
    change routeSetCost (erratum1Problem.scenarios s) [[0, 2], [1]] = 24
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_nil, add_zero,
      erratum1_routeCost_pair, erratum1_routeCost_singleton]
    norm_num [erratum1DistNat]
  have hfeasR : [[1, 0], [2]] ∈
      feasibleRouteSets (erratum1Problem.scenarios s) erratum1RightChild.windows := by
    let a : Fin 3 → ℝ | ⟨0, _⟩ => 14 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 15
    refine mem_feasibleRouteSets_iff.mpr ⟨⟨fun r hr ↦ ?_,
      show ([[1, 0], [2]] : List (List (Fin 3))).flatten.Nodup by decide, fun i ↦ by
      fin_cases s <;> fin_cases i <;> simp [erratum1Problem]⟩, a,
      mem_arrivalTimeSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [a],
        fun i ↦ by
          fin_cases i
          · change a 0 ∈ erratum1RightChild.windows 0
            exact NonemptyInterval.mem_def.mpr
              (by simp [erratum1RightChild, discBranchRight_windows, erratum1Problem,
                erratum1DiscWin0, erratum1DiscWin1, a]; norm_num)
          · change a 1 ∈ erratum1RightChild.windows 1
            simp only [erratum1RightChild, discBranchRight_windows,
              updateWindow_ne _ _ (by decide : (1 : Fin 3) ≠ 0)]
            exact NonemptyInterval.mem_def.mpr (by simp [erratum1Problem, a]; norm_num)
          · change a 2 ∈ erratum1RightChild.windows 2
            simp only [erratum1RightChild, discBranchRight_windows,
              updateWindow_ne _ _ (by decide : (2 : Fin 3) ≠ 0)]
            exact NonemptyInterval.mem_def.mpr (by simp [erratum1Problem, a]; norm_num),
        fun r hr ↦ ?_⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        exact ⟨by decide, by decide, fun _ _ ↦ by fin_cases s <;> exact Digraph.top_adj _ _, by
          fin_cases s <;>
            (simp only [routeDemand_cons, routeDemand_nil, erratum1Problem]; norm_num)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · fin_cases s <;>
          exact ⟨by simp only [erratum1Problem, erratum1Dist_apply, erratum1DistNat, a]; norm_num,
            by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
                 erratum1Problem, erratum1Dist_apply, erratum1DistNat, a]; norm_num,
            by simp only [erratum1Problem, erratum1Dist_apply, erratum1DistNat, a]; norm_num⟩
      · fin_cases s <;>
          exact ⟨by simp only [erratum1Problem, erratum1Dist_apply, erratum1DistNat, a]; norm_num,
            List.isChain_singleton _,
            by simp only [erratum1Problem, erratum1Dist_apply, erratum1DistNat, a]; norm_num⟩
  have hcostR : routeSetCost (erratum1Problem.scenarios s) [[1, 0], [2]] = 24 := by
    rw [routeSetCost_cons, routeSetCost_cons, routeSetCost_nil, add_zero,
      erratum1_routeCost_pair, erratum1_routeCost_singleton]
    norm_num [erratum1DistNat]
  refine ⟨le_antisymm ((vrptwOptVal_le_of_mem hfeasL).trans (by rw [hcostL]; norm_cast))
    (le_sInf fun _ ⟨R, hR, hEq⟩ ↦ hEq ▸ EReal.coe_le_coe_iff.mpr ?_),
    le_antisymm ((vrptwOptVal_le_of_mem hfeasR).trans (by rw [hcostR]; norm_cast))
      (le_sInf fun _ ⟨R, hR, hEq⟩ ↦ hEq ▸ EReal.coe_le_coe_iff.mpr ?_)⟩
  · by_contra hlt; push Not at hlt
    have hEqR := (erratum1_cost_classification s erratum1LeftChild_windows_le hR).2 hlt
    rw [hEqR] at hR
    exact (erratum1_all_2S_children_infeasible.1 s).1
      (mem_feasibleRouteSetsFP_iff.mpr ⟨hR, satisfiesForbiddenPaths_nil _ _⟩)
  · by_contra hlt; push Not at hlt
    have hEqR := (erratum1_cost_classification s erratum1RightChild_windows_le hR).2 hlt
    rw [hEqR] at hR
    exact (erratum1_all_2S_children_infeasible.1 s).2
      (mem_feasibleRouteSetsFP_iff.mpr ⟨hR, satisfiesForbiddenPaths_nil _ _⟩)

end Erratum1Counterexample

end Papers.arxiv_1806_03220
