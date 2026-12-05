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
public import Mathlib.Logic.Relation
public import Papers.arxiv_1806_03220.Defs
public import Papers.arxiv_1806_03220.Formulation
public import Papers.arxiv_1806_03220.PathDisjunctions
public import Papers.arxiv_1806_03220.TimeWindowDisjunctions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences

/-!
# Exact Branch-and-Bound Algorithm and Finite Convergence

Formalizes Sections 4.1 and 4.2 of Subramanyam, Wang, and Gounaris (`arXiv:1806.03220v2`,
*Transportation Research Part B: Methodological* 117:296–317, 2018) under standard Lean axioms:

1. Search-tree nodes and branching steps (Steps 6a, 6b, 6'c): validity, cut-off, and progress.
2. Exact branch-and-bound algorithm (Steps 1–6 / 1'–6') with arbitrary node selection: global
   invariants, exact optimality, non-existence of infinite chains, and finite termination.

## Source correspondence

- `paper.tex` (Sections 4.1 and 4.2, Steps 1–6 and 1'–6').
-/

@[expose] public section

namespace Papers.arxiv_1806_03220

section Helpers

private theorem pairwise_le_of_lt' {α : Type*} {f : α → ℝ} {l : List α}
    (h : l.Pairwise (fun x y ↦ f x < f y)) {j k : ℕ} (hj : j < l.length) (hk : k < l.length)
    (hjk : j ≤ k) : f l[j] ≤ f l[k] :=
  (eq_or_lt_of_le hjk).elim (fun h' ↦ h' ▸ le_rfl)
    fun hlt ↦ (List.pairwise_iff_getElem.mp h j k hj hk hlt).le

private theorem pairwise_eq_of_eq {α : Type*} {f : α → ℝ} {l : List α}
    (h : l.Pairwise (fun x y ↦ f x < f y)) {j k : ℕ} (hj : j < l.length) (hk : k < l.length)
    (heq : f l[j] = f l[k]) : j = k := by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (List.pairwise_iff_getElem.mp h j k hj hk hlt))
  · rfl
  · exact absurd heq.symm (ne_of_lt (List.pairwise_iff_getElem.mp h k j hk hj hgt))

private theorem pairwise_lt_of_lt {α : Type*} {f : α → ℝ} {l : List α}
    (h : l.Pairwise (fun x y ↦ f x < f y)) {j k : ℕ} (hj : j < l.length) (hk : k < l.length)
    (hlt : f l[j] < f l[k]) : j < k := by
  by_contra hge; linarith [pairwise_le_of_lt' h hk hj (Nat.le_of_not_lt hge)]

/-- Pointwise update of a customer time-window vector at a single customer `i`. -/
noncomputable def updateWindow {C : Type*} (τ : C → NonemptyInterval ℝ) (i : C)
    (I : NonemptyInterval ℝ) : C → NonemptyInterval ℝ := by
  classical exact Function.update τ i I

@[simp]
theorem updateWindow_same {C : Type*} (τ : C → NonemptyInterval ℝ) (i : C)
    (I : NonemptyInterval ℝ) : updateWindow τ i I i = I := by
  classical simp [updateWindow]

@[simp]
theorem updateWindow_ne {C : Type*} (τ : C → NonemptyInterval ℝ) {i j : C}
    (I : NonemptyInterval ℝ) (hji : j ≠ i) : updateWindow τ i I j = τ j := by
  classical simp [updateWindow, hji]

private theorem updateWindow_le {C : Type*} {τ : C → NonemptyInterval ℝ} {i : C}
    {I : NonemptyInterval ℝ} (hI : I ≤ τ i) : updateWindow τ i I ≤ τ := fun j ↦ by
  by_cases hji : j = i
  · subst hji; simpa using hI
  · simp [hji]

private theorem expectedRoutingCost_le_of_vrptwfpOptVal {C S : Type*} [Fintype S]
    {P : TwavrpProblem C S} {τ : C → NonemptyInterval ℝ} {F : List (ForbiddenPath C)}
    {R R' : S → List (List C)}
    (hR : ∀ s, vrptwfpOptVal (P.scenarios s) τ F = (routeSetCost (P.scenarios s) (R s) : EReal))
    (hR' : ∀ s, R' s ∈ feasibleRouteSetsFP (P.scenarios s) τ F) :
    expectedRoutingCost P R ≤ expectedRoutingCost P R' :=
  Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (EReal.coe_le_coe_iff.mp (hR s ▸ vrptwfpOptVal_le_of_mem (hR' s))) (P.prob_pos s).le

private theorem infinite_fiber_subseq {β : Type*} [Finite β] (f : ℕ → β) :
    ∃ (y : β) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ j, f (φ j) = y := by
  obtain ⟨y, hinf⟩ := Finite.exists_infinite_fiber f
  have hS : (f ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hinf
  let φ : ℕ → ℕ := Nat.rec hS.nonempty.some fun _ prev ↦ (hS.exists_gt prev).choose
  refine ⟨y, φ, strictMono_nat_of_lt_succ fun j ↦ (hS.exists_gt (φ j)).choose_spec.2, fun j ↦ ?_⟩
  cases j with
  | zero => exact hS.nonempty.some_mem
  | succ j => exact (hS.exists_gt (φ j)).choose_spec.1

end Helpers

/-! ### Search-Tree Nodes -/

section SearchNodes

variable {C S : Type*} [Fintype S]

/-- A node of the branch-and-bound search tree, recording tightened customer time windows `τ`
together with the list `F` of accumulated forbidden paths. -/
@[ext]
structure SearchNode (C : Type*) where
  /-- Customer time windows enforced at the node. -/
  windows : C → NonemptyInterval ℝ
  /-- Forbidden-path constraints enforced at the node. -/
  forbidden : List (ForbiddenPath C)

/-- Root node enforcing only the exogenous time windows `[e, ℓ]` and no forbidden paths. -/
def SearchNode.root (P : TwavrpProblem C S) : SearchNode C := ⟨P.exogWindows, []⟩

@[simp] theorem SearchNode.root_windows (P : TwavrpProblem C S) :
    (SearchNode.root P).windows = P.exogWindows := rfl

@[simp] theorem SearchNode.root_forbidden (P : TwavrpProblem C S) :
    (SearchNode.root P).forbidden = [] := rfl

/-- Node validity: windows lie inside exogenous windows, and each discrete customer's node window
spans a contiguous index block `[ws[kL].fst, ws[kU].snd]`. -/
def SearchNode.IsValidFor (P : TwavrpProblem C S) (N : SearchNode C) : Prop :=
  N.windows ≤ P.exogWindows ∧
  ∀ (i : C) (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)) (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)),
    P.windows i = .discrete ws hne hf hs →
    ∃ kL kU : ℕ, ∃ (hkLU : kL ≤ kU) (hkU : kU < ws.length),
      (N.windows i).fst = (ws[kL]'(lt_of_le_of_lt hkLU hkU)).fst ∧
      (N.windows i).snd = (ws[kU]'hkU).snd

/-- Coverage predicate asserting that node `N` retains the TWAVRP solution `(τ', R')`. -/
def SearchNode.Covers (P : TwavrpProblem C S) (N : SearchNode C)
    (τ' : C → NonemptyInterval ℝ) (R' : S → List (List C)) : Prop :=
  (∀ s : S, SatisfiesForbiddenPaths (P.scenarios s) N.forbidden (R' s)) ∧
  ∃ a : S → C → ℝ, (∀ s : S, a s ∈ arrivalTimeSet (P.scenarios s) (R' s) N.windows) ∧
    ∀ s : S, ∀ i : C, a s i ∈ τ' i

theorem SearchNode.isValidFor_root (P : TwavrpProblem C S) : (SearchNode.root P).IsValidFor P := by
  refine ⟨le_rfl, fun i ws hne hf hs hwin ↦ ?_⟩
  have hpos := List.length_pos_of_ne_nil hne
  refine ⟨0, ws.length - 1, Nat.zero_le _, by omega, ?_, ?_⟩
  · change (P.exogWindows i).fst = ws[0].fst
    rw [P.exogWindows_apply, hwin, TimeWindowSet.exogWindow_discrete_fst,
      List.head_eq_getElem_zero hne]
  · change (P.exogWindows i).snd = ws[ws.length - 1].snd
    rw [P.exogWindows_apply, hwin, TimeWindowSet.exogWindow_discrete_snd,
      List.getLast_eq_getElem hne]

theorem SearchNode.covers_root_of_feasible {P : TwavrpProblem C S}
    {τ' : C → NonemptyInterval ℝ} {R' : S → List (List C)}
    (hsol : P.IsFeasibleSolution τ' R') : (SearchNode.root P).Covers P τ' R' := by
  choose a ha using fun s : S ↦ (mem_feasibleRouteSets_iff.mp (hsol.2 s)).2
  exact ⟨fun _ ↦ satisfiesForbiddenPaths_nil _ _, a, fun s ↦ arrivalTimeSet_mono (P.scenarios s)
    (R' s) (P.le_exogWindows_of_feasible hsol.1) (ha s),
    fun s i ↦ (mem_arrivalTimeSet_iff.mp (ha s)).2.1 i⟩

theorem SearchNode.mem_feasibleRouteSetsFP_of_covers {P : TwavrpProblem C S} {N : SearchNode C}
    {τ' : C → NonemptyInterval ℝ} {R' : S → List (List C)}
    (hsol : P.IsFeasibleSolution τ' R') (hcov : N.Covers P τ' R') (s : S) :
    R' s ∈ feasibleRouteSetsFP (P.scenarios s) N.windows N.forbidden := by
  rcases hcov with ⟨hforb, a, ha, _⟩
  exact mem_feasibleRouteSetsFP_iff.mpr
    ⟨mem_feasibleRouteSets_iff.mpr ⟨(mem_feasibleRouteSets_iff.mp (hsol.2 s)).1, a s, ha s⟩,
     hforb s⟩

private theorem covers_updateWindow {P : TwavrpProblem C S} {N : SearchNode C} {i : C}
    {I : NonemptyInterval ℝ} {τ' : C → NonemptyInterval ℝ} {R' : S → List (List C)}
    {a : S → C → ℝ} (hforb : ∀ s, SatisfiesForbiddenPaths (P.scenarios s) N.forbidden (R' s))
    (ha : ∀ s, a s ∈ arrivalTimeSet (P.scenarios s) (R' s) N.windows)
    (haτ : ∀ s j, a s j ∈ τ' j) (haI : ∀ s, a s i ∈ I) :
    (SearchNode.mk (updateWindow N.windows i I) N.forbidden).Covers P τ' R' :=
  ⟨hforb, a, fun s ↦ by
    have has := mem_arrivalTimeSet_iff.mp (ha s)
    refine mem_arrivalTimeSet_iff.mpr ⟨has.1, fun j ↦ ?_, has.2.2⟩
    by_cases hji : j = i
    · subst hji; simpa using haI s
    · simp [hji, has.2.1 j], haτ⟩

end SearchNodes

/-! ### Branching Steps (Steps 6a, 6b, 6'c) -/

section Branching

variable {C S : Type*} [Fintype S]

/-- Continuous branching midpoint `β⋆ = (max_s a_{si} + min_s a_{si}) / 2`. -/
noncomputable def contBranchMidpoint [Nonempty S] (a : S → C → ℝ) (i : C) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty (fun s ↦ a s i) +
    Finset.univ.inf' Finset.univ_nonempty (fun s ↦ a s i)) / 2

theorem contBranchMidpoint_def [Nonempty S] (a : S → C → ℝ) (i : C) :
    contBranchMidpoint a i =
      (Finset.univ.sup' Finset.univ_nonempty (fun s ↦ a s i) +
        Finset.univ.inf' Finset.univ_nonempty (fun s ↦ a s i)) / 2 := rfl

/-- Left child of continuous branching Step 6a, tightening `i` to `[L_i, β + w / 2]`. -/
noncomputable def contBranchLeft (N : SearchNode C) (i : C) (β w : ℝ)
    (h : (N.windows i).fst ≤ β + w / 2) : SearchNode C :=
  ⟨updateWindow N.windows i ⟨((N.windows i).fst, β + w / 2), h⟩, N.forbidden⟩

@[simp]
theorem contBranchLeft_windows (N : SearchNode C) (i : C) (β w : ℝ)
    (h : (N.windows i).fst ≤ β + w / 2) :
    (contBranchLeft N i β w h).windows =
      updateWindow N.windows i ⟨((N.windows i).fst, β + w / 2), h⟩ := rfl

@[simp]
theorem contBranchLeft_forbidden (N : SearchNode C) (i : C) (β w : ℝ)
    (h : (N.windows i).fst ≤ β + w / 2) :
    (contBranchLeft N i β w h).forbidden = N.forbidden := rfl

/-- Right child of continuous branching Step 6a, tightening `i` to `[β - w / 2, U_i]`. -/
noncomputable def contBranchRight (N : SearchNode C) (i : C) (β w : ℝ)
    (h : β - w / 2 ≤ (N.windows i).snd) : SearchNode C :=
  ⟨updateWindow N.windows i ⟨(β - w / 2, (N.windows i).snd), h⟩, N.forbidden⟩

@[simp]
theorem contBranchRight_windows (N : SearchNode C) (i : C) (β w : ℝ)
    (h : β - w / 2 ≤ (N.windows i).snd) :
    (contBranchRight N i β w h).windows =
      updateWindow N.windows i ⟨(β - w / 2, (N.windows i).snd), h⟩ := rfl

@[simp]
theorem contBranchRight_forbidden (N : SearchNode C) (i : C) (β w : ℝ)
    (h : β - w / 2 ≤ (N.windows i).snd) :
    (contBranchRight N i β w h).forbidden = N.forbidden := rfl

theorem contBranch_wellDefined [Nonempty S] {N : SearchNode C} {a : S → C → ℝ} {i : C}
    {w : ℝ} (hw : 0 ≤ w) (ha : ∀ s : S, a s i ∈ N.windows i) :
    (N.windows i).fst ≤ contBranchMidpoint a i + w / 2 ∧
    contBranchMidpoint a i - w / 2 ≤ (N.windows i).snd := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hL := Finset.le_inf' Finset.univ_nonempty (fun s ↦ a s i) fun s _ ↦
    (NonemptyInterval.mem_def.mp (ha s)).1
  have hU := Finset.sup'_le Finset.univ_nonempty (fun s ↦ a s i) fun s _ ↦
    (NonemptyInterval.mem_def.mp (ha s)).2
  have hle := le_trans (Finset.inf'_le (fun s ↦ a s i) (Finset.mem_univ s₀))
    (Finset.le_sup' (fun s ↦ a s i) (Finset.mem_univ s₀))
  dsimp only [contBranchMidpoint]; exact ⟨by linarith, by linarith⟩

/-- Structural properties of Step 6a children: containment, validity, and length drop `≥ δ / 2`. -/
theorem contBranch_props [Nonempty S] {P : TwavrpProblem C S} {N : SearchNode C}
    {a : S → C → ℝ} {i : C} {exog : NonemptyInterval ℝ} {w δ : ℝ} {hw : 0 ≤ w}
    {hle : w ≤ exog.length} (hvalid : N.IsValidFor P)
    (hwin : P.windows i = .continuous exog w hw hle) (hδ : 0 ≤ δ)
    (ha : ∀ s : S, a s i ∈ N.windows i)
    (hgap : δ = Finset.univ.sup' Finset.univ_nonempty (fun s ↦ a s i) -
      Finset.univ.inf' Finset.univ_nonempty (fun s ↦ a s i) - w)
    (hL : (N.windows i).fst ≤ contBranchMidpoint a i + w / 2)
    (hR : contBranchMidpoint a i - w / 2 ≤ (N.windows i).snd) :
    let cL := contBranchLeft N i (contBranchMidpoint a i) w hL
    let cR := contBranchRight N i (contBranchMidpoint a i) w hR
    (cL.windows ≤ N.windows ∧ cL.IsValidFor P ∧
      (cL.windows i).length + δ / 2 ≤ (N.windows i).length) ∧
    (cR.windows ≤ N.windows ∧ cR.IsValidFor P ∧
      (cR.windows i).length + δ / 2 ≤ (N.windows i).length) := by
  have hLm := Finset.le_inf' Finset.univ_nonempty (fun s ↦ a s i) fun s _ ↦
    (NonemptyInterval.mem_def.mp (ha s)).1
  have hMU := Finset.sup'_le Finset.univ_nonempty (fun s ↦ a s i) fun s _ ↦
    (NonemptyInterval.mem_def.mp (ha s)).2
  have hval : ∀ {I : NonemptyInterval ℝ}, I ≤ N.windows i →
      (SearchNode.mk (updateWindow N.windows i I) N.forbidden).windows ≤ N.windows ∧
      (SearchNode.mk (updateWindow N.windows i I) N.forbidden).IsValidFor P := fun hI ↦ by
    have hleI := updateWindow_le hI
    refine ⟨hleI, le_trans hleI hvalid.1, fun j ws hne hf hs hwinj ↦ ?_⟩
    have hji : j ≠ i := fun h ↦ by rw [h, hwin] at hwinj; cases hwinj
    rcases hvalid.2 j ws hne hf hs hwinj with ⟨kL, kU, h1, h2, h3, h4⟩
    exact ⟨kL, kU, h1, h2, by simp [hji, h3], by simp [hji, h4]⟩
  have h1 := hval (I := ⟨((N.windows i).fst, contBranchMidpoint a i + w / 2), hL⟩)
    (NonemptyInterval.le_def.mpr ⟨le_rfl, by dsimp [contBranchMidpoint]; linarith⟩)
  have h2 := hval (I := ⟨(contBranchMidpoint a i - w / 2, (N.windows i).snd), hR⟩)
    (NonemptyInterval.le_def.mpr ⟨by dsimp [contBranchMidpoint]; linarith, le_rfl⟩)
  refine ⟨⟨h1.1, h1.2, ?_⟩, ⟨h2.1, h2.2, ?_⟩⟩
  · simp only [contBranchLeft, updateWindow_same]
    change (contBranchMidpoint a i + w / 2) - (N.windows i).fst + δ / 2 ≤
      (N.windows i).snd - (N.windows i).fst; dsimp only [contBranchMidpoint]; linarith
  · simp only [contBranchRight, updateWindow_same]
    change (N.windows i).snd - (contBranchMidpoint a i - w / 2) + δ / 2 ≤
      (N.windows i).snd - (N.windows i).fst; dsimp only [contBranchMidpoint]; linarith

/-- Validity of continuous branching Step 6a. -/
theorem contBranch_valid {P : TwavrpProblem C S} {N : SearchNode C}
    {i : C} {exog : NonemptyInterval ℝ} {w : ℝ} {hw : 0 ≤ w} {hle : w ≤ exog.length}
    (hwin : P.windows i = .continuous exog w hw hle) {β : ℝ}
    (hL : (N.windows i).fst ≤ β + w / 2) (hR : β - w / 2 ≤ (N.windows i).snd)
    {τ' : C → NonemptyInterval ℝ} {R' : S → List (List C)}
    (hsol : P.IsFeasibleSolution τ' R') (hcov : N.Covers P τ' R') :
    (contBranchLeft N i β w hL).Covers P τ' R' ∨
      (contBranchRight N i β w hR).Covers P τ' R' := by
  rcases hcov with ⟨hforb, a, ha, haτ⟩
  exact ((satisfiesTimeWindowDisjunctions_of_mem_feasibleAssignment hsol.1 haτ).1
      i exog w hw hle hwin β).imp
    (fun hleft ↦ covers_updateWindow hforb ha haτ fun s ↦ NonemptyInterval.mem_def.mpr
      ⟨(NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp (ha s)).2.1 i)).1, hleft s⟩)
    (fun hright ↦ covers_updateWindow hforb ha haτ fun s ↦ NonemptyInterval.mem_def.mpr
      ⟨hright s, (NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp (ha s)).2.1 i)).2⟩)

/-- Arrival-time cut-off of continuous branching Step 6a when `δ > 0`. -/
theorem contBranch_cuts_off_arrival [Nonempty S] {P : TwavrpProblem C S} {N : SearchNode C}
    {R : S → List (List C)} {a : S → C → ℝ} {i : C} {w δ : ℝ} (hδ : 0 < δ)
    (hgap : δ = Finset.univ.sup' Finset.univ_nonempty (fun s ↦ a s i) -
      Finset.univ.inf' Finset.univ_nonempty (fun s ↦ a s i) - w)
    (hL : (N.windows i).fst ≤ contBranchMidpoint a i + w / 2)
    (hR : contBranchMidpoint a i - w / 2 ≤ (N.windows i).snd) :
    (∃ s : S, a s ∉ arrivalTimeSet (P.scenarios s) (R s)
      (contBranchLeft N i (contBranchMidpoint a i) w hL).windows) ∧
    (∃ s : S, a s ∉ arrivalTimeSet (P.scenarios s) (R s)
      (contBranchRight N i (contBranchMidpoint a i) w hR).windows) := by
  obtain ⟨s₁, _, hs₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s ↦ a s i)
  obtain ⟨s₂, _, hs₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun s ↦ a s i)
  refine ⟨⟨s₁, fun hm ↦ ?_⟩, ⟨s₂, fun hm ↦ ?_⟩⟩
  · have h := (NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp hm).2.1 i)).2
    simp only [contBranchLeft, updateWindow_same, contBranchMidpoint] at h; linarith
  · have h := (NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp hm).2.1 i)).1
    simp only [contBranchRight, updateWindow_same, contBranchMidpoint] at h; linarith

/-! #### Discrete Branching (Step 6b) -/

/-- Branching index `b⋆` of Step 6b: `b₀` if `μ̄_i ≥ μ̲_i`, and `b₀ - 1` otherwise. -/
noncomputable def discBranchIndex (μBar μUnder : ℝ) (b₀ : ℕ) : ℕ := by
  classical exact if μUnder ≤ μBar then b₀ else b₀ - 1

/-- Left child of discrete branching Step 6b, tightening `i` to `[L_i, ȳ_{i,b⋆}]`. -/
noncomputable def discBranchLeft (N : SearchNode C) (i : C) (ws : List (NonemptyInterval ℝ))
    (b : ℕ) (hb : b < ws.length) (h : (N.windows i).fst ≤ (ws[b]'hb).snd) : SearchNode C :=
  ⟨updateWindow N.windows i ⟨((N.windows i).fst, (ws[b]'hb).snd), h⟩, N.forbidden⟩

@[simp]
theorem discBranchLeft_windows (N : SearchNode C) (i : C) (ws : List (NonemptyInterval ℝ))
    (b : ℕ) (hb : b < ws.length) (h : (N.windows i).fst ≤ (ws[b]'hb).snd) :
    (discBranchLeft N i ws b hb h).windows =
      updateWindow N.windows i ⟨((N.windows i).fst, (ws[b]'hb).snd), h⟩ := rfl

@[simp]
theorem discBranchLeft_forbidden (N : SearchNode C) (i : C) (ws : List (NonemptyInterval ℝ))
    (b : ℕ) (hb : b < ws.length) (h : (N.windows i).fst ≤ (ws[b]'hb).snd) :
    (discBranchLeft N i ws b hb h).forbidden = N.forbidden := rfl

/-- Right child of discrete branching Step 6b, tightening `i` to `[y̲_{i,b⋆+1}, U_i]`. -/
noncomputable def discBranchRight (N : SearchNode C) (i : C) (ws : List (NonemptyInterval ℝ))
    (b : ℕ) (hb : b + 1 < ws.length) (h : (ws[b + 1]'hb).fst ≤ (N.windows i).snd) : SearchNode C :=
  ⟨updateWindow N.windows i ⟨((ws[b + 1]'hb).fst, (N.windows i).snd), h⟩, N.forbidden⟩

@[simp]
theorem discBranchRight_windows (N : SearchNode C) (i : C) (ws : List (NonemptyInterval ℝ))
    (b : ℕ) (hb : b + 1 < ws.length) (h : (ws[b + 1]'hb).fst ≤ (N.windows i).snd) :
    (discBranchRight N i ws b hb h).windows =
      updateWindow N.windows i ⟨((ws[b + 1]'hb).fst, (N.windows i).snd), h⟩ := rfl

@[simp]
theorem discBranchRight_forbidden (N : SearchNode C) (i : C) (ws : List (NonemptyInterval ℝ))
    (b : ℕ) (hb : b + 1 < ws.length) (h : (ws[b + 1]'hb).fst ≤ (N.windows i).snd) :
    (discBranchRight N i ws b hb h).forbidden = N.forbidden := rfl

/-- Tight optimality forces `kL ≤ b₀ ≤ kU`, `kL ≤ b⋆ ∧ b⋆ + 1 ≤ kU`, and strict arrival cut-off. -/
theorem discBranch_index_bounds [Fintype C] [Nonempty S] {P : TwavrpProblem C S}
    {N : SearchNode C} {R : S → List (List C)} {pt : SeparationPoint P R N.windows}
    (hopt : IsTightOptimal pt) {i : C} {ws : List (NonemptyInterval ℝ)} {hne : ws ≠ []}
    {hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)} {hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)}
    (hwin : P.windows i = .discrete ws hne hf hs)
    {kL kU : ℕ} (hkLU : kL ≤ kU) (hkU : kU < ws.length)
    (hfst : (N.windows i).fst = (ws[kL]'(lt_of_le_of_lt hkLU hkU)).fst)
    (hsnd : (N.windows i).snd = (ws[kU]'hkU).snd)
    {b₀ : ℕ} (hb₀ : b₀ < ws.length) (hzb₀ : pt.zBin i b₀ = 1)
    (hpos : 0 < pt.muBar i + pt.muUnder i) :
    let bStar := discBranchIndex (pt.muBar i) (pt.muUnder i) b₀
    kL ≤ b₀ ∧ b₀ ≤ kU ∧ kL ≤ bStar ∧ bStar + 1 ≤ kU ∧
    ∃ (hbL : bStar < ws.length) (hbR : bStar + 1 < ws.length),
      (ws[bStar]'hbL).snd < Finset.univ.sup' Finset.univ_nonempty (fun s ↦ pt.arrival s i) ∧
      Finset.univ.inf' Finset.univ_nonempty (fun s ↦ pt.arrival s i) <
        (ws[bStar + 1]'hbR).fst := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ pt.arrival s i)
  set m := Finset.univ.inf' Finset.univ_nonempty (fun s ↦ pt.arrival s i)
  obtain ⟨hbar, hunder, hmin⟩ := hopt.2.1 i ws hne hf hs hwin b₀ hb₀ hzb₀
  have hmin' : ∀ k (hk : k < ws.length),
      pt.muBar i + pt.muUnder i ≤ max 0 (M - ws[k].snd) + max 0 (ws[k].fst - m) := fun k hk ↦ by
    rw [hbar, hunder]; exact hmin k hk
  have hkL_le_m : ws[kL].fst ≤ m := Finset.le_inf' _ _ fun s _ ↦ hfst ▸
    (NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp (pt.arrival_mem s)).2.1 i)).1
  have hM_le_kU : M ≤ ws[kU].snd := Finset.sup'_le _ _ fun s _ ↦ hsnd ▸
    (NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp (pt.arrival_mem s)).2.1 i)).2
  have hbar0 : 0 ≤ pt.muBar i := hbar ▸ le_max_left 0 _
  have hu0 : 0 ≤ pt.muUnder i := hunder ▸ le_max_left 0 _
  have hkL_le_b₀ : kL ≤ b₀ := by
    by_contra hlt
    have h1 := List.pairwise_iff_getElem.mp hf b₀ kL hb₀ (by omega) (by omega)
    have h2 := List.pairwise_iff_getElem.mp hs b₀ kL hb₀ (by omega) (by omega)
    have hu : pt.muUnder i = 0 := hunder.trans (max_eq_left (by linarith))
    have hb : 0 < M - ws[b₀].snd := by
      by_contra hle; linarith [hbar.trans (max_eq_left (le_of_not_gt hle))]
    have hm1 := hmin' kL (by omega)
    rw [hbar, hu, max_eq_right hb.le,
      show max 0 (ws[kL].fst - m) = 0 from max_eq_left (by linarith), add_zero, add_zero] at hm1
    linarith [max_lt hb (show M - ws[kL].snd < M - ws[b₀].snd by linarith)]
  have hb₀_le_kU : b₀ ≤ kU := by
    by_contra hlt
    have h1 := List.pairwise_iff_getElem.mp hf kU b₀ hkU hb₀ (by omega)
    have h2 := List.pairwise_iff_getElem.mp hs kU b₀ hkU hb₀ (by omega)
    have hb : pt.muBar i = 0 := hbar.trans (max_eq_left (by linarith))
    have hu : 0 < ws[b₀].fst - m := by
      by_contra hle; linarith [hunder.trans (max_eq_left (le_of_not_gt hle))]
    have hm1 := hmin' kU hkU
    rw [hb, hunder, max_eq_right hu.le,
      show max 0 (M - ws[kU].snd) = 0 from max_eq_left (by linarith), zero_add, zero_add] at hm1
    linarith [max_lt hu (show ws[kU].fst - m < ws[b₀].fst - m by linarith)]
  classical
  dsimp only [discBranchIndex]; split_ifs with hge
  · have hM_gt : ws[b₀].snd < M := by
      by_contra hle; linarith [hbar.trans (max_eq_left (by linarith))]
    have hb₀_lt_kU : b₀ < kU := pairwise_lt_of_lt hs hb₀ hkU (lt_of_lt_of_le hM_gt hM_le_kU)
    have hm_lt : m < ws[b₀ + 1].fst := by
      by_contra hle
      have h2 := List.pairwise_iff_getElem.mp hs b₀ (b₀ + 1) hb₀ (by omega) (Nat.lt_succ_self b₀)
      have hm1 := hmin' (b₀ + 1) (by omega)
      rw [show max 0 (ws[b₀ + 1].fst - m) = 0 from max_eq_left (by linarith), add_zero, hbar,
        max_eq_right (by linarith)] at hm1
      linarith [max_lt (show 0 < M - ws[b₀].snd by linarith)
        (show M - ws[b₀ + 1].snd < M - ws[b₀].snd by linarith)]
    exact ⟨hkL_le_b₀, hb₀_le_kU, hkL_le_b₀, hb₀_lt_kU, hb₀, by omega, hM_gt, hm_lt⟩
  · have hm_lt : m < ws[b₀].fst := by
      by_contra hle; linarith [hunder.trans (max_eq_left (by linarith))]
    have hkL_lt_b₀ : kL < b₀ := pairwise_lt_of_lt hf (by omega) hb₀ (lt_of_le_of_lt hkL_le_m hm_lt)
    have hsucc : b₀ - 1 + 1 = b₀ := by omega
    have hM_gt : ws[b₀ - 1].snd < M := by
      by_contra hle
      have h1 := List.pairwise_iff_getElem.mp hf (b₀ - 1) b₀ (by omega) hb₀ (by omega)
      have hm1 := hmin' (b₀ - 1) (by omega)
      rw [show max 0 (M - ws[b₀ - 1].snd) = 0 from max_eq_left (by linarith), zero_add, hunder,
        max_eq_right (by linarith)] at hm1
      linarith [max_lt (show 0 < ws[b₀].fst - m by linarith)
        (show ws[b₀ - 1].fst - m < ws[b₀].fst - m by linarith)]
    exact ⟨hkL_le_b₀, hb₀_le_kU, by omega, by omega, by omega, by omega, hM_gt, by
      simpa only [hsucc] using hm_lt⟩

theorem discBranch_wellDefined {N : SearchNode C} {i : C} {ws : List (NonemptyInterval ℝ)}
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)) {kL b kU : ℕ} (hkLb : kL ≤ b)
    (hbkU : b + 1 ≤ kU) (hkU : kU < ws.length)
    (hfst : (N.windows i).fst = (ws[kL]'(by omega)).fst)
    (hsnd : (N.windows i).snd = (ws[kU]'hkU).snd) :
    (N.windows i).fst ≤ (ws[b]'(by omega)).snd ∧
    (ws[b + 1]'(by omega)).fst ≤ (N.windows i).snd :=
  ⟨hfst ▸ le_trans (pairwise_le_of_lt' hf (by omega) (by omega) hkLb) ws[b].fst_le_snd,
   hsnd ▸ le_trans (pairwise_le_of_lt' hf (by omega) hkU hbkU) ws[kU].fst_le_snd⟩

/-- Discrete index span `kU - kL` of an interval `I` relative to a `TimeWindowSet`. -/
noncomputable def windowDiscSpan (tw : TimeWindowSet) (I : NonemptyInterval ℝ) : ℕ := by
  classical
  exact match tw with
  | .continuous _ _ _ _ => 0
  | .discrete ws _ _ _ =>
    if h : ∃ kL kU : ℕ, ∃ (hkLU : kL ≤ kU) (hkU : kU < ws.length),
        I.fst = (ws[kL]'(lt_of_le_of_lt hkLU hkU)).fst ∧ I.snd = (ws[kU]'hkU).snd
    then h.choose_spec.choose - h.choose else 0

/-- Discrete index span `kU - kL` of a single customer at node `N` (`0` for continuous). -/
noncomputable def customerDiscSpan (P : TwavrpProblem C S) (N : SearchNode C) (i : C) : ℕ :=
  windowDiscSpan (P.windows i) (N.windows i)

theorem customerDiscSpan_eq {P : TwavrpProblem C S} {N : SearchNode C} {i : C}
    {ws : List (NonemptyInterval ℝ)} {hne : ws ≠ []}
    {hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)} {hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)}
    (hwin : P.windows i = .discrete ws hne hf hs)
    {kL kU : ℕ} (hkLU : kL ≤ kU) (hkU : kU < ws.length)
    (hfst : (N.windows i).fst = (ws[kL]'(lt_of_le_of_lt hkLU hkU)).fst)
    (hsnd : (N.windows i).snd = (ws[kU]'hkU).snd) :
    customerDiscSpan P N i = kU - kL := by
  classical
  have hex : ∃ l u : ℕ, ∃ (hlu : l ≤ u) (hu : u < ws.length),
      (N.windows i).fst = (ws[l]'(lt_of_le_of_lt hlu hu)).fst ∧
      (N.windows i).snd = (ws[u]'hu).snd := ⟨kL, kU, hkLU, hkU, hfst, hsnd⟩
  unfold customerDiscSpan windowDiscSpan; simp only [hwin, hex, ↓reduceDIte]
  obtain ⟨hlu, hu, h1, h2⟩ := hex.choose_spec.choose_spec
  exact congrArg₂ (· - ·) (pairwise_eq_of_eq hs hu hkU (h2.symm.trans hsnd))
    (pairwise_eq_of_eq hf (lt_of_le_of_lt hlu hu) (lt_of_le_of_lt hkLU hkU) (h1.symm.trans hfst))

/-- Total discrete index span `∑_{i ∈ V_disc} (kU_i - kL_i)` at node `N`. -/
noncomputable def discSpan [Fintype C] (P : TwavrpProblem C S) (N : SearchNode C) : ℕ :=
  ∑ i ∈ discreteCustomers P, customerDiscSpan P N i

theorem discSpan_eq_of_windows_eq_on_disc [Fintype C] {P : TwavrpProblem C S}
    {N₁ N₂ : SearchNode C} (h : ∀ i ∈ discreteCustomers P, N₁.windows i = N₂.windows i) :
    discSpan P N₁ = discSpan P N₂ :=
  Finset.sum_congr rfl fun i hi ↦ congrArg (windowDiscSpan (P.windows i)) (h i hi)

/-- Structural properties of Step 6b children: containment, validity, and `discSpan` drop `≥ 1`. -/
theorem discBranch_props [Fintype C] {P : TwavrpProblem C S} {N : SearchNode C}
    {i : C} {ws : List (NonemptyInterval ℝ)} {hne : ws ≠ []}
    {hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)} {hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)}
    (hvalid : N.IsValidFor P) (hwin : P.windows i = .discrete ws hne hf hs)
    {kL b kU : ℕ} (hkLb : kL ≤ b) (hbkU : b + 1 ≤ kU) (hkU : kU < ws.length)
    (hfst : (N.windows i).fst = (ws[kL]'(by omega)).fst)
    (hsnd : (N.windows i).snd = (ws[kU]'hkU).snd)
    (hL : (N.windows i).fst ≤ (ws[b]'(by omega)).snd)
    (hR : (ws[b + 1]'(by omega)).fst ≤ (N.windows i).snd) :
    let cL := discBranchLeft N i ws b (by omega) hL
    let cR := discBranchRight N i ws b (by omega) hR
    (cL.windows ≤ N.windows ∧ cL.IsValidFor P ∧ discSpan P cL + 1 ≤ discSpan P N) ∧
    (cR.windows ≤ N.windows ∧ cR.IsValidFor P ∧ discSpan P cR + 1 ≤ discSpan P N) := by
  classical
  have hi : i ∈ discreteCustomers P := (mem_discreteCustomers_iff P i).mpr (by rw [hwin]; trivial)
  have hpar := customerDiscSpan_eq hwin (by omega) hkU hfst hsnd
  have hchild : ∀ (I : NonemptyInterval ℝ) (l u : ℕ) (hlu : l ≤ u) (hu : u < ws.length),
      I ≤ N.windows i → I.fst = (ws[l]'(lt_of_le_of_lt hlu hu)).fst → I.snd = (ws[u]'hu).snd →
      u - l + 1 ≤ kU - kL →
      let c := SearchNode.mk (updateWindow N.windows i I) N.forbidden
      c.windows ≤ N.windows ∧ c.IsValidFor P ∧ discSpan P c + 1 ≤ discSpan P N := by
    intro I l u hlu hu hI hIf hIs hdrop
    have hleI := updateWindow_le hI
    refine ⟨hleI, ⟨le_trans hleI hvalid.1, fun j ws' hne' hf' hs' hwinj ↦ ?_⟩, ?_⟩
    · by_cases hji : j = i
      · subst hji; rw [hwin] at hwinj; cases hwinj
        exact ⟨l, u, hlu, hu, by simp [hIf], by simp [hIs]⟩
      · rcases hvalid.2 j ws' hne' hf' hs' hwinj with ⟨l', u', h1, h2, h3, h4⟩
        exact ⟨l', u', h1, h2, by simp [hji, h3], by simp [hji, h4]⟩
    · unfold discSpan; rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
      have hrest : ∑ j ∈ (discreteCustomers P).erase i,
          customerDiscSpan P ⟨updateWindow N.windows i I, N.forbidden⟩ j =
          ∑ j ∈ (discreteCustomers P).erase i, customerDiscSpan P N j :=
        Finset.sum_congr rfl fun j hj ↦ congrArg (windowDiscSpan (P.windows j))
          (by simp [(Finset.mem_erase.mp hj).1])
      have hch := customerDiscSpan_eq (N := ⟨updateWindow N.windows i I, N.forbidden⟩) hwin hlu hu
        (by simp [hIf]) (by simp [hIs])
      rw [hrest, hpar, hch]; omega
  exact ⟨hchild _ kL b hkLb (by omega)
    (NonemptyInterval.le_def.mpr ⟨le_rfl, hsnd ▸ pairwise_le_of_lt' hs (by omega) hkU (by omega)⟩)
    hfst rfl (by omega),
    hchild _ (b + 1) kU hbkU hkU
    (NonemptyInterval.le_def.mpr ⟨hfst ▸ pairwise_le_of_lt' hf (by omega) (by omega) (by omega),
      le_rfl⟩) rfl hsnd (by omega)⟩

/-- Validity of discrete branching Step 6b. -/
theorem discBranch_valid {P : TwavrpProblem C S} {N : SearchNode C}
    {i : C} {ws : List (NonemptyInterval ℝ)} {hne : ws ≠ []}
    {hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)} {hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)}
    (hwin : P.windows i = .discrete ws hne hf hs) {b : ℕ} (hb : b + 1 < ws.length)
    (hL : (N.windows i).fst ≤ (ws[b]'(by omega)).snd)
    (hR : (ws[b + 1]'hb).fst ≤ (N.windows i).snd)
    {τ' : C → NonemptyInterval ℝ} {R' : S → List (List C)}
    (hsol : P.IsFeasibleSolution τ' R') (hcov : N.Covers P τ' R') :
    (discBranchLeft N i ws b (by omega) hL).Covers P τ' R' ∨
      (discBranchRight N i ws b hb hR).Covers P τ' R' := by
  rcases hcov with ⟨hforb, a, ha, haτ⟩
  exact ((satisfiesTimeWindowDisjunctions_of_mem_feasibleAssignment hsol.1 haτ).2
      i ws hne hf hs hwin b hb).imp
    (fun hleft ↦ covers_updateWindow hforb ha haτ fun s ↦ NonemptyInterval.mem_def.mpr
      ⟨(NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp (ha s)).2.1 i)).1, hleft s⟩)
    (fun hright ↦ covers_updateWindow hforb ha haτ fun s ↦ NonemptyInterval.mem_def.mpr
      ⟨hright s, (NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp (ha s)).2.1 i)).2⟩)

/-- Arrival-time cut-off of discrete branching Step 6b. -/
theorem discBranch_cuts_off_arrival [Fintype C] [Nonempty S] {P : TwavrpProblem C S}
    {N : SearchNode C} {R : S → List (List C)} {pt : SeparationPoint P R N.windows}
    {i : C} {ws : List (NonemptyInterval ℝ)} {b : ℕ} (hbL : b < ws.length)
    (hbR : b + 1 < ws.length) (hL : (N.windows i).fst ≤ (ws[b]'hbL).snd)
    (hR : (ws[b + 1]'hbR).fst ≤ (N.windows i).snd)
    (hM : (ws[b]'hbL).snd < Finset.univ.sup' Finset.univ_nonempty (fun s ↦ pt.arrival s i))
    (hm : Finset.univ.inf' Finset.univ_nonempty (fun s ↦ pt.arrival s i) < (ws[b + 1]'hbR).fst) :
    (∃ s : S, pt.arrival s ∉ arrivalTimeSet (P.scenarios s) (R s)
      (discBranchLeft N i ws b hbL hL).windows) ∧
    (∃ s : S, pt.arrival s ∉ arrivalTimeSet (P.scenarios s) (R s)
      (discBranchRight N i ws b hbR hR).windows) := by
  obtain ⟨s₁, _, hs₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s ↦ pt.arrival s i)
  obtain ⟨s₂, _, hs₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun s ↦ pt.arrival s i)
  refine ⟨⟨s₁, fun hm ↦ ?_⟩, ⟨s₂, fun hm ↦ ?_⟩⟩
  · have h := (NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp hm).2.1 i)).2
    simp only [discBranchLeft, updateWindow_same] at h; linarith
  · have h := (NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp hm).2.1 i)).1
    simp only [discBranchRight, updateWindow_same] at h; linarith

/-! #### Path-Based Branching (Step 6'c) -/

/-- Left child of path-based branching Step 6'c, appending `(i, j, d₁⋆)` to `N.forbidden`. -/
noncomputable def pathBranchNodeLeft (P : TwavrpProblem C S) (N : SearchNode C)
    (R : S → List (List C)) (i j : C) (hij : i ≠ j) (s₁ s₂ : S) (ε : ℝ) : SearchNode C :=
  ⟨N.windows, pathBranchLeft N.forbidden i j hij (step6cThresholds P R i j s₁ s₂ ε).1⟩

/-- Right child of path-based branching Step 6'c, appending `(j, i, d₂⋆)` to `N.forbidden`. -/
noncomputable def pathBranchNodeRight (P : TwavrpProblem C S) (N : SearchNode C)
    (R : S → List (List C)) (i j : C) (hij : i ≠ j) (s₁ s₂ : S) (ε : ℝ) : SearchNode C :=
  ⟨N.windows, pathBranchRight N.forbidden i j hij (step6cThresholds P R i j s₁ s₂ ε).2⟩

theorem pathBranchNode_isValidFor {P : TwavrpProblem C S} {N : SearchNode C}
    (hvalid : N.IsValidFor P) (R : S → List (List C)) (i j : C) (hij : i ≠ j)
    (s₁ s₂ : S) (ε : ℝ) :
    (pathBranchNodeLeft P N R i j hij s₁ s₂ ε).IsValidFor P ∧
    (pathBranchNodeRight P N R i j hij s₁ s₂ ε).IsValidFor P := ⟨hvalid, hvalid⟩

/-- Validity of path-based branching Step 6'c on search nodes. -/
theorem pathBranchNode_valid {P : TwavrpProblem C S} {N : SearchNode C}
    {R R' : S → List (List C)} {i j : C} (hij : i ≠ j) {s₁ s₂ : S} {ε : ℝ} (hε : 0 < ε)
    {τ' : C → NonemptyInterval ℝ} (hsol : P.IsFeasibleSolution τ' R') (hcov : N.Covers P τ' R') :
    (pathBranchNodeLeft P N R i j hij s₁ s₂ ε).Covers P τ' R' ∨
      (pathBranchNodeRight P N R i j hij s₁ s₂ ε).Covers P τ' R' := by
  rcases hcov with ⟨hforb, a, ha, haτ⟩
  exact (step6c_valid hij hε hsol hforb).imp (fun hL ↦ ⟨hL, a, ha, haτ⟩) fun hR ↦ ⟨hR, a, ha, haτ⟩

/-- Parent route-set cut-off of path-based branching Step 6'c on search nodes. -/
theorem pathBranchNode_cuts_off_parent {P : TwavrpProblem C S} {N : SearchNode C}
    {R : S → List (List C)} {i j : C} (hij : i ≠ j) {s₁ s₂ : S} {ε : ℝ}
    (hR : ∀ s, IsRouteSetFor (P.scenarios s) (R s))
    (hviol : (s₁, s₂) ∈ violatingPairs P R i j)
    (hε : ε ≤ scenarioPathTime (P.scenarios s₁) (R s₁) i j +
      scenarioPathTime (P.scenarios s₂) (R s₂) j i -
      ((P.windows i).maxWidth + (P.windows j).maxWidth)) :
    R s₁ ∉ feasibleRouteSetsFP (P.scenarios s₁) N.windows
      (pathBranchNodeLeft P N R i j hij s₁ s₂ ε).forbidden ∧
    R s₂ ∉ feasibleRouteSetsFP (P.scenarios s₂) N.windows
      (pathBranchNodeRight P N R i j hij s₁ s₂ ε).forbidden :=
  step6c_cuts_off_parent hij hR hviol hε

/-- Set of scenario route-set families allowed under exogenous time windows and `N.forbidden`. -/
def allowedRouteFamilies (P : TwavrpProblem C S) (N : SearchNode C) : Set (S → List (List C)) :=
  { R | ∀ s : S, R s ∈ feasibleRouteSetsFP (P.scenarios s) P.exogWindows N.forbidden }

theorem finite_allowedRouteFamilies [Finite C] (P : TwavrpProblem C S) (N : SearchNode C) :
    (allowedRouteFamilies P N).Finite :=
  Set.Finite.pi' fun s ↦ finite_feasibleRouteSetsFP (P.scenarios s) P.exogWindows N.forbidden

/-- Cardinality of the finite allowed-route-family set at node `N`. -/
noncomputable def allowedFamilyCard [Finite C] (P : TwavrpProblem C S) (N : SearchNode C) : ℕ :=
  (finite_allowedRouteFamilies P N).toFinset.card

theorem allowedFamilyCard_eq_of_forbidden_eq [Finite C] {P : TwavrpProblem C S}
    {N₁ N₂ : SearchNode C} (h : N₁.forbidden = N₂.forbidden) :
    allowedFamilyCard P N₁ = allowedFamilyCard P N₂ := by
  have hset : allowedRouteFamilies P N₁ = allowedRouteFamilies P N₂ := by
    ext R; simp only [allowedRouteFamilies, h]
  unfold allowedFamilyCard; congr 1; ext R; simp [hset]

theorem pathBranchNode_allowedFamilyCard_lt [Finite C] {P : TwavrpProblem C S} {N : SearchNode C}
    {R : S → List (List C)} {i j : C} (hij : i ≠ j) {s₁ s₂ : S} {ε : ℝ}
    (hN_le : N.windows ≤ P.exogWindows)
    (hR : ∀ s : S, R s ∈ feasibleRouteSetsFP (P.scenarios s) N.windows N.forbidden)
    (hviol : (s₁, s₂) ∈ violatingPairs P R i j)
    (hε : ε ≤ scenarioPathTime (P.scenarios s₁) (R s₁) i j +
      scenarioPathTime (P.scenarios s₂) (R s₂) j i -
      ((P.windows i).maxWidth + (P.windows j).maxWidth)) :
    allowedFamilyCard P (pathBranchNodeLeft P N R i j hij s₁ s₂ ε) + 1 ≤
      allowedFamilyCard P N ∧
    allowedFamilyCard P (pathBranchNodeRight P N R i j hij s₁ s₂ ε) + 1 ≤
      allowedFamilyCard P N := by
  have hR_exog : R ∈ allowedRouteFamilies P N := fun s ↦
    feasibleRouteSetsFP_mono (P.scenarios s) hN_le (fun _ h ↦ h) (hR s)
  have hcut := step6c_cuts_off_parent (F := N.forbidden) (τ := P.exogWindows) hij
    (fun s ↦ (hR s).1.1) hviol hε
  have hstep : ∀ {N' : SearchNode C}, (∀ fp ∈ N.forbidden, fp ∈ N'.forbidden) →
      R ∉ allowedRouteFamilies P N' → allowedFamilyCard P N' + 1 ≤ allowedFamilyCard P N :=
    fun hsub hnot ↦ Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun R' hR' ↦ by
      rw [Set.Finite.mem_toFinset] at hR' ⊢
      exact fun s ↦ feasibleRouteSetsFP_mono (P.scenarios s) le_rfl hsub (hR' s)) |>.mpr
      ⟨R, (Set.Finite.mem_toFinset _).mpr hR_exog,
        fun hm ↦ hnot ((Set.Finite.mem_toFinset _).mp hm)⟩)
  exact ⟨hstep (fun _ h ↦ List.mem_cons_of_mem _ h) (fun h ↦ hcut.1 (h s₁)),
    hstep (fun _ h ↦ List.mem_cons_of_mem _ h) (fun h ↦ hcut.2 (h s₂))⟩

/-- Unified parent-to-children branching step (Steps 6a, 6b, and when `usePaths` Step 6'c). -/
inductive BranchPair [Fintype C] [Nonempty S] (P : TwavrpProblem C S) (usePaths : Bool)
    (N : SearchNode C) (R : S → List (List C)) (pt : SeparationPoint P R N.windows) :
    SearchNode C → SearchNode C → Prop
  | cont (hpath : usePaths = true → SatisfiesPathDisjunctions P R)
      (hgt : ∑ i ∈ discreteCustomers P, (pt.muBar i + pt.muUnder i) < pt.delta)
      (i : C) (exog : NonemptyInterval ℝ) (w : ℝ) (hw : 0 ≤ w) (hle : w ≤ exog.length)
      (hwin : P.windows i = .continuous exog w hw hle)
      (hgap : pt.delta = Finset.univ.sup' Finset.univ_nonempty (fun s ↦ pt.arrival s i) -
        Finset.univ.inf' Finset.univ_nonempty (fun s ↦ pt.arrival s i) - w)
      (hL : (N.windows i).fst ≤ contBranchMidpoint pt.arrival i + w / 2)
      (hR' : contBranchMidpoint pt.arrival i - w / 2 ≤ (N.windows i).snd) :
      BranchPair P usePaths N R pt (contBranchLeft N i (contBranchMidpoint pt.arrival i) w hL)
        (contBranchRight N i (contBranchMidpoint pt.arrival i) w hR')
  | disc (hpath : usePaths = true → SatisfiesPathDisjunctions P R)
      (hdisc : pt.delta ≤ ∑ i ∈ discreteCustomers P, (pt.muBar i + pt.muUnder i))
      (i : C) (hi : i ∈ discreteCustomers P)
      (hmax : ∀ j ∈ discreteCustomers P, pt.muBar j + pt.muUnder j ≤ pt.muBar i + pt.muUnder i)
      (hpos : 0 < pt.muBar i + pt.muUnder i) (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
      (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)) (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd))
      (hwin : P.windows i = .discrete ws hne hf hs) (b₀ : ℕ) (hb₀ : b₀ < ws.length)
      (hzb₀ : pt.zBin i b₀ = 1) (b : ℕ) (hb_eq : b = discBranchIndex (pt.muBar i) (pt.muUnder i) b₀)
      (hbL : b < ws.length) (hbR : b + 1 < ws.length)
      (hL : (N.windows i).fst ≤ (ws[b]'hbL).snd) (hR' : (ws[b + 1]'hbR).fst ≤ (N.windows i).snd) :
      BranchPair P usePaths N R pt (discBranchLeft N i ws b hbL hL)
        (discBranchRight N i ws b hbR hR')
  | path (huse : usePaths = true) (i j : C) (hij : i ≠ j) (hν : 0 < violatingPairCount P R i j)
      (hmaxν : ∀ i' j' : C, i' ≠ j' → violatingPairCount P R i' j' ≤ violatingPairCount P R i j)
      (hminΔ : ∀ i' j' : C, i' ≠ j' →
        violatingPairCount P R i' j' = violatingPairCount P R i j →
        minViolatingSum P R i j ≤ minViolatingSum P R i' j')
      (s₁ s₂ : S) (hviol : (s₁, s₂) ∈ violatingPairs P R i j)
      (hΔ : minViolatingSum P R i j =
        ((scenarioPathTime (P.scenarios s₁) (R s₁) i j +
          scenarioPathTime (P.scenarios s₂) (R s₂) j i : ℝ) : EReal))
      (ε : ℝ) (hε_pos : 0 < ε)
      (hε_le : ε ≤ scenarioPathTime (P.scenarios s₁) (R s₁) i j +
        scenarioPathTime (P.scenarios s₂) (R s₂) j i -
        ((P.windows i).maxWidth + (P.windows j).maxWidth)) :
      BranchPair P usePaths N R pt (pathBranchNodeLeft P N R i j hij s₁ s₂ ε)
        (pathBranchNodeRight P N R i j hij s₁ s₂ ε)

theorem branchPair_valid_and_isValidFor [Fintype C] [Nonempty S] {P : TwavrpProblem C S}
    {usePaths : Bool} {N cL cR : SearchNode C} {R : S → List (List C)}
    {pt : SeparationPoint P R N.windows} (hN : N.IsValidFor P) (hopt : IsTightOptimal pt)
    (hδ : 0 < pt.delta) (hbp : BranchPair P usePaths N R pt cL cR) :
    cL.IsValidFor P ∧ cR.IsValidFor P ∧
    ∀ τ' R', P.IsFeasibleSolution τ' R' → N.Covers P τ' R' →
      cL.Covers P τ' R' ∨ cR.Covers P τ' R' := by
  cases hbp with
  | cont _ _ i exog w hw hle hwin hgap hL hR' =>
    have hp := contBranch_props hN hwin hδ.le
      (fun s ↦ (mem_arrivalTimeSet_iff.mp (pt.arrival_mem s)).2.1 i) hgap hL hR'
    exact ⟨hp.1.2.1, hp.2.2.1, fun _ _ hsol hcov ↦ contBranch_valid hwin hL hR' hsol hcov⟩
  | disc _ _ i _ _ hpos ws hne hf hs hwin b₀ hb₀ hzb₀ b hb_eq hbL hbR hL hR' =>
    subst hb_eq
    obtain ⟨kL, kU, hkLU, hkU, hfst, hsnd⟩ := hN.2 i ws hne hf hs hwin
    have hb := discBranch_index_bounds hopt hwin hkLU hkU hfst hsnd hb₀ hzb₀ hpos
    have hp := discBranch_props hN hwin hb.2.2.1 hb.2.2.2.1 hkU hfst hsnd hL hR'
    exact ⟨hp.1.2.1, hp.2.2.1, fun _ _ hsol hcov ↦ discBranch_valid hwin hbR hL hR' hsol hcov⟩
  | path _ i j hij _ _ _ s₁ s₂ _ _ ε hε_pos _ =>
    exact ⟨hN, hN, fun _ _ hsol hcov ↦ pathBranchNode_valid hij hε_pos hsol hcov⟩

theorem exists_branchPair [Fintype C] [Nonempty S] {P : TwavrpProblem C S} (usePaths : Bool)
    {N : SearchNode C} {R : S → List (List C)} {pt : SeparationPoint P R N.windows}
    (hN : N.IsValidFor P) (hR : ∀ s, IsRouteSetFor (P.scenarios s) (R s))
    (hopt : IsTightOptimal pt) (hδ : 0 < pt.delta) :
    ∃ cL cR : SearchNode C, BranchPair P usePaths N R pt cL cR := by
  by_cases hpath : usePaths = true ∧ ¬ SatisfiesPathDisjunctions P R
  · rcases hpath with ⟨huse, hnotpath⟩
    rw [satisfiesPathDisjunctions_iff_violatingPairCount_eq_zero hR] at hnotpath
    push Not at hnotpath; rcases hnotpath with ⟨i0, j0, hij0, hne0⟩; classical
    let L : Finset (C × C) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦
      p.1 ≠ p.2 ∧ 0 < violatingPairCount P R p.1 p.2
    have memL : ∀ {a b : C}, a ≠ b → 0 < violatingPairCount P R a b → (a, b) ∈ L :=
      fun hab hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_univ _⟩, hab, hp⟩
    obtain ⟨p0, hp0L, hp0max⟩ := Finset.exists_max_image L
      (fun p ↦ violatingPairCount P R p.1 p.2) ⟨(i0, j0), memL hij0 (Nat.pos_of_ne_zero hne0)⟩
    let Lmax := L.filter fun p ↦ violatingPairCount P R p.1 p.2 = violatingPairCount P R p0.1 p0.2
    obtain ⟨⟨i, j⟩, hijLmax, hijmin⟩ := Finset.exists_min_image Lmax
      (fun p ↦ minViolatingSum P R p.1 p.2) ⟨p0, Finset.mem_filter.mpr ⟨hp0L, rfl⟩⟩
    obtain ⟨hijL, hijEq⟩ := Finset.mem_filter.mp hijLmax
    obtain ⟨hij, hν⟩ := (Finset.mem_filter.mp hijL).2
    obtain ⟨⟨s₁, s₂⟩, hviol, hΔ⟩ := exists_argmin_violatingPairs P R i j (Finset.card_pos.mp hν)
    exact ⟨_, _, BranchPair.path huse i j hij hν
      (fun i' j' hij' ↦ by
        by_cases h0 : violatingPairCount P R i' j' = 0
        · omega
        · exact hijEq ▸ hp0max (i', j') (memL hij' (Nat.pos_of_ne_zero h0)))
      (fun i' j' hij' heq ↦ hijmin (i', j')
        (Finset.mem_filter.mpr ⟨memL hij' (heq ▸ hν), heq.trans hijEq⟩))
      s₁ s₂ hviol hΔ _ (by linarith [(mem_violatingPairs_iff.mp hviol).2.2]) le_rfl⟩
  · have hpath' : usePaths = true → SatisfiesPathDisjunctions P R :=
      fun huse ↦ by by_contra hnot; exact hpath ⟨huse, hnot⟩
    by_cases hgt : ∑ i ∈ discreteCustomers P, (pt.muBar i + pt.muUnder i) < pt.delta
    · obtain ⟨i, exog, w, hw, hle, hwin, hgap⟩ := hopt.exists_cont_attaining_delta hgt
      have hwd := contBranch_wellDefined hw
        (fun s ↦ (mem_arrivalTimeSet_iff.mp (pt.arrival_mem s)).2.1 i)
      exact ⟨_, _, BranchPair.cont hpath' hgt i exog w hw hle hwin hgap hwd.1 hwd.2⟩
    · have hdisc := le_of_not_gt hgt
      obtain ⟨i, hi, hpos, hmax⟩ := pt.exists_disc_max_pos_violation hδ hdisc
      have hdisci := (mem_discreteCustomers_iff P i).mp hi
      cases hwin : P.windows i with
      | continuous exog w hw hle =>
        rw [hwin] at hdisci
        exact (TimeWindowSet.not_isDiscrete_continuous exog w hw hle hdisci).elim
      | discrete ws hne_ws hf hs =>
        obtain ⟨kL, kU, hkLU, hkU, hfst, hsnd⟩ := hN.2 i ws hne_ws hf hs hwin
        obtain ⟨b₀, ⟨hb₀, hzb₀⟩, _⟩ := pt.existsUnique_zBin_eq_one hwin
        have hbnds := discBranch_index_bounds hopt hwin hkLU hkU hfst hsnd hb₀ hzb₀ hpos
        have hwd := discBranch_wellDefined hf hbnds.2.2.1 hbnds.2.2.2.1 hkU hfst hsnd
        exact ⟨_, _, BranchPair.disc hpath' hdisc i hi hmax hpos ws hne_ws hf hs hwin b₀ hb₀
          hzb₀ _ rfl (by omega) (by omega) hwd.1 hwd.2⟩

end Branching

/-! ### Exact Branch-and-Bound Algorithm and Finite Convergence -/

section BranchAndBound

variable {C S : Type*} [Fintype S]

/-- Search configuration of the branch-and-bound algorithm: open node queue `𝒩`, incumbent upper
bound `UB`, and incumbent endogenous time window assignment `τ⋆`. -/
structure BBSearch (C : Type*) where
  /-- Active queue of unexplored search-tree nodes. -/
  queue : List (SearchNode C)
  /-- Best known upper bound `UB` in `EReal` (`⊤` before any feasible solution is found). -/
  ub : EReal
  /-- Best known feasible endogenous time window assignment `τ⋆` (`none` initially). -/
  best : Option (C → NonemptyInterval ℝ)

/-- Initial branch-and-bound search configuration (Step 1 / 1'). -/
noncomputable def bbInit (P : TwavrpProblem C S) : BBSearch C := ⟨[SearchNode.root P], ⊤, none⟩

@[simp]
theorem bbInit_queue (P : TwavrpProblem C S) : (bbInit P).queue = [SearchNode.root P] := rfl

@[simp]
theorem bbInit_ub (P : TwavrpProblem C S) : (bbInit P).ub = ⊤ := rfl

@[simp]
theorem bbInit_best (P : TwavrpProblem C S) : (bbInit P).best = none := rfl

/-- Global invariant maintained by every exact branch-and-bound state. -/
def BBInvariant (P : TwavrpProblem C S) (st : BBSearch C) : Prop :=
  (∀ N ∈ st.queue, N.IsValidFor P) ∧
  (match st.best with
   | none => st.ub = ⊤
   | some τStar => ∃ RStar, P.IsFeasibleSolution τStar RStar ∧
       (expectedRoutingCost P RStar : EReal) = st.ub) ∧
  (∀ τ' R', P.IsFeasibleSolution τ' R' → (expectedRoutingCost P R' : EReal) < st.ub →
    ∃ N ∈ st.queue, N.Covers P τ' R')

theorem bbInvariant_init (P : TwavrpProblem C S) : BBInvariant P (bbInit P) :=
  ⟨fun N hN ↦ by
      simp only [bbInit, List.mem_singleton] at hN; exact hN ▸ SearchNode.isValidFor_root P,
   rfl, fun _ _ hsol _ ↦ ⟨SearchNode.root P, List.mem_singleton_self _,
     SearchNode.covers_root_of_feasible hsol⟩⟩

/-- Single exact branch-and-bound transition (Steps 2–6 / 2'–6') with arbitrary node selection. -/
inductive BBStep [Fintype C] (P : TwavrpProblem C S) (usePaths : Bool) :
    BBSearch C → BBSearch C → Prop
  | infeasible {l₁ l₂ : List (SearchNode C)} {N : SearchNode C} {ub : EReal}
      {best : Option (C → NonemptyInterval ℝ)}
      (hinf : ∃ s : S, feasibleRouteSetsFP (P.scenarios s) N.windows N.forbidden = ∅) :
      BBStep P usePaths ⟨l₁ ++ N :: l₂, ub, best⟩ ⟨l₁ ++ l₂, ub, best⟩
  | fathomByBound {l₁ l₂ : List (SearchNode C)} {N : SearchNode C} {ub : EReal}
      {best : Option (C → NonemptyInterval ℝ)} (R : S → List (List C))
      (hR : ∀ s : S, R s ∈ feasibleRouteSetsFP (P.scenarios s) N.windows N.forbidden)
      (hoptR : ∀ s : S, vrptwfpOptVal (P.scenarios s) N.windows N.forbidden =
        (routeSetCost (P.scenarios s) (R s) : EReal))
      (hfathom : ub ≤ (expectedRoutingCost P R : EReal)) :
      BBStep P usePaths ⟨l₁ ++ N :: l₂, ub, best⟩ ⟨l₁ ++ l₂, ub, best⟩
  | incumbentUpdate {l₁ l₂ : List (SearchNode C)} {N : SearchNode C} {ub : EReal}
      {best : Option (C → NonemptyInterval ℝ)} (R : S → List (List C))
      (hR : ∀ s : S, R s ∈ feasibleRouteSetsFP (P.scenarios s) N.windows N.forbidden)
      (hoptR : ∀ s : S, vrptwfpOptVal (P.scenarios s) N.windows N.forbidden =
        (routeSetCost (P.scenarios s) (R s) : EReal))
      (hlt : (expectedRoutingCost P R : EReal) < ub) (pt : SeparationPoint P R N.windows)
      (hopt : @IsTightOptimal _ _ _ _ P.nonempty_scenarios P R N.windows pt)
      (hδ : pt.delta ≤ 0) :
      BBStep P usePaths ⟨l₁ ++ N :: l₂, ub, best⟩
        ⟨l₁ ++ l₂, (expectedRoutingCost P R : EReal),
          some (@assignedTimeWindow _ _ _ P P.nonempty_scenarios pt.arrival)⟩
  | branch {l₁ l₂ : List (SearchNode C)} {N cL cR : SearchNode C} {ub : EReal}
      {best : Option (C → NonemptyInterval ℝ)} (R : S → List (List C))
      (hR : ∀ s : S, R s ∈ feasibleRouteSetsFP (P.scenarios s) N.windows N.forbidden)
      (hoptR : ∀ s : S, vrptwfpOptVal (P.scenarios s) N.windows N.forbidden =
        (routeSetCost (P.scenarios s) (R s) : EReal))
      (hlt : (expectedRoutingCost P R : EReal) < ub) (pt : SeparationPoint P R N.windows)
      (hopt : @IsTightOptimal _ _ _ _ P.nonempty_scenarios P R N.windows pt)
      (hδ : 0 < pt.delta)
      (hbp : @BranchPair _ _ _ _ P.nonempty_scenarios P usePaths N R pt cL cR) :
      BBStep P usePaths ⟨l₁ ++ N :: l₂, ub, best⟩ ⟨cL :: cR :: (l₁ ++ l₂), ub, best⟩

theorem bbInvariant_of_step [Fintype C] {P : TwavrpProblem C S} {usePaths : Bool}
    {st st' : BBSearch C} (hinv : BBInvariant P st) (hstep : BBStep P usePaths st st') :
    BBInvariant P st' := by
  have : Nonempty S := P.nonempty_scenarios
  rcases hinv with ⟨hval, hbest, hcov⟩
  have hkeep : ∀ {l₁ l₂ : List (SearchNode C)} {N : SearchNode C} {τ' R'},
      (∃ M ∈ l₁ ++ N :: l₂, M.Covers P τ' R') → ¬ N.Covers P τ' R' →
      ∃ M ∈ l₁ ++ l₂, M.Covers P τ' R' := by
    intro l₁ l₂ N τ' R' ⟨M, hM, hMcov⟩ hnot
    simp only [List.mem_append, List.mem_cons] at hM
    rcases hM with h1 | rfl | h2
    · exact ⟨M, List.mem_append_left l₂ h1, hMcov⟩
    · exact absurd hMcov hnot
    · exact ⟨M, List.mem_append_right l₁ h2, hMcov⟩
  cases hstep with
  | @infeasible l₁ l₂ N ub best hinf =>
    refine ⟨fun M hM ↦ hval M (by simp [List.mem_append] at hM ⊢; tauto), hbest,
      fun τ' R' hsol hlt ↦ hkeep (hcov τ' R' hsol hlt) fun hMcov ↦ ?_⟩
    rcases hinf with ⟨s, hs⟩
    have hm := SearchNode.mem_feasibleRouteSetsFP_of_covers hsol hMcov s
    rw [hs] at hm; exact hm
  | @fathomByBound l₁ l₂ N ub best R _ hoptR hfathom =>
    refine ⟨fun M hM ↦ hval M (by simp [List.mem_append] at hM ⊢; tauto), hbest,
      fun τ' R' hsol hlt ↦ hkeep (hcov τ' R' hsol hlt) fun hMcov ↦ ?_⟩
    have hle := expectedRoutingCost_le_of_vrptwfpOptVal hoptR
      (SearchNode.mem_feasibleRouteSetsFP_of_covers hsol hMcov)
    exact lt_irrefl _ (lt_of_le_of_lt (le_trans hfathom (EReal.coe_le_coe_iff.mpr hle)) hlt)
  | @incumbentUpdate l₁ l₂ N ub best R hR hoptR hlt pt _ hδ =>
    refine ⟨fun M hM ↦ hval M (by simp [List.mem_append] at hM ⊢; tauto),
      ⟨R, assignedTimeWindow_feasible_of_separationPoint_delta_le_zero (hval N (by simp)).1
        (fun s ↦ (hR s).1.1) pt hδ, rfl⟩,
      fun τ' R' hsol hlt' ↦ hkeep (hcov τ' R' hsol (lt_trans hlt' hlt)) fun hMcov ↦ ?_⟩
    have hle := expectedRoutingCost_le_of_vrptwfpOptVal hoptR
      (SearchNode.mem_feasibleRouteSetsFP_of_covers hsol hMcov)
    exact lt_irrefl _ (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hle) hlt')
  | @branch l₁ l₂ N cL cR ub best R _ _ _ pt hopt hδ hbp =>
    obtain ⟨hvcL, hvcR, hsplit⟩ := branchPair_valid_and_isValidFor (hval N (by simp)) hopt hδ hbp
    refine ⟨fun M hM ↦ ?_, hbest, fun τ' R' hsol hlt' ↦ ?_⟩
    · simp only [List.mem_cons, List.mem_append] at hM
      rcases hM with rfl | rfl | h1 | h2
      · exact hvcL
      · exact hvcR
      · exact hval M (by simp [h1])
      · exact hval M (by simp [h2])
    · obtain ⟨M, hM, hMcov⟩ := hcov τ' R' hsol hlt'
      simp only [List.mem_append, List.mem_cons] at hM
      rcases hM with h1 | rfl | h2
      · exact ⟨M, by simp [h1], hMcov⟩
      · exact (hsplit τ' R' hsol hMcov).elim
          (fun hcL ↦ ⟨cL, List.mem_cons_self, hcL⟩)
          fun hcR ↦ ⟨cR, List.mem_cons_of_mem _ List.mem_cons_self, hcR⟩
      · exact ⟨M, by simp [h2], hMcov⟩

theorem bbInvariant_of_steps [Fintype C] {P : TwavrpProblem C S} {usePaths : Bool}
    {st st' : BBSearch C} (hinv : BBInvariant P st)
    (hsteps : Relation.ReflTransGen (BBStep P usePaths) st st') : BBInvariant P st' :=
  hsteps.rec hinv fun _ hstep ih ↦ bbInvariant_of_step ih hstep

/-- Exact optimality upon termination: any exact run reaching an empty queue attains `P.optVal`. -/
theorem bb_exact_optimality [Fintype C] {P : TwavrpProblem C S} {usePaths : Bool} {st : BBSearch C}
    (hreach : Relation.ReflTransGen (BBStep P usePaths) (bbInit P) st) (hempty : st.queue = []) :
    st.ub = P.optVal ∧
    ((∃ τ R, P.IsFeasibleSolution τ R) →
      ∃ τStar RStar, st.best = some τStar ∧ P.IsFeasibleSolution τStar RStar ∧
        (expectedRoutingCost P RStar : EReal) = P.optVal) ∧
    ((¬ ∃ τ R, P.IsFeasibleSolution τ R) → st.best = none ∧ st.ub = ⊤) := by
  obtain ⟨_, hbest, hcov⟩ := bbInvariant_of_steps (bbInvariant_init P) hreach
  have hub_le : st.ub ≤ P.optVal := le_sInf fun _ ⟨τ', R', hsol, hEq⟩ ↦ by
    rw [hEq]; by_contra hlt
    obtain ⟨N, hN, _⟩ := hcov τ' R' hsol (lt_of_not_ge hlt); rw [hempty] at hN; cases hN
  have hopt_le : P.optVal ≤ st.ub := by
    cases hb : st.best with
    | none => rw [hb] at hbest; rw [hbest]; exact le_top
    | some τStar =>
      rw [hb] at hbest; rcases hbest with ⟨RStar, hsol, hcost⟩
      exact hcost ▸ P.optVal_le_of_feasible hsol
  have hub_eq : st.ub = P.optVal := le_antisymm hub_le hopt_le
  refine ⟨hub_eq, fun hfeas ↦ ?_, fun hinfeas ↦ ?_⟩
  · cases hb : st.best with
    | none =>
      rw [hb] at hbest
      exact absurd (hbest.symm.trans hub_eq).symm ((P.optVal_ne_top_iff).mpr hfeas)
    | some τStar =>
      rw [hb] at hbest; rcases hbest with ⟨RStar, hsol, hcost⟩
      exact ⟨τStar, RStar, rfl, hsol, hcost.trans hub_eq⟩
  · cases hb : st.best with
    | none => rw [hb] at hbest; exact ⟨rfl, hbest⟩
    | some τStar =>
      rw [hb] at hbest; rcases hbest with ⟨RStar, hsol, _⟩
      exact absurd ⟨τStar, RStar, hsol⟩ hinfeas

/-- Progress lemma: every reachable non-empty search state admits an exact `BBStep` transition. -/
theorem bbStep_progress [Fintype C] {P : TwavrpProblem C S} {usePaths : Bool} {st : BBSearch C}
    (hinv : BBInvariant P st) (hne : st.queue ≠ []) :
    ∃ st' : BBSearch C, BBStep P usePaths st st' := by
  have : Nonempty S := P.nonempty_scenarios
  rcases st with ⟨q, ub, best⟩; rcases List.exists_cons_of_ne_nil hne with ⟨N, rest, rfl⟩
  have hN : N.IsValidFor P := hinv.1 N List.mem_cons_self
  by_cases hinf : ∃ s : S, feasibleRouteSetsFP (P.scenarios s) N.windows N.forbidden = ∅
  · exact ⟨⟨rest, ub, best⟩, BBStep.infeasible (l₁ := []) (l₂ := rest) hinf⟩
  · push Not at hinf
    choose R hR hoptR using fun s ↦
      exists_optimal_routeSetFP (P.scenarios s) N.windows N.forbidden (hinf s)
    by_cases hfat : ub ≤ (expectedRoutingCost P R : EReal)
    · exact ⟨⟨rest, ub, best⟩, BBStep.fathomByBound (l₁ := []) (l₂ := rest) R hR hoptR hfat⟩
    · have hlt : (expectedRoutingCost P R : EReal) < ub := lt_of_not_ge hfat
      obtain ⟨pt, hopt⟩ := exists_tightOptimal_separationPoint P R N.windows fun s ↦ (hR s).1
      by_cases hδ0 : pt.delta ≤ 0
      · exact ⟨_, BBStep.incumbentUpdate (l₁ := []) (l₂ := rest) R hR hoptR hlt pt hopt hδ0⟩
      · obtain ⟨cL, cR, hbp⟩ :=
          exists_branchPair usePaths hN (fun s ↦ (hR s).1.1) hopt (lt_of_not_ge hδ0)
        exact ⟨_, BBStep.branch (l₁ := []) (l₂ := rest) R hR hoptR hlt pt hopt
          (lt_of_not_ge hδ0) hbp⟩

/-! #### Finite Convergence Under Arbitrary Node Selection -/

/-- Parent-to-child branching relation capturing Steps 6a, 6b, and (when `usePaths`) 6'c. -/
def NodeBranchChild [Fintype C] (P : TwavrpProblem C S) (usePaths : Bool)
    (N child : SearchNode C) : Prop :=
  N.IsValidFor P ∧ ∃ (R : S → List (List C)) (pt : SeparationPoint P R N.windows)
    (cL cR : SearchNode C),
    (∀ s : S, R s ∈ feasibleRouteSetsFP (P.scenarios s) N.windows N.forbidden) ∧
    @IsTightOptimal _ _ _ _ P.nonempty_scenarios P R N.windows pt ∧ 0 < pt.delta ∧
    @BranchPair _ _ _ _ P.nonempty_scenarios P usePaths N R pt cL cR ∧
    (child = cL ∨ child = cR)

private theorem eventually_const_of_antitone_nat {g : ℕ → ℕ} (h : ∀ k, g (k + 1) ≤ g k) :
    ∃ K : ℕ, ∀ k, K ≤ k → g k = g K := by
  classical
  have hex : ∃ m : ℕ, ∃ k : ℕ, g k = m := ⟨g 0, 0, rfl⟩
  obtain ⟨K, hK⟩ := Nat.find_spec hex
  refine ⟨K, fun k hk ↦ le_antisymm ?_ (hK ▸ Nat.find_min' hex ⟨k, rfl⟩)⟩
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact le_trans (h n) ih

private theorem nodeBranchChild_measures [Fintype C] {P : TwavrpProblem C S} {usePaths : Bool}
    {N child : SearchNode C} (h : NodeBranchChild P usePaths N child) :
    child.windows ≤ N.windows ∧ discSpan P child ≤ discSpan P N ∧
    allowedFamilyCard P child ≤ allowedFamilyCard P N ∧
    (discSpan P child = discSpan P N → allowedFamilyCard P child = allowedFamilyCard P N →
      ∃ (R : S → List (List C)) (pt : SeparationPoint P R N.windows),
        (∀ s, R s ∈ feasibleRouteSetsFP (P.scenarios s) N.windows N.forbidden) ∧
        @IsTightOptimal _ _ _ _ P.nonempty_scenarios P R N.windows pt ∧ 0 < pt.delta ∧
        ∑ i ∈ continuousCustomers P, (child.windows i).length + pt.delta / 2 ≤
          ∑ i ∈ continuousCustomers P, (N.windows i).length) := by
  have : Nonempty S := P.nonempty_scenarios
  rcases h with ⟨hN, R, pt, cL, cR, hR, hopt, hδ, hbp, hch⟩
  cases hbp with
  | cont _ _ i exog w hw hle hwin hgap hL hR' =>
    have hp := contBranch_props hN hwin hδ.le
      (fun s ↦ (mem_arrivalTimeSet_iff.mp (pt.arrival_mem s)).2.1 i) hgap hL hR'
    have hdisc_eq : discSpan P child = discSpan P N :=
      discSpan_eq_of_windows_eq_on_disc fun j hj ↦ by
        have hji : j ≠ i := fun heq ↦ by
          have hd := (mem_discreteCustomers_iff P j).mp hj
          rw [heq, hwin] at hd; exact TimeWindowSet.not_isDiscrete_continuous _ _ _ _ hd
        rcases hch with rfl | rfl <;> simp [contBranchLeft, contBranchRight, hji]
    have hcard_eq : allowedFamilyCard P child = allowedFamilyCard P N :=
      allowedFamilyCard_eq_of_forbidden_eq (by rcases hch with rfl | rfl <;> rfl)
    refine ⟨by rcases hch with rfl | rfl; exacts [hp.1.1, hp.2.1], hdisc_eq.le, hcard_eq.le,
      fun _ _ ↦ ⟨R, pt, hR, hopt, hδ, ?_⟩⟩
    classical
    have hi : i ∈ continuousCustomers P :=
      (mem_continuousCustomers_iff P i).mpr (by rw [hwin]; trivial)
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
    have hrest : ∑ j ∈ (continuousCustomers P).erase i, (child.windows j).length =
        ∑ j ∈ (continuousCustomers P).erase i, (N.windows j).length :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hji := (Finset.mem_erase.mp hj).1
        rcases hch with rfl | rfl <;> simp [contBranchLeft, contBranchRight, hji]
    rw [hrest]; rcases hch with rfl | rfl <;> linarith [hp.1.2.2, hp.2.2.2]
  | disc _ _ i _ _ hpos ws hne hf hs hwin b₀ hb₀ hzb₀ b hb_eq hbL hbR hL hR' =>
    subst hb_eq
    obtain ⟨kL, kU, hkLU, hkU, hfst, hsnd⟩ := hN.2 i ws hne hf hs hwin
    have hb := discBranch_index_bounds hopt hwin hkLU hkU hfst hsnd hb₀ hzb₀ hpos
    have hp := discBranch_props hN hwin hb.2.2.1 hb.2.2.2.1 hkU hfst hsnd hL hR'
    have hcard_eq : allowedFamilyCard P child = allowedFamilyCard P N :=
      allowedFamilyCard_eq_of_forbidden_eq (by rcases hch with rfl | rfl <;> rfl)
    rcases hch with rfl | rfl
    · exact ⟨hp.1.1, by omega, hcard_eq.le, fun _ _ ↦ by omega⟩
    · exact ⟨hp.2.1, by omega, hcard_eq.le, fun _ _ ↦ by omega⟩
  | path _ i j hij _ _ _ s₁ s₂ hviol _ ε _ hε_le =>
    have hc := pathBranchNode_allowedFamilyCard_lt hij hN.1 hR hviol hε_le
    have hdisc_eq : discSpan P child = discSpan P N :=
      discSpan_eq_of_windows_eq_on_disc fun _ _ ↦ by rcases hch with rfl | rfl <;> rfl
    rcases hch with rfl | rfl
    · exact ⟨le_rfl, hdisc_eq.le, by omega, fun _ _ ↦ by omega⟩
    · exact ⟨le_rfl, hdisc_eq.le, by omega, fun _ _ ↦ by omega⟩

private theorem no_infinite_branch_chain_aux [Fintype C] {P : TwavrpProblem C S} {usePaths : Bool}
    (N : ℕ → SearchNode C)
    (hchain : ∀ k, NodeBranchChild P usePaths (N k) (N (k + 1))) : False := by
  have : Nonempty S := P.nonempty_scenarios
  obtain ⟨K₁, hK₁⟩ := eventually_const_of_antitone_nat (g := fun k ↦ discSpan P (N k))
    fun k ↦ (nodeBranchChild_measures (hchain k)).2.1
  obtain ⟨K₂, hK₂⟩ := eventually_const_of_antitone_nat (g := fun k ↦ allowedFamilyCard P (N k))
    fun k ↦ (nodeBranchChild_measures (hchain k)).2.2.1
  let K := max K₁ K₂
  choose Rseq ptseq hRseq hoptseq hδseq hdrop using fun m : ℕ ↦
    (nodeBranchChild_measures (hchain (K + m))).2.2.2
      (by rw [hK₁ (K + m + 1) (by omega), hK₁ (K + m) (by omega)])
      (by rw [hK₂ (K + m + 1) (by omega), hK₂ (K + m) (by omega)])
  let contLen : SearchNode C → ℝ := fun M ↦ ∑ i ∈ continuousCustomers P, (M.windows i).length
  have hsum_le : ∀ n, ∑ m ∈ Finset.range n, (ptseq m).delta / 2 ≤ contLen (N K) := fun n ↦ by
    have htele : ∑ m ∈ Finset.range n, (ptseq m).delta / 2 ≤
        contLen (N K) - contLen (N (K + n)) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, Nat.add_succ]; linarith [hdrop n]
    have hnn : 0 ≤ contLen (N (K + n)) :=
      Finset.sum_nonneg fun i _ ↦ ((N (K + n)).windows i).length_nonneg
    linarith
  have htend_δ : Filter.Tendsto (fun m ↦ (ptseq m).delta) Filter.atTop (nhds 0) := by
    have h0 := (summable_of_sum_range_le (fun m ↦ by linarith [hδseq m]) hsum_le).tendsto_atTop_zero
    simpa [mul_div_cancel₀] using h0.const_mul 2
  have : Finite { R : S → List (List C) // ∀ s, IsRouteSetFor (P.scenarios s) (R s) } :=
    Set.Finite.to_subtype (Set.Finite.pi' fun s ↦ finite_isRouteSetFor (P.scenarios s))
  obtain ⟨⟨RStar, _⟩, φ, hφ_strict, hφ_mem⟩ := infinite_fiber_subseq
    (fun m : ℕ ↦ (⟨Rseq m, fun s ↦ (hRseq m s).1.1⟩ :
      { R : S → List (List C) // ∀ s, IsRouteSetFor (P.scenarios s) (R s) }))
  have hφ_eq : ∀ j, Rseq (φ j) = RStar := fun j ↦ congrArg Subtype.val (hφ_mem j)
  have hwin_le : ∀ {a b : ℕ}, a ≤ b → (N b).windows ≤ (N a).windows := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => exact le_trans (nodeBranchChild_measures (hchain n)).1 ih
  let k0 := K + φ 0
  let A : Set (S → C → ℝ) :=
    Set.pi Set.univ fun s ↦ arrivalTimeSet (P.scenarios s) (RStar s) (N k0).windows
  have ha_mem : ∀ j, (ptseq (φ j)).arrival ∈ A := fun j s _ ↦
    arrivalTimeSet_mono (P.scenarios s) (RStar s)
      (hwin_le (Nat.add_le_add_left (hφ_strict.monotone (Nat.zero_le j)) K))
      (congrFun (hφ_eq j) s ▸ (ptseq (φ j)).arrival_mem s)
  obtain ⟨aInf, haInfA, ψ, hψ_strict, hψ_tend⟩ :=
    (isCompact_univ_pi fun s ↦ isCompact_arrivalTimeSet (P.scenarios s) (RStar s)
      (N k0).windows).tendsto_subseq ha_mem
  have hδ_tend : Filter.Tendsto (fun j ↦ (ptseq (φ (ψ j))).delta) Filter.atTop (nhds 0) :=
    htend_δ.comp (hφ_strict.comp hψ_strict).tendsto_atTop
  have ha_coord : ∀ s i, Filter.Tendsto (fun j ↦ (ptseq (φ (ψ j))).arrival s i)
      Filter.atTop (nhds (aInf s i)) := fun s i ↦
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hψ_tend s)) i
  have hdisj : SatisfiesTimeWindowDisjunctions P aInf := by
    refine ⟨(satisfiesContinuousDisjunctions_iff_diff_le P aInf).mpr
      fun i exog w hw hle hwin s₁ s₂ ↦ ?_, fun i ws hne hf hs hwin ↦ ?_⟩
    · have hle := le_of_tendsto_of_tendsto
        (((ha_coord s₁ i).sub (ha_coord s₂ i)).sub tendsto_const_nhds) hδ_tend
        (Filter.Eventually.of_forall fun j ↦
          (ptseq (φ (ψ j))).delta_ge_cont i exog w hw hle hwin s₁ s₂)
      linarith
    · choose b hb hzb using fun j ↦ ((ptseq (φ (ψ j))).existsUnique_zBin_eq_one hwin).exists
      obtain ⟨b₀, η, hη_strict, hη_mem⟩ :=
        infinite_fiber_subseq fun j : ℕ ↦ (⟨b j, hb j⟩ : Fin ws.length)
      have hi_disc : i ∈ discreteCustomers P :=
        (mem_discreteCustomers_iff P i).mpr (by rw [hwin]; trivial)
      have hmem_b₀ : ∀ s, aInf s i ∈ ws[b₀.1] := fun s ↦ by
        have hμ_le : ∀ j, (ptseq j).muBar i ≤ (ptseq j).delta ∧
            (ptseq j).muUnder i ≤ (ptseq j).delta := fun j ↦ by
          have hsum := Finset.single_le_sum (s := discreteCustomers P)
            (f := fun k ↦ (ptseq j).muBar k + (ptseq j).muUnder k)
            (fun k hk ↦ add_nonneg
              ((ptseq j).muBar_nonneg k ((mem_discreteCustomers_iff P k).mp hk))
              ((ptseq j).muUnder_nonneg k ((mem_discreteCustomers_iff P k).mp hk))) hi_disc
          have h1 := (ptseq j).muBar_nonneg i ((mem_discreteCustomers_iff P i).mp hi_disc)
          have h2 := (ptseq j).muUnder_nonneg i ((mem_discreteCustomers_iff P i).mp hi_disc)
          exact ⟨by linarith [(ptseq j).delta_ge_disc], by linarith [(ptseq j).delta_ge_disc]⟩
        have hub : aInf s i - ws[b₀.1].snd ≤ 0 := le_of_tendsto_of_tendsto
          (((ha_coord s i).comp hη_strict.tendsto_atTop).sub tendsto_const_nhds)
          (hδ_tend.comp hη_strict.tendsto_atTop) (Filter.Eventually.of_forall fun k ↦ by
            have hbk : b (η k) = b₀.1 := congrArg Fin.val (hη_mem k)
            exact le_trans ((ptseq (φ (ψ (η k)))).muBar_ge i ws hne hf hs hwin s b₀.1 b₀.2
              (hbk ▸ hzb (η k))) (hμ_le _).1)
        have hlb : ws[b₀.1].fst - aInf s i ≤ 0 := le_of_tendsto_of_tendsto
          (tendsto_const_nhds.sub ((ha_coord s i).comp hη_strict.tendsto_atTop))
          (hδ_tend.comp hη_strict.tendsto_atTop) (Filter.Eventually.of_forall fun k ↦ by
            have hbk : b (η k) = b₀.1 := congrArg Fin.val (hη_mem k)
            exact le_trans ((ptseq (φ (ψ (η k)))).muUnder_ge i ws hne hf hs hwin s b₀.1 b₀.2
              (hbk ▸ hzb (η k))) (hμ_le _).2)
        exact NonemptyInterval.mem_def.mpr ⟨by linarith, by linarith⟩
      intro b' hb'
      by_cases hle_b : b₀.1 ≤ b'
      · exact Or.inl fun s ↦ le_trans (NonemptyInterval.mem_def.mp (hmem_b₀ s)).2
          (pairwise_le_of_lt' hs b₀.2 (by omega) hle_b)
      · exact Or.inr fun s ↦ le_trans (pairwise_le_of_lt' hf hb' b₀.2 (by omega))
          (NonemptyInterval.mem_def.mp (hmem_b₀ s)).1
  have hRStar_feas : ∀ s, RStar s ∈ feasibleRouteSets (P.scenarios s) (N k0).windows := fun s ↦
    congrFun (hφ_eq 0) s ▸ (hRseq (φ 0) s).1
  have hopt_le0 : separationOptVal P RStar (N k0).windows ≤ 0 :=
    (separationOptVal_le_zero_iff P RStar (N k0).windows (hchain k0).1.1 hRStar_feas).mpr
      ⟨aInf, fun s ↦ haInfA s trivial, hdisj⟩
  have hδ0_eq : (ptseq (φ 0)).delta = separationOptVal P RStar (N k0).windows :=
    (hoptseq (φ 0)).1.trans (by rw [hφ_eq 0])
  linarith [hδseq (φ 0)]

/-- No infinite branch chain exists starting from the root node. -/
theorem no_infinite_branch_chain [Fintype C] {P : TwavrpProblem C S} {usePaths : Bool} :
    ¬ ∃ N : ℕ → SearchNode C, N 0 = SearchNode.root P ∧
      ∀ k, NodeBranchChild P usePaths (N k) (N (k + 1)) :=
  fun ⟨N, _, hchain⟩ ↦ no_infinite_branch_chain_aux N hchain

/-- Well-foundedness of the search-node child relation under Steps 6a, 6b, and 6'c. -/
theorem wf_nodeBranchChild [Fintype C] (P : TwavrpProblem C S) (usePaths : Bool) :
    WellFounded (fun child parent ↦ NodeBranchChild P usePaths parent child) :=
  wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨N, hN⟩ ↦ no_infinite_branch_chain_aux N hN⟩

private def MultisetReplace {α : Type*} (r : α → α → Prop) (m' m : Multiset α) : Prop :=
  ∃ (m₀ xs : Multiset α) (c : α), m = c ::ₘ m₀ ∧ m' = xs + m₀ ∧ ∀ x ∈ xs, r x c

private theorem acc_multisetReplace_add {α : Type*} {r : α → α → Prop} {xs : Multiset α}
    (hxs : ∀ x ∈ xs, ∀ m, Acc (MultisetReplace r) m → Acc (MultisetReplace r) (x ::ₘ m)) :
    ∀ {m : Multiset α}, Acc (MultisetReplace r) m → Acc (MultisetReplace r) (xs + m) := by
  induction xs using Multiset.induction with
  | empty => intro m hm; simpa using hm
  | cons x xs' ih =>
    intro m hm; rw [Multiset.cons_add]
    exact hxs x (Multiset.mem_cons_self x xs') (xs' + m)
      (ih (fun y hy ↦ hxs y (Multiset.mem_cons_of_mem hy)) hm)

private theorem acc_multisetReplace_cons {α : Type*} {r : α → α → Prop} {a : α} (ha : Acc r a) :
    ∀ {m : Multiset α}, Acc (MultisetReplace r) m → Acc (MultisetReplace r) (a ::ₘ m) := by
  induction ha with
  | intro a _ iha =>
    intro m hm
    induction hm with
    | intro m h_acc ihm =>
      refine Acc.intro _ fun m' hstep ↦ ?_
      rcases hstep with ⟨m₀, xs, c, heq, rfl, hxs⟩
      rcases Multiset.cons_eq_cons.mp heq with ⟨rfl, rfl⟩ | ⟨_, m₁, rfl, rfl⟩
      · exact acc_multisetReplace_add (fun x hx _ hm' ↦ iha x (hxs x hx) hm') (Acc.intro m h_acc)
      · rw [Multiset.add_cons]; exact ihm (xs + m₁) ⟨m₁, xs, c, rfl, rfl, hxs⟩

private theorem wf_multisetReplace {α : Type*} {r : α → α → Prop} (hr : WellFounded r) :
    WellFounded (MultisetReplace r) :=
  ⟨fun m ↦ by
    induction m using Multiset.induction with
    | empty => exact Acc.intro 0 fun _ ⟨_, _, _, h, _⟩ ↦ absurd h.symm Multiset.cons_ne_zero
    | cons a m ih => exact acc_multisetReplace_cons (hr.apply a) ih⟩

/-- Any search transition relation that removes one node from the queue or replaces it with two
`NodeBranchChild` children admits no infinite execution. -/
theorem no_infinite_execution_of_queue_step [Fintype C] {P : TwavrpProblem C S} {usePaths : Bool}
    {step : BBSearch C → BBSearch C → Prop}
    (hstep : ∀ st st', step st st' →
      ∃ (l₁ l₂ : List (SearchNode C)) (N : SearchNode C),
        st.queue = l₁ ++ N :: l₂ ∧
        (st'.queue = l₁ ++ l₂ ∨
          ∃ cL cR, st'.queue = cL :: cR :: (l₁ ++ l₂) ∧
            NodeBranchChild P usePaths N cL ∧ NodeBranchChild P usePaths N cR)) :
    ¬ ∃ f : ℕ → BBSearch C, ∀ k, step (f k) (f (k + 1)) := by
  have hwf : WellFounded (fun st' st : BBSearch C ↦ step st st') := by
    refine Subrelation.wf (fun {st' st} h ↦ ?_)
      (InvImage.wf (fun st : BBSearch C ↦ (st.queue : Multiset (SearchNode C)))
        (wf_multisetReplace (wf_nodeBranchChild P usePaths)))
    rcases hstep st st' h with ⟨l₁, l₂, N, hq, hq'⟩
    have hcons : ((l₁ ++ N :: l₂ : List (SearchNode C)) : Multiset (SearchNode C)) =
        N ::ₘ ((l₁ ++ l₂ : List (SearchNode C)) : Multiset (SearchNode C)) := by simp
    rcases hq' with hrem | ⟨cL, cR, hbr, hL, hR⟩
    · refine ⟨↑(l₁ ++ l₂), 0, N, ?_, ?_, fun _ hm ↦ (Multiset.notMem_zero _ hm).elim⟩
      · dsimp only; rw [hq]; exact hcons
      · dsimp only; rw [hrem]; simp
    · refine ⟨↑(l₁ ++ l₂), cL ::ₘ cR ::ₘ 0, N, ?_, ?_, fun x hx ↦ ?_⟩
      · dsimp only; rw [hq]; exact hcons
      · dsimp only; rw [hbr]
        change (cL ::ₘ cR ::ₘ ↑(l₁ ++ l₂)) = (cL ::ₘ cR ::ₘ 0) + ↑(l₁ ++ l₂); simp
      · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        exact hx.elim (fun h' ↦ h' ▸ hL) (fun h' ↦ h' ▸ hR)
  exact fun ⟨f, hf⟩ ↦ (wellFounded_iff_isEmpty_descending_chain.mp hwf).false ⟨f, hf⟩

private theorem multisetReplace_of_bbStep [Fintype C] {P : TwavrpProblem C S} {usePaths : Bool}
    {st st' : BBSearch C} (hinv : BBInvariant P st) (hstep : BBStep P usePaths st st') :
    MultisetReplace (fun child parent ↦ NodeBranchChild P usePaths parent child)
      (st'.queue : Multiset (SearchNode C)) (st.queue : Multiset (SearchNode C)) := by
  have hcons : ∀ (l₁ l₂ : List (SearchNode C)) (N : SearchNode C),
      ((l₁ ++ N :: l₂ : List (SearchNode C)) : Multiset (SearchNode C)) =
        N ::ₘ ((l₁ ++ l₂ : List (SearchNode C)) : Multiset (SearchNode C)) := fun _ _ _ ↦ by simp
  cases hstep with
  | @infeasible l₁ l₂ N _ _ _ | @fathomByBound l₁ l₂ N _ _ _ _ _ _
  | @incumbentUpdate l₁ l₂ N _ _ _ _ _ _ _ _ _ =>
    exact ⟨↑(l₁ ++ l₂), 0, N, hcons l₁ l₂ N, by simp, fun _ h ↦ (Multiset.notMem_zero _ h).elim⟩
  | @branch l₁ l₂ N cL cR _ _ R hR _ _ pt hopt hδ hbp =>
    refine ⟨↑(l₁ ++ l₂), cL ::ₘ cR ::ₘ 0, N, hcons l₁ l₂ N, ?_, fun x hx ↦ ?_⟩
    · change (cL ::ₘ cR ::ₘ ↑(l₁ ++ l₂)) = (cL ::ₘ cR ::ₘ 0) + ↑(l₁ ++ l₂); simp
    · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      exact ⟨hinv.1 N (by simp), R, pt, cL, cR, hR, hopt, hδ, hbp, hx⟩

private theorem wf_bbStep_inv [Fintype C] (P : TwavrpProblem C S) (usePaths : Bool) :
    WellFounded (fun st' st : BBSearch C ↦ BBInvariant P st ∧ BBStep P usePaths st st') :=
  Subrelation.wf (fun h ↦ multisetReplace_of_bbStep h.1 h.2)
    (InvImage.wf (fun st : BBSearch C ↦ (st.queue : Multiset (SearchNode C)))
      (wf_multisetReplace (wf_nodeBranchChild P usePaths)))

/-- Finite convergence under arbitrary node selection: no infinite execution exists. -/
theorem bb_no_infinite_execution [Fintype C] {P : TwavrpProblem C S} {usePaths : Bool} :
    ¬ ∃ f : ℕ → BBSearch C, f 0 = bbInit P ∧ ∀ k, BBStep P usePaths (f k) (f (k + 1)) := by
  rintro ⟨f, hf0, hstep⟩
  have hinv : ∀ k, BBInvariant P (f k) := fun k ↦ by
    induction k with
    | zero => exact hf0 ▸ bbInvariant_init P
    | succ k ih => exact bbInvariant_of_step ih (hstep k)
  exact (wellFounded_iff_isEmpty_descending_chain.mp (wf_bbStep_inv P usePaths)).false
    ⟨f, fun k ↦ ⟨hinv k, hstep k⟩⟩

/-- Every deterministic node-selection strategy implementing `BBStep` terminates in finitely many
steps from `bbInit P` at an empty queue attaining `P.optVal`, and a terminating optimal run
always exists. -/
theorem bb_terminates_and_optimal [Fintype C] (P : TwavrpProblem C S) (usePaths : Bool) :
    (∀ next : BBSearch C → BBSearch C,
      (∀ st, BBInvariant P st → st.queue ≠ [] → BBStep P usePaths st (next st)) →
      ∃ n : ℕ, (next^[n] (bbInit P)).queue = [] ∧ (next^[n] (bbInit P)).ub = P.optVal) ∧
    (∃ st : BBSearch C, Relation.ReflTransGen (BBStep P usePaths) (bbInit P) st ∧
      st.queue = [] ∧ st.ub = P.optVal) := by
  refine ⟨fun next hnext ↦ ?_, ?_⟩
  · by_contra hnot
    have hreach : ∀ n, (∀ k < n, (next^[k] (bbInit P)).queue ≠ []) →
        Relation.ReflTransGen (BBStep P usePaths) (bbInit P) (next^[n] (bbInit P)) := fun n hn ↦ by
      induction n with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        have hk := ih fun j hj ↦ hn j (Nat.lt_succ_of_lt hj)
        rw [Function.iterate_succ_apply']
        exact hk.tail (hnext _ (bbInvariant_of_steps (bbInvariant_init P) hk)
          (hn k (Nat.lt_succ_self k)))
    have hne : ∀ n, (next^[n] (bbInit P)).queue ≠ [] := fun n ↦ by
      by_contra hq; classical
      have hex : ∃ m, (next^[m] (bbInit P)).queue = [] := ⟨n, hq⟩
      have hm0_r := hreach (Nat.find hex) fun k hk ↦ Nat.find_min hex hk
      exact hnot ⟨Nat.find hex, Nat.find_spec hex,
        (bb_exact_optimality hm0_r (Nat.find_spec hex)).1⟩
    exact bb_no_infinite_execution (usePaths := usePaths) ⟨fun n ↦ next^[n] (bbInit P), rfl,
      fun k ↦ by
        change BBStep P usePaths (next^[k] (bbInit P)) (next^[k + 1] (bbInit P))
        rw [Function.iterate_succ_apply']
        exact hnext _ (bbInvariant_of_steps (bbInvariant_init P)
          (hreach k fun j _ ↦ hne j)) (hne k)⟩
  · suffices ∀ st, BBInvariant P st → ∃ st',
        Relation.ReflTransGen (BBStep P usePaths) st st' ∧ st'.queue = [] by
      obtain ⟨st, hr, hq⟩ := this (bbInit P) (bbInvariant_init P)
      exact ⟨st, hr, hq, (bb_exact_optimality hr hq).1⟩
    intro st; induction st using (wf_bbStep_inv P usePaths).induction with
    | h st ih =>
      intro hinv
      by_cases hq : st.queue = []
      · exact ⟨st, Relation.ReflTransGen.refl, hq⟩
      · obtain ⟨st₁, hstep⟩ := bbStep_progress hinv hq
        obtain ⟨st', hr, hq'⟩ := ih st₁ ⟨hinv, hstep⟩ (bbInvariant_of_step hinv hstep)
        exact ⟨st', Relation.ReflTransGen.head hstep hr, hq'⟩

end BranchAndBound

end Papers.arxiv_1806_03220
