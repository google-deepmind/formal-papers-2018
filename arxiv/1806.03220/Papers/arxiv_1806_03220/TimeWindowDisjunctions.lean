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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_1806_03220.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Time-Window Disjunctions and the Separation MILP

This module formalizes Section 4.1 of Subramanyam, Wang, and Gounaris (`arXiv:1806.03220v2`,
*Transportation Research Part B: Methodological* 117:296–317, 2018): valid continuous and
discrete time-window disjunctions Eq. (5a)–(5b), the explicit endogenous time window assignment
Eq. (6), compactness of the arrival-time polytope `X(R, τ; θ)`, and the separation mixed-integer
linear program Eq. (7) together with its attainment, exact separation equivalence, monotonicity
in node windows, and uniform positive violation gap.

All results are proved under standard Lean axioms.

## Main declarations

- `SatisfiesContinuousDisjunctions`, `SatisfiesDiscreteDisjunctions`,
  `SatisfiesTimeWindowDisjunctions`: valid disjunctions Eq. (5a)–(5b).
- `satisfiesTimeWindowDisjunctions_of_feasible`: necessity of Eq. (5a)–(5b).
- `assignedTimeWindow`: explicit time window assignment Eq. (6).
- `assignedTimeWindow_feasible_of_disjunctions`,
  `assignedTimeWindow_feasible_of_disjunctions_local`: sufficiency of Eq. (5a)–(5b).
- `isClosed_arrivalTimeSet`, `isCompact_arrivalTimeSet`: compactness of `X(R, τ; θ)`.
- `SeparationPoint`, `discreteWindowViolation`, `separationOptVal`, `IsTightOptimal`:
  separation MILP Eq. (7) and tight optimality.
- `exists_tightOptimal_separationPoint`: attainment of a tight optimal separation point.
- `separationOptVal_le_zero_iff`, `separationOptVal_exog_le_zero_iff_exists_feasibleSolution`:
  exact separation equivalence.
- `separationOptVal_anti_tau`: monotonicity in the node time windows `τ`.
- `exists_pos_min_separationOptVal`: uniform positive gap across infeasible route families.

## Source correspondence

- `paper.tex` (Section 4.1, Eqs. (5a)–(5b), Eq. (6), Eq. (7), Figure 2).
-/

@[expose] public section

namespace Papers.arxiv_1806_03220

section Helpers

private theorem pairwise_le_of_lt {α : Type*} {f : α → ℝ} {l : List α}
    (h : l.Pairwise (fun x y ↦ f x < f y)) {j k : ℕ} (hj : j < l.length) (hk : k < l.length)
    (hjk : j ≤ k) : f l[j] ≤ f l[k] := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp h j k hj hk hlt).le

private theorem continuous_finset_sup' {α β : Type*} [TopologicalSpace α] {s : Finset β}
    (hs : s.Nonempty) {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ s.sup' hs (fun b ↦ f b x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton b => simpa only [Finset.sup'_singleton] using hf b (Finset.mem_singleton_self b)
  | cons b t hbt ht ih =>
    have hEq : (fun x ↦ (t.cons b hbt).sup' (Finset.cons_nonempty hbt) (fun c ↦ f c x)) =
        fun x ↦ max (f b x) (t.sup' ht (fun c ↦ f c x)) := by
      funext x; rw [Finset.sup'_cons]
    rw [hEq]
    exact (hf b (Finset.mem_cons_self b t)).max (ih fun c hc ↦ hf c (Finset.mem_cons_of_mem hc))

private theorem continuous_finset_inf' {α β : Type*} [TopologicalSpace α] {s : Finset β}
    (hs : s.Nonempty) {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ s.inf' hs (fun b ↦ f b x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton b => simpa only [Finset.inf'_singleton] using hf b (Finset.mem_singleton_self b)
  | cons b t hbt ht ih =>
    have hEq : (fun x ↦ (t.cons b hbt).inf' (Finset.cons_nonempty hbt) (fun c ↦ f c x)) =
        fun x ↦ min (f b x) (t.inf' ht (fun c ↦ f c x)) := by
      funext x; rw [Finset.inf'_cons]
    rw [hEq]
    exact (hf b (Finset.mem_cons_self b t)).min (ih fun c hc ↦ hf c (Finset.mem_cons_of_mem hc))

private theorem continuous_finset_sum_real {α β : Type*} [TopologicalSpace α] (s : Finset β)
    {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert b t hbt ih =>
    have hEq : (fun x ↦ ∑ c ∈ insert b t, f c x) = fun x ↦ f b x + ∑ c ∈ t, f c x := by
      funext x; exact Finset.sum_insert hbt
    rw [hEq]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

end Helpers

/-! ### Valid Time-Window Disjunctions -/

section Disjunctions

variable {C S : Type*} [Fintype S]

/-- Continuous time-window disjunctions: for every customer with a continuous feasible window set
of width `w` and every real threshold `β`, either all scenario arrival times satisfy
`a s i ≤ β + w / 2` or all satisfy `β - w / 2 ≤ a s i`. -/
def SatisfiesContinuousDisjunctions (P : TwavrpProblem C S) (a : S → C → ℝ) : Prop :=
  ∀ (i : C) (exog : NonemptyInterval ℝ) (w : ℝ) (hw : 0 ≤ w) (hle : w ≤ exog.length),
    P.windows i = .continuous exog w hw hle →
    ∀ β : ℝ, (∀ s : S, a s i ≤ β + w / 2) ∨ (∀ s : S, β - w / 2 ≤ a s i)

/-- Discrete time-window disjunctions: for every customer with discrete candidate windows `ws` and
every adjacent index `b` (`b + 1 < ws.length`), either all scenario arrival times satisfy
`a s i ≤ ws[b].snd` or all satisfy `ws[b + 1].fst ≤ a s i`. -/
def SatisfiesDiscreteDisjunctions (P : TwavrpProblem C S) (a : S → C → ℝ) : Prop :=
  ∀ (i : C) (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)) (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)),
    P.windows i = .discrete ws hne hf hs →
    ∀ (b : ℕ) (hb : b + 1 < ws.length),
      (∀ s : S, a s i ≤ ws[b].snd) ∨ (∀ s : S, ws[b + 1].fst ≤ a s i)

/-- Combined validity predicate requiring both continuous and discrete time-window disjunctions. -/
def SatisfiesTimeWindowDisjunctions (P : TwavrpProblem C S) (a : S → C → ℝ) : Prop :=
  SatisfiesContinuousDisjunctions P a ∧ SatisfiesDiscreteDisjunctions P a

theorem satisfiesTimeWindowDisjunctions_iff (P : TwavrpProblem C S) (a : S → C → ℝ) :
    SatisfiesTimeWindowDisjunctions P a ↔
      SatisfiesContinuousDisjunctions P a ∧ SatisfiesDiscreteDisjunctions P a := Iff.rfl

omit [Fintype S] in
private theorem continuous_disj_iff_diff_le (f : S → ℝ) (w : ℝ) :
    (∀ β : ℝ, (∀ s : S, f s ≤ β + w / 2) ∨ (∀ s : S, β - w / 2 ≤ f s)) ↔
      ∀ s₁ s₂ : S, f s₁ - f s₂ ≤ w := by
  constructor
  · intro h s₁ s₂
    rcases h ((f s₁ + f s₂) / 2) with hL | hR
    · linarith [hL s₁]
    · linarith [hR s₂]
  · intro h β
    by_cases hL : ∀ s : S, f s ≤ β + w / 2
    · exact Or.inl hL
    · right
      push Not at hL
      rcases hL with ⟨s₁, hs₁⟩
      intro s₂; linarith [h s₁ s₂]

/-- The continuous time-window disjunctions hold if and only if pairwise scenario arrival-time
differences at every continuous customer are bounded above by the window width. -/
theorem satisfiesContinuousDisjunctions_iff_diff_le (P : TwavrpProblem C S) (a : S → C → ℝ) :
    SatisfiesContinuousDisjunctions P a ↔
      ∀ (i : C) (exog : NonemptyInterval ℝ) (w : ℝ) (hw : 0 ≤ w) (hle : w ≤ exog.length),
        P.windows i = .continuous exog w hw hle → ∀ s₁ s₂ : S, a s₁ i - a s₂ i ≤ w :=
  ⟨fun h i exog w hw hle hwin ↦
    (continuous_disj_iff_diff_le (fun s ↦ a s i) w).mp (h i exog w hw hle hwin),
   fun h i exog w hw hle hwin ↦
    (continuous_disj_iff_diff_le (fun s ↦ a s i) w).mpr (h i exog w hw hle hwin)⟩

omit [Fintype S] in
private theorem discrete_disj_of_mem_candidate {ws : List (NonemptyInterval ℝ)}
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)) (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd))
    {f : S → ℝ} {k : ℕ} (hk : k < ws.length) (hmem : ∀ s : S, f s ∈ ws[k]) :
    ∀ (b : ℕ) (hb : b + 1 < ws.length),
      (∀ s : S, f s ≤ ws[b].snd) ∨ (∀ s : S, ws[b + 1].fst ≤ f s) := by
  intro b hb
  by_cases hkb : k ≤ b
  · exact Or.inl fun s ↦ le_trans (NonemptyInterval.mem_def.mp (hmem s)).2
      (pairwise_le_of_lt hs hk (by omega) hkb)
  · exact Or.inr fun s ↦ le_trans (pairwise_le_of_lt hf hb hk (by omega))
      (NonemptyInterval.mem_def.mp (hmem s)).1

/-- Any arrival-time family lying within a feasible endogenous time window assignment satisfies
all continuous and discrete time-window disjunctions. -/
theorem satisfiesTimeWindowDisjunctions_of_mem_feasibleAssignment {P : TwavrpProblem C S}
    {τ : C → NonemptyInterval ℝ} {a : S → C → ℝ}
    (hτ : P.IsFeasibleAssignment τ) (ha : ∀ s : S, ∀ i : C, a s i ∈ τ i) :
    SatisfiesTimeWindowDisjunctions P a := by
  refine ⟨?_, ?_⟩
  · rw [satisfiesContinuousDisjunctions_iff_diff_le]
    intro i exog w hw hle hwin s₁ s₂
    have hmem : τ i ∈ TimeWindowSet.continuous exog w hw hle :=
      hwin ▸ (P.isFeasibleAssignment_iff τ).mp hτ i
    have hlen : (τ i).snd - (τ i).fst = w :=
      ((TimeWindowSet.mem_continuous_iff exog w hw hle (τ i)).mp hmem).2
    have h1 := (NonemptyInterval.mem_def.mp (ha s₁ i)).2
    have h2 := (NonemptyInterval.mem_def.mp (ha s₂ i)).1
    linarith
  · intro i ws hne hf hs hwin
    have hmem : τ i ∈ ws :=
      (TimeWindowSet.mem_discrete_iff ws hne hf hs (τ i)).mp
        (hwin ▸ (P.isFeasibleAssignment_iff τ).mp hτ i)
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hkeq⟩
    exact discrete_disj_of_mem_candidate hf hs hk (fun s ↦ hkeq ▸ ha s i)

/-- Every arrival-time family in `X(R_s, τ; θ_s)` for a feasible assignment `τ` satisfies the
continuous and discrete time-window disjunctions. -/
theorem satisfiesTimeWindowDisjunctions_of_arrivalTimeSet {P : TwavrpProblem C S}
    {τ : C → NonemptyInterval ℝ} {R : S → List (List C)} {a : S → C → ℝ}
    (hτ : P.IsFeasibleAssignment τ)
    (ha : ∀ s : S, a s ∈ arrivalTimeSet (P.scenarios s) (R s) τ) :
    SatisfiesTimeWindowDisjunctions P a :=
  satisfiesTimeWindowDisjunctions_of_mem_feasibleAssignment hτ
    fun s i ↦ (mem_arrivalTimeSet_iff.mp (ha s)).2.1 i

/-- Necessity of the time-window disjunctions: every feasible TWAVRP solution `(τ, R)` admits
scenario arrival-time vectors in `X(R_s, [e, ℓ]; θ_s)` satisfying both continuous and discrete
disjunctions. -/
theorem satisfiesTimeWindowDisjunctions_of_feasible {P : TwavrpProblem C S}
    {τ : C → NonemptyInterval ℝ} {R : S → List (List C)} (hsol : P.IsFeasibleSolution τ R) :
    ∃ a : S → C → ℝ,
      (∀ s : S, a s ∈ arrivalTimeSet (P.scenarios s) (R s) P.exogWindows) ∧
      SatisfiesTimeWindowDisjunctions P a := by
  have hτ := ((P.isFeasibleSolution_iff τ R).mp hsol).1
  have hne : ∀ s : S, (arrivalTimeSet (P.scenarios s) (R s) τ).Nonempty := fun s ↦
    (mem_feasibleRouteSets_iff.mp (((P.isFeasibleSolution_iff τ R).mp hsol).2 s)).2
  choose a ha using hne
  exact ⟨a, fun s ↦ arrivalTimeSet_mono (P.scenarios s) (R s)
    (P.le_exogWindows_of_feasible hτ) (ha s),
    satisfiesTimeWindowDisjunctions_of_arrivalTimeSet hτ ha⟩

/-! ### Explicit Endogenous Time Window Assignment and Sufficiency -/

/-- Index selecting the earliest candidate discrete time window whose upper endpoint is at least
`max_{s ∈ S} a_s`, defaulting to the last window if no upper endpoint suffices. -/
noncomputable def assignedDiscreteIndex [Nonempty S]
    (ws : List (NonemptyInterval ℝ)) (a : S → ℝ) : ℕ := by
  classical
  exact if h : ∃ b : ℕ, ∃ _ : b < ws.length,
      Finset.univ.sup' Finset.univ_nonempty a ≤ ws[b].snd
    then Nat.find h
    else ws.length - 1

theorem assignedDiscreteIndex_lt [Nonempty S] {ws : List (NonemptyInterval ℝ)} (hne : ws ≠ [])
    (a : S → ℝ) : assignedDiscreteIndex ws a < ws.length := by
  classical
  unfold assignedDiscreteIndex
  split_ifs with h
  · exact (Nat.find_spec h).1
  · have hpos := List.length_pos_of_ne_nil hne; omega

private theorem assignedDiscreteIndex_eq_find [Nonempty S] {ws : List (NonemptyInterval ℝ)}
    (hne : ws ≠ []) {a : S → ℝ} (hub : ∀ s : S, a s ≤ (ws.getLast hne).snd) :
    ∃ hex : ∃ b : ℕ, ∃ _ : b < ws.length,
        Finset.univ.sup' Finset.univ_nonempty a ≤ ws[b].snd,
      assignedDiscreteIndex ws a = Nat.find hex := by
  classical
  have hpos := List.length_pos_of_ne_nil hne
  have hex : ∃ b : ℕ, ∃ _ : b < ws.length,
      Finset.univ.sup' Finset.univ_nonempty a ≤ ws[b].snd := by
    refine ⟨ws.length - 1, by omega, ?_⟩
    rw [← List.getLast_eq_getElem hne]
    exact Finset.sup'_le _ _ fun s _ ↦ hub s
  refine ⟨hex, ?_⟩
  unfold assignedDiscreteIndex
  exact dite_eq_left hex

/-- When `max_s a_s ≤ (ws.getLast hne).snd`, `assignedDiscreteIndex ws a` attains the minimum upper
endpoint `ȳ_{ib}` among all candidate windows with `max_s a_s ≤ ȳ_{ib}`. -/
theorem assignedDiscreteIndex_isMin [Nonempty S] {ws : List (NonemptyInterval ℝ)} (hne : ws ≠ [])
    (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)) {a : S → ℝ}
    (hub : ∀ s : S, a s ≤ (ws.getLast hne).snd) :
    Finset.univ.sup' Finset.univ_nonempty a ≤
      (ws[assignedDiscreteIndex ws a]'(assignedDiscreteIndex_lt hne a)).snd ∧
    ∀ (b : ℕ) (hb : b < ws.length),
      Finset.univ.sup' Finset.univ_nonempty a ≤ ws[b].snd →
        (ws[assignedDiscreteIndex ws a]'(assignedDiscreteIndex_lt hne a)).snd ≤ ws[b].snd := by
  classical
  obtain ⟨hex, hidx⟩ := assignedDiscreteIndex_eq_find hne hub
  refine ⟨?_, fun b hb hle ↦ pairwise_le_of_lt hs (assignedDiscreteIndex_lt hne a) hb ?_⟩
  · simpa only [hidx] using (Nat.find_spec hex).2
  · rw [hidx]; exact Nat.find_min' hex ⟨hb, hle⟩

private theorem mem_assignedDiscreteWindow_of_disj [Nonempty S] {ws : List (NonemptyInterval ℝ)}
    (hne : ws ≠ []) (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)) {a : S → ℝ}
    (hlb : ∀ s : S, (ws.head hne).fst ≤ a s) (hub : ∀ s : S, a s ≤ (ws.getLast hne).snd)
    (hdisj : ∀ (b : ℕ) (hb : b + 1 < ws.length),
      (∀ s : S, a s ≤ ws[b].snd) ∨ (∀ s : S, ws[b + 1].fst ≤ a s)) :
    ∀ s : S, a s ∈ ws[assignedDiscreteIndex ws a]'(assignedDiscreteIndex_lt hne a) := by
  classical
  obtain ⟨hex, hidx⟩ := assignedDiscreteIndex_eq_find hne hub
  have hub_b := (assignedDiscreteIndex_isMin hne hs hub).1
  intro s
  refine NonemptyInterval.mem_def.mpr ⟨?_, le_trans (Finset.le_sup' a (Finset.mem_univ s)) hub_b⟩
  suffices ∀ (b0 : ℕ) (hb0 : b0 < ws.length),
      b0 = assignedDiscreteIndex ws a → ws[b0].fst ≤ a s from
    this _ (assignedDiscreteIndex_lt hne a) rfl
  intro b0 hb0 heq
  cases b0 with
  | zero => rw [← List.head_eq_getElem_zero hne]; exact hlb s
  | succ k =>
    have hnot : ¬ (∃ _ : k < ws.length, Finset.univ.sup' Finset.univ_nonempty a ≤ ws[k].snd) :=
      Nat.find_min hex (by omega)
    have hlt : ws[k].snd < Finset.univ.sup' Finset.univ_nonempty a := by
      by_contra hge; exact hnot ⟨by omega, le_of_not_gt hge⟩
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
    rcases hdisj k hb0 with hL | hR
    · linarith [hL s₀]
    · exact hR s

private theorem mem_assignedDiscreteWindow_of_exog [Nonempty S] {P : TwavrpProblem C S}
    {a : S → C → ℝ} {i : C} {ws : List (NonemptyInterval ℝ)} {hne : ws ≠ []}
    {hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)} {hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)}
    (hwin : P.windows i = .discrete ws hne hf hs)
    (ha_exog : ∀ s : S, a s i ∈ P.exogWindows i)
    (hdisj : SatisfiesDiscreteDisjunctions P a) :
    ∀ s : S, a s i ∈ ws[assignedDiscreteIndex ws (fun s' ↦ a s' i)]'(
      assignedDiscreteIndex_lt hne _) := by
  have hlb : ∀ s' : S, (ws.head hne).fst ≤ a s' i := fun s' ↦ by
    have hm := NonemptyInterval.mem_def.mp (ha_exog s')
    rw [P.exogWindows_apply, hwin, TimeWindowSet.exogWindow_discrete_fst] at hm
    exact hm.1
  have hub : ∀ s' : S, a s' i ≤ (ws.getLast hne).snd := fun s' ↦ by
    have hm := NonemptyInterval.mem_def.mp (ha_exog s')
    rw [P.exogWindows_apply, hwin, TimeWindowSet.exogWindow_discrete_snd] at hm
    exact hm.2
  exact mem_assignedDiscreteWindow_of_disj hne hs hlb hub (hdisj i ws hne hf hs hwin)

/-- Explicit endogenous time window assignment constructed from a scenario arrival-time family `a`:
`[y_i, y_i + w_i]` with `y_i = min (ℓ_i - w_i) (min_{s ∈ S} a_{si})` for continuous customers, and
the candidate window at `assignedDiscreteIndex` for discrete customers. -/
noncomputable def assignedTimeWindow (P : TwavrpProblem C S) [Nonempty S] (a : S → C → ℝ) :
    C → NonemptyInterval ℝ :=
  fun i ↦
    match P.windows i with
    | .continuous exog w hw _ =>
      let y := min (exog.snd - w) (Finset.univ.inf' Finset.univ_nonempty (fun s ↦ a s i))
      ⟨(y, y + w), by linarith⟩
    | .discrete ws hne _ _ =>
      ws[assignedDiscreteIndex ws (fun s ↦ a s i)]'(assignedDiscreteIndex_lt hne _)

theorem assignedTimeWindow_continuous (P : TwavrpProblem C S) [Nonempty S] (a : S → C → ℝ)
    {i : C} {exog : NonemptyInterval ℝ} {w : ℝ} {hw : 0 ≤ w} {hle : w ≤ exog.length}
    (hwin : P.windows i = .continuous exog w hw hle) :
    assignedTimeWindow P a i =
      ⟨(min (exog.snd - w) (Finset.univ.inf' Finset.univ_nonempty (fun s ↦ a s i)),
        min (exog.snd - w) (Finset.univ.inf' Finset.univ_nonempty (fun s ↦ a s i)) + w),
        by linarith⟩ := by
  simp only [assignedTimeWindow, hwin]

theorem assignedTimeWindow_discrete (P : TwavrpProblem C S) [Nonempty S] (a : S → C → ℝ)
    {i : C} {ws : List (NonemptyInterval ℝ)} {hne : ws ≠ []}
    {hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)} {hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)}
    (hwin : P.windows i = .discrete ws hne hf hs) :
    assignedTimeWindow P a i =
      ws[assignedDiscreteIndex ws (fun s ↦ a s i)]'(assignedDiscreteIndex_lt hne _) := by
  simp only [assignedTimeWindow, hwin]

/-- Local-node sufficiency of the time-window disjunctions: if `a_s ∈ X(R_s, τ; θ_s)` for
tightened windows `τ ≤ [e, ℓ]` satisfies both continuous and discrete disjunctions, then
`assignedTimeWindow P a` is a feasible endogenous assignment with `a_s ∈ X(R_s, τ'; θ_s)`. -/
theorem assignedTimeWindow_feasible_of_disjunctions_local [Nonempty S] {P : TwavrpProblem C S}
    {R : S → List (List C)} {τ : C → NonemptyInterval ℝ} {a : S → C → ℝ}
    (hτ : τ ≤ P.exogWindows) (ha : ∀ s : S, a s ∈ arrivalTimeSet (P.scenarios s) (R s) τ)
    (hdisj : SatisfiesTimeWindowDisjunctions P a) :
    P.IsFeasibleAssignment (assignedTimeWindow P a) ∧
      ∀ s : S, a s ∈ arrivalTimeSet (P.scenarios s) (R s) (assignedTimeWindow P a) := by
  have ha_exog : ∀ s : S, ∀ i : C, a s i ∈ P.exogWindows i := fun s i ↦
    NonemptyInterval.coe_subset_coe.mpr (hτ i) ((mem_arrivalTimeSet_iff.mp (ha s)).2.1 i)
  have hcont := (satisfiesContinuousDisjunctions_iff_diff_le P a).mp hdisj.1
  have hfeas : P.IsFeasibleAssignment (assignedTimeWindow P a) := by
    rw [P.isFeasibleAssignment_iff]
    intro i
    cases hwin : P.windows i with
    | continuous exog w hw hle =>
      rw [assignedTimeWindow_continuous P a hwin, TimeWindowSet.mem_continuous_iff_exists]
      set m := Finset.univ.inf' Finset.univ_nonempty (fun s ↦ a s i)
      refine ⟨min (exog.snd - w) m, ?_, min_le_left _ _, rfl, rfl⟩
      have hlen : w ≤ exog.snd - exog.fst := hle
      have hlb : exog.fst ≤ m := Finset.le_inf' _ _ fun s _ ↦ by
        have hmem := ha_exog s i
        rw [P.exogWindows_apply, hwin, TimeWindowSet.exogWindow_continuous] at hmem
        exact (NonemptyInterval.mem_def.mp hmem).1
      exact le_min (by linarith) hlb
    | discrete ws hne hf hs =>
      rw [assignedTimeWindow_discrete P a hwin, TimeWindowSet.mem_discrete_iff]
      exact List.getElem_mem _
  refine ⟨hfeas, fun s ↦ ?_⟩
  have has := mem_arrivalTimeSet_iff.mp (ha s)
  refine mem_arrivalTimeSet_iff.mpr ⟨has.1, fun i ↦ ?_, has.2.2⟩
  cases hwin : P.windows i with
  | continuous exog w hw hle =>
    rw [assignedTimeWindow_continuous P a hwin, NonemptyInterval.mem_def]
    set m := Finset.univ.inf' Finset.univ_nonempty (fun s' ↦ a s' i)
    have hmem_s := ha_exog s i
    rw [P.exogWindows_apply, hwin, TimeWindowSet.exogWindow_continuous] at hmem_s
    have hub_s := (NonemptyInterval.mem_def.mp hmem_s).2
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun s' ↦ a s' i)
    have hdiff := hcont i exog w hw hle hwin s s₀
    constructor
    · exact le_trans (min_le_right _ _) (Finset.inf'_le (fun s' ↦ a s' i) (Finset.mem_univ s))
    · change a s i ≤ min (exog.snd - w) m + w
      rw [min_add]
      exact le_min (by linarith) (by linarith)
  | discrete ws hne hf hs =>
    rw [assignedTimeWindow_discrete P a hwin]
    exact mem_assignedDiscreteWindow_of_exog hwin (fun s' ↦ ha_exog s' i) hdisj.2 s

/-- Sufficiency of the time-window disjunctions: if `a_s ∈ X(R_s, [e, ℓ]; θ_s)` and each `R_s` is
a valid route set satisfying both continuous and discrete disjunctions, then
`assignedTimeWindow P a` gives a feasible TWAVRP solution containing every `a_s`. -/
theorem assignedTimeWindow_feasible_of_disjunctions [Nonempty S] {P : TwavrpProblem C S}
    {R : S → List (List C)} {a : S → C → ℝ}
    (ha : ∀ s : S, a s ∈ arrivalTimeSet (P.scenarios s) (R s) P.exogWindows)
    (hR : ∀ s : S, IsRouteSetFor (P.scenarios s) (R s))
    (hdisj : SatisfiesTimeWindowDisjunctions P a) :
    P.IsFeasibleAssignment (assignedTimeWindow P a) ∧
      (∀ s : S, a s ∈ arrivalTimeSet (P.scenarios s) (R s) (assignedTimeWindow P a)) ∧
      P.IsFeasibleSolution (assignedTimeWindow P a) R := by
  obtain ⟨hfeas, ha'⟩ :=
    assignedTimeWindow_feasible_of_disjunctions_local (le_refl P.exogWindows) ha hdisj
  exact ⟨hfeas, ha', (P.isFeasibleSolution_iff _ _).mpr
    ⟨hfeas, fun s ↦ mem_feasibleRouteSets_iff.mpr ⟨hR s, a s, ha' s⟩⟩⟩

end Disjunctions

/-! ### Compactness of the Arrival-Time Polytope -/

section Compactness

private theorem isClosed_isChain {C : Type*} (l : List C) {Q : C → C → (C → ℝ) → Prop}
    (hQ : ∀ u v : C, IsClosed { a : C → ℝ | Q u v a }) :
    IsClosed { a : C → ℝ | l.IsChain (fun u v ↦ Q u v a) } := by
  induction l with
  | nil => simpa only [List.isChain_nil, Set.ofPred_true] using isClosed_univ
  | cons u tl ih =>
    cases tl with
    | nil => simpa only [List.isChain_singleton, Set.ofPred_true] using isClosed_univ
    | cons v rest =>
      have hEq : { a : C → ℝ | (u :: v :: rest).IsChain (fun x y ↦ Q x y a) } =
          { a : C → ℝ | Q u v a } ∩
            { a : C → ℝ | (v :: rest).IsChain (fun x y ↦ Q x y a) } := by
        ext a; exact List.isChain_cons_cons
      rw [hEq]
      exact (hQ u v).inter ih

private theorem isClosed_routeArrivalFeasible {C : Type*} (θ : RoutingNetwork C) (r : List C) :
    IsClosed { a : C → ℝ | RouteArrivalFeasible θ r a } := by
  cases r with
  | nil =>
    have hEq : { a : C → ℝ | RouteArrivalFeasible θ [] a } = Set.univ := by
      ext a; exact ⟨fun _ ↦ trivial, fun _ ↦ routeArrivalFeasible_nil θ a⟩
    rw [hEq]; exact isClosed_univ
  | cons c cs =>
    refine (isClosed_le continuous_const (continuous_apply c)).inter
      ((isClosed_isChain (c :: cs) fun u v ↦
          isClosed_le (((continuous_apply u).add continuous_const).add continuous_const)
            (continuous_apply v)).inter
        (isClosed_le (continuous_apply _) continuous_const))

/-- The arrival-time polytope `X(R, τ; θ)` is closed in the product topology on `C → ℝ`. -/
theorem isClosed_arrivalTimeSet {C : Type*} (θ : RoutingNetwork C) (R : List (List C))
    (τ : C → NonemptyInterval ℝ) :
    IsClosed (arrivalTimeSet θ R τ) := by
  have hEq : arrivalTimeSet θ R τ =
      (⋂ i : C, { a : C → ℝ | 0 ≤ a i }) ∩
      (⋂ i : C, { a : C → ℝ | (τ i).fst ≤ a i ∧ a i ≤ (τ i).snd }) ∩
      (⋂ r ∈ R, { a : C → ℝ | RouteArrivalFeasible θ r a }) := by
    ext a
    simp only [mem_arrivalTimeSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      NonemptyInterval.mem_def]
    tauto
  rw [hEq]
  exact ((isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_iInter fun i ↦ (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const))).inter
    (isClosed_iInter fun r ↦ isClosed_iInter fun _ ↦ isClosed_routeArrivalFeasible θ r)

/-- The arrival-time polytope `X(R, τ; θ)` is compact in `C → ℝ` as a closed subset of the
compact box `∏ i, [(τ i).fst, (τ i).snd]`. -/
theorem isCompact_arrivalTimeSet {C : Type*} (θ : RoutingNetwork C) (R : List (List C))
    (τ : C → NonemptyInterval ℝ) :
    IsCompact (arrivalTimeSet θ R τ) :=
  (isCompact_univ_pi fun _ : C ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_arrivalTimeSet θ R τ)
    fun _ ha i _ ↦ NonemptyInterval.mem_def.mp ((mem_arrivalTimeSet_iff.mp ha).2.1 i)

end Compactness

/-! ### Separation MILP, Tight Violations, and Attainment -/

section Separation

variable {C S : Type*} [Fintype S]

/-- Boolean indicator returning `true` for continuous time window sets and `false` for discrete
time window sets. -/
def TimeWindowSet.isContinuousBool : TimeWindowSet → Bool
  | continuous _ _ _ _ => true
  | discrete _ _ _ _ => false

/-- Finite set `V_cont` of customers with continuous feasible time window sets. -/
def continuousCustomers [Fintype C] (P : TwavrpProblem C S) : Finset C :=
  Finset.univ.filter fun i ↦ (P.windows i).isContinuousBool

/-- Finite set `V_disc` of customers with discrete feasible time window sets. -/
def discreteCustomers [Fintype C] (P : TwavrpProblem C S) : Finset C :=
  Finset.univ.filter fun i ↦ !(P.windows i).isContinuousBool

@[simp]
theorem mem_continuousCustomers_iff [Fintype C] (P : TwavrpProblem C S) (i : C) :
    i ∈ continuousCustomers P ↔ (P.windows i).IsContinuous := by
  simp only [continuousCustomers, Finset.mem_filter, Finset.mem_univ, true_and]
  cases P.windows i <;> simp [TimeWindowSet.isContinuousBool]

@[simp]
theorem mem_discreteCustomers_iff [Fintype C] (P : TwavrpProblem C S) (i : C) :
    i ∈ discreteCustomers P ↔ (P.windows i).IsDiscrete := by
  simp only [discreteCustomers, Finset.mem_filter, Finset.mem_univ, true_and]
  cases P.windows i <;> simp [TimeWindowSet.isContinuousBool]

/-- A feasible point `(δ, a, z, μ̄, μ̲)` of the separation mixed-integer linear program for route
sets `R` and node time windows `τ`. -/
structure SeparationPoint [Fintype C] (P : TwavrpProblem C S)
    (R : S → List (List C)) (τ : C → NonemptyInterval ℝ) where
  /-- Objective variable `δ ≥ 0` bounding the maximum continuous and total discrete violations. -/
  delta : ℝ
  /-- Nonnegativity `δ ≥ 0`. -/
  delta_nonneg : 0 ≤ delta
  /-- Scenario arrival-time vectors `a_s`. -/
  arrival : S → C → ℝ
  /-- Arrival-time feasibility `a_s ∈ X(R_s, τ; θ_s)` in every scenario. -/
  arrival_mem : ∀ s : S, arrival s ∈ arrivalTimeSet (P.scenarios s) (R s) τ
  /-- Binary window-selection variables `z_{ib} ∈ {0, 1}`. -/
  zBin : C → ℕ → ℝ
  /-- Upper violation variables `μ̄_i ≥ 0` for discrete customers. -/
  muBar : C → ℝ
  /-- Lower violation variables `μ̲_i ≥ 0` for discrete customers. -/
  muUnder : C → ℝ
  /-- Nonnegativity `μ̄_i ≥ 0` for discrete customers. -/
  muBar_nonneg : ∀ i : C, (P.windows i).IsDiscrete → 0 ≤ muBar i
  /-- Nonnegativity `μ̲_i ≥ 0` for discrete customers. -/
  muUnder_nonneg : ∀ i : C, (P.windows i).IsDiscrete → 0 ≤ muUnder i
  /-- Integrality `z_{ib} ∈ {0, 1}` for discrete customers and valid candidate indices. -/
  zBin_binary : ∀ (i : C) (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)) (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)),
    P.windows i = .discrete ws hne hf hs → ∀ b < ws.length, zBin i b = 0 ∨ zBin i b = 1
  /-- Assignment sum `∑_b z_{ib} = 1` for discrete customers. -/
  zBin_sum_eq_one : ∀ (i : C) (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)) (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)),
    P.windows i = .discrete ws hne hf hs → ∑ b ∈ Finset.range ws.length, zBin i b = 1
  /-- Upper implication constraint `z_{ib} = 1 → μ̄_i ≥ a_{si} - ȳ_{ib}`. -/
  muBar_ge : ∀ (i : C) (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)) (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)),
    P.windows i = .discrete ws hne hf hs →
    ∀ (s : S) (b : ℕ) (hb : b < ws.length), zBin i b = 1 → arrival s i - ws[b].snd ≤ muBar i
  /-- Lower implication constraint `z_{ib} = 1 → μ̲_i ≥ y̲_{ib} - a_{si}`. -/
  muUnder_ge : ∀ (i : C) (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)) (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)),
    P.windows i = .discrete ws hne hf hs →
    ∀ (s : S) (b : ℕ) (hb : b < ws.length), zBin i b = 1 → ws[b].fst - arrival s i ≤ muUnder i
  /-- Continuous violation constraints `δ ≥ a_{s₁ i} - a_{s₂ i} - w_i`. -/
  delta_ge_cont : ∀ (i : C) (exog : NonemptyInterval ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hle : w ≤ exog.length),
    P.windows i = .continuous exog w hw hle → ∀ s₁ s₂ : S, arrival s₁ i - arrival s₂ i - w ≤ delta
  /-- Discrete violation sum constraint `δ ≥ ∑_{i ∈ V_disc} (μ̄_i + μ̲_i)`. -/
  delta_ge_disc : ∑ i ∈ discreteCustomers P, (muBar i + muUnder i) ≤ delta

/-- Every discrete customer in a `SeparationPoint` has a unique selected index `b` with
`z_{ib} = 1`. -/
theorem SeparationPoint.existsUnique_zBin_eq_one [Fintype C] {P : TwavrpProblem C S}
    {R : S → List (List C)} {τ : C → NonemptyInterval ℝ} (pt : SeparationPoint P R τ)
    {i : C} {ws : List (NonemptyInterval ℝ)} {hne : ws ≠ []}
    {hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)} {hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)}
    (hwin : P.windows i = .discrete ws hne hf hs) :
    ∃! b : ℕ, b < ws.length ∧ pt.zBin i b = 1 := by
  have hnonneg : ∀ b ∈ Finset.range ws.length, 0 ≤ pt.zBin i b := fun b hb ↦ by
    rcases pt.zBin_binary i ws hne hf hs hwin b (Finset.mem_range.mp hb) with h0 | h1 <;> linarith
  have hex : ∃ b, b < ws.length ∧ pt.zBin i b = 1 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ b ∈ Finset.range ws.length, pt.zBin i b = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        rcases pt.zBin_binary i ws hne hf hs hwin b (Finset.mem_range.mp hb) with h0 | h1
        · exact h0
        · exact (hall b (Finset.mem_range.mp hb) h1).elim
    linarith [pt.zBin_sum_eq_one i ws hne hf hs hwin]
  rcases hex with ⟨b, hb, hzb⟩
  refine ⟨b, ⟨hb, hzb⟩, fun b' ⟨hb', hzb'⟩ ↦ ?_⟩
  by_contra hne_b
  have hsub : ({b', b} : Finset ℕ) ⊆ Finset.range ws.length := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr ‹_›
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦ hnonneg x hx
  rw [Finset.sum_pair hne_b, hzb', hzb, pt.zBin_sum_eq_one i ws hne hf hs hwin] at hle
  linarith

/-- Lift a feasible separation point from tighter node windows `τ₁` to wider windows `τ₂`. -/
def SeparationPoint.liftOfLe [Fintype C] {P : TwavrpProblem C S} {R : S → List (List C)}
    {τ₁ τ₂ : C → NonemptyInterval ℝ} (pt : SeparationPoint P R τ₁) (hτ : τ₁ ≤ τ₂) :
    SeparationPoint P R τ₂ :=
  { pt with arrival_mem := fun s ↦ arrivalTimeSet_mono (P.scenarios s) (R s) hτ (pt.arrival_mem s) }

/-- Total tight violation `[max_s a_s - ȳ]_+ + [y̲ - min_s a_s]_+` of scenario arrival times `a`
with respect to a candidate interval `I = [y̲, ȳ]`. -/
def discreteWindowViolation (I : NonemptyInterval ℝ) (a : S → ℝ) [Nonempty S] : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty a - I.snd) +
    max 0 (I.fst - Finset.univ.inf' Finset.univ_nonempty a)

theorem discreteWindowViolation_nonneg [Nonempty S] (I : NonemptyInterval ℝ) (a : S → ℝ) :
    0 ≤ discreteWindowViolation I a :=
  add_nonneg (le_max_left 0 _) (le_max_left 0 _)

theorem discreteWindowViolation_eq_zero_iff [Nonempty S] (I : NonemptyInterval ℝ) (a : S → ℝ) :
    discreteWindowViolation I a = 0 ↔ ∀ s : S, a s ∈ I := by
  unfold discreteWindowViolation
  constructor
  · intro h s
    have hlow : (0 : ℝ) ≤ max 0 (I.fst - Finset.univ.inf' Finset.univ_nonempty a) :=
      le_max_left 0 _
    have h1 : max 0 (Finset.univ.sup' Finset.univ_nonempty a - I.snd) = 0 :=
      le_antisymm (by linarith) (le_max_left 0 _)
    have h2 : max 0 (I.fst - Finset.univ.inf' Finset.univ_nonempty a) = 0 := by linarith
    have hub : Finset.univ.sup' Finset.univ_nonempty a ≤ I.snd := by
      linarith [max_eq_left_iff.mp h1]
    have hlb : I.fst ≤ Finset.univ.inf' Finset.univ_nonempty a := by
      linarith [max_eq_left_iff.mp h2]
    exact NonemptyInterval.mem_def.mpr
      ⟨le_trans hlb (Finset.inf'_le a (Finset.mem_univ s)),
       le_trans (Finset.le_sup' a (Finset.mem_univ s)) hub⟩
  · intro h
    have hub : Finset.univ.sup' Finset.univ_nonempty a - I.snd ≤ 0 := by
      have := Finset.sup'_le Finset.univ_nonempty a fun s _ ↦ (NonemptyInterval.mem_def.mp (h s)).2
      linarith
    have hlb : I.fst - Finset.univ.inf' Finset.univ_nonempty a ≤ 0 := by
      have := Finset.le_inf' Finset.univ_nonempty a fun s _ ↦ (NonemptyInterval.mem_def.mp (h s)).1
      linarith
    rw [max_eq_left hub, max_eq_left hlb, add_zero]

/-- Any feasible upper and lower violation variables `μ̄, μ̲ ≥ 0` satisfying `μ̄ ≥ a_s - ȳ` and
`μ̲ ≥ y̲ - a_s` for all scenarios satisfy `discreteWindowViolation I a ≤ μ̄ + μ̲`, with equality
attained by the tight formulas `[max_s a_s - ȳ]_+` and `[y̲ - min_s a_s]_+`. -/
theorem discreteWindowViolation_le_of_bounds [Nonempty S] {I : NonemptyInterval ℝ} {a : S → ℝ}
    {μBar μUnder : ℝ} (hBar0 : 0 ≤ μBar) (hUnder0 : 0 ≤ μUnder)
    (hBar : ∀ s : S, a s - I.snd ≤ μBar) (hUnder : ∀ s : S, I.fst - a s ≤ μUnder) :
    max 0 (Finset.univ.sup' Finset.univ_nonempty a - I.snd) ≤ μBar ∧
      max 0 (I.fst - Finset.univ.inf' Finset.univ_nonempty a) ≤ μUnder ∧
      discreteWindowViolation I a ≤ μBar + μUnder := by
  obtain ⟨s₁, _, hs₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
  obtain ⟨s₂, _, hs₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
  have h1 := max_le hBar0 (hs₁ ▸ hBar s₁)
  have h2 := max_le hUnder0 (hs₂ ▸ hUnder s₂)
  exact ⟨h1, h2, add_le_add h1 h2⟩

/-- Continuous time-window violation `[max_s a_{si} - min_s a_{si} - w_i]_+` for customer `i`
(`0` for discrete customers). -/
def customerContViolation [Nonempty S] (P : TwavrpProblem C S) (a : S → C → ℝ) (i : C) : ℝ :=
  match P.windows i with
  | .continuous _ w _ _ =>
    max 0 (Finset.univ.sup' Finset.univ_nonempty (fun s ↦ a s i) -
      Finset.univ.inf' Finset.univ_nonempty (fun s ↦ a s i) - w)
  | .discrete _ _ _ _ => 0

theorem customerContViolation_def [Nonempty S] (P : TwavrpProblem C S) (a : S → C → ℝ) (i : C) :
    customerContViolation P a i =
      match P.windows i with
      | .continuous _ w _ _ =>
        max 0 (Finset.univ.sup' Finset.univ_nonempty (fun s ↦ a s i) -
          Finset.univ.inf' Finset.univ_nonempty (fun s ↦ a s i) - w)
      | .discrete _ _ _ _ => 0 := rfl

/-- Maximum continuous time-window violation across all continuous customers (`0` if none). -/
def maxContViolation [Fintype C] [Nonempty S] (P : TwavrpProblem C S) (a : S → C → ℝ) : ℝ :=
  if h : (continuousCustomers P).Nonempty then
    (continuousCustomers P).sup' h (fun i ↦ customerContViolation P a i)
  else 0

theorem maxContViolation_def [Fintype C] [Nonempty S] (P : TwavrpProblem C S) (a : S → C → ℝ) :
    maxContViolation P a =
      if h : (continuousCustomers P).Nonempty then
        (continuousCustomers P).sup' h (fun i ↦ customerContViolation P a i)
      else 0 := rfl

/-- Minimum discrete window violation for customer `i` across all candidate windows in `TW_i`
(`0` for continuous customers). -/
def customerMinDiscViolation [Nonempty S] (P : TwavrpProblem C S) (a : S → C → ℝ) (i : C) : ℝ :=
  match P.windows i with
  | .continuous _ _ _ _ => 0
  | .discrete ws hne _ _ =>
    have : Nonempty (Fin ws.length) := ⟨⟨0, List.length_pos_of_ne_nil hne⟩⟩
    Finset.univ.inf' Finset.univ_nonempty fun b : Fin ws.length ↦
      discreteWindowViolation ws[b.1] (fun s ↦ a s i)

/-- Reduced separation objective as a function of arrival times `a` alone, obtained by optimizing
over `(z, μ̄, μ̲, δ)` for fixed `a`. -/
def separationObj [Fintype C] [Nonempty S] (P : TwavrpProblem C S) (a : S → C → ℝ) : ℝ :=
  max (maxContViolation P a) (∑ i ∈ discreteCustomers P, customerMinDiscViolation P a i)

theorem maxContViolation_nonneg [Fintype C] [Nonempty S] (P : TwavrpProblem C S)
    (a : S → C → ℝ) : 0 ≤ maxContViolation P a := by
  unfold maxContViolation
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have h0 : 0 ≤ customerContViolation P a i := by
      unfold customerContViolation; cases P.windows i <;> simp
    exact le_trans h0 (Finset.le_sup' _ hi)
  · exact le_rfl

private theorem continuous_separationObj [Fintype C] [Nonempty S] (P : TwavrpProblem C S) :
    Continuous (fun a : S → C → ℝ ↦ separationObj P a) := by
  have hcoord : ∀ (i : C) (s : S), Continuous (fun a : S → C → ℝ ↦ a s i) := fun i s ↦
    (continuous_apply i).comp (continuous_apply s)
  have hcont_i : ∀ i : C, Continuous (fun a : S → C → ℝ ↦ customerContViolation P a i) := fun i ↦ by
    unfold customerContViolation
    cases P.windows i with
    | continuous _ _ _ _ =>
      exact continuous_const.max
        (((continuous_finset_sup' Finset.univ_nonempty fun s _ ↦ hcoord i s).sub
          (continuous_finset_inf' Finset.univ_nonempty fun s _ ↦ hcoord i s)).sub continuous_const)
    | discrete _ _ _ _ => exact continuous_const
  have hmax_cont : Continuous (fun a : S → C → ℝ ↦ maxContViolation P a) := by
    unfold maxContViolation
    split_ifs with h
    · exact continuous_finset_sup' h fun i _ ↦ hcont_i i
    · exact continuous_const
  have hdisc_i : ∀ i : C, Continuous (fun a : S → C → ℝ ↦ customerMinDiscViolation P a i) :=
    fun i ↦ by
      unfold customerMinDiscViolation
      cases P.windows i with
      | continuous _ _ _ _ => exact continuous_const
      | discrete ws hne _ _ =>
        have : Nonempty (Fin ws.length) := ⟨⟨0, List.length_pos_of_ne_nil hne⟩⟩
        refine continuous_finset_inf' Finset.univ_nonempty fun b _ ↦ ?_
        have hsup := continuous_finset_sup' Finset.univ_nonempty fun s _ ↦ hcoord i s
        have hinf := continuous_finset_inf' Finset.univ_nonempty fun s _ ↦ hcoord i s
        exact (continuous_const.max (hsup.sub continuous_const)).add
          (continuous_const.max (continuous_const.sub hinf))
  exact hmax_cont.max (continuous_finset_sum_real (discreteCustomers P) fun i _ ↦ hdisc_i i)

/-- Every feasible `SeparationPoint` has objective value at least `separationObj P pt.arrival`. -/
theorem separationObj_le_delta [Fintype C] [Nonempty S] {P : TwavrpProblem C S}
    {R : S → List (List C)} {τ : C → NonemptyInterval ℝ} (pt : SeparationPoint P R τ) :
    separationObj P pt.arrival ≤ pt.delta := by
  refine max_le ?_ (le_trans ?_ pt.delta_ge_disc)
  · unfold maxContViolation
    split_ifs with h
    · refine Finset.sup'_le h _ fun i hi ↦ ?_
      have hcont_i := (mem_continuousCustomers_iff P i).mp hi
      unfold customerContViolation
      cases hwin : P.windows i with
      | continuous exog w hw hle =>
        obtain ⟨s₁, _, hs₁⟩ :=
          Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s ↦ pt.arrival s i)
        obtain ⟨s₂, _, hs₂⟩ :=
          Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun s ↦ pt.arrival s i)
        exact max_le pt.delta_nonneg
          (by rw [hs₁, hs₂]; exact pt.delta_ge_cont i exog w hw hle hwin s₁ s₂)
      | discrete ws hne hf hs =>
        rw [hwin] at hcont_i
        exact (TimeWindowSet.not_isContinuous_discrete ws hne hf hs hcont_i).elim
    · exact pt.delta_nonneg
  · refine Finset.sum_le_sum fun i hi ↦ ?_
    have hdisc_i := (mem_discreteCustomers_iff P i).mp hi
    unfold customerMinDiscViolation
    cases hwin : P.windows i with
    | continuous exog w hw hle =>
      rw [hwin] at hdisc_i
      exact (TimeWindowSet.not_isDiscrete_continuous exog w hw hle hdisc_i).elim
    | discrete ws hne hf hs =>
      obtain ⟨b, ⟨hb, hzb⟩, _⟩ := pt.existsUnique_zBin_eq_one hwin
      have : Nonempty (Fin ws.length) := ⟨⟨0, List.length_pos_of_ne_nil hne⟩⟩
      exact le_trans
        (Finset.inf'_le (fun b' : Fin ws.length ↦
          discreteWindowViolation ws[b'.1] (fun s ↦ pt.arrival s i)) (Finset.mem_univ ⟨b, hb⟩))
        (discreteWindowViolation_le_of_bounds
          (pt.muBar_nonneg i hdisc_i) (pt.muUnder_nonneg i hdisc_i)
          (fun s ↦ pt.muBar_ge i ws hne hf hs hwin s b hb hzb)
          (fun s ↦ pt.muUnder_ge i ws hne hf hs hwin s b hb hzb)).2.2

/-- Optimal objective value of the separation MILP for route sets `R` and node windows `τ`. -/
noncomputable def separationOptVal [Fintype C] (P : TwavrpProblem C S) (R : S → List (List C))
    (τ : C → NonemptyInterval ℝ) : ℝ :=
  sInf { d : ℝ | ∃ pt : SeparationPoint P R τ, pt.delta = d }

theorem separationOptVal_nonneg [Fintype C] (P : TwavrpProblem C S) (R : S → List (List C))
    (τ : C → NonemptyInterval ℝ) : 0 ≤ separationOptVal P R τ :=
  Real.sInf_nonneg fun _ ⟨pt, h⟩ ↦ h ▸ pt.delta_nonneg

theorem separationOptVal_le_of_point [Fintype C] {P : TwavrpProblem C S} {R : S → List (List C)}
    {τ : C → NonemptyInterval ℝ} (pt : SeparationPoint P R τ) :
    separationOptVal P R τ ≤ pt.delta :=
  csInf_le ⟨0, fun _ ⟨pt', h⟩ ↦ h ▸ pt'.delta_nonneg⟩ ⟨pt, rfl⟩

theorem separationOptVal_le_zero_iff_eq_zero [Fintype C] (P : TwavrpProblem C S)
    (R : S → List (List C)) (τ : C → NonemptyInterval ℝ) :
    separationOptVal P R τ ≤ 0 ↔ separationOptVal P R τ = 0 :=
  ⟨fun h ↦ le_antisymm h (separationOptVal_nonneg P R τ), le_of_eq⟩

/-- Tight optimality of a feasible `SeparationPoint`: `δ` attains `separationOptVal`, every
discrete customer selects a candidate window minimizing `discreteWindowViolation` with tight
violations `μ̄_i` and `μ̲_i`, and `δ` equals the maximum of the continuous violation and the sum of
discrete violations. -/
def IsTightOptimal [Fintype C] [Nonempty S] {P : TwavrpProblem C S} {R : S → List (List C)}
    {τ : C → NonemptyInterval ℝ} (pt : SeparationPoint P R τ) : Prop :=
  pt.delta = separationOptVal P R τ ∧
  (∀ (i : C) (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)) (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)),
    P.windows i = .discrete ws hne hf hs →
    ∀ (b : ℕ) (hb : b < ws.length), pt.zBin i b = 1 →
      pt.muBar i = max 0
        (Finset.univ.sup' Finset.univ_nonempty (fun s ↦ pt.arrival s i) - ws[b].snd) ∧
      pt.muUnder i = max 0
        (ws[b].fst - Finset.univ.inf' Finset.univ_nonempty (fun s ↦ pt.arrival s i)) ∧
      ∀ (b' : ℕ) (hb' : b' < ws.length),
        discreteWindowViolation ws[b] (fun s ↦ pt.arrival s i) ≤
          discreteWindowViolation ws[b'] (fun s ↦ pt.arrival s i)) ∧
  pt.delta = max (maxContViolation P pt.arrival)
    (∑ i ∈ discreteCustomers P, (pt.muBar i + pt.muUnder i))

private noncomputable def bestDiscFin [Nonempty S] (ws : List (NonemptyInterval ℝ))
    (hne : ws ≠ []) (f : S → ℝ) : Fin ws.length :=
  have : Nonempty (Fin ws.length) := ⟨⟨0, List.length_pos_of_ne_nil hne⟩⟩
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun b : Fin ws.length ↦ discreteWindowViolation ws[b.1] f).choose

private theorem bestDiscFin_spec [Nonempty S] (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
    (f : S → ℝ) :
    have : Nonempty (Fin ws.length) := ⟨⟨0, List.length_pos_of_ne_nil hne⟩⟩
    discreteWindowViolation ws[(bestDiscFin ws hne f).1] f =
      Finset.univ.inf' Finset.univ_nonempty
        fun b : Fin ws.length ↦ discreteWindowViolation ws[b.1] f := by
  have : Nonempty (Fin ws.length) := ⟨⟨0, List.length_pos_of_ne_nil hne⟩⟩
  exact (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun b : Fin ws.length ↦ discreteWindowViolation ws[b.1] f).choose_spec.2.symm

private noncomputable def tightSeparationPoint [Fintype C] [Nonempty S] (P : TwavrpProblem C S)
    (R : S → List (List C)) (τ : C → NonemptyInterval ℝ) (a : S → C → ℝ)
    (ha : ∀ s : S, a s ∈ arrivalTimeSet (P.scenarios s) (R s) τ) : SeparationPoint P R τ where
  delta := separationObj P a
  delta_nonneg := le_trans (maxContViolation_nonneg P a) (le_max_left _ _)
  arrival := a
  arrival_mem := ha
  zBin := fun i b ↦ match P.windows i with
    | .continuous _ _ _ _ => 0
    | .discrete ws hne _ _ => if b = (bestDiscFin ws hne (fun s ↦ a s i)).1 then 1 else 0
  muBar := fun i ↦ match P.windows i with
    | .continuous _ _ _ _ => 0
    | .discrete ws hne _ _ => max 0 (Finset.univ.sup' Finset.univ_nonempty (fun s ↦ a s i) -
        ws[(bestDiscFin ws hne (fun s ↦ a s i)).1].snd)
  muUnder := fun i ↦ match P.windows i with
    | .continuous _ _ _ _ => 0
    | .discrete ws hne _ _ => max 0 (ws[(bestDiscFin ws hne (fun s ↦ a s i)).1].fst -
        Finset.univ.inf' Finset.univ_nonempty (fun s ↦ a s i))
  muBar_nonneg := fun i _ ↦ by cases P.windows i <;> simp
  muUnder_nonneg := fun i _ ↦ by cases P.windows i <;> simp
  zBin_binary := fun i ws hne hf hs hwin b _ ↦ by
    simp only [hwin]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  zBin_sum_eq_one := fun i ws hne hf hs hwin ↦ by
    simp only [hwin]; rw [Finset.sum_ite_eq']
    exact ite_eq_left_iff.mpr fun hnot ↦
      (hnot (Finset.mem_range.mpr (bestDiscFin ws hne (fun s ↦ a s i)).2)).elim
  muBar_ge := fun i ws hne hf hs hwin s b _ hzb ↦ by
    simp only [hwin] at hzb ⊢
    split_ifs at hzb with hbeq
    · subst hbeq
      exact le_trans (sub_le_sub_right (Finset.le_sup' (fun s' ↦ a s' i) (Finset.mem_univ s)) _)
        (le_max_right 0 _)
    · norm_num at hzb
  muUnder_ge := fun i ws hne hf hs hwin s b _ hzb ↦ by
    simp only [hwin] at hzb ⊢
    split_ifs at hzb with hbeq
    · subst hbeq
      exact le_trans (sub_le_sub_left (Finset.inf'_le (fun s' ↦ a s' i) (Finset.mem_univ s)) _)
        (le_max_right 0 _)
    · norm_num at hzb
  delta_ge_cont := fun i exog w hw hle hwin s₁ s₂ ↦ by
    have hi : i ∈ continuousCustomers P :=
      (mem_continuousCustomers_iff P i).mpr (by rw [hwin]; trivial)
    have h1 : a s₁ i - a s₂ i - w ≤ customerContViolation P a i := by
      unfold customerContViolation; simp only [hwin]
      have hs₁ := Finset.le_sup' (fun s ↦ a s i) (Finset.mem_univ s₁)
      have hs₂ := Finset.inf'_le (fun s ↦ a s i) (Finset.mem_univ s₂)
      exact le_trans (by linarith) (le_max_right 0 _)
    have h2 : customerContViolation P a i ≤ maxContViolation P a := by
      unfold maxContViolation
      exact le_trans (Finset.le_sup' _ hi)
        (le_of_eq (dite_eq_left_iff.mpr fun hne ↦ (hne ⟨i, hi⟩).elim).symm)
    exact le_trans (le_trans h1 h2) (le_max_left _ _)
  delta_ge_disc := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) (le_max_right _ _)
    cases hwin : P.windows i with
    | continuous _ _ _ _ => simp [customerMinDiscViolation, hwin]
    | discrete ws hne _ _ =>
      unfold customerMinDiscViolation; simp only [hwin]
      exact bestDiscFin_spec ws hne (fun s ↦ a s i)

private theorem tightSeparationPoint_disc_sum [Fintype C] [Nonempty S] (P : TwavrpProblem C S)
    (R : S → List (List C)) (τ : C → NonemptyInterval ℝ) (a : S → C → ℝ)
    (ha : ∀ s : S, a s ∈ arrivalTimeSet (P.scenarios s) (R s) τ) :
    ∑ i ∈ discreteCustomers P,
      ((tightSeparationPoint P R τ a ha).muBar i + (tightSeparationPoint P R τ a ha).muUnder i) =
      ∑ i ∈ discreteCustomers P, customerMinDiscViolation P a i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hwin : P.windows i with
  | continuous _ _ _ _ => simp [tightSeparationPoint, customerMinDiscViolation, hwin]
  | discrete ws hne _ _ =>
    unfold customerMinDiscViolation
    simp only [tightSeparationPoint, hwin]
    exact bestDiscFin_spec ws hne (fun s ↦ a s i)

/-- Attainment of a tight optimal separation point: whenever every scenario route set is feasible
for `τ`, the separation MILP attains its infimum at a `SeparationPoint` satisfying
`IsTightOptimal`. -/
theorem exists_tightOptimal_separationPoint [Fintype C] [Nonempty S] (P : TwavrpProblem C S)
    (R : S → List (List C)) (τ : C → NonemptyInterval ℝ)
    (hR : ∀ s : S, R s ∈ feasibleRouteSets (P.scenarios s) τ) :
    ∃ pt : SeparationPoint P R τ, IsTightOptimal pt := by
  let K : Set (S → C → ℝ) :=
    Set.pi Set.univ fun s : S ↦ arrivalTimeSet (P.scenarios s) (R s) τ
  have hK_comp : IsCompact K :=
    isCompact_univ_pi fun s ↦ isCompact_arrivalTimeSet (P.scenarios s) (R s) τ
  have hK_ne : K.Nonempty := by
    choose a₀ ha₀ using fun s : S ↦ (mem_feasibleRouteSets_iff.mp (hR s)).2
    exact ⟨a₀, fun s _ ↦ ha₀ s⟩
  obtain ⟨aOpt, haOptK, hmin⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_separationObj P).continuousOn
  have haOpt : ∀ s : S, aOpt s ∈ arrivalTimeSet (P.scenarios s) (R s) τ :=
    fun s ↦ haOptK s trivial
  let pt := tightSeparationPoint P R τ aOpt haOpt
  refine ⟨pt, ?_, ?_, ?_⟩
  · refine le_antisymm (le_csInf ⟨pt.delta, pt, rfl⟩ ?_) (separationOptVal_le_of_point pt)
    rintro _ ⟨pt', rfl⟩
    exact le_trans (hmin fun s _ ↦ pt'.arrival_mem s) (separationObj_le_delta pt')
  · intro i ws hne hf hs hwin b _ hzb
    have hzb' : (if b = (bestDiscFin ws hne (fun s ↦ aOpt s i)).1 then (1 : ℝ) else 0) = 1 := by
      simpa only [pt, tightSeparationPoint, hwin] using hzb
    split_ifs at hzb' with hbeq
    · subst hbeq
      refine ⟨by simp only [pt, tightSeparationPoint, hwin],
        by simp only [pt, tightSeparationPoint, hwin], fun b' hb' ↦ ?_⟩
      have : Nonempty (Fin ws.length) := ⟨⟨0, List.length_pos_of_ne_nil hne⟩⟩
      rw [show pt.arrival = aOpt from rfl, bestDiscFin_spec ws hne (fun s ↦ aOpt s i)]
      exact Finset.inf'_le (fun j : Fin ws.length ↦
        discreteWindowViolation ws[j.1] (fun s ↦ aOpt s i)) (Finset.mem_univ ⟨b', hb'⟩)
    · norm_num at hzb'
  · change separationObj P aOpt =
      max (maxContViolation P aOpt) (∑ i ∈ discreteCustomers P, (pt.muBar i + pt.muUnder i))
    rw [tightSeparationPoint_disc_sum P R τ aOpt haOpt]
    rfl

/-! ### Exact Separation, Monotonicity, and Uniform Positive Gap -/

private theorem satisfiesTimeWindowDisjunctions_of_delta_le_zero [Fintype C]
    {P : TwavrpProblem C S} {R : S → List (List C)} {τ : C → NonemptyInterval ℝ}
    (pt : SeparationPoint P R τ) (hδ : pt.delta ≤ 0) :
    SatisfiesTimeWindowDisjunctions P pt.arrival := by
  have hδ0 : pt.delta = 0 := le_antisymm hδ pt.delta_nonneg
  refine ⟨?_, ?_⟩
  · rw [satisfiesContinuousDisjunctions_iff_diff_le]
    intro i exog w hw hle hwin s₁ s₂
    linarith [pt.delta_ge_cont i exog w hw hle hwin s₁ s₂]
  · intro i ws hne hf hs hwin
    have hi : i ∈ discreteCustomers P := (mem_discreteCustomers_iff P i).mpr (by rw [hwin]; trivial)
    have hnonneg : ∀ j ∈ discreteCustomers P, 0 ≤ pt.muBar j + pt.muUnder j := fun j hj ↦
      add_nonneg (pt.muBar_nonneg j ((mem_discreteCustomers_iff P j).mp hj))
        (pt.muUnder_nonneg j ((mem_discreteCustomers_iff P j).mp hj))
    have hsum0 : ∑ j ∈ discreteCustomers P, (pt.muBar j + pt.muUnder j) = 0 :=
      le_antisymm (hδ0 ▸ pt.delta_ge_disc) (Finset.sum_nonneg hnonneg)
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i hi
    have hdisc_i := (mem_discreteCustomers_iff P i).mp hi
    have hbar0 : pt.muBar i = 0 :=
      le_antisymm (by linarith [pt.muUnder_nonneg i hdisc_i]) (pt.muBar_nonneg i hdisc_i)
    have hunder0 : pt.muUnder i = 0 := by linarith
    obtain ⟨k, ⟨hk, hzk⟩, _⟩ := pt.existsUnique_zBin_eq_one hwin
    refine discrete_disj_of_mem_candidate hf hs hk fun s ↦ NonemptyInterval.mem_def.mpr
      ⟨by linarith [pt.muUnder_ge i ws hne hf hs hwin s k hk hzk],
       by linarith [pt.muBar_ge i ws hne hf hs hwin s k hk hzk]⟩

/-- If a separation point at a tightened node `τ ≤ [e, ℓ]` achieves `δ ≤ 0`, then
`assignedTimeWindow P pt.arrival` yields a feasible TWAVRP solution for `R`. -/
theorem assignedTimeWindow_feasible_of_separationPoint_delta_le_zero [Fintype C] [Nonempty S]
    {P : TwavrpProblem C S} {R : S → List (List C)} {τ : C → NonemptyInterval ℝ}
    (hτ : τ ≤ P.exogWindows) (hR : ∀ s : S, IsRouteSetFor (P.scenarios s) (R s))
    (pt : SeparationPoint P R τ) (hδ : pt.delta ≤ 0) :
    P.IsFeasibleSolution (assignedTimeWindow P pt.arrival) R := by
  obtain ⟨hfeas, ha'⟩ := assignedTimeWindow_feasible_of_disjunctions_local hτ pt.arrival_mem
    (satisfiesTimeWindowDisjunctions_of_delta_le_zero pt hδ)
  exact (P.isFeasibleSolution_iff _ _).mpr
    ⟨hfeas, fun s ↦ mem_feasibleRouteSets_iff.mpr ⟨hR s, pt.arrival s, ha' s⟩⟩

/-- Exact separation equivalence at any tightened node `τ ≤ [e, ℓ]`: the separation MILP optimum
is non-positive if and only if there exist scenario arrival-time vectors in `X(R_s, τ; θ_s)`
satisfying all continuous and discrete time-window disjunctions. -/
theorem separationOptVal_le_zero_iff [Fintype C] (P : TwavrpProblem C S) (R : S → List (List C))
    (τ : C → NonemptyInterval ℝ) (hτ : τ ≤ P.exogWindows)
    (hR : ∀ s : S, R s ∈ feasibleRouteSets (P.scenarios s) τ) :
    separationOptVal P R τ ≤ 0 ↔
      ∃ a : S → C → ℝ,
        (∀ s : S, a s ∈ arrivalTimeSet (P.scenarios s) (R s) τ) ∧
        SatisfiesTimeWindowDisjunctions P a := by
  have : Nonempty S := P.nonempty_scenarios
  constructor
  · intro hle
    obtain ⟨pt, hopt⟩ := exists_tightOptimal_separationPoint P R τ hR
    exact ⟨pt.arrival, pt.arrival_mem,
      satisfiesTimeWindowDisjunctions_of_delta_le_zero pt (hopt.1.trans_le hle)⟩
  · rintro ⟨a, ha, hdisj⟩
    let pt := tightSeparationPoint P R τ a ha
    refine le_trans (separationOptVal_le_of_point pt) ?_
    change separationObj P a ≤ 0
    refine max_le ?_ ?_
    · unfold maxContViolation
      split_ifs with h
      · refine Finset.sup'_le h _ fun i _ ↦ ?_
        unfold customerContViolation
        cases hwin : P.windows i with
        | continuous exog w hw hle =>
          obtain ⟨s₁, _, hs₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s ↦ a s i)
          obtain ⟨s₂, _, hs₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun s ↦ a s i)
          have hdiff :=
            (satisfiesContinuousDisjunctions_iff_diff_le P a).mp hdisj.1 i exog w hw hle hwin s₁ s₂
          exact max_le le_rfl (by linarith)
        | discrete _ _ _ _ => exact le_rfl
      · exact le_rfl
    · refine Finset.sum_nonpos fun i _ ↦ ?_
      unfold customerMinDiscViolation
      cases hwin : P.windows i with
      | continuous _ _ _ _ => exact le_rfl
      | discrete ws hne hf hs =>
        have ha_exog : ∀ s : S, a s i ∈ P.exogWindows i := fun s ↦
          NonemptyInterval.coe_subset_coe.mpr (hτ i) ((mem_arrivalTimeSet_iff.mp (ha s)).2.1 i)
        have hmem_b := mem_assignedDiscreteWindow_of_exog hwin ha_exog hdisj.2
        have hzero : discreteWindowViolation
            (ws[assignedDiscreteIndex ws (fun s ↦ a s i)]'(assignedDiscreteIndex_lt hne _))
            (fun s ↦ a s i) = 0 := (discreteWindowViolation_eq_zero_iff _ _).mpr hmem_b
        have : Nonempty (Fin ws.length) := ⟨⟨0, List.length_pos_of_ne_nil hne⟩⟩
        exact le_trans (Finset.inf'_le
          (fun b : Fin ws.length ↦ discreteWindowViolation ws[b.1] (fun s ↦ a s i))
          (Finset.mem_univ ⟨assignedDiscreteIndex ws (fun s ↦ a s i),
            assignedDiscreteIndex_lt hne _⟩)) (le_of_eq hzero)

/-- At the root exogenous windows `τ = [e, ℓ]`, the separation MILP optimum is non-positive if and
only if there exists a feasible endogenous time window assignment making `(τ', R)` a feasible
TWAVRP solution. -/
theorem separationOptVal_exog_le_zero_iff_exists_feasibleSolution [Fintype C]
    (P : TwavrpProblem C S) (R : S → List (List C))
    (hR : ∀ s : S, R s ∈ feasibleRouteSets (P.scenarios s) P.exogWindows) :
    separationOptVal P R P.exogWindows ≤ 0 ↔
      ∃ τ' : C → NonemptyInterval ℝ, P.IsFeasibleSolution τ' R := by
  have : Nonempty S := P.nonempty_scenarios
  rw [separationOptVal_le_zero_iff P R P.exogWindows le_rfl hR]
  exact ⟨fun ⟨a, ha, hdisj⟩ ↦ ⟨assignedTimeWindow P a,
      (assignedTimeWindow_feasible_of_disjunctions ha
        (fun s ↦ (mem_feasibleRouteSets_iff.mp (hR s)).1) hdisj).2.2⟩,
    fun ⟨_, hsol⟩ ↦ satisfiesTimeWindowDisjunctions_of_feasible hsol⟩

/-- Monotonicity of the separation MILP optimal value: widening the node time windows from `τ₁` to
`τ₂` can only decrease `separationOptVal`. -/
theorem separationOptVal_anti_tau [Fintype C] (P : TwavrpProblem C S) (R : S → List (List C))
    {τ₁ τ₂ : C → NonemptyInterval ℝ} (hτ : τ₁ ≤ τ₂)
    (hR : ∀ s : S, R s ∈ feasibleRouteSets (P.scenarios s) τ₁) :
    separationOptVal P R τ₂ ≤ separationOptVal P R τ₁ := by
  have : Nonempty S := P.nonempty_scenarios
  obtain ⟨pt₁, _⟩ := exists_tightOptimal_separationPoint P R τ₁ hR
  refine csInf_le_csInf ⟨0, fun _ ⟨pt, h⟩ ↦ h ▸ pt.delta_nonneg⟩ ⟨pt₁.delta, pt₁, rfl⟩ ?_
  rintro d ⟨pt, rfl⟩
  exact ⟨pt.liftOfLe hτ, rfl⟩

/-- Uniform positive violation gap: there exists `δ_min > 0` bounding below every strictly positive
root separation optimal value across all exogenously feasible scenario route-set families. -/
theorem exists_pos_min_separationOptVal [Fintype C] (P : TwavrpProblem C S) :
    ∃ δ_min : ℝ, 0 < δ_min ∧
      ∀ R : S → List (List C),
        (∀ s : S, R s ∈ feasibleRouteSets (P.scenarios s) P.exogWindows) →
        0 < separationOptVal P R P.exogWindows →
        δ_min ≤ separationOptVal P R P.exogWindows := by
  let F : Set (S → List (List C)) :=
    { R | ∀ s : S, R s ∈ feasibleRouteSets (P.scenarios s) P.exogWindows }
  have hF_fin : F.Finite :=
    Set.Finite.pi' fun s ↦ finite_feasibleRouteSets (P.scenarios s) P.exogWindows
  let D : Set ℝ :=
    (fun R ↦ separationOptVal P R P.exogWindows) ''
      { R ∈ F | 0 < separationOptVal P R P.exogWindows }
  have hD_fin : D.Finite := (hF_fin.subset (Set.sep_subset F _)).image _
  by_cases hD_ne : D.Nonempty
  · let s := hD_fin.toFinset
    have hs : s.Nonempty := hD_fin.toFinset_nonempty.mpr hD_ne
    refine ⟨s.min' hs, ?_, fun R hR hpos ↦
      Finset.min'_le s _ (hD_fin.mem_toFinset.mpr ⟨R, ⟨hR, hpos⟩, rfl⟩)⟩
    rcases hD_fin.mem_toFinset.mp (Finset.min'_mem s hs) with ⟨_, ⟨_, hpos⟩, hEq⟩
    exact hEq ▸ hpos
  · exact ⟨1, zero_lt_one, fun R hR hpos ↦
      (hD_ne ⟨separationOptVal P R P.exogWindows, R, ⟨hR, hpos⟩, rfl⟩).elim⟩

/-- In a tight optimal separation point where `δ` strictly exceeds the discrete violation sum, some
continuous customer attains `δ = max_s a_{si} - min_s a_{si} - w_i`. -/
theorem IsTightOptimal.exists_cont_attaining_delta [Fintype C] [Nonempty S]
    {P : TwavrpProblem C S} {R : S → List (List C)} {τ : C → NonemptyInterval ℝ}
    {pt : SeparationPoint P R τ} (hopt : IsTightOptimal pt)
    (hgt : ∑ i ∈ discreteCustomers P, (pt.muBar i + pt.muUnder i) < pt.delta) :
    ∃ (i : C) (exog : NonemptyInterval ℝ) (w : ℝ) (hw : 0 ≤ w) (hle : w ≤ exog.length),
      P.windows i = .continuous exog w hw hle ∧
      pt.delta = Finset.univ.sup' Finset.univ_nonempty (fun s ↦ pt.arrival s i) -
        Finset.univ.inf' Finset.univ_nonempty (fun s ↦ pt.arrival s i) - w := by
  have hdisc_nonneg : 0 ≤ ∑ i ∈ discreteCustomers P, (pt.muBar i + pt.muUnder i) :=
    Finset.sum_nonneg fun i hi ↦
      add_nonneg (pt.muBar_nonneg i ((mem_discreteCustomers_iff P i).mp hi))
        (pt.muUnder_nonneg i ((mem_discreteCustomers_iff P i).mp hi))
  have hδ_pos : 0 < pt.delta := lt_of_le_of_lt hdisc_nonneg hgt
  have hδ_eq : pt.delta = maxContViolation P pt.arrival := by
    by_contra hne_max
    have hlt : maxContViolation P pt.arrival <
        ∑ i ∈ discreteCustomers P, (pt.muBar i + pt.muUnder i) := by
      by_contra hge
      exact hne_max (by rw [hopt.2.2, max_eq_left (le_of_not_gt hge)])
    have : pt.delta = ∑ i ∈ discreteCustomers P, (pt.muBar i + pt.muUnder i) := by
      rw [hopt.2.2, max_eq_right hlt.le]
    linarith
  have hne : (continuousCustomers P).Nonempty := by
    by_contra hemp
    have h0 : maxContViolation P pt.arrival = 0 := by
      unfold maxContViolation
      exact dite_eq_right_iff.mpr fun h ↦ (hemp h).elim
    linarith
  have hmax_eq : pt.delta =
      (continuousCustomers P).sup' hne (fun i ↦ customerContViolation P pt.arrival i) := by
    rw [hδ_eq]; unfold maxContViolation
    exact dite_eq_left hne
  obtain ⟨i, hi, hi_eq⟩ :=
    Finset.exists_mem_eq_sup' hne (fun i ↦ customerContViolation P pt.arrival i)
  have hcont_i := (mem_continuousCustomers_iff P i).mp hi
  cases hwin : P.windows i with
  | continuous exog w hw hle =>
    refine ⟨i, exog, w, hw, hle, hwin, ?_⟩
    have hcv : pt.delta = max 0
        (Finset.univ.sup' Finset.univ_nonempty (fun s ↦ pt.arrival s i) -
          Finset.univ.inf' Finset.univ_nonempty (fun s ↦ pt.arrival s i) - w) := by
      rw [hmax_eq, hi_eq]; unfold customerContViolation; simp only [hwin]
    have hpos_arg : 0 < Finset.univ.sup' Finset.univ_nonempty (fun s ↦ pt.arrival s i) -
        Finset.univ.inf' Finset.univ_nonempty (fun s ↦ pt.arrival s i) - w := by
      by_contra hle0
      have : pt.delta = 0 := by rw [hcv, max_eq_left (le_of_not_gt hle0)]
      linarith
    rw [hcv, max_eq_right hpos_arg.le]
  | discrete ws hne_ws hf hs =>
    rw [hwin] at hcont_i
    exact (TimeWindowSet.not_isContinuous_discrete ws hne_ws hf hs hcont_i).elim

/-- In a separation point with `0 < δ ≤ ∑_{i ∈ V_disc} (μ̄_i + μ̲_i)`, there exists a discrete
customer maximizing `μ̄_i + μ̲_i` with strictly positive violation. -/
theorem SeparationPoint.exists_disc_max_pos_violation [Fintype C] {P : TwavrpProblem C S}
    {R : S → List (List C)} {τ : C → NonemptyInterval ℝ} (pt : SeparationPoint P R τ)
    (hδ_pos : 0 < pt.delta)
    (hle : pt.delta ≤ ∑ i ∈ discreteCustomers P, (pt.muBar i + pt.muUnder i)) :
    ∃ i ∈ discreteCustomers P,
      0 < pt.muBar i + pt.muUnder i ∧
      ∀ j ∈ discreteCustomers P, pt.muBar j + pt.muUnder j ≤ pt.muBar i + pt.muUnder i := by
  have hsum_pos : 0 < ∑ i ∈ discreteCustomers P, (pt.muBar i + pt.muUnder i) :=
    lt_of_lt_of_le hδ_pos hle
  have hne : (discreteCustomers P).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_pos
    exact lt_irrefl 0 hsum_pos
  obtain ⟨i, hi, hi_eq⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ pt.muBar j + pt.muUnder j)
  refine ⟨i, hi, ?_, fun j hj ↦ ?_⟩
  · by_contra hle0
    have hnonpos : ∑ j ∈ discreteCustomers P, (pt.muBar j + pt.muUnder j) ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ le_trans
        (by rw [← hi_eq]; exact Finset.le_sup' (f := fun k ↦ pt.muBar k + pt.muUnder k) hj)
        (le_of_not_gt hle0)
    linarith
  · rw [← hi_eq]
    exact Finset.le_sup' (f := fun k ↦ pt.muBar k + pt.muUnder k) hj

end Separation

end Papers.arxiv_1806_03220
