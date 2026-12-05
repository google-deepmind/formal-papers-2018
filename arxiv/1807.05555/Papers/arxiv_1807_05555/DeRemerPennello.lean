module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola Quaglia, "Briefly on Bottom-up",
   arXiv:1807.05555, https://arxiv.org/abs/1807.05555. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.DFS.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Tauto

/-!
# DeRemer–Pennello SCC-Based Transitive-Closure Traversal (Algorithm 6)

This module formalizes Algorithm 6 (`alg:traverse_DeRemer`, `main.tex` lines 1499–1562) of Paola
Quaglia, *Briefly on Bottom-up* (`arXiv:1807.05555`), an adaptation of DeRemer–Pennello's
`Digraph` algorithm (`DeRemerP82`), Tarjan's SCC traversal (`Tarjan72`), and Eve–Kurki-Suonio's
transitive-closure computation (`EveK77`).

It reuses `Cslib.Algorithms.Lean.DFS.Edge` and `Cslib.Algorithms.Lean.DFS.StronglyConnected` from
`CslibFrontier.Algorithms.Lean.DFS.Basic`.

## Main definitions

* `Papers.arxiv_1807_05555.DPState`: runtime state `(stack, scc, val)` of Algorithm 6, with
  `scc : V → WithTop ℕ` (`0` unvisited, `↑d` on-stack depth, `⊤` finished / `∞`).
* `Papers.arxiv_1807_05555.popSCC`: the `repeat ... until pop(S) = x` SCC-finalization loop.
* `Papers.arxiv_1807_05555.dpSearchAux`, `traverseDeRemer`: exact implementation of Algorithm 6.
* `Papers.arxiv_1807_05555.reachInit`: semantic least fixed point `⋃_{x →* y} init(y)`.

## Main results

* `Papers.arxiv_1807_05555.traverseDeRemer_val_eq_reachInit`: for every vertex `x` of a closed
  finite dependency graph `DG`, `(traverseDeRemer vs adj init).val x = reachInit vs adj init x`.
* `Papers.arxiv_1807_05555.traverseDeRemer_eq_leastSolution`: `traverseDeRemer` computes the
  unique least solution of the dependency-graph set equations.
* `Papers.arxiv_1807_05555.traverseDeRemer_val_eq_of_stronglyConnected`: vertices in the same
  strongly connected component receive identical values.
-/

public section

namespace Papers.arxiv_1807_05555

open Cslib.Algorithms.Lean.DFS

section Definitions

variable {V α : Type*}

/-- Closedness of a finite vertex list `vs` under the adjacency relation `adj`. -/
def ClosedAdj (vs : List V) (adj : V → List V) : Prop :=
  ∀ u ∈ vs, ∀ v ∈ adj u, v ∈ vs

/-- Unfolding characterization of `ClosedAdj`. -/
theorem closedAdj_iff {vs : List V} {adj : V → List V} :
    ClosedAdj vs adj ↔ ∀ u ∈ vs, ∀ v ∈ adj u, v ∈ vs :=
  Iff.rfl

/-- Runtime state of Algorithm 6 (`alg:traverse_DeRemer`): the Tarjan stack `S`, the SCC index
map `scc : V → WithTop ℕ` (`0` = unvisited, `↑d` = stack depth, `⊤` = `∞`), and the accumulated
lookahead value map `val : V → Finset α`. -/
@[ext]
structure DPState (V α : Type*) where
  /-- Current stack `S` (head is top of stack). -/
  stack : List V
  /-- SCC index: `0` unvisited, `↑d` (`d ≥ 1`) active/on-stack, `⊤` (`∞`) completed. -/
  scc : V → WithTop ℕ
  /-- Accumulated value set for each vertex. -/
  val : V → Finset α

/-- Pop vertices off the stack down to `x` (inclusive), marking each finished (`scc ← ∞`) and
assigning `val ← vx` (Algorithm 6, `main.tex` lines 1551–1555). -/
@[expose] def popSCC [DecidableEq V] (x : V) (vx : Finset α) :
    List V → (V → WithTop ℕ) → (V → Finset α) → DPState V α
  | [], scc, val => ⟨[], scc, val⟩
  | y :: ys, scc, val =>
    let scc' := Function.update scc y ⊤
    let val' := Function.update val y vx
    if y = x then ⟨ys, scc', val'⟩
    else popSCC x vx ys scc' val'

/-- Recursive `search(x)` procedure of Algorithm 6 (`main.tex` lines 1521–1557), structurally
indexed by fuel `k` (instantiated with `vs.length`, which is never exhausted). -/
@[expose] def dpSearchAux [DecidableEq V] [DecidableEq α] (adj : V → List V) (init : V → Finset α) :
    ℕ → V → DPState V α → DPState V α
  | 0, _, st => st
  | k + 1, x, st =>
    let stack₁ := x :: st.stack
    let depth : WithTop ℕ := (stack₁.length : ℕ)
    let st₁ : DPState V α :=
      ⟨stack₁, Function.update st.scc x depth, Function.update st.val x (init x)⟩
    let st₂ := (adj x).foldl (fun s y ↦
      let s' := if s.scc y = 0 then dpSearchAux adj init k y s else s
      ⟨s'.stack,
        Function.update s'.scc x (min (s'.scc x) (s'.scc y)),
        Function.update s'.val x (s'.val x ∪ s'.val y)⟩) st₁
    if st₂.scc x = depth then
      popSCC x (st₂.val x) st₂.stack st₂.scc st₂.val
    else
      st₂

/-- Top-level Algorithm 6 (`alg:traverse_DeRemer`, `main.tex` lines 1501–1514): initialize `scc`
to `0` and run `search(x)` on each unvisited vertex of the dependency graph `DG`. -/
@[expose] def traverseDeRemer [DecidableEq V] [DecidableEq α]
    (vs : List V) (adj : V → List V) (init : V → Finset α) : DPState V α :=
  vs.foldl
    (fun st x ↦ if st.scc x = 0 then dpSearchAux adj init vs.length x st else st)
    ⟨[], fun _ ↦ 0, fun _ ↦ ∅⟩

/-- Semantic least-fixed-point value of vertex `x`: the union of `init y` over all `y ∈ vs`
reachable from `x` in `adj`. -/
noncomputable def reachInit [DecidableEq α] (vs : List V) (adj : V → List V)
    (init : V → Finset α) (x : V) : Finset α := by
  classical
  exact (vs.toFinset.filter (fun y ↦ Relation.ReflTransGen (Edge adj) x y)).biUnion init

/-- A function `f : V → Finset α` is a solution (pre-fixed point) of the dependency-graph
equation system `(vs, adj, init)` if `init x ⊆ f x` and `f y ⊆ f x` along every edge `x → y`. -/
def IsGraphSolution (vs : List V) (adj : V → List V) (init : V → Finset α)
    (f : V → Finset α) : Prop :=
  ∀ x ∈ vs, init x ⊆ f x ∧ ∀ y ∈ adj x, f y ⊆ f x

/-- Unfolding characterization of `IsGraphSolution`. -/
theorem isGraphSolution_iff {vs : List V} {adj : V → List V} {init : V → Finset α}
    {f : V → Finset α} :
    IsGraphSolution vs adj init f ↔
      ∀ x ∈ vs, init x ⊆ f x ∧ ∀ y ∈ adj x, f y ⊆ f x :=
  Iff.rfl

end Definitions

/-! ### Properties of `reachInit` and least solutions -/

section ReachInit

variable {V α : Type*} [DecidableEq α]

theorem mem_reachInit_iff {vs : List V} {adj : V → List V} {init : V → Finset α}
    {x : V} {a : α} :
    a ∈ reachInit vs adj init x ↔
      ∃ y ∈ vs, Relation.ReflTransGen (Edge adj) x y ∧ a ∈ init y := by
  classical
  simp [reachInit, and_assoc]

theorem init_subset_reachInit {vs : List V} {adj : V → List V} {init : V → Finset α}
    {x : V} (hx : x ∈ vs) :
    init x ⊆ reachInit vs adj init x := by
  intro a ha
  exact mem_reachInit_iff.mpr ⟨x, hx, .refl, ha⟩

theorem reachInit_mono_of_reach {vs : List V} {adj : V → List V} {init : V → Finset α}
    {x y : V} (hxy : Relation.ReflTransGen (Edge adj) x y) :
    reachInit vs adj init y ⊆ reachInit vs adj init x := by
  intro a ha
  rcases mem_reachInit_iff.mp ha with ⟨z, hz, hyz, haz⟩
  exact mem_reachInit_iff.mpr ⟨z, hz, hxy.trans hyz, haz⟩

theorem reachInit_mono_of_edge {vs : List V} {adj : V → List V} {init : V → Finset α}
    {x y : V} (hxy : Edge adj x y) :
    reachInit vs adj init y ⊆ reachInit vs adj init x :=
  reachInit_mono_of_reach (Relation.ReflTransGen.single hxy)

theorem reachInit_eq_of_stronglyConnected {vs : List V} {adj : V → List V} {init : V → Finset α}
    {x y : V} (hxy : StronglyConnected adj x y) :
    reachInit vs adj init x = reachInit vs adj init y :=
  Finset.Subset.antisymm (reachInit_mono_of_reach hxy.2) (reachInit_mono_of_reach hxy.1)

theorem reachInit_isGraphSolution (vs : List V) (adj : V → List V) (init : V → Finset α) :
    IsGraphSolution vs adj init (reachInit vs adj init) := by
  intro x hx
  exact ⟨init_subset_reachInit hx, fun y hy ↦ reachInit_mono_of_edge hy⟩

theorem reachInit_le_of_isGraphSolution {vs : List V} {adj : V → List V} {init : V → Finset α}
    (hclosed : ClosedAdj vs adj) {f : V → Finset α} (hf : IsGraphSolution vs adj init f)
    {x : V} (hx : x ∈ vs) :
    reachInit vs adj init x ⊆ f x := by
  intro a ha
  rcases mem_reachInit_iff.mp ha with ⟨y, _, hxy, hay⟩
  clear ha
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hf y hx).1 hay
  | head hstep _ ih =>
    have hmid : _ ∈ vs := hclosed _ hx _ hstep
    exact (hf _ hx).2 _ hstep (ih hmid)

end ReachInit

/-! ### Correctness proof of Algorithm 6 (`traverseDeRemer`) -/

section Correctness

variable {V α : Type*} [DecidableEq V] [DecidableEq α]

/-- 1-based depth from the bottom of `stack` (`0` if absent, `stack.length` at the top). -/
private def stackDepth : List V → V → ℕ
  | [], _ => 0
  | y :: ys, v => if v = y then ys.length + 1 else stackDepth ys v

private theorem stackDepth_eq_zero_of_not_mem :
    ∀ {s : List V} {v : V}, v ∉ s → stackDepth s v = 0
  | [], _, _ => rfl
  | y :: ys, v, h => by
    simp only [List.mem_cons, not_or] at h
    simp [stackDepth, h.1, stackDepth_eq_zero_of_not_mem h.2]

private theorem stackDepth_pos_of_mem :
    ∀ {s : List V} {v : V}, v ∈ s → 1 ≤ stackDepth s v
  | [], _, h => by cases h
  | y :: ys, v, h => by
    simp only [stackDepth]
    split_ifs
    · omega
    · rcases List.mem_cons.mp h with rfl | hys
      · contradiction
      · exact stackDepth_pos_of_mem hys

private theorem stackDepth_le_length :
    ∀ {s : List V} {v : V}, stackDepth s v ≤ s.length
  | [], _ => by simp [stackDepth]
  | y :: ys, v => by
    simp only [stackDepth, List.length_cons]
    split_ifs
    · exact le_rfl
    · exact Nat.le_succ_of_le stackDepth_le_length

private theorem stackDepth_append_of_mem {pre suf : List V} {v : V}
    (hnd : (pre ++ suf).Nodup) (hv : v ∈ suf) :
    stackDepth (pre ++ suf) v = stackDepth suf v := by
  induction pre with
  | nil => rfl
  | cons y ys ih =>
    rw [List.cons_append] at hnd ⊢
    rw [List.nodup_cons] at hnd
    have hne : v ≠ y := fun h ↦ hnd.1 (by subst h; exact List.mem_append_right _ hv)
    simp [stackDepth, hne, ih hnd.2]

private theorem stackDepth_gt_of_mem_prefix {pre suf : List V} {v : V}
    (hv : v ∈ pre) :
    suf.length < stackDepth (pre ++ suf) v := by
  induction pre with
  | nil => cases hv
  | cons y ys ih =>
    rw [List.cons_append]
    simp only [stackDepth]
    split_ifs with h
    · rw [List.length_append]; omega
    · rcases List.mem_cons.mp hv with rfl | hys
      · contradiction
      · exact ih hys

private theorem stackDepth_inj {s : List V} (hnd : s.Nodup) {u v : V}
    (hu : u ∈ s) (hv : v ∈ s) (heq : stackDepth s u = stackDepth s v) : u = v := by
  induction s with
  | nil => cases hu
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    simp only [stackDepth] at heq
    split_ifs at heq with h1 h2
    · exact h1.trans h2.symm
    · rcases List.mem_cons.mp hv with rfl | hv'
      · contradiction
      · have hle : stackDepth ys v ≤ ys.length := stackDepth_le_length
        omega
    · rcases List.mem_cons.mp hu with rfl | hu'
      · contradiction
      · have hle : stackDepth ys u ≤ ys.length := stackDepth_le_length
        omega
    · rcases List.mem_cons.mp hu with rfl | hu'
      · contradiction
      · rcases List.mem_cons.mp hv with rfl | hv'
        · contradiction
        · exact ih hnd.2 hu' hv' heq

omit [DecidableEq α] in
private theorem popSCC_append {x : V} {vx : Finset α} {pre suf : List V}
    (hx : x ∉ pre) (scc : V → WithTop ℕ) (val : V → Finset α) :
    let res := popSCC x vx (pre ++ x :: suf) scc val
    res.stack = suf ∧
    (∀ u, res.scc u = if u ∈ pre ∨ u = x then ⊤ else scc u) ∧
    (∀ u, res.val u = if u ∈ pre ∨ u = x then vx else val u) := by
  induction pre generalizing scc val with
  | nil =>
    simp only [List.nil_append, popSCC, ↓reduceIte, List.not_mem_nil, false_or]
    refine ⟨trivial, fun u ↦ ?_, fun u ↦ ?_⟩
    · by_cases h : u = x <;> simp [Function.update, h]
    · by_cases h : u = x <;> simp [Function.update, h]
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at hx
    have hne : y ≠ x := Ne.symm hx.1
    simp only [List.cons_append, popSCC, hne, ↓reduceIte]
    have hrec := ih hx.2 (Function.update scc y ⊤) (Function.update val y vx)
    refine ⟨hrec.1, fun u ↦ ?_, fun u ↦ ?_⟩
    · rw [hrec.2.1 u]
      by_cases h1 : u ∈ ys ∨ u = x
      · have h2 : u ∈ y :: ys ∨ u = x := by
          rcases h1 with hys | rfl
          · exact Or.inl (List.mem_cons_of_mem _ hys)
          · exact Or.inr rfl
        simp only [h1, h2, ↓reduceIte]
      · by_cases huy : u = y
        · subst huy; simp [h1]
        · have h2 : ¬(u ∈ y :: ys ∨ u = x) := by
            simp only [List.mem_cons, not_or] at h1 ⊢
            exact ⟨⟨huy, h1.1⟩, h1.2⟩
          simp only [h1, h2, ↓reduceIte, Function.update_of_ne huy]
    · rw [hrec.2.2 u]
      by_cases h1 : u ∈ ys ∨ u = x
      · have h2 : u ∈ y :: ys ∨ u = x := by
          rcases h1 with hys | rfl
          · exact Or.inl (List.mem_cons_of_mem _ hys)
          · exact Or.inr rfl
        simp only [h1, h2, ↓reduceIte]
      · by_cases huy : u = y
        · subst huy; simp [h1]
        · have h2 : ¬(u ∈ y :: ys ∨ u = x) := by
            simp only [List.mem_cons, not_or] at h1 ⊢
            exact ⟨⟨huy, h1.1⟩, h1.2⟩
          simp only [h1, h2, ↓reduceIte, Function.update_of_ne huy]

/-- Number of unvisited vertices in `vs`. -/
private def unvisitedCount (vs : List V) (st : DPState V α) : ℕ :=
  (vs.toFinset.filter fun v ↦ st.scc v = 0).card

/-- Global Tarjan/DeRemer–Pennello invariant parameterized by the active call stack `active`. -/
private structure DPInv (vs : List V) (adj : V → List V) (init : V → Finset α)
    (active : Finset V) (st : DPState V α) : Prop where
  stack_nodup : st.stack.Nodup
  stack_sub : ∀ v ∈ st.stack, v ∈ vs
  active_sub : ∀ v ∈ active, v ∈ st.stack
  outside_zero : ∀ v, v ∉ vs → st.scc v = 0
  mem_stack_iff : ∀ v, v ∈ st.stack ↔ st.scc v ≠ 0 ∧ st.scc v ≠ ⊤
  scc_le_depth : ∀ v ∈ st.stack, st.scc v ≤ (stackDepth st.stack v : WithTop ℕ)
  lowlink_reach : ∀ v ∈ st.stack, ∃ w ∈ st.stack,
    (stackDepth st.stack w : WithTop ℕ) = st.scc v ∧ Relation.ReflTransGen (Edge adj) v w
  val_sub_reach : ∀ v, st.scc v ≠ 0 → st.val v ⊆ reachInit vs adj init v
  finished_spec : ∀ v, st.scc v = ⊤ →
    st.val v = reachInit vs adj init v ∧ ∀ y ∈ adj v, st.scc y = ⊤
  passive_lt : ∀ v ∈ st.stack, v ∉ active →
    st.scc v < (stackDepth st.stack v : WithTop ℕ)
  passive_init : ∀ v ∈ st.stack, v ∉ active → init v ⊆ st.val v
  passive_adj : ∀ v ∈ st.stack, v ∉ active → ∀ y ∈ adj v,
    st.scc y ≠ 0 ∧
    (st.scc y = ⊤ → st.val y ⊆ st.val v) ∧
    (y ∈ st.stack → st.scc v ≤ (stackDepth st.stack y : WithTop ℕ))

/-- Monotonicity / frame relation between states before and after a sub-call while `active` stays
intact on the stack. -/
private structure DPExt (vs : List V) (st st' : DPState V α) : Prop where
  stack_suf : ∃ pre, st'.stack = pre ++ st.stack
  visited_mono : ∀ v, st.scc v ≠ 0 → st'.scc v ≠ 0
  finished_mono : ∀ v, st.scc v = ⊤ → st'.scc v = ⊤ ∧ st'.val v = st.val v
  stack_preserve : ∀ v ∈ st.stack, st'.scc v = st.scc v ∧ st'.val v = st.val v
  unvisited_le : unvisitedCount vs st' ≤ unvisitedCount vs st

omit [DecidableEq α] in
private theorem DPExt.refl (vs : List V) (st : DPState V α) : DPExt vs st st :=
  ⟨⟨[], rfl⟩, fun _ h ↦ h, fun _ h ↦ ⟨h, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, le_rfl⟩

omit [DecidableEq α] in
private theorem DPExt.trans {vs : List V} {s₁ s₂ s₃ : DPState V α}
    (h₁ : DPExt vs s₁ s₂) (h₂ : DPExt vs s₂ s₃) : DPExt vs s₁ s₃ where
  stack_suf := by
    rcases h₁.stack_suf with ⟨p₁, hp₁⟩
    rcases h₂.stack_suf with ⟨p₂, hp₂⟩
    exact ⟨p₂ ++ p₁, by rw [hp₂, hp₁, List.append_assoc]⟩
  visited_mono := fun v hv ↦ h₂.visited_mono v (h₁.visited_mono v hv)
  finished_mono := fun v hv ↦ by
    have ⟨h2s, h2v⟩ := h₁.finished_mono v hv
    have ⟨h3s, h3v⟩ := h₂.finished_mono v h2s
    exact ⟨h3s, h3v.trans h2v⟩
  stack_preserve := fun v hv ↦ by
    rcases h₁.stack_suf with ⟨p₁, hp₁⟩
    have hv₂ : v ∈ s₂.stack := by rw [hp₁]; exact List.mem_append_right _ hv
    have ⟨h2s, h2v⟩ := h₁.stack_preserve v hv
    have ⟨h3s, h3v⟩ := h₂.stack_preserve v hv₂
    exact ⟨h3s.trans h2s, h3v.trans h2v⟩
  unvisited_le := h₂.unvisited_le.trans h₁.unvisited_le

/-- Helper: any vertex in `st'.stack` has positive `scc` if `scc v ≠ 0 ∧ scc v ≠ ⊤`. -/
private theorem scc_ne_zero_of_mem_stack {vs : List V} {adj : V → List V} {init : V → Finset α}
    {active : Finset V} {st : DPState V α} (hinv : DPInv vs adj init active st)
    {v : V} (hv : v ∈ st.stack) : st.scc v ≠ 0 :=
  ((hinv.mem_stack_iff v).mp hv).1

/-- Core inductive lemma for `dpSearchAux`: preserves `DPInv`, never pops below `st.stack`,
and every vertex remaining on the stack above `st.stack` satisfies the DFS-tree properties
(`x →* v`, `scc x ≤ scc v`, `val v ⊆ val x`). -/
private theorem dpSearchAux_spec {vs : List V} {adj : V → List V} {init : V → Finset α}
    (hclosed : ClosedAdj vs adj) :
    ∀ k {active : Finset V} {x : V} {st : DPState V α},
      DPInv vs adj init active st →
      x ∈ vs →
      st.scc x = 0 →
      unvisitedCount vs st ≤ k →
      let st' := dpSearchAux adj init k x st
      DPInv vs adj init active st' ∧
      DPExt vs st st' ∧
      st'.scc x ≠ 0 ∧
      (∀ v ∈ st'.stack, v ∉ st.stack →
        Relation.ReflTransGen (Edge adj) x v ∧
        st'.scc x ≤ st'.scc v ∧
        st'.val v ⊆ st'.val x) ∧
      (st'.scc x = ⊤ → st'.stack = st.stack) := by
  intro k
  induction k with
  | zero =>
    intro active x st _ hx hzero hcnt
    have hpos : 0 < unvisitedCount vs st := by
      unfold unvisitedCount
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hzero⟩⟩
    omega
  | succ k ih =>
    intro active x st hinv hx hzero hcnt
    -- Step 1: Analyze `st₁` after pushing `x` onto `st.stack`
    have hx_not_stack : x ∉ st.stack := fun hmem ↦ ((hinv.mem_stack_iff x).mp hmem).1 hzero
    have hx_not_active : x ∉ active := fun hmem ↦ hx_not_stack (hinv.active_sub x hmem)
    set stack₁ : List V := x :: st.stack
    set depth : WithTop ℕ := ((stack₁.length : ℕ) : WithTop ℕ)
    set active₁ : Finset V := insert x active
    set st₁ : DPState V α :=
      ⟨stack₁, Function.update st.scc x depth, Function.update st.val x (init x)⟩
    have hdepth_ne_zero : depth ≠ 0 := by
      intro h
      have h0 : ((st.stack.length + 1 : ℕ) : WithTop ℕ) = ((0 : ℕ) : WithTop ℕ) := h
      exact Nat.succ_ne_zero st.stack.length (WithTop.coe_inj.mp h0)
    have hdepth_ne_top : depth ≠ ⊤ := WithTop.coe_ne_top
    have hstack₁_nodup : stack₁.Nodup := List.nodup_cons.mpr ⟨hx_not_stack, hinv.stack_nodup⟩
    have hdepth_x : stackDepth stack₁ x = stack₁.length := by
      simp [stackDepth, stack₁]
    have hdepth_old : ∀ v ≠ x, stackDepth stack₁ v = stackDepth st.stack v := by
      intro v hne; simp [stackDepth, stack₁, hne]
    -- `unvisitedCount vs st₁ ≤ k`
    have hcnt₁ : unvisitedCount vs st₁ ≤ k := by
      have hsub : (vs.toFinset.filter fun v ↦ st₁.scc v = 0) ⊆
          (vs.toFinset.filter fun v ↦ st.scc v = 0).erase x := by
        intro v hv
        simp only [Finset.mem_filter, List.mem_toFinset, st₁] at hv
        by_cases hvx : v = x
        · subst hvx
          simp only [Function.update_self] at hv
          exact absurd hv.2 hdepth_ne_zero
        · simp only [Function.update_of_ne hvx] at hv
          exact Finset.mem_erase.mpr ⟨hvx, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv.1, hv.2⟩⟩
      have hx_mem : x ∈ vs.toFinset.filter fun v ↦ st.scc v = 0 :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hzero⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hx_mem] at hle
      change (vs.toFinset.filter fun v ↦ st₁.scc v = 0).card ≤ k
      unfold unvisitedCount at hcnt
      omega
    -- `DPInv vs adj init active₁ st₁`
    have hinv₁ : DPInv vs adj init active₁ st₁ := by
      refine ⟨hstack₁_nodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hx
        · exact hinv.stack_sub v hv'
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hinv.active_sub v hv')
      · intro v hv
        have hne : v ≠ x := fun h ↦ hv (h ▸ hx)
        simpa [st₁, Function.update_of_ne hne] using hinv.outside_zero v hv
      · intro v
        by_cases hvx : v = x
        · subst hvx
          simp [st₁, stack₁, hdepth_ne_zero, hdepth_ne_top]
        · simpa [st₁, stack₁, hvx, Function.update_of_ne hvx] using hinv.mem_stack_iff v
      · intro v hv
        by_cases hvx : v = x
        · subst hvx
          simp [st₁, hdepth_x, depth]
        · rcases List.mem_cons.mp hv with rfl | hv'
          · exact absurd rfl hvx
          · rw [hdepth_old v hvx]
            simpa [st₁, Function.update_of_ne hvx] using hinv.scc_le_depth v hv'
      · intro v hv
        by_cases hvx : v = x
        · subst v
          exact ⟨x, List.mem_cons_self, by simp [st₁, hdepth_x, depth], .refl⟩
        · rcases List.mem_cons.mp hv with rfl | hv'
          · exact absurd rfl hvx
          · rcases hinv.lowlink_reach v hv' with ⟨w, hw, hwd, hreach⟩
            have hwx : w ≠ x := fun h ↦ hx_not_stack (h ▸ hw)
            exact ⟨w, List.mem_cons_of_mem _ hw,
              by simpa [st₁, Function.update_of_ne hvx, hdepth_old w hwx] using hwd, hreach⟩
      · intro v hv
        by_cases hvx : v = x
        · subst v
          simpa [st₁] using init_subset_reachInit hx
        · simp only [st₁, Function.update_of_ne hvx] at hv ⊢
          exact hinv.val_sub_reach v hv
      · intro v hv
        have hvx : v ≠ x := by
          intro h
          rw [h] at hv
          simp [st₁, hdepth_ne_top] at hv
        simp only [st₁, Function.update_of_ne hvx] at hv ⊢
        rcases hinv.finished_spec v hv with ⟨hval, hadj⟩
        refine ⟨hval, fun y hy ↦ ?_⟩
        have hyx : y ≠ x := by
          intro h
          have := hadj y hy
          rw [h, hzero] at this
          exact (WithTop.coe_ne_top : (0 : WithTop ℕ) ≠ ⊤) this
        simpa [Function.update_of_ne hyx] using hadj y hy
      · intro v hv hvact
        have hvx : v ≠ x := fun h ↦ hvact (h ▸ Finset.mem_insert_self x active)
        have hv' : v ∈ st.stack := (List.mem_cons.mp hv).resolve_left hvx
        have hvact' : v ∉ active := fun h ↦ hvact (Finset.mem_insert_of_mem h)
        rw [hdepth_old v hvx]
        simpa [st₁, Function.update_of_ne hvx] using hinv.passive_lt v hv' hvact'
      · intro v hv hvact
        have hvx : v ≠ x := fun h ↦ hvact (h ▸ Finset.mem_insert_self x active)
        have hv' : v ∈ st.stack := (List.mem_cons.mp hv).resolve_left hvx
        have hvact' : v ∉ active := fun h ↦ hvact (Finset.mem_insert_of_mem h)
        simpa [st₁, Function.update_of_ne hvx] using hinv.passive_init v hv' hvact'
      · intro v hv hvact y hy
        have hvx : v ≠ x := fun h ↦ hvact (h ▸ Finset.mem_insert_self x active)
        have hv' : v ∈ st.stack := (List.mem_cons.mp hv).resolve_left hvx
        have hvact' : v ∉ active := fun h ↦ hvact (Finset.mem_insert_of_mem h)
        rcases hinv.passive_adj v hv' hvact' y hy with ⟨hy0, hyfin, hyst⟩
        have hyx : y ≠ x := fun h ↦ hy0 (h ▸ hzero)
        refine ⟨by simpa [st₁, Function.update_of_ne hyx] using hy0, ?_, ?_⟩
        · intro hytop
          simp only [st₁, Function.update_of_ne hvx, Function.update_of_ne hyx] at hytop ⊢
          exact hyfin hytop
        · intro hyst1
          have hy' : y ∈ st.stack := (List.mem_cons.mp hyst1).resolve_left hyx
          rw [hdepth_old y hyx]
          simpa [st₁, Function.update_of_ne hvx] using hyst hy'
    -- Step 2: Loop invariant over neighbors `l ⊆ adj x`
    let stepFn : DPState V α → V → DPState V α := fun s y ↦
      let s' := if s.scc y = 0 then dpSearchAux adj init k y s else s
      ⟨s'.stack,
        Function.update s'.scc x (min (s'.scc x) (s'.scc y)),
        Function.update s'.val x (s'.val x ∪ s'.val y)⟩
    -- Define the loop invariant for processing a prefix `done` of `adj x`
    let LoopInv (done : List V) (s : DPState V α) : Prop :=
      DPInv vs adj init active₁ s ∧
      (∃ pre, s.stack = pre ++ x :: st.stack) ∧
      (∀ v, st.scc v ≠ 0 → s.scc v ≠ 0) ∧
      (∀ v, st.scc v = ⊤ → s.scc v = ⊤ ∧ s.val v = st.val v) ∧
      (∀ v ∈ st.stack, s.scc v = st.scc v ∧ s.val v = st.val v) ∧
      unvisitedCount vs s ≤ k ∧
      init x ⊆ s.val x ∧
      (∀ v ∈ s.stack, v ∉ st.stack →
        Relation.ReflTransGen (Edge adj) x v ∧
        s.scc x ≤ s.scc v ∧
        s.val v ⊆ s.val x) ∧
      (∀ y ∈ done,
        s.scc y ≠ 0 ∧
        (s.scc y = ⊤ → s.val y ⊆ s.val x) ∧
        (y ∈ s.stack → s.scc x ≤ (stackDepth s.stack y : WithTop ℕ)))
    have hloop_init : LoopInv [] st₁ := by
      refine ⟨hinv₁, ⟨[], rfl⟩, ?_, ?_, ?_, hcnt₁, by simp [st₁], ?_, by simp⟩
      · intro v hv
        have hne : v ≠ x := fun h ↦ hv (h ▸ hzero)
        simpa [st₁, Function.update_of_ne hne] using hv
      · intro v hv
        have hne : v ≠ x := fun h ↦ by
          have : (0 : WithTop ℕ) = ⊤ := by rw [← hzero, ← h, hv]
          exact WithTop.coe_ne_top this
        simp [st₁, Function.update_of_ne hne, hv]
      · intro v hv
        have hne : v ≠ x := fun h ↦ hx_not_stack (h ▸ hv)
        simp [st₁, Function.update_of_ne hne]
      · intro v hv hvold
        have hvx : v = x := (List.mem_cons.mp hv).resolve_right hvold
        subst hvx
        exact ⟨.refl, le_rfl, Finset.Subset.refl _⟩
    have hloop_step : ∀ (done : List V) (s : DPState V α) (y : V),
        y ∈ adj x → LoopInv done s → LoopInv (y :: done) (stepFn s y) := by
      intro done s y hy
        ⟨hs_inv, ⟨pre, hstack_eq⟩, hvis, hfin, hst_pres, hscnt, hinitx, htree, hdone⟩
      have hy_vs : y ∈ vs := hclosed x hx y hy
      have hx_in_s : x ∈ s.stack := by rw [hstack_eq]; simp
      have hx_ne0_s : s.scc x ≠ 0 := scc_ne_zero_of_mem_stack hs_inv hx_in_s
      have hx_netop_s : s.scc x ≠ ⊤ := ((hs_inv.mem_stack_iff x).mp hx_in_s).2
      -- First analyze `s' := if s.scc y = 0 then dpSearchAux adj init k y s else s`
      set s' : DPState V α := if s.scc y = 0 then dpSearchAux adj init k y s else s
      have hs'_facts :
          DPInv vs adj init active₁ s' ∧
          DPExt vs s s' ∧
          s'.scc y ≠ 0 ∧
          (∀ v ∈ s'.stack, v ∉ s.stack →
            Relation.ReflTransGen (Edge adj) y v ∧
            s'.scc y ≤ s'.scc v ∧
            s'.val v ⊆ s'.val y) := by
        by_cases hy0 : s.scc y = 0
        · simp only [s', hy0, ↓reduceIte]
          have hrec := ih hs_inv hy_vs hy0 hscnt
          exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1⟩
        · simp only [s', hy0, ↓reduceIte]
          exact ⟨hs_inv, DPExt.refl vs s, hy0, fun v hv hnv ↦ absurd hv hnv⟩
      rcases hs'_facts with ⟨hs'_inv, hs'_ext, hy_ne0', htree_y⟩
      rcases hs'_ext.stack_suf with ⟨pre', hstack_s'⟩
      have hstack_s'_full : s'.stack = (pre' ++ pre) ++ x :: st.stack := by
        rw [hstack_s', hstack_eq, List.append_assoc]
      have hx_in_s' : x ∈ s'.stack := by rw [hstack_s'_full]; simp
      have hx_pres : s'.scc x = s.scc x ∧ s'.val x = s.val x :=
        hs'_ext.stack_preserve x hx_in_s
      -- Now analyze `s'' := stepFn s y`
      set s'' : DPState V α :=
        ⟨s'.stack,
          Function.update s'.scc x (min (s'.scc x) (s'.scc y)),
          Function.update s'.val x (s'.val x ∪ s'.val y)⟩
      change LoopInv (y :: done) s''
      have hmin_ne0 : min (s'.scc x) (s'.scc y) ≠ 0 := by
        have h1 : s'.scc x ≠ 0 := by rw [hx_pres.1]; exact hx_ne0_s
        cases le_total (s'.scc x) (s'.scc y) with
        | inl hle => rwa [min_eq_left hle]
        | inr hle => rwa [min_eq_right hle]
      have hmin_netop : min (s'.scc x) (s'.scc y) ≠ ⊤ := by
        have h1 : s'.scc x ≠ ⊤ := by rw [hx_pres.1]; exact hx_netop_s
        intro htop
        rw [min_eq_top] at htop
        exact h1 htop.1
      have hmin_le_x : min (s'.scc x) (s'.scc y) ≤ s'.scc x := min_le_left _ _
      have hmin_le_y : min (s'.scc x) (s'.scc y) ≤ s'.scc y := min_le_right _ _
      have hval_x_sub : s'.val x ⊆ s''.val x := by
        simp [s'']
      have hval_y_sub : s'.val y ⊆ s''.val x := by
        simp [s'']
      -- Prove `DPInv vs adj init active₁ s''`
      have hs''_inv : DPInv vs adj init active₁ s'' := by
        refine ⟨hs'_inv.stack_nodup, hs'_inv.stack_sub, hs'_inv.active_sub,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro v hv
          have hvx : v ≠ x := fun h ↦ hv (h ▸ hx)
          simpa [s'', Function.update_of_ne hvx] using hs'_inv.outside_zero v hv
        · intro v
          by_cases hvx : v = x
          · subst v
            simp [s'', hx_in_s', hmin_ne0, hmin_netop]
          · simpa [s'', Function.update_of_ne hvx] using hs'_inv.mem_stack_iff v
        · intro v hv
          by_cases hvx : v = x
          · subst v
            simp only [s'', Function.update_self]
            exact hmin_le_x.trans (hs'_inv.scc_le_depth x hx_in_s')
          · simpa [s'', Function.update_of_ne hvx] using hs'_inv.scc_le_depth v hv
        · intro v hv
          by_cases hvx : v = x
          · subst v
            simp only [s'', Function.update_self]
            cases le_total (s'.scc x) (s'.scc y) with
            | inl hle =>
              rw [min_eq_left hle]
              exact hs'_inv.lowlink_reach x hx_in_s'
            | inr hle =>
              rw [min_eq_right hle]
              have hy_netop : s'.scc y ≠ ⊤ := by
                intro htop
                rw [htop] at hle
                exact ((hs'_inv.mem_stack_iff x).mp hx_in_s').2 (top_unique hle)
              have hy_st : y ∈ s'.stack := (hs'_inv.mem_stack_iff y).mpr ⟨hy_ne0', hy_netop⟩
              rcases hs'_inv.lowlink_reach y hy_st with ⟨w, hw, hwd, hyw⟩
              exact ⟨w, hw, hwd, Relation.ReflTransGen.head hy hyw⟩
          · simpa [s'', Function.update_of_ne hvx] using hs'_inv.lowlink_reach v hv
        · intro v hv
          by_cases hvx : v = x
          · subst v
            simp only [s'', Function.update_self]
            exact Finset.union_subset
              (hs'_inv.val_sub_reach x (scc_ne_zero_of_mem_stack hs'_inv hx_in_s'))
              ((hs'_inv.val_sub_reach y hy_ne0').trans (reachInit_mono_of_edge hy))
          · simp only [s'', Function.update_of_ne hvx] at hv ⊢
            exact hs'_inv.val_sub_reach v hv
        · intro v hv
          have hvx : v ≠ x := by
            intro h
            rw [h] at hv
            simp [s'', hmin_netop] at hv
          simp only [s'', Function.update_of_ne hvx] at hv ⊢
          rcases hs'_inv.finished_spec v hv with ⟨hval, hadj⟩
          refine ⟨hval, fun z hz ↦ ?_⟩
          have hzx : z ≠ x := by
            intro h
            have := hadj z hz
            rw [h] at this
            exact ((hs'_inv.mem_stack_iff x).mp hx_in_s').2 this
          simpa [Function.update_of_ne hzx] using hadj z hz
        · intro v hv hvact
          have hvx : v ≠ x := fun h ↦ hvact (h ▸ Finset.mem_insert_self x active)
          simpa [s'', Function.update_of_ne hvx] using hs'_inv.passive_lt v hv hvact
        · intro v hv hvact
          have hvx : v ≠ x := fun h ↦ hvact (h ▸ Finset.mem_insert_self x active)
          simpa [s'', Function.update_of_ne hvx] using hs'_inv.passive_init v hv hvact
        · intro v hv hvact z hz
          have hvx : v ≠ x := fun h ↦ hvact (h ▸ Finset.mem_insert_self x active)
          rcases hs'_inv.passive_adj v hv hvact z hz with ⟨hz0, hzfin, hzst⟩
          by_cases hzx : z = x
          · subst hzx
            refine ⟨by simp [s'', hmin_ne0], fun htop ↦ absurd htop (by simp [s'', hmin_netop]),
              fun hmem ↦ by simpa [s'', Function.update_of_ne hvx] using hzst hmem⟩
          · refine ⟨by simpa [s'', Function.update_of_ne hzx] using hz0, ?_, ?_⟩
            · intro htop
              simp only [s'', Function.update_of_ne hvx, Function.update_of_ne hzx] at htop ⊢
              exact hzfin htop
            · intro hmem
              simpa [s'', Function.update_of_ne hvx] using hzst hmem
      -- Prove the remaining `LoopInv` fields for `s''`
      refine ⟨hs''_inv, ⟨pre' ++ pre, hstack_s'_full⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv
        by_cases hvx : v = x
        · subst hvx; simp [s'', hmin_ne0]
        · simpa [s'', Function.update_of_ne hvx] using hs'_ext.visited_mono v (hvis v hv)
      · intro v hv
        have hvx : v ≠ x := fun h ↦ by
          have : (0 : WithTop ℕ) = ⊤ := by rw [← hzero, ← h, hv]
          exact WithTop.coe_ne_top this
        have ⟨h1s, h1v⟩ := hfin v hv
        have ⟨h2s, h2v⟩ := hs'_ext.finished_mono v h1s
        simp [s'', Function.update_of_ne hvx, h2s, h2v, h1v]
      · intro v hv
        have hvx : v ≠ x := fun h ↦ hx_not_stack (h ▸ hv)
        have hv_s : v ∈ s.stack := by
          rw [hstack_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
        have ⟨h1s, h1v⟩ := hst_pres v hv
        have ⟨h2s, h2v⟩ := hs'_ext.stack_preserve v hv_s
        simp [s'', Function.update_of_ne hvx, h2s, h2v, h1s, h1v]
      · have hsub_unv : (vs.toFinset.filter fun v ↦ s''.scc v = 0) ⊆
            (vs.toFinset.filter fun v ↦ s'.scc v = 0) := by
          intro v hv
          simp only [Finset.mem_filter] at hv ⊢
          by_cases hvx : v = x
          · subst v; simp [s'', hmin_ne0] at hv
          · simpa [s'', Function.update_of_ne hvx] using hv
        exact (Finset.card_le_card hsub_unv).trans (hs'_ext.unvisited_le.trans hscnt)
      · exact hinitx.trans (hx_pres.2 ▸ hval_x_sub)
      · -- Tree property for all `v ∈ s''.stack` with `v ∉ st.stack`
        intro v hv hv_not_old
        by_cases hvx : v = x
        · subst v; exact ⟨.refl, le_rfl, Finset.Subset.refl _⟩
        · simp only [s'', Function.update_self, Function.update_of_ne hvx]
          by_cases hvs : v ∈ s.stack
          · rcases htree v hvs hv_not_old with ⟨hxv, hscc, hval⟩
            have hv_pres := hs'_ext.stack_preserve v hvs
            refine ⟨hxv, ?_, ?_⟩
            · rw [hv_pres.1]; exact hmin_le_x.trans (by rw [hx_pres.1]; exact hscc)
            · rw [hv_pres.2]; exact hval.trans (by rw [hx_pres.2]; exact Finset.subset_union_left)
          · rcases htree_y v hv hvs with ⟨hyv, hscc, hval⟩
            exact ⟨Relation.ReflTransGen.head hy hyv, hmin_le_y.trans hscc,
              hval.trans Finset.subset_union_right⟩
      · -- `done` + `y` edge property
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hzd
        · -- `z = y`
          by_cases hyx : z = x
          · subst z
            refine ⟨by simp [s'', hx_pres.1, hx_ne0_s],
              fun htop ↦ absurd htop (by simp [s'', hx_pres.1, hx_netop_s]),
              fun _ ↦ by
                simp only [s'', Function.update_self]
                exact hmin_le_x.trans (hs'_inv.scc_le_depth x hx_in_s')⟩
          · refine ⟨by simpa [s'', Function.update_of_ne hyx] using hy_ne0', ?_, ?_⟩
            · intro _
              simp only [s'', Function.update_of_ne hyx, Function.update_self]
              exact Finset.subset_union_right
            · intro hmem
              simp only [s'', Function.update_self]
              exact hmin_le_y.trans (hs'_inv.scc_le_depth z hmem)
        · rcases hdone z hzd with ⟨hz0, hzfin, hzst⟩
          by_cases hzx : z = x
          · subst z
            refine ⟨by simp [s'', hmin_ne0], fun htop ↦ absurd htop (by simp [s'', hmin_netop]),
              fun _ ↦ by
                simp only [s'', Function.update_self]
                exact hmin_le_x.trans (hs'_inv.scc_le_depth x hx_in_s')⟩
          · refine ⟨by simpa [s'', Function.update_of_ne hzx] using hs'_ext.visited_mono z hz0,
              ?_, ?_⟩
            · intro htop
              simp only [s'', Function.update_of_ne hzx, Function.update_self] at htop ⊢
              -- `s'` never pops anything from `s.stack`, so `z` was already finished in `s`.
              have hz_fin_s : s.scc z = ⊤ := by
                by_contra hntop
                have hz_s : z ∈ s.stack := (hs_inv.mem_stack_iff z).mpr ⟨hz0, hntop⟩
                have := (hs'_ext.stack_preserve z hz_s).1
                rw [htop] at this
                exact hntop this.symm
              have ⟨_, hzval⟩ := hs'_ext.finished_mono z hz_fin_s
              rw [hzval]
              exact (hzfin hz_fin_s).trans (by rw [← hx_pres.2]; exact Finset.subset_union_left)
            · intro hmem
              -- Since `s.scc z ≠ 0` and `z ∈ s'.stack`, `z` was already in `s.stack`!
              have hz_s : z ∈ s.stack := by
                by_contra hnot
                have hz_top : s.scc z = ⊤ := by
                  by_contra hntop
                  exact hnot ((hs_inv.mem_stack_iff z).mpr ⟨hz0, hntop⟩)
                have ⟨hz_top', _⟩ := hs'_ext.finished_mono z hz_top
                exact ((hs'_inv.mem_stack_iff z).mp hmem).2 hz_top'
              have hd_eq : stackDepth s'.stack z = stackDepth s.stack z := by
                rw [hstack_s']
                exact stackDepth_append_of_mem (hstack_s' ▸ hs'_inv.stack_nodup) hz_s
              simp only [s'', Function.update_self]
              rw [hd_eq]
              exact hmin_le_x.trans (by rw [hx_pres.1]; exact hzst hz_s)
    -- Apply foldl induction over `adj x`
    have hfold : ∀ (rem done : List V) (s : DPState V α),
        (∀ y ∈ rem, y ∈ adj x) → LoopInv done s →
        LoopInv (rem.reverse ++ done) (rem.foldl stepFn s) := by
      intro rem
      induction rem with
      | nil => intro done s _ h; simpa using h
      | cons y ys ih_rem =>
        intro done s hsub hinv_s
        have hstep := hloop_step done s y (hsub y List.mem_cons_self) hinv_s
        have hnext := ih_rem (y :: done) (stepFn s y)
          (fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz)) hstep
        simpa [List.foldl_cons, List.reverse_cons, List.append_assoc] using hnext
    set st₂ := (adj x).foldl stepFn st₁
    have hst₂_loop : LoopInv (adj x).reverse st₂ := by
      simpa using hfold (adj x) [] st₁ (fun _ h ↦ h) hloop_init
    rcases hst₂_loop with
      ⟨hinv₂, ⟨pre₂, hstack₂⟩, hvis₂, hfin₂, hst_pres₂, hcnt₂, hinitx₂, htree₂, hdone₂⟩
    have hdone₂' : ∀ y ∈ adj x,
        st₂.scc y ≠ 0 ∧
        (st₂.scc y = ⊤ → st₂.val y ⊆ st₂.val x) ∧
        (y ∈ st₂.stack → st₂.scc x ≤ (stackDepth st₂.stack y : WithTop ℕ)) :=
      fun y hy ↦ hdone₂ y (List.mem_reverse.mpr hy)
    have hx_in_st₂ : x ∈ st₂.stack := by rw [hstack₂]; simp
    have hx_depth_st₂ : (stackDepth st₂.stack x : WithTop ℕ) = depth := by
      have h1 : stackDepth (pre₂ ++ x :: st.stack) x = stackDepth (x :: st.stack) x :=
        stackDepth_append_of_mem (hstack₂ ▸ hinv₂.stack_nodup) List.mem_cons_self
      rw [hstack₂, h1, hdepth_x]
    have hx_not_pre₂ : x ∉ pre₂ := by
      have hnd := hstack₂ ▸ hinv₂.stack_nodup
      intro hxpre
      have hdisj := List.disjoint_of_nodup_append hnd
      exact hdisj hxpre List.mem_cons_self
    have hpre₂_not_old : ∀ v ∈ pre₂, v ∉ st.stack := by
      have hnd := hstack₂ ▸ hinv₂.stack_nodup
      intro v hv hvold
      exact List.disjoint_of_nodup_append hnd hv (List.mem_cons_of_mem _ hvold)
    have hpre₂_not_active : ∀ v ∈ pre₂, v ∉ active₁ := by
      intro v hv hvact
      rcases Finset.mem_insert.mp hvact with rfl | hvact'
      · exact hx_not_pre₂ hv
      · exact hpre₂_not_old v hv (hinv.active_sub v hvact')
    -- Step 3: Split on `st₂.scc x = depth` (whether `x` is the SCC root)
    have hdp : dpSearchAux adj init (k + 1) x st =
        if st₂.scc x = depth then popSCC x (st₂.val x) st₂.stack st₂.scc st₂.val else st₂ := rfl
    dsimp only
    rw [hdp]
    by_cases hroot : st₂.scc x = depth
    · -- Case A: `x` IS the SCC root; pop `pre₂ ++ [x]`!
      simp only [hroot, ↓reduceIte]
      set res := popSCC x (st₂.val x) st₂.stack st₂.scc st₂.val
      have hpop := popSCC_append (vx := st₂.val x) (suf := st.stack) hx_not_pre₂ st₂.scc st₂.val
      rw [← hstack₂] at hpop
      rcases hpop with ⟨hres_stack, hres_scc, hres_val⟩
      -- Let `K = {v | v ∈ pre₂ ∨ v = x}`
      have hK_in_st₂ : ∀ v, v ∈ pre₂ ∨ v = x → v ∈ st₂.stack := by
        intro v hv
        rw [hstack₂]
        rcases hv with hvp | rfl
        · exact List.mem_append_left _ hvp
        · exact List.mem_append_right _ List.mem_cons_self
      have hK_not_old : ∀ v, v ∈ pre₂ ∨ v = x → v ∉ st.stack := by
        rintro v (hvp | rfl)
        · exact hpre₂_not_old v hvp
        · exact hx_not_stack
      have hK_tree : ∀ v, v ∈ pre₂ ∨ v = x →
          Relation.ReflTransGen (Edge adj) x v ∧
          depth ≤ st₂.scc v ∧
          st₂.val v ⊆ st₂.val x := by
        intro v hv
        have := htree₂ v (hK_in_st₂ v hv) (hK_not_old v hv)
        rwa [hroot] at this
      -- No edge from `K` goes to `st.stack` (below `x`) or to an unvisited vertex!
      have hK_adj : ∀ v, (v ∈ pre₂ ∨ v = x) → ∀ y ∈ adj v,
          st₂.scc y ≠ 0 ∧
          (st₂.scc y = ⊤ → st₂.val y ⊆ st₂.val x) ∧
          (y ∈ st₂.stack → y ∈ pre₂ ∨ y = x) := by
        intro v hv y hy
        have hstep : st₂.scc y ≠ 0 ∧
            (st₂.scc y = ⊤ → st₂.val y ⊆ st₂.val v) ∧
            (y ∈ st₂.stack → st₂.scc v ≤ (stackDepth st₂.stack y : WithTop ℕ)) := by
          rcases hv with hvp | rfl
          · exact hinv₂.passive_adj v (hK_in_st₂ v (Or.inl hvp)) (hpre₂_not_active v hvp) y hy
          · exact hdone₂' y hy
        rcases hstep with ⟨hy0, hyfin, hyst⟩
        have ⟨_, hdepth_le_v, hvalv_sub⟩ := hK_tree v hv
        refine ⟨hy0, fun htop ↦ (hyfin htop).trans hvalv_sub, fun hymem ↦ ?_⟩
        rw [hstack₂] at hymem
        rcases List.mem_append.mp hymem with hyp | hy_tail
        · exact Or.inl hyp
        · rcases List.mem_cons.mp hy_tail with rfl | hy_old
          · exact Or.inr rfl
          · exfalso
            have hdle : depth ≤ (stackDepth st₂.stack y : WithTop ℕ) := by
              refine hdepth_le_v.trans (hyst ?_)
              rw [hstack₂]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hy_old)
            have hdy : stackDepth st₂.stack y = stackDepth st.stack y := by
              have h1 : stackDepth (pre₂ ++ x :: st.stack) y = stackDepth (x :: st.stack) y :=
                stackDepth_append_of_mem (hstack₂ ▸ hinv₂.stack_nodup)
                  (List.mem_cons_of_mem _ hy_old)
              have hyx : y ≠ x := fun h ↦ hx_not_stack (h ▸ hy_old)
              rw [hstack₂, h1, hdepth_old y hyx]
            have hylen : stackDepth st.stack y ≤ st.stack.length := stackDepth_le_length
            rw [hdy] at hdle
            change ((st.stack.length + 1 : ℕ) : WithTop ℕ) ≤
              (stackDepth st.stack y : WithTop ℕ) at hdle
            have : st.stack.length + 1 ≤ stackDepth st.stack y := WithTop.coe_le_coe.mp hdle
            omega
      -- Every vertex in `K` can reach `x` (by strong induction on `stackDepth st₂.stack v`)
      have hK_reach_x : ∀ v, v ∈ pre₂ ∨ v = x → Relation.ReflTransGen (Edge adj) v x := by
        suffices ∀ d v, (v ∈ pre₂ ∨ v = x) → stackDepth st₂.stack v = d →
            Relation.ReflTransGen (Edge adj) v x from
          fun v hv ↦ this (stackDepth st₂.stack v) v hv rfl
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ihd =>
          intro v hv hd
          rcases hv with hvp | rfl
          · have hv_mem := hK_in_st₂ v (Or.inl hvp)
            have hv_lt : st₂.scc v < (d : WithTop ℕ) := by
              rw [← hd]
              exact hinv₂.passive_lt v hv_mem (hpre₂_not_active v hvp)
            rcases hinv₂.lowlink_reach v hv_mem with ⟨w, hw, hwd, hvw⟩
            -- `w` must lie in `K` because `K` has no edges to `st.stack` and finished vertices
            -- have no edges back to `st₂.stack`!
            have hwK : w ∈ pre₂ ∨ w = x := by
              have hstay : ∀ {a b : V}, Relation.ReflTransGen (Edge adj) a b →
                  (a ∈ pre₂ ∨ a = x) → (b ∈ pre₂ ∨ b = x) ∨ st₂.scc b = ⊤ := by
                intro a b hab
                induction hab with
                | refl => intro ha; exact Or.inl ha
                | @tail u c _ hstep iha =>
                  intro ha
                  rcases iha ha with haK | haTop
                  · rcases hK_adj u haK c hstep with ⟨hb0, _, hbst⟩
                    by_cases hbtop : st₂.scc c = ⊤
                    · exact Or.inr hbtop
                    · exact Or.inl (hbst ((hinv₂.mem_stack_iff c).mpr ⟨hb0, hbtop⟩))
                  · exact Or.inr ((hinv₂.finished_spec u haTop).2 c hstep)
              rcases hstay hvw (Or.inl hvp) with h | htop
              · exact h
              · exact absurd htop ((hinv₂.mem_stack_iff w).mp hw).2
            have hdw_lt : stackDepth st₂.stack w < d := by
              have : (stackDepth st₂.stack w : WithTop ℕ) < (d : WithTop ℕ) := by
                rw [hwd]; exact hv_lt
              exact WithTop.coe_lt_coe.mp this
            exact hvw.trans (ihd (stackDepth st₂.stack w) hdw_lt w hwK rfl)
          · exact .refl
      -- Hence `st₂.val x = reachInit vs adj init x`!
      have hvalx_eq : st₂.val x = reachInit vs adj init x := by
        apply Finset.Subset.antisymm
        · exact hinv₂.val_sub_reach x (scc_ne_zero_of_mem_stack hinv₂ hx_in_st₂)
        · intro a ha
          rcases mem_reachInit_iff.mp ha with ⟨z, _, hxz, haz⟩
          suffices ∀ {u : V}, Relation.ReflTransGen (Edge adj) x u →
              (u ∈ pre₂ ∨ u = x) ∨ st₂.scc u = ⊤ ∧ st₂.val u ⊆ st₂.val x by
            rcases this hxz with huK | ⟨hutop, huvsub⟩
            · have hinitu : init z ⊆ st₂.val z := by
                rcases huK with hzp | rfl
                · exact hinv₂.passive_init z (hK_in_st₂ z (Or.inl hzp)) (hpre₂_not_active z hzp)
                · exact hinitx₂
              exact (hK_tree z huK).2.2 (hinitu haz)
            · have hzr : a ∈ reachInit vs adj init z :=
                mem_reachInit_iff.mpr ⟨z, hclosed_reach hclosed hx hxz, .refl, haz⟩
              have hzv : st₂.val z = reachInit vs adj init z := (hinv₂.finished_spec z hutop).1
              exact huvsub (hzv ▸ hzr)
          intro u hxu
          induction hxu with
          | refl => exact Or.inl (Or.inr rfl)
          | @tail u c _ hstep iha =>
            rcases iha with haK | ⟨hatop, havsub⟩
            · rcases hK_adj u haK c hstep with ⟨hb0, hbfin, hbst⟩
              by_cases hbtop : st₂.scc c = ⊤
              · exact Or.inr ⟨hbtop, hbfin hbtop⟩
              · exact Or.inl (hbst ((hinv₂.mem_stack_iff c).mpr ⟨hb0, hbtop⟩))
            · have hbtop := (hinv₂.finished_spec u hatop).2 c hstep
              refine Or.inr ⟨hbtop, ?_⟩
              rw [(hinv₂.finished_spec c hbtop).1]
              exact (reachInit_mono_of_edge hstep).trans ((hinv₂.finished_spec u hatop).1 ▸ havsub)
      -- Wait: replace `hclosed_reach` inline (simple lemma!)
      have hvalK_eq : ∀ v, v ∈ pre₂ ∨ v = x → st₂.val x = reachInit vs adj init v := by
        intro v hv
        rw [hvalx_eq]
        exact reachInit_eq_of_stronglyConnected ⟨(hK_tree v hv).1, hK_reach_x v hv⟩
      -- Now verify all postconditions for `res`!
      have hres_inv : DPInv vs adj init active res := by
        refine ⟨hres_stack ▸ hinv.stack_nodup, hres_stack ▸ hinv.stack_sub,
          hres_stack ▸ hinv.active_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro v hv
          rw [hres_scc]
          have hnotK : ¬(v ∈ pre₂ ∨ v = x) := fun hK ↦ hv (hinv₂.stack_sub v (hK_in_st₂ v hK))
          simp [hnotK, hinv₂.outside_zero v hv]
        · intro v
          rw [hres_stack, hres_scc]
          by_cases hK : v ∈ pre₂ ∨ v = x
          · simp [hK, hK_not_old v hK]
          · simp only [hK, ↓reduceIte]
            constructor
            · intro hv
              have hv₂ : v ∈ st₂.stack := by
                rw [hstack₂]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
              exact (hinv₂.mem_stack_iff v).mp hv₂
            · intro hne
              have hv₂ : v ∈ st₂.stack := (hinv₂.mem_stack_iff v).mpr hne
              rw [hstack₂] at hv₂
              rcases List.mem_append.mp hv₂ with hvp | hvt
              · exact absurd (Or.inl hvp) hK
              · exact (List.mem_cons.mp hvt).resolve_left (fun h ↦ hK (Or.inr h))
        · intro v hv
          rw [hres_stack] at hv ⊢
          rw [hres_scc]
          have hnotK : ¬(v ∈ pre₂ ∨ v = x) := fun hK ↦ hK_not_old v hK hv
          simp only [hnotK, ↓reduceIte, (hst_pres₂ v hv).1]
          exact hinv.scc_le_depth v hv
        · intro v hv
          rw [hres_stack] at hv ⊢
          rw [hres_scc]
          have hnotK : ¬(v ∈ pre₂ ∨ v = x) := fun hK ↦ hK_not_old v hK hv
          simp only [hnotK, ↓reduceIte, (hst_pres₂ v hv).1]
          exact hinv.lowlink_reach v hv
        · intro v hv
          rw [hres_scc] at hv
          rw [hres_val]
          by_cases hK : v ∈ pre₂ ∨ v = x
          · simp only [hK, ↓reduceIte, hvalK_eq v hK]
            exact Finset.Subset.refl _
          · simp only [hK, ↓reduceIte] at hv ⊢
            exact hinv₂.val_sub_reach v hv
        · intro v hv
          rw [hres_scc] at hv
          by_cases hK : v ∈ pre₂ ∨ v = x
          · rw [hres_val]
            simp only [hK, ↓reduceIte]
            refine ⟨hvalK_eq v hK, fun y hy ↦ ?_⟩
            rw [hres_scc]
            by_cases hyK : y ∈ pre₂ ∨ y = x
            · simp [hyK]
            · simp only [hyK, ↓reduceIte]
              rcases hK_adj v hK y hy with ⟨hy0, _, hyst⟩
              by_contra hntop
              exact hyK (hyst ((hinv₂.mem_stack_iff y).mpr ⟨hy0, hntop⟩))
          · simp only [hK, ↓reduceIte] at hv
            rw [hres_val]
            simp only [hK, ↓reduceIte]
            rcases hinv₂.finished_spec v hv with ⟨hval, hadj⟩
            refine ⟨hval, fun y hy ↦ ?_⟩
            rw [hres_scc]
            split_ifs
            · rfl
            · exact hadj y hy
        · intro v hv hvact
          rw [hres_stack] at hv ⊢
          rw [hres_scc]
          have hnotK : ¬(v ∈ pre₂ ∨ v = x) := fun hK ↦ hK_not_old v hK hv
          simp only [hnotK, ↓reduceIte, (hst_pres₂ v hv).1]
          exact hinv.passive_lt v hv hvact
        · intro v hv hvact
          rw [hres_stack] at hv
          rw [hres_val]
          have hnotK : ¬(v ∈ pre₂ ∨ v = x) := fun hK ↦ hK_not_old v hK hv
          simp only [hnotK, ↓reduceIte, (hst_pres₂ v hv).2]
          exact hinv.passive_init v hv hvact
        · intro v hv hvact y hy
          rw [hres_stack] at hv ⊢
          have hv₂ : v ∈ st₂.stack := by
            rw [hstack₂]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
          have hnotK : ¬(v ∈ pre₂ ∨ v = x) := fun hK ↦ hK_not_old v hK hv
          have hv_not_act₁ : v ∉ active₁ := fun h ↦ by
            rcases Finset.mem_insert.mp h with rfl | h'
            · exact hx_not_stack hv
            · exact hvact h'
          rcases hinv₂.passive_adj v hv₂ hv_not_act₁ y hy with ⟨hy0, hyfin, hyst⟩
          refine ⟨?_, ?_, ?_⟩
          · rw [hres_scc]
            split_ifs
            · exact WithTop.top_ne_zero
            · exact hy0
          · intro hytop
            rw [hres_scc] at hytop
            rw [hres_val, hres_val]
            simp only [hnotK, ↓reduceIte]
            -- Can `y ∈ K`? No! `v ∈ st.stack` is already passive in `st`, so `st.scc y ≠ 0`!
            have hy_notK : ¬(y ∈ pre₂ ∨ y = x) := by
              intro hyK
              have hy0_old : st.scc y ≠ 0 := (hinv.passive_adj v hv hvact y hy).1
              have hy_not_top_old : st.scc y ≠ ⊤ := fun htop ↦
                ((hinv₂.mem_stack_iff y).mp (hK_in_st₂ y hyK)).2 (hfin₂ y htop).1
              exact hK_not_old y hyK ((hinv.mem_stack_iff y).mpr ⟨hy0_old, hy_not_top_old⟩)
            simp only [hy_notK, ↓reduceIte] at hytop ⊢
            exact hyfin hytop
          · intro hy_st
            rw [hres_scc]
            simp only [hnotK, ↓reduceIte, (hst_pres₂ v hv).1]
            exact (hinv.passive_adj v hv hvact y hy).2.2 hy_st
      have hres_vis : ∀ v, st.scc v ≠ 0 → res.scc v ≠ 0 := by
        intro v hv
        rw [hres_scc]
        split_ifs
        · exact WithTop.top_ne_zero
        · exact hvis₂ v hv
      have hres_ext' : DPExt vs st res := by
        refine ⟨⟨[], hres_stack⟩, hres_vis, ?_, ?_, Finset.card_le_card ?_⟩
        · intro v hv
          have hnotK : ¬(v ∈ pre₂ ∨ v = x) := fun hK ↦
            ((hinv₂.mem_stack_iff v).mp (hK_in_st₂ v hK)).2 (hfin₂ v hv).1
          rw [hres_scc, hres_val]
          simp only [hnotK, ↓reduceIte]
          exact hfin₂ v hv
        · intro v hv
          have hnotK : ¬(v ∈ pre₂ ∨ v = x) := fun hK ↦ hK_not_old v hK hv
          rw [hres_scc, hres_val]
          simp only [hnotK, ↓reduceIte]
          exact hst_pres₂ v hv
        · intro v hv
          simp only [Finset.mem_filter] at hv ⊢
          refine ⟨hv.1, ?_⟩
          by_contra hne
          exact hres_vis v hne hv.2
      refine ⟨hres_inv, hres_ext', ?_, ?_, fun _ ↦ hres_stack⟩
      · rw [hres_scc]; simp
      · intro v hv hnv
        rw [hres_stack] at hv
        exact absurd hv hnv
    · -- Case B: `x` is NOT the SCC root (`st₂.scc x < depth`), so `x` stays on stack as passive!
      simp only [hroot, ↓reduceIte]
      have hx_lt : st₂.scc x < (stackDepth st₂.stack x : WithTop ℕ) := by
        rw [hx_depth_st₂]
        exact lt_of_le_of_ne (hx_depth_st₂ ▸ hinv₂.scc_le_depth x hx_in_st₂) hroot
      have hinv₂_down : DPInv vs adj init active st₂ := by
        refine ⟨hinv₂.stack_nodup, hinv₂.stack_sub,
          fun v hv ↦ hinv₂.active_sub v (Finset.mem_insert_of_mem hv),
          hinv₂.outside_zero, hinv₂.mem_stack_iff, hinv₂.scc_le_depth, hinv₂.lowlink_reach,
          hinv₂.val_sub_reach, hinv₂.finished_spec, ?_, ?_, ?_⟩
        · intro v hv hvact
          by_cases hvx : v = x
          · subst hvx; exact hx_lt
          · exact hinv₂.passive_lt v hv (fun h ↦ hvact ((Finset.mem_insert.mp h).resolve_left hvx))
        · intro v hv hvact
          by_cases hvx : v = x
          · subst hvx; exact hinitx₂
          · exact hinv₂.passive_init v hv
              (fun h ↦ hvact ((Finset.mem_insert.mp h).resolve_left hvx))
        · intro v hv hvact y hy
          by_cases hvx : v = x
          · subst hvx; exact hdone₂' y hy
          · exact hinv₂.passive_adj v hv
              (fun h ↦ hvact ((Finset.mem_insert.mp h).resolve_left hvx)) y hy
      have hext₂ : DPExt vs st st₂ := by
        refine ⟨⟨pre₂ ++ [x], by simpa [List.append_assoc] using hstack₂⟩,
          hvis₂, hfin₂, hst_pres₂, Finset.card_le_card ?_⟩
        intro v hv
        simp only [Finset.mem_filter] at hv ⊢
        refine ⟨hv.1, ?_⟩
        by_contra hne
        exact hvis₂ v hne hv.2
      refine ⟨hinv₂_down, hext₂, scc_ne_zero_of_mem_stack hinv₂ hx_in_st₂, htree₂, fun htop ↦ ?_⟩
      exact absurd htop ((hinv₂.mem_stack_iff x).mp hx_in_st₂).2
where
  hclosed_reach {vs : List V} {adj : V → List V} (hclosed : ClosedAdj vs adj)
      {a b : V} (ha : a ∈ vs) (hab : Relation.ReflTransGen (Edge adj) a b) : b ∈ vs := by
    induction hab with
    | refl => exact ha
    | tail _ hstep ih => exact hclosed _ ih _ hstep

/-- Main correctness theorem for Algorithm 6 (`alg:traverse_DeRemer`): for any closed finite
dependency graph `(vs, adj, init)`, every vertex `x ∈ vs` is assigned its exact transitive-closure
value `reachInit vs adj init x = ⋃_{x →* y} init(y)`. -/
theorem traverseDeRemer_val_eq_reachInit {vs : List V} {adj : V → List V} {init : V → Finset α}
    (hclosed : ClosedAdj vs adj) {x : V} (hx : x ∈ vs) :
    (traverseDeRemer vs adj init).val x = reachInit vs adj init x := by
  let initSt : DPState V α := ⟨[], fun _ ↦ 0, fun _ ↦ ∅⟩
  have hinit_inv : DPInv vs adj init ∅ initSt := by
    refine ⟨List.nodup_nil, by simp [initSt], by simp, by simp [initSt], by simp [initSt],
      by simp [initSt], by simp [initSt], by simp [initSt], by simp [initSt],
      by simp [initSt], by simp [initSt], by simp [initSt]⟩
  have hfold : ∀ (rem done : List V) (st : DPState V α),
      (∀ u ∈ rem, u ∈ vs) →
      DPInv vs adj init ∅ st →
      st.stack = [] →
      (∀ u ∈ done, st.scc u = ⊤) →
      let st' := rem.foldl
        (fun s v ↦ if s.scc v = 0 then dpSearchAux adj init vs.length v s else s) st
      DPInv vs adj init ∅ st' ∧ st'.stack = [] ∧ ∀ u ∈ rem ++ done, st'.scc u = ⊤ := by
    intro rem
    induction rem with
    | nil =>
      intro done st _ hinv hst hdone
      exact ⟨hinv, hst, hdone⟩
    | cons u us ih =>
      intro done st hsub hinv hst hdone
      have hu_vs : u ∈ vs := hsub u List.mem_cons_self
      let st₁ := if st.scc u = 0 then dpSearchAux adj init vs.length u st else st
      have hst₁ : DPInv vs adj init ∅ st₁ ∧ st₁.stack = [] ∧
          ∀ w ∈ u :: done, st₁.scc w = ⊤ := by
        by_cases hu0 : st.scc u = 0
        · simp only [st₁, hu0, ↓reduceIte]
          have hcnt : unvisitedCount vs st ≤ vs.length :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans (List.toFinset_card_le vs)
          have hrec := dpSearchAux_spec hclosed vs.length hinv hu_vs hu0 hcnt
          rcases hrec with ⟨hinv₁, hext₁, hu_ne0, _, htop_stack⟩
          -- Since `active = ∅` and `st.stack = []`, `u` MUST be finished (`st₁.scc u = ⊤`)!
          have hu_top : (dpSearchAux adj init vs.length u st).scc u = ⊤ := by
            by_contra hntop
            have hu_st : u ∈ (dpSearchAux adj init vs.length u st).stack :=
              (hinv₁.mem_stack_iff u).mpr ⟨hu_ne0, hntop⟩
            -- Wait: `active = ∅`, so `u` is passive, so `scc u < depth u`!
            -- Take the vertex `v ∈ stack` with minimum `stackDepth`!
            have hne : (dpSearchAux adj init vs.length u st).stack ≠ [] :=
              List.ne_nil_of_mem hu_st
            -- The bottom of `stack` has `stackDepth = 1`, contradicting `scc b < 1` and `scc b ≠ 0`
            have hbot : ∀ {stk : List V}, stk.Nodup → stk ≠ [] →
                ∃ b ∈ stk, stackDepth stk b = 1 := by
              intro stk hnd hne
              induction stk with
              | nil => cases hne rfl
              | cons a as iha =>
                rw [List.nodup_cons] at hnd
                cases as with
                | nil => exact ⟨a, List.mem_cons_self, by simp [stackDepth]⟩
                | cons c cs =>
                  rcases iha hnd.2 (List.cons_ne_nil _ _) with ⟨b, hb, hbd⟩
                  have hba : b ≠ a := fun h ↦ hnd.1 (h ▸ hb)
                  refine ⟨b, List.mem_cons_of_mem _ hb, ?_⟩
                  simp only [stackDepth, hba, ↓reduceIte]
                  exact hbd
            rcases hbot hinv₁.stack_nodup hne with ⟨b, hb, hbd⟩
            have hblt := hinv₁.passive_lt b hb (by simp)
            rw [hbd] at hblt
            rcases hinv₁.lowlink_reach b hb with ⟨w, hw, hwd, _⟩
            rw [← hwd] at hblt
            have hwpos : 1 ≤ stackDepth _ w := stackDepth_pos_of_mem hw
            have hwlt : stackDepth _ w < 1 := WithTop.coe_lt_coe.mp hblt
            omega
          refine ⟨hinv₁, htop_stack hu_top |>.trans hst, fun w hw ↦ ?_⟩
          rcases List.mem_cons.mp hw with rfl | hwd
          · exact hu_top
          · exact (hext₁.finished_mono w (hdone w hwd)).1
        · simp only [st₁, hu0, ↓reduceIte]
          have hu_top : st.scc u = ⊤ := by
            by_contra hntop
            have := (hinv.mem_stack_iff u).mpr ⟨hu0, hntop⟩
            rw [hst] at this; cases this
          refine ⟨hinv, hst, fun w hw ↦ ?_⟩
          rcases List.mem_cons.mp hw with rfl | hwd
          · exact hu_top
          · exact hdone w hwd
      have hrec := ih (u :: done) st₁ (fun w hw ↦ hsub w (List.mem_cons_of_mem _ hw))
        hst₁.1 hst₁.2.1 hst₁.2.2
      refine ⟨hrec.1, hrec.2.1, fun w hw ↦ hrec.2.2 w ?_⟩
      simp only [List.mem_append, List.mem_cons] at hw ⊢
      tauto
  have hres := hfold vs [] initSt (fun _ h ↦ h) hinit_inv rfl (by simp)
  have hx_top : (traverseDeRemer vs adj init).scc x = ⊤ := hres.2.2 x (by simp [hx])
  exact (hres.1.finished_spec x hx_top).1

/-- Algorithm 6 computes the unique least solution of the dependency-graph equation system. -/
theorem traverseDeRemer_eq_leastSolution {vs : List V} {adj : V → List V} {init : V → Finset α}
    (hclosed : ClosedAdj vs adj) :
    IsGraphSolution vs adj init (traverseDeRemer vs adj init).val ∧
    ∀ f : V → Finset α, IsGraphSolution vs adj init f →
      ∀ x ∈ vs, (traverseDeRemer vs adj init).val x ⊆ f x := by
  refine ⟨fun x hx ↦ ?_, fun f hf x hx ↦ ?_⟩
  · rw [traverseDeRemer_val_eq_reachInit hclosed hx]
    refine ⟨init_subset_reachInit hx, fun y hy ↦ ?_⟩
    rw [traverseDeRemer_val_eq_reachInit hclosed (hclosed x hx y hy)]
    exact reachInit_mono_of_edge hy
  · rw [traverseDeRemer_val_eq_reachInit hclosed hx]
    exact reachInit_le_of_isGraphSolution hclosed hf hx

/-- Vertices in the same strongly connected component receive identical values under Algorithm 6. -/
theorem traverseDeRemer_val_eq_of_stronglyConnected {vs : List V} {adj : V → List V}
    {init : V → Finset α} (hclosed : ClosedAdj vs adj) {x y : V}
    (hx : x ∈ vs) (hy : y ∈ vs) (hsc : StronglyConnected adj x y) :
    (traverseDeRemer vs adj init).val x = (traverseDeRemer vs adj init).val y := by
  rw [traverseDeRemer_val_eq_reachInit hclosed hx, traverseDeRemer_val_eq_reachInit hclosed hy]
  exact reachInit_eq_of_stronglyConnected hsc

end Correctness

end Papers.arxiv_1807_05555
