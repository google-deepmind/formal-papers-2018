module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Cliff Liu, Robert E. Tarjan, "Simple
   Concurrent Labeling Algorithms for Connected Components", arXiv:1812.06177,
   https://arxiv.org/abs/1812.06177. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Algorithmic Framework, Diameter Lower Bound, and Label Forests

This module formalizes Section 2 of S. Cliff Liu and Robert E. Tarjan,
*Simple Concurrent Labeling Algorithms for Connected Components* (`arXiv:1812.06177`).

## Main definitions

* `Entity`, `KnowledgeState`, `initialKnowledge`, `IsValidKnowledgeStep`,
  `ComputesConnectedComponentsIn`: the synchronous message-passing (MPC) knowledge-propagation
  framework of Section 2.
* `maxComponentDiam`: the maximum of the diameters of the connected components of a simple graph.
* `IsMinLabeling`, `isRoot`, `isChild`, `isChildOf`, `isLeaf`, `isFlat`, `shortcut`, `treeRoot`,
  `treeDepth`, `treeVerts`, `treeHeight`, `flatten`, `shortcutStepsToFlat`: canonical label-forest
  definitions on a finite linearly ordered vertex set.

## Main results

* `lower_bound`: computing connected components in the synchronous MPC
  framework takes at least `max 1 (Real.logb 2 d - 1)` steps (specifically `1 ≤ k` and
  `d < 2 ^ (k + 1)`), where `d` is the maximum of the diameters of the connected components.
* `treeDepth_shortcut`, `treeHeight_shortcut`, `isFlat_iterate_shortcut_iff`,
  `shortcutStepsToFlat_le_clog`: exact halving and flattening properties of `shortcut`.
-/

public section

namespace Papers.arxiv_1812_06177

/-! ### Section 2.1: Synchronous MPC Knowledge Model and Diameter Lower Bound -/

section MPCLowerBound

variable {V : Type*}

/-- An active participant in the Section 2 synchronous MPC model is either a vertex or an edge
of the input graph `G`. -/
inductive Entity (G : SimpleGraph V) where
  /-- A vertex process. -/
  | vertex (v : V)
  /-- An edge process. -/
  | edge (e : G.edgeSet)

/-- The base vertices owned by an entity (`{v}` for a vertex `v`, and `{a, b}` for an edge
`s(a, b)`). -/
def Entity.verts {G : SimpleGraph V} : Entity G → Set V
  | .vertex v => {v}
  | .edge e => {u | u ∈ e.1}

/-- The knowledge state of all vertices and edges after a round of synchronous message passing. -/
@[ext]
structure KnowledgeState (G : SimpleGraph V) where
  /-- Set of vertices known to each entity. -/
  knowsV : Entity G → Set V
  /-- Set of edges known to each entity. -/
  knowsE : Entity G → Set G.edgeSet

/-- Whether entity `y` knows about entity `x` in knowledge state `s`. -/
def Entity.knownBy {G : SimpleGraph V} (s : KnowledgeState G) (y x : Entity G) : Prop :=
  match x with
  | .vertex v => v ∈ s.knowsV y
  | .edge e => e ∈ s.knowsE y

lemma entity_knownBy_vertex {G : SimpleGraph V} (s : KnowledgeState G) (y : Entity G) (v : V) :
    Entity.knownBy s y (.vertex v) ↔ v ∈ s.knowsV y :=
  Iff.rfl

lemma entity_knownBy_edge {G : SimpleGraph V} (s : KnowledgeState G) (y : Entity G)
    (e : G.edgeSet) :
    Entity.knownBy s y (.edge e) ↔ e ∈ s.knowsE y :=
  Iff.rfl

/-- Initial knowledge state: each vertex knows only itself, and each edge knows only its two
endpoints and itself. -/
def initialKnowledge (G : SimpleGraph V) : KnowledgeState G where
  knowsV
    | .vertex v => {v}
    | .edge e => {u | u ∈ e.1}
  knowsE
    | .vertex _ => ∅
    | .edge e => {e}

lemma initialKnowledge_knowsV_vertex (G : SimpleGraph V) (v : V) :
    (initialKnowledge G).knowsV (.vertex v) = {v} := by
  unfold initialKnowledge; rfl

lemma initialKnowledge_knowsV_edge (G : SimpleGraph V) (e : G.edgeSet) :
    (initialKnowledge G).knowsV (.edge e) = {u | u ∈ e.1} := by
  unfold initialKnowledge; rfl

lemma initialKnowledge_knowsE_vertex (G : SimpleGraph V) (v : V) :
    (initialKnowledge G).knowsE (.vertex v) = ∅ := by
  unfold initialKnowledge; rfl

lemma initialKnowledge_knowsE_edge (G : SimpleGraph V) (e : G.edgeSet) :
    (initialKnowledge G).knowsE (.edge e) = {e} := by
  unfold initialKnowledge; rfl

/-- One synchronous message-passing step: each entity retains its knowledge and may learn any
vertex or edge sent to it by an entity that already knows both the recipient and the payload. -/
def IsValidKnowledgeStep (G : SimpleGraph V) (s s' : KnowledgeState G) : Prop :=
  (∀ x w, w ∈ s'.knowsV x →
    w ∈ s.knowsV x ∨ ∃ y : Entity G, Entity.knownBy s y x ∧ w ∈ s.knowsV y) ∧
  (∀ x e, e ∈ s'.knowsE x →
    e ∈ s.knowsE x ∨ ∃ y : Entity G, Entity.knownBy s y x ∧ e ∈ s.knowsE y)

lemma isValidKnowledgeStep_iff (G : SimpleGraph V) (s s' : KnowledgeState G) :
    IsValidKnowledgeStep G s s' ↔
      (∀ x w, w ∈ s'.knowsV x →
        w ∈ s.knowsV x ∨ ∃ y : Entity G, Entity.knownBy s y x ∧ w ∈ s.knowsV y) ∧
      (∀ x e, e ∈ s'.knowsE x →
        e ∈ s.knowsE x ∨ ∃ y : Entity G, Entity.knownBy s y x ∧ e ∈ s.knowsE y) :=
  Iff.rfl

/-- Two entities are within extended graph distance `r` if some base vertex of the first is within
extended distance `r` of some base vertex of the second. -/
def WithinRadius (G : SimpleGraph V) (r : ℕ) (x y : Entity G) : Prop :=
  ∃ a ∈ Entity.verts x, ∃ b ∈ Entity.verts y, G.edist a b ≤ r

private lemma edist_le_one_of_mem_entity_verts {G : SimpleGraph V} {y : Entity G}
    {a b : V} (ha : a ∈ Entity.verts y) (hb : b ∈ Entity.verts y) :
    G.edist a b ≤ 1 := by
  cases y with
  | vertex v =>
    have ha' : a = v := ha
    have hb' : b = v := hb
    subst ha'; subst hb'
    simp
  | edge e =>
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : G.Adj u w := he
      have ha' : a = u ∨ a = w := Sym2.mem_iff.mp ha
      have hb' : b = u ∨ b = w := Sym2.mem_iff.mp hb
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · simp
      · exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
      · exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm).le
      · simp

private lemma withinRadius_trans_step {G : SimpleGraph V} {r : ℕ} {x y z : Entity G}
    (hxy : WithinRadius G r y x) (hyz : WithinRadius G r y z) :
    WithinRadius G (2 * r + 1) x z := by
  rcases hxy with ⟨a₁, ha₁, b₁, hb₁, hd₁⟩
  rcases hyz with ⟨a₂, ha₂, b₂, hb₂, hd₂⟩
  refine ⟨b₁, hb₁, b₂, hb₂, ?_⟩
  have hmid : G.edist a₁ a₂ ≤ 1 := edist_le_one_of_mem_entity_verts ha₁ ha₂
  have h1 : G.edist b₁ a₁ ≤ r := by rwa [SimpleGraph.edist_comm]
  calc G.edist b₁ b₂
      ≤ G.edist b₁ a₁ + G.edist a₁ b₂ := SimpleGraph.edist_triangle
    _ ≤ G.edist b₁ a₁ + (G.edist a₁ a₂ + G.edist a₂ b₂) :=
        add_le_add_right SimpleGraph.edist_triangle _
    _ ≤ (r : ℕ∞) + ((1 : ℕ∞) + (r : ℕ∞)) :=
        add_le_add h1 (add_le_add hmid hd₂)
    _ = ((2 * r + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- Distance-doubling knowledge invariant after `k` steps: every known vertex or edge lies within
graph distance `2 ^ k - 1` of the knowing entity. -/
def KnowledgeWithinRadius (G : SimpleGraph V) (r : ℕ) (s : KnowledgeState G) : Prop :=
  (∀ x w, w ∈ s.knowsV x → WithinRadius G r x (.vertex w)) ∧
  (∀ x e, e ∈ s.knowsE x → WithinRadius G r x (.edge e))

private lemma knowledgeWithinRadius_initial (G : SimpleGraph V) :
    KnowledgeWithinRadius G 0 (initialKnowledge G) := by
  refine ⟨?_, ?_⟩
  · intro x w hw
    cases x with
    | vertex v =>
      have : w = v := hw
      subst this
      exact ⟨w, rfl, w, rfl, by simp⟩
    | edge e =>
      exact ⟨w, hw, w, rfl, by simp⟩
  · intro x e he
    cases x with
    | vertex v => exact False.elim he
    | edge e' =>
      have : e = e' := he
      subst this
      rcases e with ⟨e, he'⟩
      induction e using Sym2.ind with
      | _ u w =>
        exact ⟨u, Sym2.mem_mk_left u w, u, Sym2.mem_mk_left u w, by simp⟩

private lemma withinRadius_mono {G : SimpleGraph V} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {x y : Entity G} (h : WithinRadius G r₁ x y) : WithinRadius G r₂ x y := by
  rcases h with ⟨a, ha, b, hb, hd⟩
  exact ⟨a, ha, b, hb, hd.trans (Nat.cast_le.mpr hr)⟩

private lemma knowledgeWithinRadius_step {G : SimpleGraph V} {r : ℕ} {s s' : KnowledgeState G}
    (hs : KnowledgeWithinRadius G r s) (hstep : IsValidKnowledgeStep G s s') :
    KnowledgeWithinRadius G (2 * r + 1) s' := by
  have hle : r ≤ 2 * r + 1 := by omega
  refine ⟨?_, ?_⟩
  · intro x w hw
    rcases hstep.1 x w hw with h0 | ⟨y, hyx, hyw⟩
    · exact withinRadius_mono hle (hs.1 x w h0)
    · have h1 : WithinRadius G r y x := by
        cases x with
        | vertex v => exact hs.1 y v hyx
        | edge e => exact hs.2 y e hyx
      exact withinRadius_trans_step h1 (hs.1 y w hyw)
  · intro x e he
    rcases hstep.2 x e he with h0 | ⟨y, hyx, hye⟩
    · exact withinRadius_mono hle (hs.2 x e h0)
    · have h1 : WithinRadius G r y x := by
        cases x with
        | vertex v => exact hs.1 y v hyx
        | edge e' => exact hs.2 y e' hyx
      exact withinRadius_trans_step h1 (hs.2 y e hye)

/-- An execution of `k` synchronous MPC steps computes the connected components of `G` via
labeling `label` if it starts from `initialKnowledge G`, takes `k` valid knowledge steps, labels
vertices identically iff they lie in the same component, chooses each component's label from
within that component, and ends with every vertex knowing its assigned label. -/
def ComputesConnectedComponentsIn (G : SimpleGraph V) (k : ℕ) (label : V → V) : Prop :=
  ∃ s : Fin (k + 1) → KnowledgeState G,
    s 0 = initialKnowledge G ∧
    (∀ i : Fin k, IsValidKnowledgeStep G (s i.castSucc) (s i.succ)) ∧
    (∀ u v, G.Reachable u v ↔ label u = label v) ∧
    (∀ v, G.Reachable v (label v)) ∧
    (∀ v, label v ∈ (s (Fin.last k)).knowsV (.vertex v))

lemma computesConnectedComponentsIn_iff (G : SimpleGraph V) (k : ℕ) (label : V → V) :
    ComputesConnectedComponentsIn G k label ↔
      ∃ s : Fin (k + 1) → KnowledgeState G,
        s 0 = initialKnowledge G ∧
        (∀ i : Fin k, IsValidKnowledgeStep G (s i.castSucc) (s i.succ)) ∧
        (∀ u v, G.Reachable u v ↔ label u = label v) ∧
        (∀ v, G.Reachable v (label v)) ∧
        (∀ v, label v ∈ (s (Fin.last k)).knowsV (.vertex v)) :=
  Iff.rfl

/-- After `k` synchronous MPC steps from `initialKnowledge G`, any vertex `w` known by vertex `v`
satisfies `G.edist v w ≤ 2 ^ k - 1`. -/
theorem edist_le_two_pow_sub_one_of_knowsV {G : SimpleGraph V} {k : ℕ}
    {s : Fin (k + 1) → KnowledgeState G}
    (h0 : s 0 = initialKnowledge G)
    (hsteps : ∀ i : Fin k, IsValidKnowledgeStep G (s i.castSucc) (s i.succ))
    {v w : V} (hw : w ∈ (s (Fin.last k)).knowsV (.vertex v)) :
    G.edist v w ≤ (2 ^ k - 1 : ℕ) := by
  have hinv : ∀ i : Fin (k + 1), KnowledgeWithinRadius G (2 ^ i.val - 1) (s i) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      simpa [h0] using knowledgeWithinRadius_initial G
    | succ j ih =>
      have hstep := knowledgeWithinRadius_step ih (hsteps j)
      have hpow : 2 * (2 ^ j.val - 1) + 1 = 2 ^ (j.val + 1) - 1 := by
        have hpos : 1 ≤ 2 ^ j.val := Nat.one_le_two_pow
        omega
      simpa [Fin.val_succ, hpow] using hstep
  have hr := (hinv (Fin.last k)).1 (.vertex v) w hw
  rcases hr with ⟨a, ha, b, hb, hd⟩
  have ha' : a = v := ha
  have hb' : b = w := hb
  subst ha'; subst hb'
  simpa using hd

/-- The maximum of the diameters of the connected components of a finite simple graph `G`,
defined as the supremum of `G.dist u v` over all reachable vertex pairs `(u, v)`. -/
noncomputable def maxComponentDiam [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (fun p : V × V ↦ G.dist p.1 p.2)

/-- Every vertex pair has graph distance at most `maxComponentDiam G`. -/
lemma dist_le_maxComponentDiam [Fintype V] (G : SimpleGraph V) (u v : V) :
    G.dist u v ≤ maxComponentDiam G :=
  Finset.le_sup (f := fun p : V × V ↦ G.dist p.1 p.2) (Finset.mem_univ (u, v))

/-- For a finite connected graph, `maxComponentDiam G` agrees with `G.diam`. -/
theorem maxComponentDiam_eq_diam [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    maxComponentDiam G = G.diam := by
  classical
  have hediam : G.ediam ≠ ⊤ := (SimpleGraph.connected_iff_ediam_ne_top).mp hconn
  apply le_antisymm
  · refine Finset.sup_le fun p _ ↦ ?_
    exact SimpleGraph.dist_le_diam hediam
  · rcases G.exists_dist_eq_diam with ⟨u, v, huv⟩
    rw [← huv]
    exact Finset.le_sup (f := fun p : V × V ↦ G.dist p.1 p.2) (Finset.mem_univ (u, v))

/-- Every pair of vertices at distance `d` in `G` has one endpoint at distance at least `d / 2`
from any vertex `u` in the same connected component. -/
lemma exists_two_mul_dist_ge {G : SimpleGraph V} {x y u : V}
    (hxu : G.Reachable x u) (hyu : G.Reachable y u) :
    ∃ v : V, G.Reachable v u ∧ G.dist x y ≤ 2 * G.dist v u := by
  have htri : G.dist x y ≤ G.dist x u + G.dist u y := hxu.dist_triangle_left y
  rw [SimpleGraph.dist_comm (u := u) (v := y)] at htri
  by_cases h : G.dist x u ≤ G.dist y u
  · exact ⟨y, hyu, by omega⟩
  · exact ⟨x, hxu, by omega⟩

/-- **Theorem 1:** Computing connected components in the synchronous MPC
framework takes `Ω(lg d)` steps, where `d = maxComponentDiam G` is the maximum of the diameters
of the connected components. Concretely, if `d ≥ 1` and an algorithm computes connected components
in `k` steps, then `1 ≤ k`, `d < 2 ^ (k + 1)`, and `Real.logb 2 d - 1 ≤ k`. -/
theorem lower_bound [Fintype V] {G : SimpleGraph V} {k : ℕ} {label : V → V}
    (hd : 1 ≤ maxComponentDiam G)
    (hcomp : ComputesConnectedComponentsIn G k label) :
    1 ≤ k ∧ maxComponentDiam G < 2 ^ (k + 1) ∧
      Real.logb 2 (maxComponentDiam G : ℝ) - 1 ≤ (k : ℝ) := by
  classical
  rcases hcomp with ⟨s, h0, hsteps, hsame, hreach, hknows⟩
  have hne : (Finset.univ : Finset (V × V)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [maxComponentDiam, hempty] at hd
  obtain ⟨⟨x, y⟩, -, hxy⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun p : V × V ↦ G.dist p.1 p.2)
  have hdist_eq : G.dist x y = maxComponentDiam G := hxy.symm
  have hdist_pos : 0 < G.dist x y := by omega
  have hxy_reach : G.Reachable x y := SimpleGraph.Reachable.of_dist_ne_zero (by omega)
  set u := label x
  have hxu : G.Reachable x u := hreach x
  have hyu : G.Reachable y u := by
    have hly : label y = u := (hsame x y).mp hxy_reach |>.symm
    simpa [hly] using hreach y
  obtain ⟨v, hvu, h2dist⟩ := exists_two_mul_dist_ge hxu hyu
  have hlv : label v = u := by
    have hvx : G.Reachable v x := hvu.trans hxu.symm
    exact (hsame v x).mp hvx
  have hv_knows : u ∈ (s (Fin.last k)).knowsV (.vertex v) := by
    rw [← hlv]
    exact hknows v
  have hed : G.edist v u ≤ (2 ^ k - 1 : ℕ) :=
    edist_le_two_pow_sub_one_of_knowsV h0 hsteps hv_knows
  have hdv : G.dist v u ≤ 2 ^ k - 1 := by
    rw [← hvu.coe_dist_eq_edist] at hed
    exact Nat.cast_le.mp hed
  have hdist_le : maxComponentDiam G ≤ 2 * (2 ^ k - 1) := by omega
  have hk_ge_one : 1 ≤ k := by
    by_contra hk0
    have hkzero : k = 0 := by omega
    subst hkzero
    simp at hdist_le
    omega
  have hd_lt_pow : maxComponentDiam G < 2 ^ (k + 1) := by
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  have hlog : Real.logb 2 (maxComponentDiam G : ℝ) - 1 ≤ (k : ℝ) := by
    have hd_pos_r : (0 : ℝ) < (maxComponentDiam G : ℝ) := by positivity
    have hlog_lt : Real.logb 2 (maxComponentDiam G : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hd_pos_r, Real.rpow_natCast]
      exact_mod_cast hd_lt_pow
    push_cast at hlog_lt
    linarith
  exact ⟨hk_ge_one, hd_lt_pow, hlog⟩

end MPCLowerBound

/-! ### Section 2.2: Label Forests, Roots, Depth, Height, and Shortcutting -/

section LabelForestBasic

variable {V : Type*}

/-- Minimum-labeling invariant: every vertex's parent is at most itself (`v.p ≤ v`).
This guarantees that the label digraph has no cycles other than self-loops at roots. -/
def IsMinLabeling [LinearOrder V] (p : V → V) : Prop :=
  ∀ v : V, p v ≤ v

/-- A vertex is a *root* if its parent is itself (`v.p = v`). -/
def isRoot (p : V → V) (v : V) : Prop :=
  p v = v

/-- A vertex is a *child* (non-root) if its parent differs from itself (`v.p ≠ v`). -/
def isChild (p : V → V) (v : V) : Prop :=
  p v ≠ v

/-- `v` is a child of `w` if `v ≠ w` and `v.p = w`. -/
def isChildOf (p : V → V) (v w : V) : Prop :=
  v ≠ w ∧ p v = w

/-- A vertex is a *leaf* if it is a non-root with no children. -/
def isLeaf (p : V → V) (v : V) : Prop :=
  p v ≠ v ∧ ∀ w : V, p w ≠ v

/-- A label forest is *flat* if every vertex's parent is a root (`v.p.p = v.p`). -/
def isFlat (p : V → V) : Prop :=
  ∀ v : V, p (p v) = p v

/-- One `\textsc{shortcut}` step replaces each vertex's parent by its grandparent. -/
@[expose]
def shortcut (p : V → V) : V → V :=
  fun v ↦ p (p v)

lemma isMinLabeling_iff [LinearOrder V] {p : V → V} :
    IsMinLabeling p ↔ ∀ v : V, p v ≤ v :=
  Iff.rfl

lemma IsMinLabeling.le [LinearOrder V] {p : V → V} (hp : IsMinLabeling p) (v : V) :
    p v ≤ v :=
  hp v

lemma isRoot_iff {p : V → V} {v : V} : isRoot p v ↔ p v = v :=
  Iff.rfl

lemma isChild_iff {p : V → V} {v : V} : isChild p v ↔ p v ≠ v :=
  Iff.rfl

lemma isChildOf_iff {p : V → V} {v w : V} : isChildOf p v w ↔ v ≠ w ∧ p v = w :=
  Iff.rfl

lemma isLeaf_iff {p : V → V} {v : V} : isLeaf p v ↔ p v ≠ v ∧ ∀ w : V, p w ≠ v :=
  Iff.rfl

lemma isFlat_iff {p : V → V} : isFlat p ↔ ∀ v : V, p (p v) = p v :=
  Iff.rfl

lemma shortcut_eq (p : V → V) (v : V) : shortcut p v = p (p v) :=
  rfl

lemma isFlat_iff_shortcut_eq {p : V → V} :
    isFlat p ↔ shortcut p = p := by
  constructor
  · intro h; funext v; exact h v
  · intro h v; exact congrFun h v

lemma iterate_eq_of_root {p : V → V} {v : V} (hr : p v = v) (k : ℕ) :
    p^[k] v = v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hr]

lemma isMinLabeling_id [LinearOrder V] : IsMinLabeling (id : V → V) :=
  fun _ ↦ le_rfl

lemma isMinLabeling_shortcut [LinearOrder V] {p : V → V} (hp : IsMinLabeling p) :
    IsMinLabeling (shortcut p) :=
  fun v ↦ (hp (p v)).trans (hp v)

lemma isMinLabeling_iterate_shortcut [LinearOrder V] {p : V → V} (hp : IsMinLabeling p) (k : ℕ) :
    IsMinLabeling (shortcut^[k] p) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact isMinLabeling_shortcut ih

lemma IsMinLabeling.iterate_antitone [LinearOrder V] {p : V → V} (hp : IsMinLabeling p) (v : V) :
    Antitone (fun k : ℕ ↦ p^[k] v) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact hp _

lemma IsMinLabeling.lt_of_ne [LinearOrder V] {p : V → V} (hp : IsMinLabeling p) {v : V}
    (hne : p v ≠ v) :
    p v < v :=
  lt_of_le_of_ne (hp v) hne

end LabelForestBasic

section LabelForest

variable {V : Type*} [Fintype V] [LinearOrder V]

instance instDecidablePredIsRoot (p : V → V) : DecidablePred (isRoot p) :=
  fun v ↦ inferInstanceAs (Decidable (p v = v))

instance instDecidablePredIsChild (p : V → V) : DecidablePred (isChild p) :=
  fun v ↦ inferInstanceAs (Decidable (p v ≠ v))

instance instDecidablePredIsLeaf (p : V → V) : DecidablePred (isLeaf p) :=
  fun v ↦ inferInstanceAs (Decidable (p v ≠ v ∧ ∀ w, p w ≠ v))

instance instDecidableIsFlat (p : V → V) : Decidable (isFlat p) :=
  inferInstanceAs (Decidable (∀ v, p (p v) = p v))

private lemma card_lt_strict_decrease {p : V → V} (hp : IsMinLabeling p) {v : V}
    (hne : p v ≠ v) :
    (Finset.univ.filter (· < p v)).card < (Finset.univ.filter (· < v)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  have hlt : p v < v := hp.lt_of_ne hne
  refine ⟨fun w hw ↦ ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.trans hlt
  · intro heq
    have hmem : p v ∈ Finset.univ.filter (· < v) := by simp [hlt]
    rw [← heq] at hmem
    simp at hmem

private lemma card_lt_lt_card (v : V) :
    (Finset.univ.filter (· < v)).card < Fintype.card V := by
  have hsub : Finset.univ.filter (· < v) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
    have hmem : v ∈ Finset.univ.filter (· < v) := by rw [heq]; exact Finset.mem_univ v
    simp at hmem
  exact Finset.card_lt_card hsub

/-- Fuel-bounded auxiliary definition for the depth of a vertex in its label tree. -/
def treeDepthAux (p : V → V) : ℕ → V → ℕ
  | 0, _ => 0
  | n + 1, v => if p v = v then 0 else treeDepthAux p n (p v) + 1

private lemma treeDepthAux_eq_of_ge {p : V → V} (hp : IsMinLabeling p) :
    ∀ m₁ m₂ : ℕ, ∀ v : V,
      (Finset.univ.filter (· < v)).card ≤ m₁ →
      (Finset.univ.filter (· < v)).card ≤ m₂ →
      treeDepthAux p m₁ v = treeDepthAux p m₂ v := by
  intro m₁
  induction m₁ with
  | zero =>
    intro m₂ v hm₁ hm₂
    have hmin : ∀ w : V, ¬ w < v := by
      intro w hw
      have hpos : 0 < (Finset.univ.filter (· < v)).card :=
        Finset.card_pos.mpr ⟨w, by simp [hw]⟩
      omega
    have hroot : p v = v := by
      by_contra hne
      exact hmin (p v) (hp.lt_of_ne hne)
    cases m₂ with
    | zero => rfl
    | succ m₂ => simp [treeDepthAux, hroot]
  | succ m₁ ih =>
    intro m₂ v hm₁ hm₂
    cases m₂ with
    | zero =>
      have hmin : ∀ w : V, ¬ w < v := by
        intro w hw
        have hpos : 0 < (Finset.univ.filter (· < v)).card :=
          Finset.card_pos.mpr ⟨w, by simp [hw]⟩
        omega
      have hroot : p v = v := by
        by_contra hne
        exact hmin (p v) (hp.lt_of_ne hne)
      simp [treeDepthAux, hroot]
    | succ m₂ =>
      simp only [treeDepthAux]
      split_ifs with hroot
      · rfl
      · have hdec := card_lt_strict_decrease hp hroot
        congr 1
        exact ih m₂ (p v) (by omega) (by omega)

/-- The depth of vertex `v` in its label tree: the number of tree arcs on the path from `v` to
the root of its tree. -/
def treeDepth (p : V → V) (v : V) : ℕ :=
  treeDepthAux p (Fintype.card V) v

/-- The root of the label tree containing vertex `v`. -/
def treeRoot (p : V → V) (v : V) : V :=
  p^[Fintype.card V] v

/-- The set of vertices in the label tree rooted at `r`. -/
def treeVerts (p : V → V) (r : V) : Finset V :=
  Finset.univ.filter (fun v ↦ treeRoot p v = r)

/-- The height of the label tree rooted at `r`: maximum depth of any vertex in the tree. -/
def treeHeight (p : V → V) (r : V) : ℕ :=
  (treeVerts p r).sup (treeDepth p)

/-- The maximum tree height across the entire label forest. -/
def maxTreeHeight (p : V → V) : ℕ :=
  Finset.univ.sup (treeDepth p)

/-- Flattening a label forest by repeating `shortcut` until every tree is flat. -/
def flatten (p : V → V) : V → V :=
  shortcut^[Fintype.card V] p

/-- Number of `shortcut` iterations needed for a label forest to become flat (0 if already flat). -/
def shortcutStepsToFlat (p : V → V) : ℕ :=
  Nat.clog 2 (maxTreeHeight p)

lemma treeDepth_of_isRoot {p : V → V} {v : V} (hr : p v = v) :
    treeDepth p v = 0 := by
  unfold treeDepth
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  cases hcard : Fintype.card V with
  | zero => omega
  | succ n => simp [treeDepthAux, hr]

lemma treeDepth_of_ne {p : V → V} (hp : IsMinLabeling p) {v : V} (hne : p v ≠ v) :
    treeDepth p v = treeDepth p (p v) + 1 := by
  unfold treeDepth
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcard_pos)
  rw [hm]
  conv_lhs => rw [treeDepthAux]
  simp only [hne, ↓reduceIte]
  have hdec := card_lt_strict_decrease hp hne
  have hlt := card_lt_lt_card v
  have hm1 : (Finset.univ.filter (· < p v)).card ≤ m := by omega
  have hm2 : (Finset.univ.filter (· < p v)).card ≤ m + 1 := by omega
  rw [treeDepthAux_eq_of_ge hp m (m + 1) (p v) hm1 hm2]

lemma treeDepth_eq_zero_iff {p : V → V} (hp : IsMinLabeling p) {v : V} :
    treeDepth p v = 0 ↔ p v = v := by
  constructor
  · intro h
    by_contra hne
    rw [treeDepth_of_ne hp hne] at h
    omega
  · exact treeDepth_of_isRoot

lemma treeDepth_le_card_lt {p : V → V} (hp : IsMinLabeling p) (v : V) :
    treeDepth p v ≤ (Finset.univ.filter (· < v)).card := by
  have hgen : ∀ k (u : V), (Finset.univ.filter (· < u)).card ≤ k → treeDepth p u ≤ k := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have hroot : p u = u := by
        by_contra hne
        have hpos : 0 < (Finset.univ.filter (· < u)).card :=
          Finset.card_pos.mpr ⟨p u, by simp [hp.lt_of_ne hne]⟩
        omega
      simp [treeDepth_of_isRoot hroot]
    | succ k ih =>
      intro u hu
      by_cases hroot : p u = u
      · simp [treeDepth_of_isRoot hroot]
      · rw [treeDepth_of_ne hp hroot]
        have hdec := card_lt_strict_decrease hp hroot
        have := ih (p u) (by omega)
        omega
  exact hgen _ v le_rfl

lemma treeDepth_lt_card {p : V → V} (hp : IsMinLabeling p) (v : V) :
    treeDepth p v < Fintype.card V :=
  (treeDepth_le_card_lt hp v).trans_lt (card_lt_lt_card v)

lemma iterate_treeDepth_isRoot {p : V → V} (hp : IsMinLabeling p) (v : V) :
    p (p^[treeDepth p v] v) = p^[treeDepth p v] v := by
  have hgen : ∀ d (u : V), treeDepth p u = d → p (p^[d] u) = p^[d] u := by
    intro d
    induction d with
    | zero =>
      intro u hu
      simpa using (treeDepth_eq_zero_iff hp).mp hu
    | succ d ih =>
      intro u hu
      have hne : p u ≠ u := by
        intro hr
        rw [treeDepth_of_isRoot hr] at hu
        omega
      have hpu : treeDepth p (p u) = d := by
        rw [treeDepth_of_ne hp hne] at hu
        omega
      rw [Function.iterate_succ_apply]
      exact ih (p u) hpu
  exact hgen (treeDepth p v) v rfl

lemma iterate_eq_of_ge_treeDepth {p : V → V} (hp : IsMinLabeling p) {v : V} {k : ℕ}
    (hk : treeDepth p v ≤ k) :
    p^[k] v = p^[treeDepth p v] v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, Function.iterate_add_apply]
  exact iterate_eq_of_root (iterate_treeDepth_isRoot hp v) m

lemma treeRoot_eq_iterate_treeDepth {p : V → V} (hp : IsMinLabeling p) (v : V) :
    treeRoot p v = p^[treeDepth p v] v :=
  iterate_eq_of_ge_treeDepth hp (treeDepth_lt_card hp v).le

lemma isRoot_treeRoot {p : V → V} (hp : IsMinLabeling p) (v : V) :
    p (treeRoot p v) = treeRoot p v := by
  rw [treeRoot_eq_iterate_treeDepth hp v]
  exact iterate_treeDepth_isRoot hp v

lemma treeRoot_of_isRoot {p : V → V} (hp : IsMinLabeling p) {v : V} (hr : p v = v) :
    treeRoot p v = v := by
  rw [treeRoot_eq_iterate_treeDepth hp v, treeDepth_of_isRoot hr]
  rfl

lemma treeRoot_eq_self_iff {p : V → V} (hp : IsMinLabeling p) {v : V} :
    treeRoot p v = v ↔ p v = v := by
  constructor
  · intro h
    have := isRoot_treeRoot hp v
    rwa [h] at this
  · exact treeRoot_of_isRoot hp

lemma treeRoot_parent {p : V → V} (hp : IsMinLabeling p) (v : V) :
    treeRoot p (p v) = treeRoot p v := by
  by_cases hr : p v = v
  · rw [hr]
  · rw [treeRoot_eq_iterate_treeDepth hp v, treeDepth_of_ne hp hr,
      Function.iterate_succ_apply, ← treeRoot_eq_iterate_treeDepth hp (p v)]

lemma treeRoot_iterate {p : V → V} (hp : IsMinLabeling p) (k : ℕ) (v : V) :
    treeRoot p (p^[k] v) = treeRoot p v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', treeRoot_parent hp, ih]

lemma treeRoot_le {p : V → V} (hp : IsMinLabeling p) (v : V) :
    treeRoot p v ≤ v :=
  hp.iterate_antitone v (Nat.zero_le _)

lemma iterate_treeDepth_sub {p : V → V} (hp : IsMinLabeling p) (v : V) (k : ℕ) :
    treeDepth p (p^[k] v) = treeDepth p v - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases hr : p (p^[k] v) = p^[k] v
    · rw [hr, ih]
      have h0 : treeDepth p (p^[k] v) = 0 := treeDepth_of_isRoot hr
      omega
    · have hstep := treeDepth_of_ne hp hr
      omega

lemma iterate_eq_treeRoot_iff {p : V → V} (hp : IsMinLabeling p) (v : V) (k : ℕ) :
    p^[k] v = treeRoot p v ↔ treeDepth p v ≤ k := by
  constructor
  · intro h
    have hd : treeDepth p (p^[k] v) = 0 := by
      rw [h]
      exact treeDepth_of_isRoot (isRoot_treeRoot hp v)
    rw [iterate_treeDepth_sub hp] at hd
    omega
  · intro hk
    rw [treeRoot_eq_iterate_treeDepth hp v]
    exact iterate_eq_of_ge_treeDepth hp hk

lemma treeDepth_shortcut {p : V → V} (hp : IsMinLabeling p) (v : V) :
    treeDepth (shortcut p) v = (treeDepth p v + 1) / 2 := by
  have hgen : ∀ d (u : V), treeDepth p u = d →
      treeDepth (shortcut p) u = (d + 1) / 2 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u hu
      match d with
      | 0 =>
        have hr : p u = u := (treeDepth_eq_zero_iff hp).mp hu
        have hrs : shortcut p u = u := by simp [shortcut, hr]
        simp [treeDepth_of_isRoot hrs]
      | 1 =>
        have hne : p u ≠ u := by
          intro hr; rw [treeDepth_of_isRoot hr] at hu; omega
        have hpu0 : treeDepth p (p u) = 0 := by
          rw [treeDepth_of_ne hp hne] at hu; omega
        have hppu : p (p u) = p u := (treeDepth_eq_zero_iff hp).mp hpu0
        have hne_s : shortcut p u ≠ u := by simpa [shortcut, hppu] using hne
        have hroot_s : shortcut p (shortcut p u) = shortcut p u := by
          simp [shortcut, hppu]
        rw [treeDepth_of_ne (isMinLabeling_shortcut hp) hne_s, treeDepth_of_isRoot hroot_s]
      | d + 2 =>
        have hne1 : p u ≠ u := by
          intro hr; rw [treeDepth_of_isRoot hr] at hu; omega
        have hpu : treeDepth p (p u) = d + 1 := by
          rw [treeDepth_of_ne hp hne1] at hu; omega
        have hne2 : p (p u) ≠ p u := by
          intro hr; rw [treeDepth_of_isRoot hr] at hpu; omega
        have hppu : treeDepth p (p (p u)) = d := by
          rw [treeDepth_of_ne hp hne2] at hpu; omega
        have hne_s : shortcut p u ≠ u := by
          intro heq
          have hlt1 : p u < u := hp.lt_of_ne hne1
          have hle2 : p (p u) ≤ p u := hp (p u)
          exact ne_of_lt (hle2.trans_lt hlt1) heq
        rw [treeDepth_of_ne (isMinLabeling_shortcut hp) hne_s]
        have hrec := ih d (by omega) (p (p u)) hppu
        change treeDepth (shortcut p) (p (p u)) + 1 = (d + 2 + 1) / 2
        omega
  exact hgen (treeDepth p v) v rfl

lemma treeDepth_iterate_shortcut {p : V → V} (hp : IsMinLabeling p) (k : ℕ) (v : V) :
    treeDepth (shortcut^[k] p) v = (treeDepth p v + 2 ^ k - 1) / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      treeDepth_shortcut (isMinLabeling_iterate_shortcut hp k), ih]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
    rw [hpow, ← Nat.div_div_eq_div_mul]
    congr 1
    have h1 : (treeDepth p v + 2 ^ k - 1) / 2 ^ k + 1 =
        (treeDepth p v + 2 ^ k - 1 + 2 ^ k) / 2 ^ k :=
      (Nat.add_div_right _ hpos).symm
    rw [h1]
    congr 1
    omega

lemma treeRoot_shortcut {p : V → V} (hp : IsMinLabeling p) (v : V) :
    treeRoot (shortcut p) v = treeRoot p v := by
  have hstep : ∀ k (u : V), (shortcut p)^[k] u = p^[2 * k] u := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro u
      rw [Function.iterate_succ_apply', ih]
      change p (p (p^[2 * k] u)) = p^[2 * (k + 1)] u
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [h2, Function.iterate_succ_apply', Function.iterate_succ_apply']
  unfold treeRoot
  rw [hstep]
  have hd : treeDepth p v ≤ Fintype.card V := (treeDepth_lt_card hp v).le
  have hd2 : treeDepth p v ≤ 2 * Fintype.card V := by omega
  rw [iterate_eq_of_ge_treeDepth hp hd2, iterate_eq_of_ge_treeDepth hp hd]

lemma treeRoot_iterate_shortcut {p : V → V} (hp : IsMinLabeling p) (k : ℕ) (v : V) :
    treeRoot (shortcut^[k] p) v = treeRoot p v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      treeRoot_shortcut (isMinLabeling_iterate_shortcut hp k), ih]

lemma treeVerts_shortcut {p : V → V} (hp : IsMinLabeling p) (r : V) :
    treeVerts (shortcut p) r = treeVerts p r := by
  ext v
  simp [treeVerts, treeRoot_shortcut hp]

lemma treeHeight_shortcut {p : V → V} (hp : IsMinLabeling p) (r : V) :
    treeHeight (shortcut p) r = (treeHeight p r + 1) / 2 := by
  unfold treeHeight
  rw [treeVerts_shortcut hp]
  apply le_antisymm
  · refine Finset.sup_le fun v hv ↦ ?_
    rw [treeDepth_shortcut hp]
    have hle : treeDepth p v ≤ (treeVerts p r).sup (treeDepth p) := Finset.le_sup hv
    omega
  · by_cases hne : (treeVerts p r).Nonempty
    · obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup (treeVerts p r) hne (treeDepth p)
      rw [hmax, ← treeDepth_shortcut hp v]
      exact Finset.le_sup (f := treeDepth (shortcut p)) hv
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]

lemma isFlat_iff_treeDepth_le_one {p : V → V} (hp : IsMinLabeling p) :
    isFlat p ↔ ∀ v, treeDepth p v ≤ 1 := by
  constructor
  · intro hflat v
    by_cases hr : p v = v
    · simp [treeDepth_of_isRoot hr]
    · rw [treeDepth_of_ne hp hr, treeDepth_of_isRoot (hflat v)]
  · intro hd v
    by_cases hr : p v = v
    · simp [hr]
    · have h1 := hd v
      rw [treeDepth_of_ne hp hr] at h1
      have h0 : treeDepth p (p v) = 0 := by omega
      exact (treeDepth_eq_zero_iff hp).mp h0

lemma isFlat_iff_parent_eq_treeRoot {p : V → V} (hp : IsMinLabeling p) :
    isFlat p ↔ ∀ v, p v = treeRoot p v := by
  constructor
  · intro hflat v
    rw [← treeRoot_parent hp v]
    exact (treeRoot_of_isRoot hp (hflat v)).symm
  · intro h v
    rw [h v, h (treeRoot p v), treeRoot_of_isRoot hp (isRoot_treeRoot hp v)]

lemma isFlat_iterate_shortcut_iff {p : V → V} (hp : IsMinLabeling p) (k : ℕ) :
    isFlat (shortcut^[k] p) ↔ maxTreeHeight p ≤ 2 ^ k := by
  rw [isFlat_iff_treeDepth_le_one (isMinLabeling_iterate_shortcut hp k)]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  constructor
  · intro h
    refine Finset.sup_le fun v _ ↦ ?_
    have hv := h v
    rw [treeDepth_iterate_shortcut hp] at hv
    have : (treeDepth p v + 2 ^ k - 1) / 2 ^ k < 2 := by omega
    rw [Nat.div_lt_iff_lt_mul hpos] at this
    omega
  · intro h v
    rw [treeDepth_iterate_shortcut hp]
    have hv : treeDepth p v ≤ 2 ^ k := (Finset.le_sup (Finset.mem_univ v)).trans h
    have hdiv := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega : treeDepth p v + 2 ^ k - 1 < 2 * 2 ^ k)
    omega

lemma isFlat_shortcut_stepsToFlat {p : V → V} (hp : IsMinLabeling p) :
    isFlat (shortcut^[shortcutStepsToFlat p] p) := by
  rw [isFlat_iterate_shortcut_iff hp]
  exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp le_rfl

lemma shortcutStepsToFlat_le_of_isFlat {p : V → V} (hp : IsMinLabeling p) {k : ℕ}
    (hk : isFlat (shortcut^[k] p)) :
    shortcutStepsToFlat p ≤ k := by
  rw [isFlat_iterate_shortcut_iff hp] at hk
  exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hk

lemma shortcutStepsToFlat_le_clog {p : V → V} (hp : IsMinLabeling p) :
    shortcutStepsToFlat p ≤ Nat.clog 2 (Fintype.card V) := by
  unfold shortcutStepsToFlat
  refine Nat.clog_mono_right 2 ?_
  refine Finset.sup_le fun v _ ↦ (treeDepth_lt_card hp v).le

lemma iterate_shortcut_eq_flatten_of_ge {p : V → V} (hp : IsMinLabeling p) {k : ℕ}
    (hk : shortcutStepsToFlat p ≤ k) :
    shortcut^[k] p = fun v ↦ treeRoot p v := by
  have hflat : isFlat (shortcut^[k] p) := by
    rw [isFlat_iterate_shortcut_iff hp]
    exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp hk
  funext v
  rw [(isFlat_iff_parent_eq_treeRoot (isMinLabeling_iterate_shortcut hp k)).mp hflat v,
    treeRoot_iterate_shortcut hp]

lemma flatten_eq_treeRoot {p : V → V} (hp : IsMinLabeling p) (v : V) :
    flatten p v = treeRoot p v := by
  have hclog_le : Nat.clog 2 (Fintype.card V) ≤ Fintype.card V :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  have hle : shortcutStepsToFlat p ≤ Fintype.card V :=
    (shortcutStepsToFlat_le_clog hp).trans hclog_le
  exact congrFun (iterate_shortcut_eq_flatten_of_ge hp hle) v

lemma isFlat_flatten {p : V → V} (hp : IsMinLabeling p) :
    isFlat (flatten p) := by
  intro v
  rw [flatten_eq_treeRoot hp, flatten_eq_treeRoot hp,
    treeRoot_of_isRoot hp (isRoot_treeRoot hp v)]

lemma isMinLabeling_flatten {p : V → V} (hp : IsMinLabeling p) :
    IsMinLabeling (flatten p) :=
  fun v ↦ by rw [flatten_eq_treeRoot hp]; exact treeRoot_le hp v

lemma mem_treeVerts {p : V → V} {r v : V} :
    v ∈ treeVerts p r ↔ treeRoot p v = r := by
  simp [treeVerts]

lemma treeDepth_le_treeHeight {p : V → V} {r v : V} (hv : v ∈ treeVerts p r) :
    treeDepth p v ≤ treeHeight p r :=
  Finset.le_sup (f := treeDepth p) hv

lemma treeHeight_le_iff {p : V → V} {r : V} {k : ℕ} :
    treeHeight p r ≤ k ↔ ∀ v ∈ treeVerts p r, treeDepth p v ≤ k := by
  simp [treeHeight]

lemma exists_treeDepth_eq_treeHeight {p : V → V} {r : V} (hne : (treeVerts p r).Nonempty) :
    ∃ v ∈ treeVerts p r, treeDepth p v = treeHeight p r := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup (treeVerts p r) hne (treeDepth p)
  exact ⟨v, hv, hmax.symm⟩

lemma treeDepth_le_maxTreeHeight {p : V → V} (v : V) :
    treeDepth p v ≤ maxTreeHeight p :=
  Finset.le_sup (f := treeDepth p) (Finset.mem_univ v)

lemma maxTreeHeight_le_iff {p : V → V} {k : ℕ} :
    maxTreeHeight p ≤ k ↔ ∀ v : V, treeDepth p v ≤ k := by
  simp [maxTreeHeight]

lemma treeHeight_le_maxTreeHeight {p : V → V} (r : V) :
    treeHeight p r ≤ maxTreeHeight p :=
  Finset.sup_le fun v _ ↦ treeDepth_le_maxTreeHeight v

lemma treeVerts_nonempty_of_isRoot {p : V → V} (hp : IsMinLabeling p) {r : V}
    (hr : isRoot p r) :
    (treeVerts p r).Nonempty :=
  ⟨r, mem_treeVerts.mpr (treeRoot_of_isRoot hp hr)⟩

lemma treeHeight_eq_zero_iff_subsingleton {p : V → V} (hp : IsMinLabeling p) {r : V}
    (hr : isRoot p r) :
    treeHeight p r = 0 ↔ treeVerts p r = {r} := by
  constructor
  · intro h0
    ext v
    simp only [mem_treeVerts, Finset.mem_singleton]
    constructor
    · intro hv
      have hd : treeDepth p v = 0 :=
        Nat.eq_zero_of_le_zero (h0 ▸ treeDepth_le_treeHeight (mem_treeVerts.mpr hv))
      have hrv : p v = v := (treeDepth_eq_zero_iff hp).mp hd
      rw [← hv, treeRoot_of_isRoot hp hrv]
    · rintro rfl
      exact treeRoot_of_isRoot hp hr
  · intro hsing
    unfold treeHeight
    rw [hsing]
    simp [treeDepth_of_isRoot hr]

lemma treeHeight_pos_of_two_le_card {p : V → V} (hp : IsMinLabeling p) {r : V}
    (hr : isRoot p r) (hcard : 2 ≤ (treeVerts p r).card) :
    1 ≤ treeHeight p r := by
  by_contra h0
  have hzero : treeHeight p r = 0 := by omega
  have hsing := (treeHeight_eq_zero_iff_subsingleton hp hr).mp hzero
  rw [hsing, Finset.card_singleton] at hcard
  omega

omit [LinearOrder V] in
lemma treeRoot_eq_iterate_card (p : V → V) (v : V) :
    treeRoot p v = p^[Fintype.card V] v := by
  rfl

lemma shortcutStepsToFlat_eq (p : V → V) :
    shortcutStepsToFlat p = Nat.clog 2 (maxTreeHeight p) := by
  rfl

lemma treeHeight_lt_card_treeVerts {p : V → V} (hp : IsMinLabeling p) {r : V}
    (hr : isRoot p r) :
    treeHeight p r < (treeVerts p r).card := by
  obtain ⟨v, hv, hdv⟩ := exists_treeDepth_eq_treeHeight (treeVerts_nonempty_of_isRoot hp hr)
  rw [← hdv]
  have hinj : Function.Injective (fun i : Fin (treeDepth p v + 1) ↦ p^[i.val] v) := by
    intro i j hij
    dsimp only at hij
    have hdi := iterate_treeDepth_sub hp v i.val
    have hdj := iterate_treeDepth_sub hp v j.val
    rw [hij] at hdi
    ext
    omega
  have hsub : (Finset.univ.image (fun i : Fin (treeDepth p v + 1) ↦ p^[i.val] v)) ⊆
      treeVerts p r := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, -, rfl⟩
    rw [mem_treeVerts, treeRoot_iterate hp]
    exact mem_treeVerts.mp hv
  have hcard_img : (Finset.univ.image (fun i : Fin (treeDepth p v + 1) ↦ p^[i.val] v)).card =
      treeDepth p v + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hle := Finset.card_le_card hsub
  rw [hcard_img] at hle
  omega

end LabelForest

end Papers.arxiv_1812_06177
