/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Relation

/-!
# Directed mixed graphs, walks and `μ`-separation

Basic definitions of Sections 2.3 and 3.1 of
*Markov equivalence of marginalized local independence graphs*
(S. W. Mogensen and N. R. Hansen, arXiv:1802.10163v2).

A directed mixed graph (DMG) on a vertex type `V` has, for every ordered pair of vertices, at most
one directed edge, and for every unordered pair at most one bidirected edge; loops of both kinds
are allowed. A walk is a sequence of *oriented* steps, so that the orientation of directed loops
along a walk is part of the walk, as required in the source.
-/

namespace Papers.arxiv_1802_10163

public section

universe u

/-- A directed mixed graph (Definition 2.6), given by its set of directed edges and its set of
bidirected edges. The bidirected edge `a ↔ b` is the same edge as `b ↔ a`. -/
structure DMG (V : Type u) where
  /-- The directed edges: `(a, b)` is the edge `a → b`. -/
  dirSet : Set (V × V)
  /-- The bidirected edges: `(a, b)` is the edge `a ↔ b`. -/
  biSet : Set (V × V)
  /-- The edge `a ↔ b` is the same as the edge `b ↔ a`. -/
  biSet_symm : ∀ ⦃a b : V⦄, (a, b) ∈ biSet → (b, a) ∈ biSet

variable {V : Type u}

/-- An independence model over `V` (Section 2): a set of independence statements
`⟨A, B | C⟩` with `A, B, C ⊆ V`. -/
abbrev IndepModel (V : Type u) : Type u := Set (Set V × Set V × Set V)

namespace IndepModel

/-- The marginal independence model over `O ⊆ V` (Definition 2.4). -/
def marginal (I : IndepModel V) (O : Set V) : IndepModel V :=
  {s | s ∈ I ∧ s.1 ⊆ O ∧ s.2.1 ⊆ O ∧ s.2.2 ⊆ O}

theorem mem_marginal {I : IndepModel V} {O A B C : Set V} :
    (A, B, C) ∈ I.marginal O ↔ (A, B, C) ∈ I ∧ A ⊆ O ∧ B ⊆ O ∧ C ⊆ O := Iff.rfl

/-- `β` is separable from `α` in the independence model `I` (Definition 2.5): there is
`C ⊆ V \ {α}` such that `⟨α, β | C⟩ ∈ I`. -/
def Separable (I : IndepModel V) (α β : V) : Prop :=
  ∃ C : Set V, α ∉ C ∧ (({α} : Set V), ({β} : Set V), C) ∈ I

theorem separable_iff {I : IndepModel V} {α β : V} :
    I.Separable α β ↔ ∃ C : Set V, α ∉ C ∧ (({α} : Set V), ({β} : Set V), C) ∈ I := Iff.rfl

/-- The set `s(β, I)` of nodes from which `β` is separable (Definition 2.5). -/
def s (I : IndepModel V) (β : V) : Set V := {γ | I.Separable γ β}

/-- The set `u(β, I) = V \ s(β, I)` of nodes from which `β` is inseparable
(Definition 2.5). -/
def u (I : IndepModel V) (β : V) : Set V := (I.s β)ᶜ

theorem mem_s {I : IndepModel V} {β γ : V} : γ ∈ I.s β ↔ I.Separable γ β := Iff.rfl

theorem mem_u {I : IndepModel V} {β γ : V} : γ ∈ I.u β ↔ ¬ I.Separable γ β := Iff.rfl

end IndepModel

namespace DMG

/-- `G.dir a b` holds when the directed edge `a → b` is in the graph. -/
@[expose] def dir (G : DMG V) (a b : V) : Prop := (a, b) ∈ G.dirSet

/-- `G.bi a b` holds when the bidirected edge `a ↔ b` is in the graph. -/
@[expose] def bi (G : DMG V) (a b : V) : Prop := (a, b) ∈ G.biSet

theorem bi_symm (G : DMG V) ⦃a b : V⦄ (h : G.bi a b) : G.bi b a := G.biSet_symm h

/-- The DMG with given directed and bidirected edge relations. -/
@[expose] def ofRel (dir bi : V → V → Prop) (bi_symm : ∀ ⦃a b : V⦄, bi a b → bi b a) :
    DMG V where
  dirSet := {p | dir p.1 p.2}
  biSet := {p | bi p.1 p.2}
  biSet_symm := fun _ _ h => bi_symm h

@[ext] theorem ext {G G' : DMG V} (hd : ∀ a b : V, G.dir a b ↔ G'.dir a b)
    (hb : ∀ a b : V, G.bi a b ↔ G'.bi a b) : G = G' := by
  cases G
  cases G'
  simp only [mk.injEq]
  exact ⟨Set.ext fun p => hd p.1 p.2, Set.ext fun p => hb p.1 p.2⟩

/-- The graph `G` with the directed edge `α → β` added. -/
def addDir (G : DMG V) (α β : V) : DMG V :=
  ofRel (fun a b => G.dir a b ∨ (a = α ∧ b = β)) G.bi G.bi_symm

/-- The graph `G` with the bidirected edge `α ↔ β` added. -/
def addBi (G : DMG V) (α β : V) : DMG V :=
  ofRel G.dir (fun a b => G.bi a b ∨ (a = α ∧ b = β) ∨ (a = β ∧ b = α)) (by
    rintro a b (h | h | h)
    · exact .inl (G.bi_symm h)
    · exact .inr (.inr ⟨h.2, h.1⟩)
    · exact .inr (.inl ⟨h.2, h.1⟩))

theorem addDir_dir_iff {G : DMG V} {α β a b : V} :
    (G.addDir α β).dir a b ↔ G.dir a b ∨ (a = α ∧ b = β) := Iff.rfl

theorem addDir_bi_iff {G : DMG V} {α β a b : V} : (G.addDir α β).bi a b ↔ G.bi a b := Iff.rfl

theorem addBi_dir_iff {G : DMG V} {α β a b : V} : (G.addBi α β).dir a b ↔ G.dir a b := Iff.rfl

theorem addBi_bi_iff {G : DMG V} {α β a b : V} :
    (G.addBi α β).bi a b ↔ G.bi a b ∨ (a = α ∧ b = β) ∨ (a = β ∧ b = α) := Iff.rfl

/-- The graph `G` with the directed edge `α → β` removed. -/
def delDir (G : DMG V) (α β : V) : DMG V :=
  ofRel (fun a b => G.dir a b ∧ ¬ (a = α ∧ b = β)) G.bi G.bi_symm

/-- The graph `G` with the bidirected edge `α ↔ β` removed. -/
def delBi (G : DMG V) (α β : V) : DMG V :=
  ofRel G.dir (fun a b => G.bi a b ∧ ¬ (a = α ∧ b = β) ∧ ¬ (a = β ∧ b = α)) (by
    rintro a b ⟨h, h1, h2⟩
    exact ⟨G.bi_symm h, fun hh => h2 ⟨hh.2, hh.1⟩, fun hh => h1 ⟨hh.2, hh.1⟩⟩)

theorem delDir_dir_iff {G : DMG V} {α β a b : V} :
    (G.delDir α β).dir a b ↔ G.dir a b ∧ ¬ (a = α ∧ b = β) := Iff.rfl

theorem delDir_bi_iff {G : DMG V} {α β a b : V} : (G.delDir α β).bi a b ↔ G.bi a b := Iff.rfl

theorem delBi_dir_iff {G : DMG V} {α β a b : V} : (G.delBi α β).dir a b ↔ G.dir a b := Iff.rfl

theorem delBi_bi_iff {G : DMG V} {α β a b : V} :
    (G.delBi α β).bi a b ↔ G.bi a b ∧ ¬ (a = α ∧ b = β) ∧ ¬ (a = β ∧ b = α) := Iff.rfl

/-- Removing an edge `α → β` of `G` and adding it again gives `G`. -/
theorem addDir_delDir {G : DMG V} {α β : V} (h : G.dir α β) :
    (G.delDir α β).addDir α β = G := by
  ext a b
  · constructor
    · rintro (h' | ⟨rfl, rfl⟩)
      · exact h'.1
      · exact h
    · intro h'
      by_cases hab : a = α ∧ b = β
      · exact .inr hab
      · exact .inl ⟨h', hab⟩
  · exact Iff.rfl

/-- Removing an edge `α ↔ β` of `G` and adding it again gives `G`. -/
theorem addBi_delBi {G : DMG V} {α β : V} (h : G.bi α β) :
    (G.delBi α β).addBi α β = G := by
  ext a b
  · exact Iff.rfl
  · constructor
    · rintro (h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h'.1
      · exact h
      · exact G.bi_symm h
    · intro h'
      by_cases hab : a = α ∧ b = β
      · exact .inr (.inl hab)
      · by_cases hba : a = β ∧ b = α
        · exact .inr (.inr hba)
        · exact .inl ⟨h', hab, hba⟩

theorem addBi_comm (G : DMG V) (α β : V) : G.addBi α β = G.addBi β α := by
  ext a b
  · exact Iff.rfl
  · exact or_congr Iff.rfl or_comm

/-- The subgraph of `G` induced by `O` (Section 2.3). -/
def induce (G : DMG V) (O : Set V) : DMG O :=
  ofRel (fun a b => G.dir a.1 b.1) (fun a b => G.bi a.1 b.1) (fun _ _ h => G.bi_symm h)

theorem induce_dir_iff {G : DMG V} {O : Set V} {a b : O} :
    (G.induce O).dir a b ↔ G.dir a.1 b.1 := Iff.rfl

theorem induce_bi_iff {G : DMG V} {O : Set V} {a b : O} :
    (G.induce O).bi a b ↔ G.bi a.1 b.1 := Iff.rfl

/-- `G₁ ≤ G₂` means that `G₂` is a supergraph of `G₁` (Section 2.3): every edge of `G₁` is an
edge of `G₂`. -/
instance : LE (DMG V) where
  le G₁ G₂ := (∀ a b : V, G₁.dir a b → G₂.dir a b) ∧ (∀ a b : V, G₁.bi a b → G₂.bi a b)

theorem le_iff {G₁ G₂ : DMG V} :
    G₁ ≤ G₂ ↔ (∀ a b : V, G₁.dir a b → G₂.dir a b) ∧ (∀ a b : V, G₁.bi a b → G₂.bi a b) :=
  Iff.rfl

theorem le_refl' (G : DMG V) : G ≤ G := ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem le_trans' {G₁ G₂ G₃ : DMG V} (h₁ : G₁ ≤ G₂) (h₂ : G₂ ≤ G₃) : G₁ ≤ G₃ :=
  ⟨fun a b h => h₂.1 a b (h₁.1 a b h), fun a b h => h₂.2 a b (h₁.2 a b h)⟩

/-- An edge: `Sum.inl (a, b)` is the directed edge `a → b` and `Sum.inr (a, b)` is the
bidirected edge `a ↔ b` (the same edge as `Sum.inr (b, a)`). -/
abbrev Edge (V : Type u) : Type u := (V × V) ⊕ (V × V)

/-- The edge `e` is in the graph. -/
@[expose] def HasEdge (G : DMG V) (e : Edge V) : Prop :=
  Sum.elim (fun p => G.dir p.1 p.2) (fun p => G.bi p.1 p.2) e

@[simp] theorem hasEdge_inl {G : DMG V} {a b : V} :
    G.HasEdge (Sum.inl (a, b)) ↔ G.dir a b := Iff.rfl

@[simp] theorem hasEdge_inr {G : DMG V} {a b : V} :
    G.HasEdge (Sum.inr (a, b)) ↔ G.bi a b := Iff.rfl

/-- The graph `G` with the edge `e` added. -/
@[expose] def addEdge (G : DMG V) (e : Edge V) : DMG V :=
  Sum.elim (fun p => G.addDir p.1 p.2) (fun p => G.addBi p.1 p.2) e

@[simp] theorem addEdge_inl {G : DMG V} {a b : V} :
    G.addEdge (Sum.inl (a, b)) = G.addDir a b := by rfl

@[simp] theorem addEdge_inr {G : DMG V} {a b : V} :
    G.addEdge (Sum.inr (a, b)) = G.addBi a b := by rfl

/-- An oriented traversal of one edge of `G` from `a` to `b`. For a directed loop the two
constructors `fwd` and `bwd` are the two orientations of the loop along a walk. -/
inductive Step (G : DMG V) : V → V → Type u
  /-- Traversing `a → b` from tail to head. -/
  | fwd {a b : V} (h : G.dir a b) : Step G a b
  /-- Traversing `b → a` from head to tail, that is, `a ← b`. -/
  | bwd {a b : V} (h : G.dir b a) : Step G a b
  /-- Traversing `a ↔ b`. -/
  | bi {a b : V} (h : G.bi a b) : Step G a b

variable {G : DMG V}

/-- The step has a head (arrowhead) at the node it ends in. -/
def Step.HeadAtTarget {a b : V} : G.Step a b → Prop
  | .fwd _ => True
  | .bwd _ => False
  | .bi _ => True

/-- The step has a head (arrowhead) at the node it starts in. -/
def Step.HeadAtSource {a b : V} : G.Step a b → Prop
  | .fwd _ => False
  | .bwd _ => True
  | .bi _ => True

/-- The same edge traversed in the opposite direction. -/
def Step.reverse {a b : V} : G.Step a b → G.Step b a
  | .fwd h => .bwd h
  | .bwd h => .fwd h
  | .bi h => .bi (G.bi_symm h)

@[simp] theorem Step.headAtTarget_fwd {a b : V} (h : G.dir a b) :
    (Step.fwd h : G.Step a b).HeadAtTarget = True := by rfl

@[simp] theorem Step.headAtTarget_bwd {a b : V} (h : G.dir b a) :
    (Step.bwd h : G.Step a b).HeadAtTarget = False := by rfl

@[simp] theorem Step.headAtTarget_bi {a b : V} (h : G.bi a b) :
    (Step.bi h : G.Step a b).HeadAtTarget = True := by rfl

@[simp] theorem Step.headAtSource_fwd {a b : V} (h : G.dir a b) :
    (Step.fwd h : G.Step a b).HeadAtSource = False := by rfl

@[simp] theorem Step.headAtSource_bwd {a b : V} (h : G.dir b a) :
    (Step.bwd h : G.Step a b).HeadAtSource = True := by rfl

@[simp] theorem Step.headAtSource_bi {a b : V} (h : G.bi a b) :
    (Step.bi h : G.Step a b).HeadAtSource = True := by rfl

@[simp] theorem Step.reverse_headAtTarget {a b : V} (s : G.Step a b) :
    s.reverse.HeadAtTarget = s.HeadAtSource := by cases s <;> rfl

@[simp] theorem Step.reverse_headAtSource {a b : V} (s : G.Step a b) :
    s.reverse.HeadAtSource = s.HeadAtTarget := by cases s <;> rfl

/-- An edge with a tail at one end has a head at the other end. -/
theorem Step.headAtTarget_of_not_headAtSource {a b : V} (s : G.Step a b)
    (h : ¬ s.HeadAtSource) : s.HeadAtTarget := by
  cases s with
  | fwd _ => trivial
  | bwd _ => exact h trivial
  | bi _ => trivial

/-- A step with a tail at its source traverses a directed edge from tail to head. -/
theorem Step.dir_of_not_headAtSource {a b : V} (s : G.Step a b)
    (h : ¬ s.HeadAtSource) : G.dir a b := by
  cases s with
  | fwd hab => exact hab
  | bwd _ => exact (h trivial).elim
  | bi _ => exact (h trivial).elim

/-- A step with a tail at its target traverses a directed edge from head to tail. -/
theorem Step.dir_of_not_headAtTarget {a b : V} (s : G.Step a b)
    (h : ¬ s.HeadAtTarget) : G.dir b a := by
  cases s with
  | fwd _ => exact (h trivial).elim
  | bwd hba => exact hba
  | bi _ => exact (h trivial).elim

/-- A walk from `a` to `b`: an alternating sequence of nodes and oriented edges. `nil a` is the
trivial walk at `a`. -/
inductive Walk (G : DMG V) : V → V → Type u
  /-- The trivial walk. -/
  | nil (a : V) : Walk G a a
  /-- Prepending an oriented edge to a walk. -/
  | cons {a b c : V} (s : G.Step a b) (w : Walk G b c) : Walk G a c

/-- The number of edges on a walk. -/
def Walk.length : {a b : V} → G.Walk a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ w => w.length + 1

/-- Composition of walks. -/
def Walk.append : {a b c : V} → G.Walk a b → G.Walk b c → G.Walk a c
  | _, _, _, .nil _, w' => w'
  | _, _, _, .cons s w, w' => .cons s (w.append w')

@[simp] theorem Walk.nil_append {a b : V} (w : G.Walk a b) : (Walk.nil a).append w = w := by rfl

@[simp] theorem Walk.cons_append {a b c d : V} (s : G.Step a b) (w : G.Walk b c)
    (w' : G.Walk c d) : (Walk.cons s w).append w' = .cons s (w.append w') := by rfl

@[simp] theorem Walk.length_nil {a : V} : (Walk.nil a : G.Walk a a).length = 0 := by rfl

@[simp] theorem Walk.length_cons {a b c : V} (s : G.Step a b) (w : G.Walk b c) :
    (Walk.cons s w).length = w.length + 1 := by rfl

@[simp] theorem Walk.length_append {a b c : V} (w : G.Walk a b) (w' : G.Walk b c) :
    (w.append w').length = w.length + w'.length := by
  induction w with
  | nil _ => simp
  | cons s w ih => simp [ih]; omega

/-- The nodes of a walk in order, with repetitions. -/
def Walk.support : {a b : V} → G.Walk a b → List V
  | a, _, .nil _ => [a]
  | a, _, .cons _ w => a :: w.support

@[simp] theorem Walk.support_nil {a : V} : (Walk.nil a : G.Walk a a).support = [a] := by rfl

@[simp] theorem Walk.support_cons {a b c : V} (s : G.Step a b) (w : G.Walk b c) :
    (Walk.cons s w).support = a :: w.support := by rfl

/-- The nodes of a walk in order, with repetitions, except the final node: these are the nodes
at which an edge of the walk starts. -/
def Walk.sources : {a b : V} → G.Walk a b → List V
  | _, _, .nil _ => []
  | a, _, .cons _ w => a :: w.sources

@[simp] theorem Walk.sources_nil {a : V} : (Walk.nil a : G.Walk a a).sources = [] := by rfl

@[simp] theorem Walk.sources_cons {a b c : V} (s : G.Step a b) (w : G.Walk b c) :
    (Walk.cons s w).sources = a :: w.sources := by rfl

@[simp] theorem Walk.sources_append {a b c : V} (w : G.Walk a b) (w' : G.Walk b c) :
    (w.append w').sources = w.sources ++ w'.sources := by
  induction w with
  | nil _ => simp
  | cons s w ih => simp [ih]

theorem Walk.support_eq_sources_append {a b : V} (w : G.Walk a b) :
    w.support = w.sources ++ [b] := by
  induction w with
  | nil _ => rfl
  | cons s w ih => simp [Walk.support, ih]

theorem Walk.start_mem_support {a b : V} (w : G.Walk a b) : a ∈ w.support := by
  cases w <;> simp

theorem Walk.end_mem_support {a b : V} (w : G.Walk a b) : b ∈ w.support := by
  rw [Walk.support_eq_sources_append]
  simp

theorem Walk.mem_support_of_mem_sources {a b v : V} {w : G.Walk a b} (h : v ∈ w.sources) :
    v ∈ w.support := by
  rw [Walk.support_eq_sources_append]
  exact List.mem_append_left _ h

theorem Walk.start_mem_sources {a b : V} (w : G.Walk a b) (hw : 0 < w.length) :
    a ∈ w.sources := by
  cases w with
  | nil => simp at hw
  | cons s w => simp

theorem Walk.support_append {a b c : V} (w : G.Walk a b) (w' : G.Walk b c) :
    (w.append w').support = w.sources ++ w'.support := by
  induction w with
  | nil _ => simp
  | cons s w ih => simp [ih]

@[simp] theorem Step.reverse_bi {a b : V} (h : G.bi a b) :
    (Step.bi h : G.Step a b).reverse = Step.bi (G.bi_symm h) := by rfl

/-- The edge of the graph traversed by a step: an ordered pair for a directed edge and an
unordered pair for a bidirected edge. -/
def Step.edge {a b : V} : G.Step a b → (V × V) ⊕ Sym2 V
  | .fwd _ => .inl (a, b)
  | .bwd _ => .inl (b, a)
  | .bi _ => .inr s(a, b)

/-- The edges of a walk in order, with repetitions. -/
def Walk.edges : {a b : V} → G.Walk a b → List ((V × V) ⊕ Sym2 V)
  | _, _, .nil _ => []
  | _, _, .cons s w => s.edge :: w.edges

@[simp] theorem Walk.edges_nil {a : V} : (Walk.nil a : G.Walk a a).edges = [] := by rfl

@[simp] theorem Walk.edges_cons {a b c : V} (s : G.Step a b) (w : G.Walk b c) :
    (Walk.cons s w).edges = s.edge :: w.edges := by rfl

@[simp] theorem Walk.edges_append {a b c : V} (w : G.Walk a b) (w' : G.Walk b c) :
    (w.append w').edges = w.edges ++ w'.edges := by
  induction w with
  | nil _ => simp
  | cons s w ih => simp [ih]

/-- A route from `a` to `b` (Definition 3.4): a walk from `a` to `b` such that no node
different from `b` occurs more than once, and `b` occurs at most twice. -/
def Walk.IsRoute [DecidableEq V] {a b : V} (w : G.Walk a b) : Prop :=
  (∀ v : V, v ≠ b → w.support.count v ≤ 1) ∧ w.support.count b ≤ 2

theorem Walk.isRoute_iff [DecidableEq V] {a b : V} (w : G.Walk a b) :
    w.IsRoute ↔ (∀ v : V, v ≠ b → w.support.count v ≤ 1) ∧ w.support.count b ≤ 2 := Iff.rfl

/-- Whether the last edge has a head at the final node of the walk, where `h` records this
for the edge entering the first node of `w`. -/
@[expose] def Walk.LastHead : {b c : V} → Prop → G.Walk b c → Prop
  | _, _, h, .nil _ => h
  | _, _, _, .cons t w => Walk.LastHead t.HeadAtTarget w

/-- The ancestors of a set `C`: nodes with a directed path (possibly trivial) to a node of `C`. -/
def An (G : DMG V) (C : Set V) : Set V :=
  {γ | ∃ α ∈ C, Relation.ReflTransGen G.dir γ α}

theorem mem_An {G : DMG V} {C : Set V} {γ : V} :
    γ ∈ G.An C ↔ ∃ α ∈ C, Relation.ReflTransGen G.dir γ α := Iff.rfl

/-- Auxiliary predicate for `μ`-connecting walks. The proposition `h` records whether the edge
entering the first node `b` of `w` has a head at `b`. The predicate says that every collider
from `b` onwards is in `D`, no noncollider from `b` onwards is in `C`, and the final edge has a
head at the final node. -/
def Walk.OpenFrom (D C : Set V) : {b c : V} → Prop → G.Walk b c → Prop
  | _, _, h, .nil _ => h
  | b, _, h, .cons t w =>
    (h ∧ t.HeadAtSource → b ∈ D) ∧ (¬ (h ∧ t.HeadAtSource) → b ∉ C) ∧
      Walk.OpenFrom D C t.HeadAtTarget w

/-- Auxiliary predicate: the conditions of `Walk.OpenFrom` at all nodes of `w` except the
final one, with no condition on the final edge. -/
def Walk.InteriorFrom (D C : Set V) : {b c : V} → Prop → G.Walk b c → Prop
  | _, _, _, .nil _ => True
  | b, _, h, .cons t w =>
    (h ∧ t.HeadAtSource → b ∈ D) ∧ (¬ (h ∧ t.HeadAtSource) → b ∉ C) ∧
      Walk.InteriorFrom D C t.HeadAtTarget w

/-- A `μ`-connecting walk from `a` to `b` given `C` (Definition 3.1): the walk is nontrivial,
`a ∉ C`, every collider is in `An C`, no noncollider is in `C`, and the last edge has a head
at `b`. A node is a collider when both adjacent edges of the walk have a head at it. -/
def Walk.MuConnecting (C : Set V) : {a b : V} → G.Walk a b → Prop
  | _, _, .nil _ => False
  | a, _, .cons s w => a ∉ C ∧ w.OpenFrom (G.An C) C s.HeadAtTarget

/-- Auxiliary predicate: every collider from the first node of `w` onwards is in `D`, where `h`
records whether the edge entering the first node of `w` has a head there. -/
def Walk.CollidersFrom (D : Set V) : {b c : V} → Prop → G.Walk b c → Prop
  | _, _, _, .nil _ => True
  | b, _, h, .cons t w => (h ∧ t.HeadAtSource → b ∈ D) ∧ Walk.CollidersFrom D t.HeadAtTarget w

/-- Every collider on the walk is in `D`. -/
def Walk.AllColliders (D : Set V) : {a b : V} → G.Walk a b → Prop
  | _, _, .nil _ => True
  | _, _, .cons s w => w.CollidersFrom D s.HeadAtTarget

/-- `μ`-separation (Definition 3.2): `B` is `μ`-separated from `A` given `C` if there is no
`μ`-connecting walk from any `α ∈ A` to any `β ∈ B` given `C`. -/
def MuSep (G : DMG V) (A B C : Set V) : Prop :=
  ∀ α ∈ A, ∀ β ∈ B, ∀ w : G.Walk α β, ¬ w.MuConnecting C

theorem muSep_iff {G : DMG V} {A B C : Set V} :
    G.MuSep A B C ↔ ∀ α ∈ A, ∀ β ∈ B, ∀ w : G.Walk α β, ¬ w.MuConnecting C := Iff.rfl

@[simp] theorem Walk.openFrom_nil {D C : Set V} {b : V} {h : Prop} :
    (Walk.nil b : G.Walk b b).OpenFrom D C h ↔ h := Iff.rfl

theorem Walk.openFrom_cons {D C : Set V} {b c d : V} {h : Prop} (t : G.Step b c)
    (w : G.Walk c d) :
    (Walk.cons t w).OpenFrom D C h ↔
      (h ∧ t.HeadAtSource → b ∈ D) ∧ (¬ (h ∧ t.HeadAtSource) → b ∉ C) ∧
        w.OpenFrom D C t.HeadAtTarget := Iff.rfl

@[simp] theorem Walk.interiorFrom_nil {D C : Set V} {b : V} {h : Prop} :
    (Walk.nil b : G.Walk b b).InteriorFrom D C h ↔ True := Iff.rfl

theorem Walk.interiorFrom_cons {D C : Set V} {b c d : V} {h : Prop} (t : G.Step b c)
    (w : G.Walk c d) :
    (Walk.cons t w).InteriorFrom D C h ↔
      (h ∧ t.HeadAtSource → b ∈ D) ∧ (¬ (h ∧ t.HeadAtSource) → b ∉ C) ∧
        w.InteriorFrom D C t.HeadAtTarget := Iff.rfl

theorem Walk.openFrom_append {D C : Set V} {b c d : V} (h : Prop) (p : G.Walk b c)
    (q : G.Walk c d) :
    (p.append q).OpenFrom D C h ↔ p.InteriorFrom D C h ∧ q.OpenFrom D C (p.LastHead h) := by
  induction p generalizing h with
  | nil _ => simp [Walk.LastHead]
  | cons t p ih =>
    rw [Walk.cons_append, Walk.openFrom_cons, Walk.interiorFrom_cons, ih]
    simp only [Walk.LastHead, and_assoc]

theorem Walk.OpenFrom.lastHead {D C : Set V} {b c : V} {h : Prop} {w : G.Walk b c}
    (hw : w.OpenFrom D C h) : w.LastHead h := by
  induction w generalizing h with
  | nil _ => exact hw
  | cons t w ih => exact ih hw.2.2

theorem Walk.OpenFrom.interiorFrom {D C : Set V} {b c : V} {h : Prop} {w : G.Walk b c}
    (hw : w.OpenFrom D C h) : w.InteriorFrom D C h := by
  induction w generalizing h with
  | nil _ => trivial
  | cons t w ih => exact ⟨hw.1, hw.2.1, ih hw.2.2⟩

/-- Ancestry is transitive: ancestors of ancestors of `C'` are ancestors of `C'`. -/
theorem An_subset_An_of_subset_An {G : DMG V} {C C' : Set V} (h : C ⊆ G.An C') :
    G.An C ⊆ G.An C' := by
  rintro x ⟨c, hc, hxc⟩
  obtain ⟨c', hc', hcc'⟩ := h hc
  exact ⟨c', hc', hxc.trans hcc'⟩

/-- A node with a directed path to an ancestor of `C` is an ancestor of `C`. -/
theorem An_of_reflTransGen {G : DMG V} {C : Set V} {x y : V}
    (hxy : Relation.ReflTransGen G.dir x y) (hy : y ∈ G.An C) : x ∈ G.An C := by
  obtain ⟨c, hc, hyc⟩ := hy
  exact ⟨c, hc, hxy.trans hyc⟩

theorem Walk.lastHead_append_walk {b c d : V} (h : Prop) (u : G.Walk b c) (K : G.Walk c d) :
    (u.append K).LastHead h = K.LastHead (u.LastHead h) := by
  induction u generalizing h with
  | nil _ => rfl
  | cons t u ih => exact ih _ K

theorem Walk.lastHead_append {b c d : V} (h : Prop) (u : G.Walk b c) (t : G.Step c d) :
    (u.append (.cons t (.nil d))).LastHead h = t.HeadAtTarget := by
  rw [Walk.lastHead_append_walk]
  rfl

theorem Walk.interiorFrom_append {D C : Set V} {b c d : V} (h : Prop) (p : G.Walk b c)
    (q : G.Walk c d) :
    (p.append q).InteriorFrom D C h ↔
      p.InteriorFrom D C h ∧ q.InteriorFrom D C (p.LastHead h) := by
  induction p generalizing h with
  | nil _ => simp [Walk.LastHead]
  | cons t p ih =>
    rw [Walk.cons_append, Walk.interiorFrom_cons, Walk.interiorFrom_cons, ih]
    simp only [Walk.LastHead, and_assoc]

theorem Walk.openFrom_iff_interiorFrom_lastHead {D C : Set V} {b c : V} {h : Prop}
    {w : G.Walk b c} : w.OpenFrom D C h ↔ w.InteriorFrom D C h ∧ w.LastHead h := by
  induction w generalizing h with
  | nil _ => simp [Walk.LastHead]
  | cons t w ih =>
    rw [Walk.openFrom_cons, Walk.interiorFrom_cons, ih]
    simp only [Walk.LastHead, and_assoc]

/-- A parent of an ancestor of `C` is an ancestor of `C`. -/
theorem An_of_dir {G : DMG V} {C : Set V} {x y : V} (hxy : G.dir x y) (hy : y ∈ G.An C) :
    x ∈ G.An C := by
  obtain ⟨c, hc, hyc⟩ := hy
  exact ⟨c, hc, .head hxy hyc⟩

@[simp] theorem Walk.not_muConnecting_nil {C : Set V} {a : V} :
    ¬ (Walk.nil a : G.Walk a a).MuConnecting C := fun h => h

theorem Walk.muConnecting_cons {C : Set V} {a b c : V} (s : G.Step a b) (w : G.Walk b c) :
    (Walk.cons s w).MuConnecting C ↔ a ∉ C ∧ w.OpenFrom (G.An C) C s.HeadAtTarget := Iff.rfl

/-- The independence model `I(G)` induced by a DMG via `μ`-separation (Section 3.1). -/
def indepModel (G : DMG V) : IndepModel V := {s | G.MuSep s.1 s.2.1 s.2.2}

theorem mem_indepModel {G : DMG V} {A B C : Set V} :
    (A, B, C) ∈ G.indepModel ↔ G.MuSep A B C := Iff.rfl

/-- Markov equivalence of DMGs on the same node set (Definition 4.1). -/
def MarkovEquiv (G₁ G₂ : DMG V) : Prop := G₁.indepModel = G₂.indepModel

theorem markovEquiv_iff {G₁ G₂ : DMG V} :
    G₁.MarkovEquiv G₂ ↔ G₁.indepModel = G₂.indepModel := Iff.rfl

/-- A directed graph (DG): a DMG without bidirected edges. -/
def IsDG (G : DMG V) : Prop := ∀ a b : V, ¬ G.bi a b

theorem isDG_iff {G : DMG V} : G.IsDG ↔ ∀ a b : V, ¬ G.bi a b := Iff.rfl

/-- Property (3.3) of the source: if `α ↔ β` is in the graph then so is the loop `α ↔ α`. -/
def BiLoopClosed (G : DMG V) : Prop := ∀ ⦃α β : V⦄, G.bi α β → G.bi α α

theorem biLoopClosed_iff {G : DMG V} :
    G.BiLoopClosed ↔ ∀ ⦃α β : V⦄, G.bi α β → G.bi α α := Iff.rfl

/-- `C ⊆ An C`, since trivial directed paths are allowed. -/
theorem subset_An (G : DMG V) (C : Set V) : C ⊆ G.An C :=
  fun γ hγ => ⟨γ, hγ, Relation.ReflTransGen.refl⟩

/-- If `A ⊆ C` then `B` is `μ`-separated from `A` given `C` (remark after Definition 3.2). -/
theorem muSep_of_subset {G : DMG V} {A B C : Set V} (h : A ⊆ C) : G.MuSep A B C := by
  intro α hα β _ w hw
  cases w with
  | nil => exact hw
  | cons s w => exact hw.1 (h hα)

theorem Walk.OpenFrom.collidersFrom {D C : Set V} :
    ∀ {b c : V} {h : Prop} {w : G.Walk b c}, w.OpenFrom D C h → w.CollidersFrom D h
  | _, _, _, .nil _, _ => trivial
  | _, _, _, .cons _ _, hw => ⟨hw.1, Walk.OpenFrom.collidersFrom hw.2.2⟩

theorem Walk.OpenFrom.mono {D D' C : Set V} (hD : D ⊆ D') :
    ∀ {b c : V} {h : Prop} {w : G.Walk b c}, w.OpenFrom D C h → w.OpenFrom D' C h
  | _, _, _, .nil _, hw => hw
  | _, _, _, .cons _ _, hw => ⟨fun hc => hD (hw.1 hc), hw.2.1, Walk.OpenFrom.mono hD hw.2.2⟩

/-- Going down a directed path from `b` to the first node of `C` and back up again, and then
continuing along `K`. -/
theorem Walk.exists_openFrom_detour {D C : Set V} (hCD : C ⊆ D) {b c : V}
    (hbc : Relation.ReflTransGen G.dir b c) (hc : c ∈ C) :
    b ∉ C → ∀ {e : V} (h : Prop) (K : G.Walk b e), K.OpenFrom D C False →
      ∃ W : G.Walk b e, W.OpenFrom D C h := by
  induction hbc using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hb => absurd hc hb
  | @head b x hbx _ ih =>
    intro hb e h K hK
    by_cases hx : x ∈ C
    · exact ⟨.cons (.fwd hbx) (.cons (.bwd hbx) K), fun hh => hh.2.elim, fun _ => hb,
        fun _ => hCD hx, fun hn => absurd ⟨trivial, trivial⟩ hn, hK⟩
    · obtain ⟨W, hW⟩ := ih hx True (.cons (.bwd hbx) K)
        ⟨fun hh => hh.1.elim, fun _ => hx, hK⟩
      exact ⟨.cons (.fwd hbx) W, fun hh => hh.2.elim, fun _ => hb, hW⟩

theorem Walk.exists_openFrom_colliders_mem {C : Set V} :
    ∀ {b c : V} (h : Prop) (w : G.Walk b c), w.OpenFrom (G.An C) C h →
      ∃ w' : G.Walk b c, w'.OpenFrom C C h
  | _, _, _, .nil _, hw => ⟨.nil _, hw⟩
  | b, _, h, .cons t w, hw => by
    obtain ⟨w', hw'⟩ := Walk.exists_openFrom_colliders_mem t.HeadAtTarget w hw.2.2
    by_cases hcol : h ∧ t.HeadAtSource
    · by_cases hb : b ∈ C
      · exact ⟨.cons t w', fun _ => hb, fun hn => absurd hcol hn, hw'⟩
      · obtain ⟨c, hc, hbc⟩ := hw.1 hcol
        exact Walk.exists_openFrom_detour subset_rfl hbc hc hb h (.cons t w')
          ⟨fun hh => hh.1.elim, fun _ => hb, hw'⟩
    · exact ⟨.cons t w', fun hh => absurd hh hcol, hw.2.1, hw'⟩

/-- **Proposition 3.3.** If there is a `μ`-connecting walk from `α` to `β` given `C`, then there
is a `μ`-connecting walk from `α` to `β` given `C` on which every collider is in `C`. -/
theorem exists_muConnecting_allColliders {C : Set V} {α β : V} (w : G.Walk α β)
    (hw : w.MuConnecting C) : ∃ w' : G.Walk α β, w'.MuConnecting C ∧ w'.AllColliders C := by
  cases w with
  | nil => exact hw.elim
  | cons s w =>
    obtain ⟨w', hw'⟩ := Walk.exists_openFrom_colliders_mem s.HeadAtTarget w hw.2
    exact ⟨.cons s w', ⟨hw.1, hw'.mono (G.subset_An C)⟩, hw'.collidersFrom⟩

/-- A walk is `μ`-connecting given `C` if and only if, read with no edge entering its first
node, it satisfies the interior conditions at all nodes but the last and has a head at the
last node. -/
theorem Walk.muConnecting_iff_interiorFrom {C : Set V} {a b : V} {w : G.Walk a b} :
    w.MuConnecting C ↔ w.InteriorFrom (G.An C) C False ∧ w.LastHead False := by
  cases w with
  | nil => simp [Walk.LastHead]
  | cons s w =>
    rw [Walk.muConnecting_cons, Walk.interiorFrom_cons, Walk.openFrom_iff_interiorFrom_lastHead]
    simp only [Walk.LastHead, false_and, false_imp_iff, not_false_eq_true, true_imp_iff,
      true_and, and_assoc]

/-- Appending an edge to a `μ`-connecting walk. -/
theorem Walk.MuConnecting.append_step {C : Set V} {γ β δ : V} {w : G.Walk γ β}
    (hw : w.MuConnecting C) (t : G.Step β δ) (ht : t.HeadAtTarget)
    (h1 : t.HeadAtSource → β ∈ G.An C) (h2 : ¬ t.HeadAtSource → β ∉ C) :
    (w.append (.cons t (.nil δ))).MuConnecting C := by
  rw [Walk.muConnecting_iff_interiorFrom] at hw ⊢
  rw [Walk.interiorFrom_append, Walk.lastHead_append, Walk.interiorFrom_cons]
  exact ⟨⟨hw.1, fun hh => h1 hh.2, fun hn => h2 fun hs => hn ⟨hw.2, hs⟩,
    Walk.interiorFrom_nil.2 trivial⟩, ht⟩

theorem muSep_singleton_iff {G : DMG V} {γ δ : V} {C : Set V} :
    G.MuSep {γ} {δ} C ↔ ¬ ∃ w : G.Walk γ δ, w.MuConnecting C := by
  constructor
  · rintro h ⟨w, hw⟩
    exact h γ rfl δ rfl w hw
  · intro h a ha b hb w hw
    obtain rfl : γ = a := (ha : a = γ).symm
    obtain rfl : δ = b := (hb : b = δ).symm
    exact h ⟨w, hw⟩

theorem Walk.InteriorFrom.of_false {D C : Set V} {a b : V} {h : Prop} {w : G.Walk a b}
    (hw : w.InteriorFrom D C False) (ha : a ∈ D) : w.InteriorFrom D C h := by
  cases w with
  | nil => trivial
  | cons t w => exact ⟨fun _ => ha, fun _ => hw.2.1 fun hh => hh.1, hw.2.2⟩

theorem Walk.lastHead_of_false {a b : V} {h : Prop} {w : G.Walk a b}
    (hw : w.LastHead False) : w.LastHead h := by
  cases w with
  | nil => exact hw.elim
  | cons t w => exact hw

/-- A nontrivial walk is a walk followed by one more edge. -/
theorem Walk.exists_eq_append_step {a b : V} (w : G.Walk a b) (hw : 0 < w.length) :
    ∃ (x : V) (P : G.Walk a x) (t : G.Step x b), w = P.append (.cons t (.nil b)) := by
  induction w with
  | nil _ => simp at hw
  | cons s w ih =>
    cases w with
    | nil => exact ⟨_, .nil _, s, rfl⟩
    | cons s' w' =>
      obtain ⟨x, P, t, hP⟩ := ih (by simp)
      exact ⟨x, .cons s P, t, by rw [hP]; rfl⟩

end DMG

end

end Papers.arxiv_1802_10163
