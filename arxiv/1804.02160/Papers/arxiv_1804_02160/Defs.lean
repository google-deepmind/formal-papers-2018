module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Nakahata, Jun Kawahara, Shoji Kasahara,
   "Enumerating Graph Partitions Without Too Small Connected Components Using Zero-suppressed
   Binary and Ternary Decision Diagrams", arXiv:1804.02160, https://arxiv.org/abs/1804.02160.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.WithBot

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Core Definitions for Graph Partitions, ZDDs, TDDs, and Frontiers (`arXiv:1804.02160`)

This module defines the foundational mathematical objects of Nakahata, Kawahara, and Kasahara
(`arXiv:1804.02160`, Section 2 and Section 3.1):

- Graph partitions, endpoint domains `dom(S)`, edge-bearing connected components, component
  weights, and the lower-bound constraint on connected component weights (`Sec. 2.1, 3.1, 3.4`).
- Signed sets, signed subgraphs, signed subgraphs with minimal cutsets `S^± = S^+ ∪ S^-`
  (`Eqs. (1)–(3)`), and the Observation 2 characterization predicate (`Sec. 3.3`).
- Edge-ordered graphs and vertex frontiers `F_k` (`Sec. 2.4`), using the post-edge-`k` indexing
  consistent with `F_0 = F_m = ∅` and Algorithms 1–2 (`main.tex:219-220, 816, 835, 843`).
- Zero-suppressed binary decision diagrams (`ZDD`, `Sec. 2.2`) and ternary decision diagrams
  (`TDD`, `Sec. 2.3`) as ordered directed acyclic graphs with path-based set/signed-set semantics,
  width, size, and deterministic prefix evaluation.

All definitions and theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1804_02160

universe u

/-! ### Graph Partitions, Domains, and Connected Components -/

section GraphPartitionsBase

variable {V : Type*}

/-- The simple graph `(V, A)` determined by an edge subset `A : Finset (Sym2 V)`. -/
def partitionGraph (A : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (A : Set (Sym2 V))

@[simp]
theorem partitionGraph_empty : partitionGraph (∅ : Finset (Sym2 V)) = ⊥ := by
  simp [partitionGraph]

theorem partitionGraph_adj {A : Finset (Sym2 V)} {u v : V} :
    (partitionGraph A).Adj u v ↔ s(u, v) ∈ A ∧ u ≠ v := by
  simp [partitionGraph, SimpleGraph.fromEdgeSet_adj]

theorem partitionGraph_mono {A B : Finset (Sym2 V)} (h : A ⊆ B) :
    partitionGraph A ≤ partitionGraph B :=
  SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr h)

theorem partitionGraph_le_of_subset_edgeSet {G : SimpleGraph V} {A : Finset (Sym2 V)}
    (hA : ∀ e ∈ A, e ∈ G.edgeSet) : partitionGraph A ≤ G := by
  intro u v huv
  rw [partitionGraph_adj] at huv
  exact G.mem_edgeSet.mp (hA _ huv.1)

theorem partitionGraph_adj_of_mem {G : SimpleGraph V} {A : Finset (Sym2 V)}
    (hA : ∀ e ∈ A, e ∈ G.edgeSet) {u v : V} (huv : s(u, v) ∈ A) :
    (partitionGraph A).Adj u v := by
  rw [partitionGraph_adj]
  exact ⟨huv, (G.mem_edgeSet.mp (hA _ huv)).ne⟩

end GraphPartitionsBase

section GraphPartitionsFintype

variable {V : Type*} [Fintype V]

/-- The finite set of edges of a simple graph `G` on a finite vertex type. -/
noncomputable def graphEdges (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter fun e ↦ e ∈ G.edgeSet

@[simp]
theorem mem_graphEdges {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ graphEdges G ↔ e ∈ G.edgeSet := by
  classical
  simp [graphEdges]

/-- The vertices of a Mathlib connected component `C` of `(V, A)`, as a `Finset V`. -/
noncomputable def compVerts (A : Finset (Sym2 V))
    (C : (partitionGraph A).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ v ∈ C.supp

@[simp]
theorem mem_compVerts {A : Finset (Sym2 V)}
    {C : (partitionGraph A).ConnectedComponent} {v : V} :
    v ∈ compVerts A C ↔ v ∈ C.supp := by
  classical
  simp [compVerts]

/-- The total weight `∑_{v ∈ C} p(v)` of a connected component `C` of `(V, A)`. -/
noncomputable def compWeight (p : V → ℕ) (A : Finset (Sym2 V))
    (C : (partitionGraph A).ConnectedComponent) : ℕ :=
  ∑ v ∈ compVerts A C, p v

theorem compWeight_eq_sum (p : V → ℕ) (A : Finset (Sym2 V))
    (C : (partitionGraph A).ConnectedComponent) :
    compWeight p A C = ∑ v ∈ compVerts A C, p v := by rfl

/-- Lower bound constraint (`main.tex:292`): every connected component of the graph partition
`(V, A)` has weight at least `L`. -/
def SatisfiesLowerBound (p : V → ℕ) (L : ℕ) (A : Finset (Sym2 V)) : Prop :=
  ∀ C : (partitionGraph A).ConnectedComponent, L ≤ compWeight p A C

theorem satisfiesLowerBound_iff {p : V → ℕ} {L : ℕ} {A : Finset (Sym2 V)} :
    SatisfiesLowerBound p L A ↔
      ∀ C : (partitionGraph A).ConnectedComponent, L ≤ compWeight p A C := by rfl

/-- The set `ℱ_v` of graph partitions of `G` having `({v}, ∅)` as an isolated connected component
(`Sec. 3.4`, `main.tex:393-394`). -/
def isolatedVertexFamily (G : SimpleGraph V) (v : V) : Set (Finset (Sym2 V)) :=
  {A | A ⊆ graphEdges G ∧ ∀ e ∈ A, v ∉ e}

theorem mem_isolatedVertexFamily_iff {G : SimpleGraph V} {v : V} {A : Finset (Sym2 V)} :
    A ∈ isolatedVertexFamily G v ↔ A ⊆ graphEdges G ∧ ∀ e ∈ A, v ∉ e := by rfl

end GraphPartitionsFintype

section GraphPartitionsDecEq

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set `dom(S)` of vertices incident to at least one edge in `S`. -/
def edgeDom (S : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v ↦ ∃ e ∈ S, v ∈ e

@[simp]
theorem mem_edgeDom {S : Finset (Sym2 V)} {v : V} :
    v ∈ edgeDom S ↔ ∃ e ∈ S, v ∈ e := by
  simp [edgeDom]

@[simp]
theorem edgeDom_empty : edgeDom (∅ : Finset (Sym2 V)) = ∅ := by
  ext v
  simp

theorem edgeDom_mono {S₁ S₂ : Finset (Sym2 V)} (h : S₁ ⊆ S₂) :
    edgeDom S₁ ⊆ edgeDom S₂ := by
  intro v hv
  rw [mem_edgeDom] at hv ⊢
  rcases hv with ⟨e, he, hve⟩
  exact ⟨e, h he, hve⟩

theorem edgeDom_union (S₁ S₂ : Finset (Sym2 V)) :
    edgeDom (S₁ ∪ S₂) = edgeDom S₁ ∪ edgeDom S₂ := by
  ext v
  simp only [mem_edgeDom, Finset.mem_union]
  constructor
  · rintro ⟨e, he | he, hve⟩
    · exact Or.inl ⟨e, he, hve⟩
    · exact Or.inr ⟨e, he, hve⟩
  · rintro (⟨e, he, hve⟩ | ⟨e, he, hve⟩)
    · exact ⟨e, Or.inl he, hve⟩
    · exact ⟨e, Or.inr he, hve⟩

theorem mem_edgeDom_singleton {e : Sym2 V} {v : V} :
    v ∈ edgeDom {e} ↔ v ∈ e := by
  simp [edgeDom]

theorem edgeDom_insert (e : Sym2 V) (S : Finset (Sym2 V)) :
    edgeDom (insert e S) = edgeDom {e} ∪ edgeDom S := by
  rw [← Finset.singleton_union, edgeDom_union]

theorem edgeDom_nonempty_of_nonempty {S : Finset (Sym2 V)} (hS : S.Nonempty) :
    (edgeDom S).Nonempty := by
  rcases hS with ⟨e, he⟩
  refine Sym2.inductionOn e (fun a b hab ↦ ?_) he
  exact ⟨a, mem_edgeDom.mpr ⟨s(a, b), hab, Sym2.mem_mk_left a b⟩⟩

/-- An edge subset `S` of `G` whose endpoint subgraph `(dom(S), S)` is connected. -/
def IsConnectedEdgeSet (G : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  S ⊆ graphEdges G ∧
    ∀ u ∈ edgeDom S, ∀ v ∈ edgeDom S, (partitionGraph S).Reachable u v

theorem isConnectedEdgeSet_iff {G : SimpleGraph V} {S : Finset (Sym2 V)} :
    IsConnectedEdgeSet G S ↔
      S ⊆ graphEdges G ∧
        ∀ u ∈ edgeDom S, ∀ v ∈ edgeDom S, (partitionGraph S).Reachable u v := by rfl

/-- Literal definition from Section 2.1 (`main.tex:99`): `(dom(S), S)` is included in the
graph partition `(V, A)` as a connected component. -/
def IsEdgeComponentIn (G : SimpleGraph V) (A S : Finset (Sym2 V)) : Prop :=
  A ⊆ graphEdges G ∧
    S ⊆ A ∧
    (∀ e ∈ A \ S, ∀ v ∈ e, v ∉ edgeDom S) ∧
    (∀ u ∈ edgeDom S, ∀ v ∈ edgeDom S, (partitionGraph S).Reachable u v)

theorem isEdgeComponentIn_iff {G : SimpleGraph V} {A S : Finset (Sym2 V)} :
    IsEdgeComponentIn G A S ↔
      A ⊆ graphEdges G ∧
        S ⊆ A ∧
        (∀ e ∈ A \ S, ∀ v ∈ e, v ∉ edgeDom S) ∧
        (∀ u ∈ edgeDom S, ∀ v ∈ edgeDom S, (partitionGraph S).Reachable u v) := by rfl

/-- The total weight `∑_{v ∈ dom(S)} p(v)` of the vertices incident to `S`. -/
def edgeDomWeight (p : V → ℕ) (S : Finset (Sym2 V)) : ℕ :=
  ∑ v ∈ edgeDom S, p v

theorem edgeDomWeight_eq_sum (p : V → ℕ) (S : Finset (Sym2 V)) :
    edgeDomWeight p S = ∑ v ∈ edgeDom S, p v := by rfl

/-- The set `𝒮` of nonempty forbidden connected components of `G` with weight `< L`
(`Sec. 3.1–3.2`, `main.tex:298, 308`). -/
def forbiddenComponents (G : SimpleGraph V) (p : V → ℕ) (L : ℕ) : Set (Finset (Sym2 V)) :=
  {S | S.Nonempty ∧ IsConnectedEdgeSet G S ∧ edgeDomWeight p S < L}

theorem mem_forbiddenComponents_iff {G : SimpleGraph V} {p : V → ℕ} {L : ℕ}
    {S : Finset (Sym2 V)} :
    S ∈ forbiddenComponents G p L ↔
      S.Nonempty ∧ IsConnectedEdgeSet G S ∧ edgeDomWeight p S < L := by rfl

end GraphPartitionsDecEq

/-! ### Signed Sets and Signed Subgraphs with Minimal Cutset -/

/-- The ternary sign of an element in a signed set: absent (`zero`), positive (`pos`), or
negative (`neg`). -/
inductive EdgeSign : Type
  | zero
  | pos
  | neg
  deriving DecidableEq, Repr

instance : Fintype EdgeSign where
  elems := {.zero, .pos, .neg}
  complete x := by cases x <;> simp

/-- A signed set `S^± = S^+ ∪ S^-` over `α`, containing at most one of `+e` and `-e` for each
`e : α` (`Sec. 2.1`, `main.tex:105-110`). -/
@[ext]
structure SignedSet (α : Type*) [DecidableEq α] where
  /-- Positive items `{e | +e ∈ S^±}`. -/
  pos : Finset α
  /-- Negative items `{e | -e ∈ S^±}`. -/
  neg : Finset α
  /-- No item appears both positively and negatively. -/
  disjoint_pos_neg : Disjoint pos neg

namespace SignedSet

variable {α : Type*} [DecidableEq α]

instance : EmptyCollection (SignedSet α) :=
  ⟨⟨∅, ∅, Finset.disjoint_empty_left ∅⟩⟩

@[simp]
theorem pos_empty : (∅ : SignedSet α).pos = ∅ := by rfl

@[simp]
theorem neg_empty : (∅ : SignedSet α).neg = ∅ := by rfl

/-- The unsigned support `abs(S^±) = {e | +e ∈ S^± ∨ -e ∈ S^±}` (`main.tex:110`). -/
def abs (S : SignedSet α) : Finset α :=
  S.pos ∪ S.neg

@[simp]
theorem mem_abs {S : SignedSet α} {a : α} :
    a ∈ S.abs ↔ a ∈ S.pos ∨ a ∈ S.neg := by
  simp [abs]

@[simp]
theorem abs_empty : (∅ : SignedSet α).abs = ∅ := by
  simp [abs]

/-- The ternary sign assigned to `a` by `S`. -/
def signOf (S : SignedSet α) (a : α) : EdgeSign :=
  if a ∈ S.pos then .pos else if a ∈ S.neg then .neg else .zero

theorem signOf_eq_pos {S : SignedSet α} {a : α} :
    S.signOf a = .pos ↔ a ∈ S.pos := by
  unfold signOf
  split_ifs <;> simp_all

theorem signOf_eq_neg {S : SignedSet α} {a : α} :
    S.signOf a = .neg ↔ a ∈ S.neg := by
  unfold signOf
  by_cases hp : a ∈ S.pos
  · have hn : a ∉ S.neg := Finset.disjoint_left.mp S.disjoint_pos_neg hp
    simp [hp, hn]
  · split_ifs <;> simp_all

theorem signOf_eq_zero {S : SignedSet α} {a : α} :
    S.signOf a = .zero ↔ a ∉ S.abs := by
  unfold signOf
  simp only [mem_abs, not_or]
  split_ifs <;> simp_all

/-- Insert `+a` into a signed set when `-a` is not already present. -/
def insertPos (S : SignedSet α) (a : α) (ha : a ∉ S.neg) : SignedSet α where
  pos := insert a S.pos
  neg := S.neg
  disjoint_pos_neg := Finset.disjoint_insert_left.mpr ⟨ha, S.disjoint_pos_neg⟩

/-- Insert `-a` into a signed set when `+a` is not already present. -/
def insertNeg (S : SignedSet α) (a : α) (ha : a ∉ S.pos) : SignedSet α where
  pos := S.pos
  neg := insert a S.neg
  disjoint_pos_neg := Finset.disjoint_insert_right.mpr ⟨ha, S.disjoint_pos_neg⟩

@[simp]
theorem pos_insertPos (S : SignedSet α) (a : α) (ha : a ∉ S.neg) :
    (S.insertPos a ha).pos = insert a S.pos := by rfl

@[simp]
theorem neg_insertPos (S : SignedSet α) (a : α) (ha : a ∉ S.neg) :
    (S.insertPos a ha).neg = S.neg := by rfl

@[simp]
theorem pos_insertNeg (S : SignedSet α) (a : α) (ha : a ∉ S.pos) :
    (S.insertNeg a ha).pos = S.pos := by rfl

@[simp]
theorem neg_insertNeg (S : SignedSet α) (a : α) (ha : a ∉ S.pos) :
    (S.insertNeg a ha).neg = insert a S.neg := by rfl

/-- Erase `a` from both `pos` and `neg`. -/
def erase (S : SignedSet α) (a : α) : SignedSet α where
  pos := S.pos.erase a
  neg := S.neg.erase a
  disjoint_pos_neg := S.disjoint_pos_neg.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)

@[simp]
theorem pos_erase (S : SignedSet α) (a : α) : (S.erase a).pos = S.pos.erase a := by rfl

@[simp]
theorem neg_erase (S : SignedSet α) (a : α) : (S.erase a).neg = S.neg.erase a := by rfl

/-- Construct a `SignedSet` on a finite ground type from a ternary sign assignment. -/
def ofFun [Fintype α] (f : α → EdgeSign) : SignedSet α where
  pos := Finset.univ.filter fun a ↦ f a = .pos
  neg := Finset.univ.filter fun a ↦ f a = .neg
  disjoint_pos_neg := by
    rw [Finset.disjoint_left]
    intro a hp hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hn
    rw [hp] at hn
    exact EdgeSign.noConfusion hn

@[simp]
theorem mem_pos_ofFun [Fintype α] {f : α → EdgeSign} {a : α} :
    a ∈ (ofFun f).pos ↔ f a = .pos := by
  simp [ofFun]

@[simp]
theorem mem_neg_ofFun [Fintype α] {f : α → EdgeSign} {a : α} :
    a ∈ (ofFun f).neg ↔ f a = .neg := by
  simp [ofFun]

/-- Canonical equivalence between signed sets over a finite type and ternary functions. -/
def equivFun [Fintype α] : SignedSet α ≃ (α → EdgeSign) where
  toFun := signOf
  invFun := ofFun
  left_inv S := by
    ext a
    · simp [signOf_eq_pos]
    · simp [signOf_eq_neg]
  right_inv f := by
    funext a
    cases hf : f a
    · exact signOf_eq_zero.mpr (by simp [mem_abs, hf])
    · exact signOf_eq_pos.mpr (by simp [hf])
    · exact signOf_eq_neg.mpr (by simp [hf])

/-- Map a signed set along an injective function. -/
def map {β : Type*} [DecidableEq β] (f : α ↪ β) (S : SignedSet α) : SignedSet β where
  pos := S.pos.map f
  neg := S.neg.map f
  disjoint_pos_neg := by
    rw [Finset.disjoint_left]
    intro b h1 h2
    rw [Finset.mem_map] at h1 h2
    rcases h1 with ⟨a₁, ha₁, rfl⟩
    rcases h2 with ⟨a₂, ha₂, heq⟩
    have h12 : a₂ = a₁ := f.injective heq
    exact Finset.disjoint_left.mp S.disjoint_pos_neg ha₁ (h12 ▸ ha₂)

@[simp]
theorem pos_map {β : Type*} [DecidableEq β] (f : α ↪ β) (S : SignedSet α) :
    (S.map f).pos = S.pos.map f := by rfl

@[simp]
theorem neg_map {β : Type*} [DecidableEq β] (f : α ↪ β) (S : SignedSet α) :
    (S.map f).neg = S.neg.map f := by rfl

end SignedSet

/-- Matching relation of Eq. (4) (`main.tex:385-388`): `A` contains all positive items of `S` and
none of its negative items. -/
def MatchesSignedSet {α : Type*} [DecidableEq α] (A : Finset α) (S : SignedSet α) : Prop :=
  S.pos ⊆ A ∧ Disjoint S.neg A

theorem matchesSignedSet_iff {α : Type*} [DecidableEq α] {A : Finset α} {S : SignedSet α} :
    MatchesSignedSet A S ↔ S.pos ⊆ A ∧ Disjoint S.neg A := by rfl

section MinimalCutset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The signed subgraph `S^± = S^+ ∪ S^-` with minimal cutset associated to an edge set `S`
in `G` (`Eqs. (1)–(3)`, `main.tex:278-282`). -/
noncomputable def signedSubgraphWithMinCut (G : SimpleGraph V)
    (S : Finset (Sym2 V)) : SignedSet (Sym2 V) where
  pos := S ∩ graphEdges G
  neg := (graphEdges G \ S).filter fun e ↦ ∃ v ∈ e, v ∈ edgeDom S
  disjoint_pos_neg := by
    rw [Finset.disjoint_left]
    intro e hp hn
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_sdiff] at hp hn
    exact hn.1.2 hp.1

theorem pos_signedSubgraphWithMinCut {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hS : S ⊆ graphEdges G) :
    (signedSubgraphWithMinCut G S).pos = S := by
  simp [signedSubgraphWithMinCut, Finset.inter_eq_left.mpr hS]

theorem mem_neg_signedSubgraphWithMinCut {G : SimpleGraph V} {S : Finset (Sym2 V)}
    {e : Sym2 V} :
    e ∈ (signedSubgraphWithMinCut G S).neg ↔
      e ∈ graphEdges G \ S ∧ ∃ v ∈ e, v ∈ edgeDom S := by
  simp [signedSubgraphWithMinCut]

/-- Conditions 1 and 2 of Observation 2 (`main.tex:333-339`) for a signed subgraph `S^±` of `G`:
1. No vertex `v` is incident to both a zero edge and a positive edge.
2. Every negative edge has a positive edge incident to at least one of its endpoints. -/
def SatisfiesObs2 (G : SimpleGraph V) (S : SignedSet (Sym2 V)) : Prop :=
  S.pos ⊆ graphEdges G ∧
    S.neg ⊆ graphEdges G ∧
    (∀ v : V, ¬ ((∃ e ∈ graphEdges G \ S.abs, v ∈ e) ∧ (∃ e ∈ S.pos, v ∈ e))) ∧
    (∀ e ∈ S.neg, ∃ v ∈ e, ∃ e' ∈ S.pos, v ∈ e')

theorem satisfiesObs2_iff {G : SimpleGraph V} {S : SignedSet (Sym2 V)} :
    SatisfiesObs2 G S ↔
      S.pos ⊆ graphEdges G ∧
        S.neg ⊆ graphEdges G ∧
        (∀ v : V, ¬ ((∃ e ∈ graphEdges G \ S.abs, v ∈ e) ∧ (∃ e ∈ S.pos, v ∈ e))) ∧
        (∀ e ∈ S.neg, ∃ v ∈ e, ∃ e' ∈ S.pos, v ∈ e') := by rfl

end MinimalCutset

/-! ### Edge-Ordered Graphs and Frontiers -/

section EdgeOrderBase

variable {V : Type*} {m : ℕ}

/-- The `i`-th edge `e_i` of `G` under an edge enumeration `edgeOrder : Fin m ≃ G.edgeSet`. -/
def edgeAt {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet) (i : Fin m) : Sym2 V :=
  (edgeOrder i).1

theorem edgeAt_eq_val {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet) (i : Fin m) :
    edgeAt edgeOrder i = (edgeOrder i).1 := by rfl

theorem edgeAt_mem_edgeSet {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet) (i : Fin m) :
    edgeAt edgeOrder i ∈ G.edgeSet :=
  (edgeOrder i).2

theorem edgeAt_injective {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet) :
    Function.Injective (edgeAt edgeOrder) := by
  intro i j hij
  exact edgeOrder.injective (Subtype.ext hij)

/-- Embedding `Fin m ↪ Sym2 V` induced by an edge enumeration. -/
def edgeAtEmb {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet) : Fin m ↪ Sym2 V :=
  ⟨edgeAt edgeOrder, edgeAt_injective edgeOrder⟩

/-- Edge subset of `G` corresponding to a set of edge indices `I : Finset (Fin m)`. -/
def edgeSetOf {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (I : Finset (Fin m)) : Finset (Sym2 V) :=
  I.map (edgeAtEmb edgeOrder)

theorem mem_edgeSetOf_iff {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    {I : Finset (Fin m)} {e : Sym2 V} :
    e ∈ edgeSetOf edgeOrder I ↔ ∃ i ∈ I, edgeAt edgeOrder i = e := by
  simp [edgeSetOf, edgeAtEmb]

@[simp]
theorem edgeAt_mem_edgeSetOf_iff {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    {I : Finset (Fin m)} {i : Fin m} :
    edgeAt edgeOrder i ∈ edgeSetOf edgeOrder I ↔ i ∈ I := by
  simp [edgeSetOf, edgeAtEmb]

theorem edgeSetOf_injective {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet) :
    Function.Injective (edgeSetOf edgeOrder) := by
  intro I J h
  ext i
  have := Finset.ext_iff.mp h (edgeAt edgeOrder i)
  simpa [edgeSetOf, edgeAtEmb, (edgeAt_injective edgeOrder).eq_iff] using this

end EdgeOrderBase

section EdgeOrderFintype

variable {V : Type*} [Fintype V] {m : ℕ}

theorem edgeAt_mem_graphEdges {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet) (i : Fin m) :
    edgeAt edgeOrder i ∈ graphEdges G := by
  rw [mem_graphEdges]
  exact (edgeOrder i).2

theorem edgeSetOf_subset_graphEdges {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (I : Finset (Fin m)) : edgeSetOf edgeOrder I ⊆ graphEdges G := by
  intro e he
  rw [edgeSetOf, Finset.mem_map] at he
  rcases he with ⟨i, _, rfl⟩
  exact edgeAt_mem_graphEdges edgeOrder i

end EdgeOrderFintype

section EdgeOrderDecEq

variable {V : Type*} [DecidableEq V] {m : ℕ}

/-- Index set corresponding to an edge subset of `G`. -/
def indexSetOf {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (S : Finset (Sym2 V)) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ edgeAt edgeOrder i ∈ S

@[simp]
theorem mem_indexSetOf {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    {S : Finset (Sym2 V)} {i : Fin m} :
    i ∈ indexSetOf edgeOrder S ↔ edgeAt edgeOrder i ∈ S := by
  simp [indexSetOf]

theorem indexSetOf_edgeSetOf {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (I : Finset (Fin m)) : indexSetOf edgeOrder (edgeSetOf edgeOrder I) = I := by
  ext i
  simp [indexSetOf, edgeSetOf, edgeAtEmb]

/-- Signed edge subset of `G` corresponding to a signed index set over `Fin m`. -/
def signedEdgeSetOf {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (S : SignedSet (Fin m)) : SignedSet (Sym2 V) :=
  S.map (edgeAtEmb edgeOrder)

@[simp]
theorem pos_signedEdgeSetOf {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (S : SignedSet (Fin m)) :
    (signedEdgeSetOf edgeOrder S).pos = edgeSetOf edgeOrder S.pos := by rfl

@[simp]
theorem neg_signedEdgeSetOf {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (S : SignedSet (Fin m)) :
    (signedEdgeSetOf edgeOrder S).neg = edgeSetOf edgeOrder S.neg := by rfl

end EdgeOrderDecEq

section Frontier

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}

theorem edgeSetOf_indexSetOf {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    {S : Finset (Sym2 V)} (hS : S ⊆ graphEdges G) :
    edgeSetOf edgeOrder (indexSetOf edgeOrder S) = S := by
  ext e
  simp only [edgeSetOf, Finset.mem_map, mem_indexSetOf, edgeAtEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro he
    have heg : e ∈ G.edgeSet := mem_graphEdges.mp (hS he)
    refine ⟨edgeOrder.symm ⟨e, heg⟩, ?_, ?_⟩
    · simpa [edgeAt] using he
    · simp [edgeAt]

/-- The edges with index strictly less than `k` (`E^{< k+1}` in 1-indexed notation). -/
def edgesBefore {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (k : ℕ) : Finset (Sym2 V) :=
  edgeSetOf edgeOrder (Finset.univ.filter fun i : Fin m ↦ i.1 < k)

omit [Fintype V] [DecidableEq V] in
theorem mem_edgesBefore_iff {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    {k : ℕ} {e : Sym2 V} :
    e ∈ edgesBefore edgeOrder k ↔ ∃ i : Fin m, i.1 < k ∧ edgeAt edgeOrder i = e := by
  simp [edgesBefore, mem_edgeSetOf_iff]

omit [Fintype V] [DecidableEq V] in
theorem edgesBefore_subset_succ {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet) (k : ℕ) :
    edgesBefore edgeOrder k ⊆ edgesBefore edgeOrder (k + 1) := by
  intro e he
  rcases (mem_edgesBefore_iff edgeOrder).mp he with ⟨i, hi, rfl⟩
  exact (mem_edgesBefore_iff edgeOrder).mpr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩

omit [DecidableEq V] in
theorem edgesBefore_subset_graphEdges {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet) (k : ℕ) :
    edgesBefore edgeOrder k ⊆ graphEdges G :=
  edgeSetOf_subset_graphEdges edgeOrder _

/-- The edges with index at least `k` (`E^{≥ k+1}` in 1-indexed notation). -/
def edgesFrom {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (k : ℕ) : Finset (Sym2 V) :=
  edgeSetOf edgeOrder (Finset.univ.filter fun i : Fin m ↦ k ≤ i.1)

omit [Fintype V] [DecidableEq V] in
theorem mem_edgesFrom_iff {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    {k : ℕ} {e : Sym2 V} :
    e ∈ edgesFrom edgeOrder k ↔ ∃ i : Fin m, k ≤ i.1 ∧ edgeAt edgeOrder i = e := by
  simp [edgesFrom, mem_edgeSetOf_iff]

omit [Fintype V] [DecidableEq V] in
theorem edgesFrom_succ_subset {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet) (k : ℕ) :
    edgesFrom edgeOrder (k + 1) ⊆ edgesFrom edgeOrder k := by
  intro e he
  rcases (mem_edgesFrom_iff edgeOrder).mp he with ⟨i, hi, rfl⟩
  exact (mem_edgesFrom_iff edgeOrder).mpr ⟨i, Nat.le_of_succ_le hi, rfl⟩

omit [DecidableEq V] in
theorem edgesFrom_subset_graphEdges {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet) (k : ℕ) :
    edgesFrom edgeOrder k ⊆ graphEdges G :=
  edgeSetOf_subset_graphEdges edgeOrder _

/-- The `k`-th vertex frontier `F_k = dom(E_{<k}) ∩ dom(E_{≥k})` (`0 ≤ k ≤ m`), satisfying
`F_0 = F_m = ∅`. When processing edge `i : Fin m` (1-indexed `i + 1`), the active frontier before
edge `i` is `frontier edgeOrder i.1` and after edge `i` is `frontier edgeOrder (i.1 + 1)`. -/
def frontier {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet) (k : ℕ) : Finset V :=
  edgeDom (edgesBefore edgeOrder k) ∩ edgeDom (edgesFrom edgeOrder k)

theorem mem_frontier_inter_iff {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    {k : ℕ} {v : V} :
    v ∈ frontier edgeOrder k ↔
      v ∈ edgeDom (edgesBefore edgeOrder k) ∧ v ∈ edgeDom (edgesFrom edgeOrder k) := by
  simp [frontier]

@[simp]
theorem frontier_zero {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet) :
    frontier edgeOrder 0 = ∅ := by
  ext v
  simp [frontier, edgesBefore, edgeSetOf]

@[simp]
theorem frontier_end {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet) :
    frontier edgeOrder m = ∅ := by
  ext v
  simp only [frontier, edgesFrom, edgeSetOf, Finset.mem_inter, mem_edgeDom, Finset.mem_map,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
  intro _ ⟨e, ⟨i, hi, _⟩, _⟩
  exact absurd hi (Nat.not_le_of_lt i.2)

theorem mem_frontier_iff {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    {k : ℕ} {v : V} :
    v ∈ frontier edgeOrder k ↔
      (∃ i : Fin m, i.1 < k ∧ v ∈ edgeAt edgeOrder i) ∧
      (∃ j : Fin m, k ≤ j.1 ∧ v ∈ edgeAt edgeOrder j) := by
  simp [frontier, edgesBefore, edgesFrom, edgeSetOf, edgeAtEmb]

/-- Any vertex leaving the frontier at step `i` (`v ∈ F_i \ F_{i+1}`) must be an endpoint of
edge `e_i`. -/
theorem mem_edge_of_mem_frontier_sdiff {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (i : Fin m) {v : V} (hv : v ∈ frontier edgeOrder i.1)
    (hv' : v ∉ frontier edgeOrder (i.1 + 1)) :
    v ∈ edgeAt edgeOrder i := by
  rw [mem_frontier_iff] at hv hv'
  rcases hv with ⟨⟨a, ha, hva⟩, ⟨b, hb, hvb⟩⟩
  by_contra hvi
  apply hv'
  refine ⟨⟨a, by omega, hva⟩, ⟨b, ?_, hvb⟩⟩
  have hbi : b ≠ i := fun h ↦ hvi (h ▸ hvb)
  have hval : b.1 ≠ i.1 := fun h ↦ hbi (Fin.ext h)
  omega

/-- Any vertex in `F_{i+1}` either already belonged to `F_i` or is an endpoint of `e_i`. -/
theorem frontier_succ_subset {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    (i : Fin m) {v : V} (hv : v ∈ frontier edgeOrder (i.1 + 1)) :
    v ∈ frontier edgeOrder i.1 ∨ v ∈ edgeAt edgeOrder i := by
  rw [mem_frontier_iff] at hv
  rcases hv with ⟨⟨a, ha, hva⟩, ⟨b, hb, hvb⟩⟩
  by_cases hai : a = i
  · exact Or.inr (hai ▸ hva)
  · left
    rw [mem_frontier_iff]
    have hval : a.1 ≠ i.1 := fun h ↦ hai (Fin.ext h)
    exact ⟨⟨a, by omega, hva⟩, ⟨b, by omega, hvb⟩⟩

/-- Maximum frontier width `f = max_{0 ≤ k ≤ m} |F_k|` (`Sec. 3.2–3.3`, `main.tex:318, 361`). -/
def maxFrontierWidth {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet) : ℕ :=
  (Finset.range (m + 1)).sup fun k ↦ (frontier edgeOrder k).card

theorem card_frontier_le_maxFrontierWidth {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet)
    {k : ℕ} (hk : k ≤ m) :
    (frontier edgeOrder k).card ≤ maxFrontierWidth edgeOrder := by
  exact Finset.le_sup (f := fun j ↦ (frontier edgeOrder j).card)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

theorem maxFrontierWidth_le_iff {G : SimpleGraph V} (edgeOrder : Fin m ≃ G.edgeSet) {B : ℕ} :
    maxFrontierWidth edgeOrder ≤ B ↔ ∀ k ≤ m, (frontier edgeOrder k).card ≤ B := by
  simp [maxFrontierWidth]

end Frontier

/-! ### Zero-Suppressed Binary Decision Diagrams (ZDDs) -/

/-- A node in a decision diagram: terminal `⊥` (`bot`), terminal `⊤` (`top`), or a non-terminal
node `nonTerm v` (`Sec. 2.2–2.3`, `main.tex:141-142`). -/
inductive DDNode (Node : Type u) : Type u
  | bot
  | top
  | nonTerm (v : Node)
  deriving DecidableEq

/-- Extended label `l(α) ∈ Fin m ∪ {∞}`, with `l(⊥) = l(⊤) = ∞` (`main.tex:145-147`). -/
def fullLabel {m : ℕ} {Node : Type u} (label : Node → Fin m) : DDNode Node → WithTop (Fin m)
  | .bot => ⊤
  | .top => ⊤
  | .nonTerm v => (label v : WithTop (Fin m))

@[simp]
theorem fullLabel_bot {m : ℕ} {Node : Type u} (label : Node → Fin m) :
    fullLabel label .bot = ⊤ := by rfl

@[simp]
theorem fullLabel_top {m : ℕ} {Node : Type u} (label : Node → Fin m) :
    fullLabel label .top = ⊤ := by rfl

@[simp]
theorem fullLabel_nonTerm {m : ℕ} {Node : Type u} (label : Node → Fin m) (v : Node) :
    fullLabel label (.nonTerm v) = (label v : WithTop (Fin m)) := by rfl

/-- A zero-suppressed binary decision diagram (`ZDD`) over `Fin m` (`Sec. 2.2`,
`main.tex:138-163`). Strictly increasing labels along every arc guarantee acyclicity. -/
structure ZDD.{v} (m : ℕ) : Type (v + 1) where
  /-- The type of non-terminal nodes. -/
  Node : Type v
  /-- Finiteness of the non-terminal node set. -/
  fintypeNode : Fintype Node
  /-- Decidable equality on non-terminal nodes. -/
  decEqNode : DecidableEq Node
  /-- Variable label `l(α) ∈ Fin m` of each non-terminal node. -/
  label : Node → Fin m
  /-- Destination of the `0`-arc of each non-terminal node. -/
  lo : Node → DDNode Node
  /-- Destination of the `1`-arc of each non-terminal node. -/
  hi : Node → DDNode Node
  /-- The root node `r_Z`. -/
  root : DDNode Node
  /-- Strict label ordering along `0`-arcs (`l(α) < l(lo(α))`). -/
  lo_lt : ∀ α, (label α : WithTop (Fin m)) < fullLabel label (lo α)
  /-- Strict label ordering along `1`-arcs (`l(α) < l(hi(α))`). -/
  hi_lt : ∀ α, (label α : WithTop (Fin m)) < fullLabel label (hi α)

attribute [instance] ZDD.fintypeNode ZDD.decEqNode

namespace ZDD

variable {m : ℕ}

/-- A directed path in `Z` from node `u` to `⊤` whose `1`-arcs collect the exact set `S`
(`Sec. 2.2`, `main.tex:155-158`). -/
inductive AcceptPath (Z : ZDD.{u} m) : DDNode Z.Node → Finset (Fin m) → Prop
  | top : Z.AcceptPath .top ∅
  | lo (α : Z.Node) (S : Finset (Fin m)) :
      Z.AcceptPath (Z.lo α) S → Z.AcceptPath (.nonTerm α) S
  | hi (α : Z.Node) (S : Finset (Fin m)) :
      Z.AcceptPath (Z.hi α) S → Z.AcceptPath (.nonTerm α) (insert (Z.label α) S)

/-- The family of sets represented by `Z` (`{S_p | p ∈ 𝒫_Z}`). -/
def family (Z : ZDD.{u} m) : Set (Finset (Fin m)) :=
  {S | Z.AcceptPath Z.root S}

theorem mem_family_iff {Z : ZDD.{u} m} {S : Finset (Fin m)} :
    S ∈ Z.family ↔ Z.AcceptPath Z.root S := Iff.rfl

theorem acceptPath_bot_iff (Z : ZDD.{u} m) (S : Finset (Fin m)) :
    Z.AcceptPath .bot S ↔ False := by
  constructor
  · intro h
    cases h
  · exact False.elim

theorem acceptPath_top_iff (Z : ZDD.{u} m) (S : Finset (Fin m)) :
    Z.AcceptPath .top S ↔ S = ∅ := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .top

/-- Every element in a set accepted from `u` has index at least `fullLabel u`. -/
theorem label_le_of_acceptPath {Z : ZDD.{u} m} {u : DDNode Z.Node} {S : Finset (Fin m)}
    (h : Z.AcceptPath u S) : ∀ i ∈ S, fullLabel Z.label u ≤ (i : WithTop (Fin m)) := by
  induction h with
  | top => intro i hi; simp at hi
  | lo α S _ ih =>
    intro i hi
    exact le_of_lt (lt_of_lt_of_le (Z.lo_lt α) (ih i hi))
  | hi α S _ ih =>
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact le_rfl
    · exact le_of_lt (lt_of_lt_of_le (Z.hi_lt α) (ih i hi'))

theorem label_notMem_of_acceptPath_lo {Z : ZDD.{u} m} {α : Z.Node} {S : Finset (Fin m)}
    (h : Z.AcceptPath (Z.lo α) S) : Z.label α ∉ S := by
  intro hmem
  have hle := label_le_of_acceptPath h (Z.label α) hmem
  exact not_lt_of_ge hle (Z.lo_lt α)

theorem label_notMem_of_acceptPath_hi {Z : ZDD.{u} m} {α : Z.Node} {S : Finset (Fin m)}
    (h : Z.AcceptPath (Z.hi α) S) : Z.label α ∉ S := by
  intro hmem
  have hle := label_le_of_acceptPath h (Z.label α) hmem
  exact not_lt_of_ge hle (Z.hi_lt α)

/-- Recursive characterization of `ZDD` acceptance at a non-terminal node (`Sec. 3.1`,
`main.tex:237`). -/
theorem acceptPath_nonTerm_iff {Z : ZDD.{u} m} {α : Z.Node} {S : Finset (Fin m)} :
    Z.AcceptPath (.nonTerm α) S ↔
      (Z.label α ∉ S ∧ Z.AcceptPath (Z.lo α) S) ∨
      (Z.label α ∈ S ∧ Z.AcceptPath (Z.hi α) (S.erase (Z.label α))) := by
  constructor
  · intro h
    cases h with
    | lo _ _ hlo =>
      exact Or.inl ⟨label_notMem_of_acceptPath_lo hlo, hlo⟩
    | hi _ S' hhi =>
      have hnot := label_notMem_of_acceptPath_hi hhi
      refine Or.inr ⟨Finset.mem_insert_self _ _, ?_⟩
      simpa [Finset.erase_insert hnot] using hhi
  · rintro (⟨_, hlo⟩ | ⟨hmem, hhi⟩)
    · exact .lo α S hlo
    · have h := AcceptPath.hi α (S.erase (Z.label α)) hhi
      rwa [Finset.insert_erase hmem] at h

/-- Rank measure `m - label` for well-founded recursion on `DDNode Z.Node`. -/
def nodeRank (Z : ZDD.{u} m) : DDNode Z.Node → ℕ
  | .bot => 0
  | .top => 0
  | .nonTerm α => m - (Z.label α).1

theorem nodeRank_lo_lt (Z : ZDD.{u} m) (α : Z.Node) :
    Z.nodeRank (Z.lo α) < Z.nodeRank (.nonTerm α) := by
  have hlt := Z.lo_lt α
  cases h : Z.lo α with
  | bot => simp [nodeRank]
  | top => simp [nodeRank]
  | nonTerm β =>
    rw [h, fullLabel_nonTerm, WithTop.coe_lt_coe] at hlt
    simp only [nodeRank]
    have h1 : (Z.label α).1 < (Z.label β).1 := hlt
    have h2 : (Z.label β).1 < m := (Z.label β).2
    omega

theorem nodeRank_hi_lt (Z : ZDD.{u} m) (α : Z.Node) :
    Z.nodeRank (Z.hi α) < Z.nodeRank (.nonTerm α) := by
  have hlt := Z.hi_lt α
  cases h : Z.hi α with
  | bot => simp [nodeRank]
  | top => simp [nodeRank]
  | nonTerm β =>
    rw [h, fullLabel_nonTerm, WithTop.coe_lt_coe] at hlt
    simp only [nodeRank]
    have h1 : (Z.label α).1 < (Z.label β).1 := hlt
    have h2 : (Z.label β).1 < m := (Z.label β).2
    omega

/-- Deterministic traversal of `Z` from node `u` consuming a prefix `P` of elements `< c`,
stopping at the first node with `fullLabel ≥ c` (returning `.bot` if any element of `P` is
skipped). -/
def evalPrefixFrom (Z : ZDD.{u} m) (c : ℕ) (P : Finset (Fin m)) :
    DDNode Z.Node → DDNode Z.Node
  | .bot => .bot
  | .top => if P = ∅ then .top else .bot
  | .nonTerm α =>
    if (Z.label α).1 < c then
      if ∀ i ∈ P, Z.label α ≤ i then
        if Z.label α ∈ P then
          have : Z.nodeRank (Z.hi α) < Z.nodeRank (.nonTerm α) := Z.nodeRank_hi_lt α
          Z.evalPrefixFrom c (P.erase (Z.label α)) (Z.hi α)
        else
          have : Z.nodeRank (Z.lo α) < Z.nodeRank (.nonTerm α) := Z.nodeRank_lo_lt α
          Z.evalPrefixFrom c P (Z.lo α)
      else .bot
    else
      if P = ∅ then .nonTerm α else .bot
termination_by u => Z.nodeRank u

/-- Deterministic prefix evaluation starting from `Z.root`. -/
def evalPrefix (Z : ZDD.{u} m) (c : ℕ) (P : Finset (Fin m)) : DDNode Z.Node :=
  Z.evalPrefixFrom c P Z.root

/-- Prefix-suffix splitting lemma for ZDDs: if `P ⊆ {i | i < c}` and `Q ⊆ {i | c ≤ i}`, then
`P ∪ Q` is accepted from `u` iff `Q` is accepted from `Z.evalPrefixFrom c P u`. -/
theorem acceptPath_union_iff_evalPrefixFrom (Z : ZDD.{u} m) (c : ℕ) :
    ∀ (u : DDNode Z.Node) (P Q : Finset (Fin m)),
      (∀ i ∈ P, i.1 < c) → (∀ i ∈ Q, c ≤ i.1) →
      (Z.AcceptPath u (P ∪ Q) ↔ Z.AcceptPath (Z.evalPrefixFrom c P u) Q) := by
  intro u
  induction hrank : Z.nodeRank u using Nat.strong_induction_on generalizing u with
  | ind r ih =>
    intro P Q hP hQ
    cases u with
    | bot =>
      rw [evalPrefixFrom]
      simp [acceptPath_bot_iff]
    | top =>
      rw [evalPrefixFrom]
      by_cases hPe : P = ∅
      · simp [hPe]
      · simp only [hPe, ↓reduceIte, acceptPath_top_iff, acceptPath_bot_iff, iff_false]
        intro hPQ
        exact hPe (Finset.union_eq_empty.mp hPQ).1
    | nonTerm α =>
      rw [evalPrefixFrom]
      split_ifs with hlt hleP hαP hPe
      · have hαQ : Z.label α ∉ Q := fun hmem ↦ Nat.not_le_of_lt hlt (hQ _ hmem)
        have hrank' : Z.nodeRank (Z.hi α) < r := hrank ▸ Z.nodeRank_hi_lt α
        have hP' : ∀ i ∈ P.erase (Z.label α), i.1 < c :=
          fun i hi ↦ hP i (Finset.mem_of_mem_erase hi)
        have herase : (P ∪ Q).erase (Z.label α) = P.erase (Z.label α) ∪ Q := by
          rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hαQ]
        rw [acceptPath_nonTerm_iff]
        have hmem : Z.label α ∈ P ∪ Q := Finset.mem_union_left Q hαP
        simp only [hmem, not_true_eq_false, false_and, true_and, false_or, herase]
        exact ih _ hrank' (Z.hi α) rfl (P.erase (Z.label α)) Q hP' hQ
      · have hαQ : Z.label α ∉ Q := fun hmem ↦ Nat.not_le_of_lt hlt (hQ _ hmem)
        have hrank' : Z.nodeRank (Z.lo α) < r := hrank ▸ Z.nodeRank_lo_lt α
        have hnotmem : Z.label α ∉ P ∪ Q := by
          simp [hαP, hαQ]
        rw [acceptPath_nonTerm_iff]
        simp only [hnotmem, not_false_eq_true, true_and, false_and, or_false]
        exact ih _ hrank' (Z.lo α) rfl P Q hP hQ
      · rw [acceptPath_bot_iff]
        simp only [iff_false]
        intro hacc
        apply hleP
        intro i hi
        have := label_le_of_acceptPath hacc i (Finset.mem_union_left Q hi)
        simpa [fullLabel_nonTerm] using this
      · rw [hPe, Finset.empty_union]
      · rw [acceptPath_bot_iff]
        simp only [iff_false]
        intro hacc
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hPe
        have h1 := label_le_of_acceptPath hacc i (Finset.mem_union_left Q hi)
        rw [fullLabel_nonTerm, WithTop.coe_le_coe] at h1
        have h2 : (Z.label α).1 ≤ i.1 := h1
        have h3 : i.1 < c := hP i hi
        omega

/-- Prefix-suffix splitting at the root of `Z`. -/
theorem mem_family_union_iff_evalPrefix (Z : ZDD.{u} m) (c : ℕ) {P Q : Finset (Fin m)}
    (hP : ∀ i ∈ P, i.1 < c) (hQ : ∀ i ∈ Q, c ≤ i.1) :
    P ∪ Q ∈ Z.family ↔ Z.AcceptPath (Z.evalPrefix c P) Q :=
  Z.acceptPath_union_iff_evalPrefixFrom c Z.root P Q hP hQ

/-- Every node returned by `evalPrefixFrom cFin.1 P u` has label at least `cFin` (in `WithTop`). -/
theorem le_fullLabel_evalPrefixFrom (Z : ZDD.{u} m) (cFin : Fin m) :
    ∀ (u : DDNode Z.Node) (P : Finset (Fin m)),
      (cFin : WithTop (Fin m)) ≤ fullLabel Z.label (Z.evalPrefixFrom cFin.1 P u) := by
  intro u
  induction hrank : Z.nodeRank u using Nat.strong_induction_on generalizing u with
  | ind r ih =>
    intro P
    cases u with
    | bot => rw [evalPrefixFrom]; simp
    | top =>
      rw [evalPrefixFrom]
      split_ifs <;> simp
    | nonTerm α =>
      rw [evalPrefixFrom]
      split_ifs with hlt hleP hαP hPe
      · exact ih _ (hrank ▸ Z.nodeRank_hi_lt α) (Z.hi α) rfl _
      · exact ih _ (hrank ▸ Z.nodeRank_lo_lt α) (Z.lo α) rfl _
      · simp
      · rw [fullLabel_nonTerm, WithTop.coe_le_coe]
        exact Fin.le_def.mpr (Nat.le_of_not_lt hlt)
      · simp

/-- If a prefix `P` (with elements `< cFin`) has an accepting suffix `Q` containing `cFin`, then
`evalPrefix cFin.1 P` is a non-terminal node at level `cFin`. -/
theorem exists_levelNode_of_evalPrefix (Z : ZDD.{u} m) (cFin : Fin m)
    {P Q : Finset (Fin m)} (hcQ : cFin ∈ Q)
    (hacc : Z.AcceptPath (Z.evalPrefix cFin.1 P) Q) :
    ∃ α : Z.Node, Z.evalPrefix cFin.1 P = .nonTerm α ∧ Z.label α = cFin := by
  have hge : (cFin : WithTop (Fin m)) ≤ fullLabel Z.label (Z.evalPrefix cFin.1 P) :=
    Z.le_fullLabel_evalPrefixFrom cFin Z.root P
  have hle : fullLabel Z.label (Z.evalPrefix cFin.1 P) ≤ (cFin : WithTop (Fin m)) :=
    Z.label_le_of_acceptPath hacc cFin hcQ
  have heq : fullLabel Z.label (Z.evalPrefix cFin.1 P) = (cFin : WithTop (Fin m)) :=
    le_antisymm hle hge
  cases h : Z.evalPrefix cFin.1 P with
  | bot => rw [h, fullLabel_bot] at heq; exact absurd heq (WithTop.top_ne_coe)
  | top => rw [h, fullLabel_top] at heq; exact absurd heq (WithTop.top_ne_coe)
  | nonTerm α =>
    rw [h, fullLabel_nonTerm, WithTop.coe_eq_coe] at heq
    exact ⟨α, rfl, heq⟩

/-- The set `𝒩_i` of non-terminal nodes of `Z` with label `i` (`main.tex:224`). -/
def levelNodes (Z : ZDD.{u} m) (i : Fin m) : Finset Z.Node :=
  Finset.univ.filter fun α ↦ Z.label α = i

@[simp]
theorem mem_levelNodes {Z : ZDD.{u} m} {i : Fin m} {α : Z.Node} :
    α ∈ Z.levelNodes i ↔ Z.label α = i := by
  simp [levelNodes]

/-- The size `|Z|` of `Z`: the number of non-terminal nodes (`main.tex:152`). -/
def size (Z : ZDD.{u} m) : ℕ :=
  Fintype.card Z.Node

theorem size_eq_card (Z : ZDD.{u} m) : Z.size = Fintype.card Z.Node := by rfl

/-- The width `W_Z = max_i |𝒩_i|` of `Z` (`main.tex:224`). -/
def width (Z : ZDD.{u} m) : ℕ :=
  Finset.univ.sup fun i : Fin m ↦ (Z.levelNodes i).card

theorem width_le_iff {Z : ZDD.{u} m} {B : ℕ} :
    Z.width ≤ B ↔ ∀ i : Fin m, (Z.levelNodes i).card ≤ B := by
  simp [width]

theorem card_levelNodes_le_width (Z : ZDD.{u} m) (i : Fin m) :
    (Z.levelNodes i).card ≤ Z.width :=
  Finset.le_sup (f := fun j : Fin m ↦ (Z.levelNodes j).card) (Finset.mem_univ i)

/-- Size-width inequality (`main.tex:225`): `|Z| ≤ m · W_Z`. -/
theorem size_le_mul_width (Z : ZDD.{u} m) : Z.size ≤ m * Z.width := by
  unfold size
  have hpart :
      Fintype.card Z.Node = ∑ i : Fin m, (Z.levelNodes i).card := by
    rw [← Finset.card_univ]
    have hbi : (Finset.univ : Finset Z.Node) =
        Finset.univ.biUnion (fun i : Fin m ↦ Z.levelNodes i) := by
      ext α
      simp [levelNodes]
    rw [hbi, Finset.card_biUnion]
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro α h1 h2
    simp only [levelNodes, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hij (h1.symm.trans h2)
  rw [hpart]
  calc
    ∑ i : Fin m, (Z.levelNodes i).card
      ≤ ∑ _i : Fin m, Z.width := Finset.sum_le_sum fun i _ ↦ Z.card_levelNodes_le_width i
    _ = m * Z.width := by simp

end ZDD

/-! ### Ternary Decision Diagrams (TDDs) -/

/-- A ternary decision diagram (`TDD`) over the ordered universe `Fin m` (`Sec. 2.3`,
`main.tex:164-176`). Each non-terminal node has a ZERO-arc, POS-arc, and NEG-arc. -/
structure TDD.{v} (m : ℕ) : Type (v + 1) where
  /-- The type of non-terminal nodes. -/
  Node : Type v
  /-- Finiteness of the non-terminal node set. -/
  fintypeNode : Fintype Node
  /-- Decidable equality on non-terminal nodes. -/
  decEqNode : DecidableEq Node
  /-- Variable label `l(α) ∈ Fin m` of each non-terminal node. -/
  label : Node → Fin m
  /-- Destination of the ZERO-arc. -/
  zeroChild : Node → DDNode Node
  /-- Destination of the POS-arc. -/
  posChild : Node → DDNode Node
  /-- Destination of the NEG-arc. -/
  negChild : Node → DDNode Node
  /-- The root node `r_T`. -/
  root : DDNode Node
  /-- Strict label ordering along ZERO-arcs. -/
  zero_lt : ∀ α, (label α : WithTop (Fin m)) < fullLabel label (zeroChild α)
  /-- Strict label ordering along POS-arcs. -/
  pos_lt : ∀ α, (label α : WithTop (Fin m)) < fullLabel label (posChild α)
  /-- Strict label ordering along NEG-arcs. -/
  neg_lt : ∀ α, (label α : WithTop (Fin m)) < fullLabel label (negChild α)

attribute [instance] TDD.fintypeNode TDD.decEqNode

namespace TDD

variable {m : ℕ}

/-- A directed path in `T` from node `u` to `⊤` whose POS-arcs and NEG-arcs collect the signed
set `S^±` (`Sec. 2.3`, `main.tex:169-172`). -/
inductive AcceptPath (T : TDD.{u} m) : DDNode T.Node → SignedSet (Fin m) → Prop
  | top : T.AcceptPath .top ∅
  | zero (α : T.Node) (S : SignedSet (Fin m)) :
      T.AcceptPath (T.zeroChild α) S → T.AcceptPath (.nonTerm α) S
  | pos (α : T.Node) (S : SignedSet (Fin m)) (h : T.label α ∉ S.neg) :
      T.AcceptPath (T.posChild α) S →
      T.AcceptPath (.nonTerm α) (S.insertPos (T.label α) h)
  | neg (α : T.Node) (S : SignedSet (Fin m)) (h : T.label α ∉ S.pos) :
      T.AcceptPath (T.negChild α) S →
      T.AcceptPath (.nonTerm α) (S.insertNeg (T.label α) h)

/-- The signed family represented by `T` (`{S^±_p | p ∈ 𝒫_T}`). -/
def family (T : TDD.{u} m) : Set (SignedSet (Fin m)) :=
  {S | T.AcceptPath T.root S}

theorem mem_family_iff {T : TDD.{u} m} {S : SignedSet (Fin m)} :
    S ∈ T.family ↔ T.AcceptPath T.root S := Iff.rfl

theorem acceptPath_bot_iff (T : TDD.{u} m) (S : SignedSet (Fin m)) :
    T.AcceptPath .bot S ↔ False := by
  constructor
  · intro h; cases h
  · exact False.elim

theorem acceptPath_top_iff (T : TDD.{u} m) (S : SignedSet (Fin m)) :
    T.AcceptPath .top S ↔ S = ∅ := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .top

/-- Every item in `abs(S^±)` for a signed set accepted from `u` has index `≥ fullLabel u`. -/
theorem label_le_of_acceptPath {T : TDD.{u} m} {u : DDNode T.Node} {S : SignedSet (Fin m)}
    (h : T.AcceptPath u S) : ∀ i ∈ S.abs, fullLabel T.label u ≤ (i : WithTop (Fin m)) := by
  induction h with
  | top => intro i hi; simp at hi
  | zero α S _ ih =>
    intro i hi
    exact le_of_lt (lt_of_lt_of_le (T.zero_lt α) (ih i hi))
  | pos α S h _ ih =>
    intro i hi
    rw [SignedSet.mem_abs, SignedSet.pos_insertPos, SignedSet.neg_insertPos,
      Finset.mem_insert] at hi
    rcases hi with (rfl | hi) | hi
    · exact le_rfl
    · exact le_of_lt (lt_of_lt_of_le (T.pos_lt α) (ih i (SignedSet.mem_abs.mpr (Or.inl hi))))
    · exact le_of_lt (lt_of_lt_of_le (T.pos_lt α) (ih i (SignedSet.mem_abs.mpr (Or.inr hi))))
  | neg α S h _ ih =>
    intro i hi
    rw [SignedSet.mem_abs, SignedSet.pos_insertNeg, SignedSet.neg_insertNeg,
      Finset.mem_insert] at hi
    rcases hi with hi | (rfl | hi)
    · exact le_of_lt (lt_of_lt_of_le (T.neg_lt α) (ih i (SignedSet.mem_abs.mpr (Or.inl hi))))
    · exact le_rfl
    · exact le_of_lt (lt_of_lt_of_le (T.neg_lt α) (ih i (SignedSet.mem_abs.mpr (Or.inr hi))))

theorem label_notMem_abs_of_zero {T : TDD.{u} m} {α : T.Node} {S : SignedSet (Fin m)}
    (h : T.AcceptPath (T.zeroChild α) S) : T.label α ∉ S.abs := by
  intro hmem
  exact not_lt_of_ge (label_le_of_acceptPath h _ hmem) (T.zero_lt α)

theorem label_notMem_abs_of_pos {T : TDD.{u} m} {α : T.Node} {S : SignedSet (Fin m)}
    (h : T.AcceptPath (T.posChild α) S) : T.label α ∉ S.abs := by
  intro hmem
  exact not_lt_of_ge (label_le_of_acceptPath h _ hmem) (T.pos_lt α)

theorem label_notMem_abs_of_neg {T : TDD.{u} m} {α : T.Node} {S : SignedSet (Fin m)}
    (h : T.AcceptPath (T.negChild α) S) : T.label α ∉ S.abs := by
  intro hmem
  exact not_lt_of_ge (label_le_of_acceptPath h _ hmem) (T.neg_lt α)

/-- Recursive characterization of `TDD` acceptance at a non-terminal node. -/
theorem acceptPath_nonTerm_iff {T : TDD.{u} m} {α : T.Node} {S : SignedSet (Fin m)} :
    T.AcceptPath (.nonTerm α) S ↔
      (T.label α ∉ S.abs ∧ T.AcceptPath (T.zeroChild α) S) ∨
      (T.label α ∈ S.pos ∧ T.AcceptPath (T.posChild α) (S.erase (T.label α))) ∨
      (T.label α ∈ S.neg ∧ T.AcceptPath (T.negChild α) (S.erase (T.label α))) := by
  constructor
  · intro h
    cases h with
    | zero _ _ hz =>
      exact Or.inl ⟨label_notMem_abs_of_zero hz, hz⟩
    | pos _ S' hn hp =>
      have hnot := label_notMem_abs_of_pos hp
      have hnotp : T.label α ∉ S'.pos := fun h ↦ hnot (SignedSet.mem_abs.mpr (Or.inl h))
      have hnotn : T.label α ∉ S'.neg := fun h ↦ hnot (SignedSet.mem_abs.mpr (Or.inr h))
      refine Or.inr (Or.inl ⟨Finset.mem_insert_self _ _, ?_⟩)
      have heq : (S'.insertPos (T.label α) hn).erase (T.label α) = S' := by
        ext i
        · simp [Finset.erase_insert hnotp]
        · simp [Finset.erase_eq_of_notMem hnotn]
      rwa [heq]
    | neg _ S' hp hn =>
      have hnot := label_notMem_abs_of_neg hn
      have hnotp : T.label α ∉ S'.pos := fun h ↦ hnot (SignedSet.mem_abs.mpr (Or.inl h))
      have hnotn : T.label α ∉ S'.neg := fun h ↦ hnot (SignedSet.mem_abs.mpr (Or.inr h))
      refine Or.inr (Or.inr ⟨Finset.mem_insert_self _ _, ?_⟩)
      have heq : (S'.insertNeg (T.label α) hp).erase (T.label α) = S' := by
        ext i
        · simp [Finset.erase_eq_of_notMem hnotp]
        · simp [Finset.erase_insert hnotn]
      rwa [heq]
  · rintro (⟨_, hz⟩ | ⟨hmem, hp⟩ | ⟨hmem, hn⟩)
    · exact .zero α S hz
    · have hnot := label_notMem_abs_of_pos hp
      have hnotn : T.label α ∉ (S.erase (T.label α)).neg :=
        fun h ↦ hnot (SignedSet.mem_abs.mpr (Or.inr h))
      have hnotnS : T.label α ∉ S.neg := Finset.disjoint_left.mp S.disjoint_pos_neg hmem
      have heq : (S.erase (T.label α)).insertPos (T.label α) hnotn = S := by
        ext i
        · simp [Finset.insert_erase hmem]
        · simp [Finset.erase_eq_of_notMem hnotnS]
      rw [← heq]
      exact .pos α (S.erase (T.label α)) hnotn hp
    · have hnot := label_notMem_abs_of_neg hn
      have hnotp : T.label α ∉ (S.erase (T.label α)).pos :=
        fun h ↦ hnot (SignedSet.mem_abs.mpr (Or.inl h))
      have hnotpS : T.label α ∉ S.pos := Finset.disjoint_right.mp S.disjoint_pos_neg hmem
      have heq : (S.erase (T.label α)).insertNeg (T.label α) hnotp = S := by
        ext i
        · simp [Finset.erase_eq_of_notMem hnotpS]
        · simp [Finset.insert_erase hmem]
      rw [← heq]
      exact .neg α (S.erase (T.label α)) hnotp hn

/-- The set `𝒩_i` of non-terminal nodes of `T` with label `i`. -/
def levelNodes (T : TDD.{u} m) (i : Fin m) : Finset T.Node :=
  Finset.univ.filter fun α ↦ T.label α = i

@[simp]
theorem mem_levelNodes {T : TDD.{u} m} {i : Fin m} {α : T.Node} :
    α ∈ T.levelNodes i ↔ T.label α = i := by
  simp [levelNodes]

/-- The size `|T|` of `T`: the number of non-terminal nodes. -/
def size (T : TDD.{u} m) : ℕ :=
  Fintype.card T.Node

theorem size_eq_card (T : TDD.{u} m) : T.size = Fintype.card T.Node := by rfl

/-- The width `W_T = max_i |𝒩_i|` of `T` (`main.tex:361`). -/
def width (T : TDD.{u} m) : ℕ :=
  Finset.univ.sup fun i : Fin m ↦ (T.levelNodes i).card

theorem width_le_iff {T : TDD.{u} m} {B : ℕ} :
    T.width ≤ B ↔ ∀ i : Fin m, (T.levelNodes i).card ≤ B := by
  simp [width]

theorem card_levelNodes_le_width (T : TDD.{u} m) (i : Fin m) :
    (T.levelNodes i).card ≤ T.width :=
  Finset.le_sup (f := fun j : Fin m ↦ (T.levelNodes j).card) (Finset.mem_univ i)

/-- Size-width inequality: `|T| ≤ m · W_T`. -/
theorem size_le_mul_width (T : TDD.{u} m) : T.size ≤ m * T.width := by
  unfold size
  have hpart :
      Fintype.card T.Node = ∑ i : Fin m, (T.levelNodes i).card := by
    rw [← Finset.card_univ]
    have hbi : (Finset.univ : Finset T.Node) =
        Finset.univ.biUnion (fun i : Fin m ↦ T.levelNodes i) := by
      ext α
      simp [levelNodes]
    rw [hbi, Finset.card_biUnion]
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro α h1 h2
    simp only [levelNodes, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hij (h1.symm.trans h2)
  rw [hpart]
  calc
    ∑ i : Fin m, (T.levelNodes i).card
      ≤ ∑ _i : Fin m, T.width := Finset.sum_le_sum fun i _ ↦ T.card_levelNodes_le_width i
    _ = m * T.width := by simp

end TDD

end Papers.arxiv_1804_02160
