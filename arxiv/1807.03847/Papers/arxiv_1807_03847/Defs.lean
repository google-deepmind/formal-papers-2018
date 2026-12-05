module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander van der Grinten, Elisabetta
   Bergamini, Oded Green, David A. Bader, Henning Meyerhenke, "Scalable Katz Ranking Computation
   in Large Static and Dynamic Graphs", arXiv:1807.03847, https://arxiv.org/abs/1807.03847.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import CslibFrontier.Foundations.Combinatorics.Digraph.MatrixTree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Katz Centrality, Walk Counts, and Linear Algebra Formulation

Core definitions and foundational identities for *Scalable Katz Ranking Computation in Large Static
and Dynamic Graphs* (`arXiv:1807.03847`, Sections 1 and 2).

## Main definitions

* `ofSimpleGraph`: models an undirected `SimpleGraph V` as a symmetric `Digraph V` (Section 2.1).
* `outNeighbors`, `outDegree`, `maxOutDegree`, `arcCount`: finite digraph out-degree quantities
  (Section 2.1).
* `walkCountTo`, `walkCount`: exact numbers `ω_i(v, x)` and `ω_i(v)` of directed walks of length `i`
  defined via `TauCeti.ArrowWalk G.AdjHom` (Sections 1 and 3.1).
* `partialKatz`, `katzCentrality`: partial sums `c_r(v)` and Katz centrality `c(v)` (Eq. (1),
  ).
* `inboundWalkCount`, `inboundKatzCentrality`: inbound walk counts and inbound Katz centrality
  (Section 2.1).
* `neumannMatrix`, `fosterIter`: Neumann series matrix `(I - α A)⁻¹` (Eq. (2), ) and
  Foster et al.'s iterative recurrence (Section 2.2).

## Main results

* `walkCountTo_eq_adjMatrix_pow`, `walkCount_eq_sum_adjMatrix_pow`: combinatorial walk counts match
  powers of `Digraph.adjMatrix`.
* `walkCount_succ_eq_sum_outDegree`, `walkCount_succ_le`, `walkCount_add_le`: Eq. (4) and its
  inductive bound `ω_{i+j}(v) ≤ deg_max^j · ω_i(v)`.
* `walkCount_succ_eq_sum_outNeighbors`: Eq. (5).
* `walkCount_le_walkCount_succ_of_symm`: walk-count growth `ω_r(v) ≤ ω_{r+1}(v)` for `r ≥ 1` on
  symmetric (undirected) graphs (Section 3.1).
* `summable_katzTerm`, `katzCentrality_ofSimpleGraph_eq_sum_adjMatrix_pow`,
  `inboundKatzCentrality_eq_katzCentrality_reverse`: convergence, undirected adjacency-matrix
  form, and inbound/reverse-graph identity.
* `isUnit_one_sub_smul_adjMatrix`, `katzCentrality_eq_linearSystem`: equivalence between Eq. (1)
  and the linear system `(I - α A) z = 1`, `c = α A z` (Eq. (2), ).
* `fosterIter_succ_eq_one_add_partialKatz`: identity linking Foster et al.'s iteration to `c_r`.
-/

public section

namespace Papers.arxiv_1807_03847

open Matrix TauCeti

section GraphDefs

variable {V : Type*}

/-- Model an undirected `SimpleGraph V` as a symmetric `Digraph V` by replacing each undirected
edge with two directed arcs in opposite directions (Section 2.1). -/
@[expose]
def ofSimpleGraph (G : SimpleGraph V) : Digraph V where
  Adj := G.Adj

/-- Adjacency in `ofSimpleGraph G` is identical to adjacency in `G`. -/
@[simp]
theorem ofSimpleGraph_adj (G : SimpleGraph V) (u v : V) :
    (ofSimpleGraph G).Adj u v ↔ G.Adj u v := Iff.rfl

/-- `ofSimpleGraph G` has a symmetric adjacency relation. -/
theorem ofSimpleGraph_symm (G : SimpleGraph V) {u v : V}
    (h : (ofSimpleGraph G).Adj u v) : (ofSimpleGraph G).Adj v u :=
  G.adj_symm h

/-- Decidable adjacency instance for `ofSimpleGraph G`. -/
instance instDecidableRelOfSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (ofSimpleGraph G).Adj :=
  inferInstanceAs (DecidableRel G.Adj)

/-- The adjacency matrix of `ofSimpleGraph G` equals `G.adjMatrix R`. -/
theorem adjMatrix_ofSimpleGraph (G : SimpleGraph V) (R : Type*) [Zero R] [One R]
    [DecidableRel G.Adj] : (ofSimpleGraph G).adjMatrix R = G.adjMatrix R := by
  ext u v
  rw [Digraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  simp [ofSimpleGraph_adj]

variable [Fintype V]

/-- The finite set of out-neighbors `{u ∈ V | G.Adj v u}` of a vertex `v` in a digraph `G`. -/
def outNeighbors (G : Digraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (G.Adj v)

/-- Membership characterization of `outNeighbors`. -/
@[simp]
theorem mem_outNeighbors {G : Digraph V} [DecidableRel G.Adj] {v u : V} :
    u ∈ outNeighbors G v ↔ G.Adj v u := by
  simp [outNeighbors]

/-- The out-degree `deg(v)` of vertex `v` in a finite digraph `G` (Section 2.1). -/
noncomputable def outDegree (G : Digraph V) (v : V) : ℕ :=
  let _ := Classical.decRel G.Adj
  (outNeighbors G v).card

/-- `outDegree G v` equals the cardinality of `outNeighbors G v` for any decidability instance. -/
theorem outDegree_eq_card_outNeighbors (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    outDegree G v = (outNeighbors G v).card := by
  unfold outDegree
  dsimp only
  congr 1
  ext u
  simp [mem_outNeighbors]

/-- `outDegree G v` equals the `v`-th row sum of the `(0, 1)`-adjacency matrix over `ℕ`. -/
theorem outDegree_eq_sum_adjMatrix (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    outDegree G v = ∑ u : V, G.adjMatrix ℕ v u := by
  rw [outDegree_eq_card_outNeighbors, outNeighbors, Finset.card_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Digraph.adjMatrix_apply]

/-- `outDegree (ofSimpleGraph G) v` equals `SimpleGraph.degree G v`. -/
theorem outDegree_ofSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    outDegree (ofSimpleGraph G) v = G.degree v := by
  rw [outDegree_eq_card_outNeighbors, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborFinset]

/-- Out-degree is positive if `v` has at least one outgoing edge. -/
theorem outDegree_pos_of_adj {G : Digraph V} {v u : V} (h : G.Adj v u) :
    0 < outDegree G v := by
  classical
  rw [outDegree_eq_card_outNeighbors, Finset.card_pos]
  exact ⟨u, mem_outNeighbors.mpr h⟩

/-- Out-degree of `v` in a finite digraph is at most `|V|`. -/
theorem outDegree_le_card (G : Digraph V) (v : V) : outDegree G v ≤ Fintype.card V := by
  classical
  rw [outDegree_eq_card_outNeighbors]
  exact Finset.card_le_univ _

/-- The maximum out-degree `deg_max = max_{v ∈ V} deg(v)` of a finite digraph `G` (Section 2.1). -/
noncomputable def maxOutDegree (G : Digraph V) : ℕ :=
  Finset.univ.sup (outDegree G)

/-- Every vertex's out-degree is bounded above by `maxOutDegree G`. -/
theorem outDegree_le_maxOutDegree (G : Digraph V) (v : V) :
    outDegree G v ≤ maxOutDegree G :=
  Finset.le_sup (f := outDegree G) (Finset.mem_univ v)

/-- `maxOutDegree G ≤ d` iff every vertex has `outDegree G v ≤ d`. -/
theorem maxOutDegree_le_iff {G : Digraph V} {d : ℕ} :
    maxOutDegree G ≤ d ↔ ∀ v : V, outDegree G v ≤ d := by
  simp [maxOutDegree]

/-- `maxOutDegree` of a `d`-out-regular digraph on a nonempty vertex set equals `d`. -/
theorem maxOutDegree_eq_of_outRegular [Nonempty V] {G : Digraph V} {d : ℕ}
    (hreg : ∀ v : V, outDegree G v = d) : maxOutDegree G = d := by
  apply le_antisymm
  · exact maxOutDegree_le_iff.mpr fun v ↦ (hreg v).le
  · obtain ⟨v⟩ := ‹Nonempty V›
    rw [← hreg v]
    exact outDegree_le_maxOutDegree G v

/-- `maxOutDegree` of `ofSimpleGraph (⊤ : SimpleGraph V)` is `Fintype.card V - 1`. -/
theorem maxOutDegree_completeGraph [Nonempty V] :
    maxOutDegree (ofSimpleGraph (⊤ : SimpleGraph V)) = Fintype.card V - 1 := by
  classical
  apply maxOutDegree_eq_of_outRegular
  intro v
  rw [outDegree_ofSimpleGraph, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_top, Finset.card_compl, Finset.card_singleton]

/-- Total number of directed edges `|E| = ∑_{v ∈ V} deg(v)` in a finite digraph `G`. -/
noncomputable def arcCount (G : Digraph V) : ℕ :=
  ∑ v : V, outDegree G v

/-- Formula for `arcCount G` as the sum of vertex out-degrees. -/
theorem arcCount_eq_sum_outDegree (G : Digraph V) : arcCount G = ∑ v : V, outDegree G v := by
  rfl

/-- `arcCount G` equals the cardinality of the set of adjacent vertex pairs. -/
theorem arcCount_eq_card_filter (G : Digraph V) [DecidableRel G.Adj] :
    arcCount G = (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).card := by
  rw [arcCount]
  simp_rw [outDegree_eq_card_outNeighbors, outNeighbors]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun (p : Σ _ : V, V) _ ↦ (p.1, p.2)) ?_ ?_ ?_
  · intro ⟨v, u⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    simp [hp]
  · intro ⟨v₁, u₁⟩ _ ⟨v₂, u₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  · intro ⟨v, u⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨⟨v, u⟩, by simp [hp], rfl⟩

end GraphDefs

section WalkCountingBase

variable {V : Type*}

/-- Equivalence decomposing directed walks of length `i + 1` from `v` to `x` at their last arc. -/
private def arrowWalkSuccEquiv (G : Digraph V) (i : ℕ) (v x : V) :
    { p : ArrowWalk G.AdjHom v x // p.length = i + 1 } ≃
      Σ u : V, { p : ArrowWalk G.AdjHom v u // p.length = i } × G.AdjHom u x where
  toFun := fun ⟨p, hp⟩ ↦
    match p, hp with
    | @Quiver.Path.cons V ⟨G.AdjHom⟩ _ u _ q e, hq =>
      ⟨u, ⟨q, Nat.succ.inj hq⟩, e⟩
  invFun := fun ⟨_, ⟨q, hq⟩, e⟩ ↦ ⟨q.cons e, congrArg Nat.succ hq⟩
  left_inv := by
    rintro ⟨p, hp⟩
    cases p with
    | nil => cases hp
    | cons q e => rfl
  right_inv := by
    rintro ⟨u, ⟨q, hq⟩, e⟩
    rfl

/-- Equivalence identifying length-`0` directed walks from `v` to `x` with `PLift (v = x)`. -/
private def arrowWalkZeroEquiv (G : Digraph V) (v x : V) :
    { p : ArrowWalk G.AdjHom v x // p.length = 0 } ≃ PLift (v = x) where
  toFun := fun ⟨p, hp⟩ ↦
    match p, hp with
    | @Quiver.Path.nil V ⟨G.AdjHom⟩ _, _ => ⟨rfl⟩
  invFun := fun ⟨h⟩ ↦ by subst h; exact ⟨ArrowWalk.nil v, rfl⟩
  left_inv := by
    rintro ⟨p, hp⟩
    cases p with
    | nil => rfl
    | cons q e => cases hp
  right_inv := by
    rintro ⟨h⟩
    subst h
    rfl

private def arrowWalkRev {G : Digraph V} {v : V} :
    ∀ {x : V}, ArrowWalk G.AdjHom v x → ArrowWalk G.reverse.AdjHom x v
  | _, @Quiver.Path.nil V ⟨G.AdjHom⟩ _ => ArrowWalk.nil v
  | _, @Quiver.Path.cons V ⟨G.AdjHom⟩ _ _ _ q e =>
    ((ArrowWalk.nil _).cons (PLift.up (Digraph.reverse_adj.mpr e.down))).comp (arrowWalkRev q)

private def arrowWalkUnrev {G : Digraph V} {v : V} :
    ∀ {x : V}, ArrowWalk G.reverse.AdjHom v x → ArrowWalk G.AdjHom x v
  | _, @Quiver.Path.nil V ⟨G.reverse.AdjHom⟩ _ => ArrowWalk.nil v
  | _, @Quiver.Path.cons V ⟨G.reverse.AdjHom⟩ _ _ _ q e =>
    ((ArrowWalk.nil _).cons (PLift.up (Digraph.reverse_adj.mp e.down))).comp (arrowWalkUnrev q)

private lemma arrowWalkRev_length {G : Digraph V} {v : V} :
    ∀ {x : V} (p : ArrowWalk G.AdjHom v x), (arrowWalkRev p).length = p.length
  | _, @Quiver.Path.nil V ⟨G.AdjHom⟩ _ => rfl
  | _, @Quiver.Path.cons V ⟨G.AdjHom⟩ _ _ _ q e => by
    change (((ArrowWalk.nil _).cons _).comp (arrowWalkRev q)).length = ArrowWalk.length q + 1
    rw [← ArrowWalk.length_arrows, ArrowWalk.arrows_comp, List.length_append,
      ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.length_singleton,
      ArrowWalk.length_arrows, arrowWalkRev_length q, Nat.add_comm]

private lemma arrowWalkUnrev_length {G : Digraph V} {v : V} :
    ∀ {x : V} (p : ArrowWalk G.reverse.AdjHom v x), (arrowWalkUnrev p).length = p.length
  | _, @Quiver.Path.nil V ⟨G.reverse.AdjHom⟩ _ => rfl
  | _, @Quiver.Path.cons V ⟨G.reverse.AdjHom⟩ _ _ _ q e => by
    change (((ArrowWalk.nil _).cons _).comp (arrowWalkUnrev q)).length = ArrowWalk.length q + 1
    rw [← ArrowWalk.length_arrows, ArrowWalk.arrows_comp, List.length_append,
      ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.length_singleton,
      ArrowWalk.length_arrows, arrowWalkUnrev_length q, Nat.add_comm]

private lemma arrowWalkRev_comp {G : Digraph V} {a b : V} (p : ArrowWalk G.AdjHom a b) :
    ∀ {c : V} (q : ArrowWalk G.AdjHom b c),
      arrowWalkRev (p.comp q) = (arrowWalkRev q).comp (arrowWalkRev p)
  | _, @Quiver.Path.nil V ⟨G.AdjHom⟩ _ => by
    change arrowWalkRev p = (ArrowWalk.nil b).comp (arrowWalkRev p)
    exact (@Quiver.Path.nil_comp V ⟨G.reverse.AdjHom⟩ _ _ _).symm
  | _, @Quiver.Path.cons V ⟨G.AdjHom⟩ _ _ _ q e => by
    change arrowWalkRev ((p.comp q).cons e) =
      (((ArrowWalk.nil _).cons _).comp (arrowWalkRev q)).comp (arrowWalkRev p)
    simp only [arrowWalkRev, arrowWalkRev_comp p q, ArrowWalk.comp]
    exact (@Quiver.Path.comp_assoc V ⟨G.reverse.AdjHom⟩ _ _ _ _ _ _ _).symm

private lemma arrowWalkUnrev_comp {G : Digraph V} {a b : V} (p : ArrowWalk G.reverse.AdjHom a b) :
    ∀ {c : V} (q : ArrowWalk G.reverse.AdjHom b c),
      arrowWalkUnrev (p.comp q) = (arrowWalkUnrev q).comp (arrowWalkUnrev p)
  | _, @Quiver.Path.nil V ⟨G.reverse.AdjHom⟩ _ => by
    change arrowWalkUnrev p = (ArrowWalk.nil b).comp (arrowWalkUnrev p)
    exact (@Quiver.Path.nil_comp V ⟨G.AdjHom⟩ _ _ _).symm
  | _, @Quiver.Path.cons V ⟨G.reverse.AdjHom⟩ _ _ _ q e => by
    change arrowWalkUnrev ((p.comp q).cons e) =
      (((ArrowWalk.nil _).cons _).comp (arrowWalkUnrev q)).comp (arrowWalkUnrev p)
    simp only [arrowWalkUnrev, arrowWalkUnrev_comp p q, ArrowWalk.comp]
    exact (@Quiver.Path.comp_assoc V ⟨G.AdjHom⟩ _ _ _ _ _ _ _).symm

private lemma arrowWalkUnrev_rev {G : Digraph V} {v : V} :
    ∀ {x : V} (p : ArrowWalk G.AdjHom v x), arrowWalkUnrev (arrowWalkRev p) = p
  | _, @Quiver.Path.nil V ⟨G.AdjHom⟩ _ => rfl
  | _, @Quiver.Path.cons V ⟨G.AdjHom⟩ _ _ _ q e => by
    change arrowWalkUnrev (((ArrowWalk.nil _).cons _).comp (arrowWalkRev q)) = ArrowWalk.cons q e
    rw [arrowWalkUnrev_comp, arrowWalkUnrev_rev q]
    rfl

private lemma arrowWalkRev_unrev {G : Digraph V} {v : V} :
    ∀ {x : V} (p : ArrowWalk G.reverse.AdjHom v x), arrowWalkRev (arrowWalkUnrev p) = p
  | _, @Quiver.Path.nil V ⟨G.reverse.AdjHom⟩ _ => rfl
  | _, @Quiver.Path.cons V ⟨G.reverse.AdjHom⟩ _ _ _ q e => by
    change arrowWalkRev (((ArrowWalk.nil _).cons _).comp (arrowWalkUnrev q)) = ArrowWalk.cons q e
    rw [arrowWalkRev_comp, arrowWalkRev_unrev q]
    rfl

private def arrowWalkReverseEquiv (G : Digraph V) (i : ℕ) (v x : V) :
    { p : ArrowWalk G.reverse.AdjHom v x // p.length = i } ≃
      { p : ArrowWalk G.AdjHom x v // p.length = i } where
  toFun := fun ⟨p, hp⟩ ↦ ⟨arrowWalkUnrev p, by rw [arrowWalkUnrev_length, hp]⟩
  invFun := fun ⟨p, hp⟩ ↦ ⟨arrowWalkRev p, by rw [arrowWalkRev_length, hp]⟩
  left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (arrowWalkRev_unrev p)
  right_inv := fun ⟨p, _⟩ ↦ Subtype.ext (arrowWalkUnrev_rev p)

private lemma finite_arrowWalk_length [Finite V] (G : Digraph V) :
    ∀ (i : ℕ) (v x : V), Finite { p : ArrowWalk G.AdjHom v x // p.length = i }
  | 0, v, x => Finite.of_equiv _ (arrowWalkZeroEquiv G v x).symm
  | i + 1, v, x => by
    have : ∀ u : V, Finite { p : ArrowWalk G.AdjHom v u // p.length = i } :=
      fun u ↦ finite_arrowWalk_length G i v u
    have : ∀ u : V, Finite (G.AdjHom u x) := fun u ↦ Finite.of_subsingleton
    exact Finite.of_equiv _ (arrowWalkSuccEquiv G i v x).symm

/-- The number `ω_i(v, x)` of directed walks of length `i` in `G` starting at `v` and ending at
`x`, defined directly as the cardinality of length-`i` `TauCeti.ArrowWalk`s (Section 3.1). -/
noncomputable def walkCountTo (G : Digraph V) (i : ℕ) (v x : V) : ℕ :=
  Nat.card { p : ArrowWalk G.AdjHom v x // p.length = i }

/-- At length `0`, `walkCountTo G 0 v x` is `1` if `v = x` and `0` otherwise. -/
theorem walkCountTo_zero [DecidableEq V] (G : Digraph V) (v x : V) :
    walkCountTo G 0 v x = if v = x then 1 else 0 := by
  unfold walkCountTo
  rw [Nat.card_congr (arrowWalkZeroEquiv G v x)]
  by_cases h : v = x
  · subst h
    have : Unique (PLift (v = v)) := ⟨⟨⟨rfl⟩⟩, fun ⟨_⟩ ↦ rfl⟩
    simp
  · have : IsEmpty (PLift (v = x)) := ⟨fun ⟨e⟩ ↦ h e⟩
    simp [h]

/-- `walkCountTo G i v x` is positive iff there exists a directed walk of length `i` from `v` to
`x`. -/
theorem walkCountTo_pos_iff [Finite V] (G : Digraph V) (i : ℕ) (v x : V) :
    0 < walkCountTo G i v x ↔ ∃ p : ArrowWalk G.AdjHom v x, p.length = i := by
  unfold walkCountTo
  have hfin : Finite { p : ArrowWalk G.AdjHom v x // p.length = i } :=
    finite_arrowWalk_length G i v x
  rw [Nat.card_pos_iff]
  exact ⟨fun ⟨⟨p, hp⟩, _⟩ ↦ ⟨p, hp⟩, fun ⟨p, hp⟩ ↦ ⟨⟨⟨p, hp⟩⟩, hfin⟩⟩

/-- Reversing a digraph transposes its `walkCountTo` counts. -/
theorem walkCountTo_reverse (G : Digraph V) (i : ℕ) (v x : V) :
    walkCountTo G.reverse i v x = walkCountTo G i x v :=
  Nat.card_congr (arrowWalkReverseEquiv G i v x)

end WalkCountingBase

section WalkCounting

variable {V : Type*} [Fintype V]

/-- One-step recurrence for `walkCountTo` expanding the final arc of a walk. -/
theorem walkCountTo_succ_eq_sum (G : Digraph V) [DecidableRel G.Adj] (i : ℕ) (v x : V) :
    walkCountTo G (i + 1) v x = ∑ u : V, walkCountTo G i v u * G.adjMatrix ℕ u x := by
  unfold walkCountTo
  rw [Nat.card_congr (arrowWalkSuccEquiv G i v x)]
  have : ∀ u : V, Finite { p : ArrowWalk G.AdjHom v u // p.length = i } :=
    fun u ↦ finite_arrowWalk_length G i v u
  have : ∀ u : V, Finite (G.AdjHom u x) := fun u ↦ Finite.of_subsingleton
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Nat.card_prod, Digraph.adjMatrix_apply]
  congr 1
  by_cases h : G.Adj u x
  · have : Unique (G.AdjHom u x) := ⟨⟨⟨h⟩⟩, fun ⟨_⟩ ↦ rfl⟩
    simp [h]
  · have : IsEmpty (G.AdjHom u x) := ⟨fun ⟨e⟩ ↦ h e⟩
    simp [h]

/-- Combinatorial walk counts `ω_i(v, x)` equal entries of the `i`-th power of `Digraph.adjMatrix`
over `ℕ`. -/
theorem walkCountTo_eq_adjMatrix_pow [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] :
    ∀ (i : ℕ) (v x : V), walkCountTo G i v x = (G.adjMatrix ℕ ^ i) v x
  | 0, v, x => by
    rw [walkCountTo_zero, pow_zero, Matrix.one_apply]
  | i + 1, v, x => by
    rw [walkCountTo_succ_eq_sum, pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [walkCountTo_eq_adjMatrix_pow G i v u]

/-- Real cast of `walkCountTo G i v x` equals the `(v, x)`-entry of `G.adjMatrix ℝ ^ i`. -/
theorem walkCountTo_cast_eq_adjMatrix_pow [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (i : ℕ) (v x : V) :
    (walkCountTo G i v x : ℝ) = (G.adjMatrix ℝ ^ i) v x := by
  rw [walkCountTo_eq_adjMatrix_pow]
  have hcast : ∀ k : ℕ, ((G.adjMatrix ℕ ^ k) v x : ℝ) = (G.adjMatrix ℝ ^ k) v x := by
    intro k
    induction k generalizing v x with
    | zero =>
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> simp
    | succ k ih =>
      simp only [pow_succ, Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [ih v u, Digraph.adjMatrix_apply, Digraph.adjMatrix_apply]
      split_ifs <;> simp
  exact hcast i

/-- First-step expansion of `walkCountTo G (i + 1) v x` over the out-neighbors of `v`. -/
theorem walkCountTo_succ_eq_sum_first (G : Digraph V) [DecidableRel G.Adj] (i : ℕ) (v x : V) :
    walkCountTo G (i + 1) v x = ∑ u ∈ outNeighbors G v, walkCountTo G i u x := by
  classical
  rw [walkCountTo_eq_adjMatrix_pow, pow_succ', Matrix.mul_apply]
  simp_rw [Digraph.adjMatrix_apply, ← walkCountTo_eq_adjMatrix_pow]
  rw [outNeighbors, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs <;> simp

/-- The number `ω_i(v)` of directed walks of length `i` in `G` starting at vertex `v`
(Section 1, Eq. (1)). -/
noncomputable def walkCount (G : Digraph V) (i : ℕ) (v : V) : ℕ :=
  ∑ x : V, walkCountTo G i v x

/-- `walkCount G i v` equals the total number of length-`i` `TauCeti.ArrowWalk`s starting at `v`. -/
theorem walkCount_eq_natCard_arrowWalk (G : Digraph V) (i : ℕ) (v : V) :
    walkCount G i v = Nat.card (Σ x : V, { p : ArrowWalk G.AdjHom v x // p.length = i }) := by
  have : ∀ x : V, Finite { p : ArrowWalk G.AdjHom v x // p.length = i } :=
    fun x ↦ finite_arrowWalk_length G i v x
  rw [Nat.card_sigma]
  rfl

/-- `walkCount G i v` equals the `v`-th row sum of `G.adjMatrix ℕ ^ i`. -/
theorem walkCount_eq_sum_adjMatrix_pow [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (i : ℕ) (v : V) :
    walkCount G i v = ∑ x : V, (G.adjMatrix ℕ ^ i) v x := by
  unfold walkCount
  refine Finset.sum_congr rfl fun x _ ↦ walkCountTo_eq_adjMatrix_pow G i v x

/-- Real cast of `walkCount G i v` equals the `v`-th row sum of `G.adjMatrix ℝ ^ i`. -/
theorem walkCount_cast_eq_sum_adjMatrix_pow [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (i : ℕ) (v : V) :
    (walkCount G i v : ℝ) = ∑ x : V, (G.adjMatrix ℝ ^ i) v x := by
  unfold walkCount
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ walkCountTo_cast_eq_adjMatrix_pow G i v x

/-- Every vertex has exactly `1` walk of length `0` starting at it (`ω_0(v) = 1`). -/
@[simp]
theorem walkCount_zero (G : Digraph V) (v : V) : walkCount G 0 v = 1 := by
  classical
  rw [walkCount]
  simp [walkCountTo_zero]

/-- The number of walks of length `1` starting at `v` equals `outDegree G v` (`ω_1(v) = deg(v)`). -/
@[simp]
theorem walkCount_one (G : Digraph V) (v : V) : walkCount G 1 v = outDegree G v := by
  classical
  rw [walkCount_eq_sum_adjMatrix_pow, pow_one, outDegree_eq_sum_adjMatrix]

/-- Equation (4) (, equality part):
`ω_{i+1}(v) = ∑_{x ∈ V} deg(x) · ω_i(v, x)`. -/
theorem walkCount_succ_eq_sum_outDegree (G : Digraph V) (i : ℕ) (v : V) :
    walkCount G (i + 1) v = ∑ x : V, outDegree G x * walkCountTo G i v x := by
  classical
  unfold walkCount
  simp_rw [walkCountTo_succ_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum, ← outDegree_eq_sum_adjMatrix, mul_comm]

/-- Equation (4) (, restricted to `S_i(v) = {x | ω_i(v, x) > 0}`):
`ω_{i+1}(v) = ∑_{x ∈ S_i(v)} deg(x) · ω_i(v, x)`. -/
theorem walkCount_succ_eq_sum_reachable_outDegree (G : Digraph V) (i : ℕ) (v : V) :
    walkCount G (i + 1) v =
      ∑ x ∈ Finset.univ.filter (fun x : V ↦ 0 < walkCountTo G i v x),
        outDegree G x * walkCountTo G i v x := by
  rw [walkCount_succ_eq_sum_outDegree]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hx
  rw [hx, mul_zero]

/-- Equation (4) (, inequality):
`ω_{i+1}(v) ≤ deg_max · ω_i(v)`. -/
theorem walkCount_succ_le (G : Digraph V) (i : ℕ) (v : V) :
    walkCount G (i + 1) v ≤ maxOutDegree G * walkCount G i v := by
  rw [walkCount_succ_eq_sum_outDegree, walkCount, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ ↦ Nat.mul_le_mul_right _ (outDegree_le_maxOutDegree G x)

/-- Inductive consequence of Eq. (4) (Section 3.1, proof of Theorem 1):
`ω_{i+j}(v) ≤ deg_max^j · ω_i(v)` for all `i, j ∈ ℕ`. -/
theorem walkCount_add_le (G : Digraph V) (i j : ℕ) (v : V) :
    walkCount G (i + j) v ≤ maxOutDegree G ^ j * walkCount G i v := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc walkCount G (i + (j + 1)) v
        = walkCount G ((i + j) + 1) v := by rw [Nat.add_assoc]
      _ ≤ maxOutDegree G * walkCount G (i + j) v := walkCount_succ_le G (i + j) v
      _ ≤ maxOutDegree G * (maxOutDegree G ^ j * walkCount G i v) :=
          Nat.mul_le_mul_left _ ih
      _ = maxOutDegree G ^ (j + 1) * walkCount G i v := by rw [pow_succ', mul_assoc]

/-- Base-case specialization of `walkCount_add_le`: `ω_j(v) ≤ deg_max^j`. -/
theorem walkCount_le_maxOutDegree_pow (G : Digraph V) (j : ℕ) (v : V) :
    walkCount G j v ≤ maxOutDegree G ^ j := by
  simpa using walkCount_add_le G 0 j v

/-- Equation (5) (, Section 3.2):
`ω_{i+1}(v) = ∑_{v → u ∈ E} ω_i(u)`. -/
theorem walkCount_succ_eq_sum_outNeighbors (G : Digraph V) [DecidableRel G.Adj] (i : ℕ) (v : V) :
    walkCount G (i + 1) v = ∑ u ∈ outNeighbors G v, walkCount G i u := by
  unfold walkCount
  simp_rw [walkCountTo_succ_eq_sum_first]
  rw [Finset.sum_comm]

/-- For a symmetric (undirected) digraph and any `r ≥ 1`, every walk of length `r` can be extended
by traversing its last edge in reverse, so `ω_r(v) ≤ ω_{r+1}(v)` (Section 3.1). -/
theorem walkCount_le_walkCount_succ_of_symm {G : Digraph V}
    (hSymm : ∀ ⦃x y : V⦄, G.Adj x y → G.Adj y x) {r : ℕ} (hr : 1 ≤ r) (v : V) :
    walkCount G r v ≤ walkCount G (r + 1) v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
  conv_rhs => rw [walkCount_succ_eq_sum_outDegree]
  conv_lhs => unfold walkCount
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases h0 : walkCountTo G (m + 1) v x = 0
  · rw [h0, mul_zero]
  · have hpos : 0 < walkCountTo G (m + 1) v x := Nat.pos_of_ne_zero h0
    obtain ⟨p, hp⟩ := (walkCountTo_pos_iff G (m + 1) v x).mp hpos
    cases p with
    | nil => cases hp
    | cons _ e =>
      have hdeg : 1 ≤ outDegree G x := outDegree_pos_of_adj (hSymm e.down)
      calc walkCountTo G (m + 1) v x
          = 1 * walkCountTo G (m + 1) v x := (one_mul _).symm
        _ ≤ outDegree G x * walkCountTo G (m + 1) v x :=
            Nat.mul_le_mul_right _ hdeg

/-- Walk counts on a `d`-out-regular digraph equal `d^i` at every vertex (Appendix A). -/
theorem walkCount_of_outRegular {G : Digraph V} {d : ℕ} (hreg : ∀ v : V, outDegree G v = d) :
    ∀ (i : ℕ) (v : V), walkCount G i v = d ^ i
  | 0, v => by simp
  | i + 1, v => by
    classical
    rw [walkCount_succ_eq_sum_outNeighbors]
    simp_rw [walkCount_of_outRegular hreg i, Finset.sum_const, smul_eq_mul,
      ← outDegree_eq_card_outNeighbors, hreg v, pow_succ']

/-- On the complete graph `K_n` (`ofSimpleGraph ⊤`), `ω_i(x) = (|V| - 1)^i` for all `x ∈ V` and
`i ∈ ℕ` (Appendix A). -/
theorem walkCount_completeGraph (i : ℕ) (v : V) :
    walkCount (ofSimpleGraph (⊤ : SimpleGraph V)) i v = (Fintype.card V - 1) ^ i := by
  classical
  refine walkCount_of_outRegular (fun x ↦ ?_) i v
  rw [outDegree_ofSimpleGraph, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_top, Finset.card_compl, Finset.card_singleton]

end WalkCounting

section KatzCentrality

variable {V : Type*} [Fintype V]

/-- The `r`-th partial sum `c_r(v) = ∑_{i=1}^r α^i · ω_i(v)` of Katz centrality
(Section 2.1). -/
noncomputable def partialKatz (G : Digraph V) (α : ℝ) (r : ℕ) (v : V) : ℝ :=
  ∑ i ∈ Finset.range r, α ^ (i + 1) * (walkCount G (i + 1) v : ℝ)

/-- Formula for `partialKatz G α r v` as a finite sum over `Finset.range r`. -/
theorem partialKatz_eq_sum (G : Digraph V) (α : ℝ) (r : ℕ) (v : V) :
    partialKatz G α r v = ∑ i ∈ Finset.range r, α ^ (i + 1) * (walkCount G (i + 1) v : ℝ) := by
  rfl

/-- At `r = 0`, `partialKatz G α 0 v = 0`. -/
@[simp]
theorem partialKatz_zero (G : Digraph V) (α : ℝ) (v : V) : partialKatz G α 0 v = 0 := by
  simp [partialKatz]

/-- One-step recurrence for `partialKatz`: `c_{r+1}(v) = c_r(v) + α^{r+1} · ω_{r+1}(v)`
(Algorithm 1). -/
theorem partialKatz_succ (G : Digraph V) (α : ℝ) (r : ℕ) (v : V) :
    partialKatz G α (r + 1) v = partialKatz G α r v + α ^ (r + 1) * (walkCount G (r + 1) v : ℝ) :=
  Finset.sum_range_succ _ r

/-- Equivalent indexing `c_r(v) = ∑_{i ∈ Icc 1 r} α^i · ω_i(v)` matching Eq. (1) directly. -/
theorem partialKatz_eq_sum_Icc (G : Digraph V) (α : ℝ) (r : ℕ) (v : V) :
    partialKatz G α r v = ∑ i ∈ Finset.Icc 1 r, α ^ i * (walkCount G i v : ℝ) := by
  unfold partialKatz
  refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    omega
  · intro _ _ _ _ h
    exact Nat.succ.inj h
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    refine ⟨j - 1, ?_, by omega⟩
    simp only [Finset.mem_range]
    omega
  · intro _ _
    rfl

/-- **Katz centrality** `c(v) := ∑_{i=1}^∞ ω_i(v) · α^i` of vertex `v` in a finite digraph `G`
(Eq. (1), ). -/
noncomputable def katzCentrality (G : Digraph V) (α : ℝ) (v : V) : ℝ :=
  ∑' i : ℕ, α ^ (i + 1) * (walkCount G (i + 1) v : ℝ)

/-- Formula for `katzCentrality G α v` as an infinite series over `ℕ`. -/
theorem katzCentrality_eq_tsum (G : Digraph V) (α : ℝ) (v : V) :
    katzCentrality G α v = ∑' i : ℕ, α ^ (i + 1) * (walkCount G (i + 1) v : ℝ) := by
  rfl

/-- The Katz series terms `i ↦ α^{i+1} · ω_{i+1}(v)` are summable whenever `0 ≤ α` and
`α · deg_max < 1` (Section 3.1). -/
theorem summable_katzTerm (G : Digraph V) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α * (maxOutDegree G : ℝ) < 1) (v : V) :
    Summable (fun i : ℕ ↦ α ^ (i + 1) * (walkCount G (i + 1) v : ℝ)) := by
  let q : ℝ := α * (maxOutDegree G : ℝ)
  have hq0 : 0 ≤ q := mul_nonneg hα0 (Nat.cast_nonneg _)
  have hgeom : Summable (fun i : ℕ ↦ q ^ (i + 1)) := by
    simpa only [pow_succ'] using (summable_geometric_of_lt_one hq0 hα).mul_left q
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (pow_nonneg hα0 _) (Nat.cast_nonneg _))
    (fun i ↦ ?_) hgeom
  have hw : (walkCount G (i + 1) v : ℝ) ≤ (maxOutDegree G : ℝ) ^ (i + 1) := by
    exact_mod_cast walkCount_le_maxOutDegree_pow G (i + 1) v
  calc α ^ (i + 1) * (walkCount G (i + 1) v : ℝ)
      ≤ α ^ (i + 1) * (maxOutDegree G : ℝ) ^ (i + 1) :=
        mul_le_mul_of_nonneg_left hw (pow_nonneg hα0 _)
    _ = q ^ (i + 1) := (mul_pow α (maxOutDegree G : ℝ) (i + 1)).symm

/-- Katz centrality is nonnegative whenever `0 ≤ α`. -/
theorem katzCentrality_nonneg (G : Digraph V) {α : ℝ} (hα0 : 0 ≤ α) (v : V) :
    0 ≤ katzCentrality G α v :=
  tsum_nonneg fun _ ↦ mul_nonneg (pow_nonneg hα0 _) (Nat.cast_nonneg _)

/-- Splitting the Katz centrality series at iteration `r`:
`c(v) = c_r(v) + ∑_{j=0}^∞ α^{r+1+j} · ω_{r+1+j}(v)`. -/
theorem katzCentrality_eq_partialKatz_add_tail (G : Digraph V) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α * (maxOutDegree G : ℝ) < 1) (r : ℕ) (v : V) :
    katzCentrality G α v =
      partialKatz G α r v + ∑' j : ℕ, α ^ (r + j + 1) * (walkCount G (r + j + 1) v : ℝ) := by
  unfold katzCentrality partialKatz
  have hs := summable_katzTerm G hα0 hα v
  rw [← hs.sum_add_tsum_nat_add r]
  congr 1
  refine tsum_congr fun j ↦ ?_
  simp only [Nat.add_assoc, Nat.add_comm j r]

/-- For an undirected `SimpleGraph V`, directed Katz centrality on `ofSimpleGraph G` coincides
with the standard symmetric walk-generating series
`∑' k : ℕ, ∑ j : V, α ^ (k + 1) * (G.adjMatrix ℝ ^ (k + 1)) j v`. -/
theorem katzCentrality_ofSimpleGraph_eq_sum_adjMatrix_pow [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) (v : V) :
    katzCentrality (ofSimpleGraph G) α v =
      ∑' k : ℕ, ∑ j : V, α ^ (k + 1) * (G.adjMatrix ℝ ^ (k + 1)) j v := by
  rw [katzCentrality]
  refine tsum_congr fun k ↦ ?_
  rw [walkCount_cast_eq_sum_adjMatrix_pow, Finset.mul_sum, adjMatrix_ofSimpleGraph]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsymm : (G.adjMatrix ℝ ^ (k + 1)) v j = (G.adjMatrix ℝ ^ (k + 1)) j v := by
    have ht : (G.adjMatrix ℝ ^ (k + 1))ᵀ = G.adjMatrix ℝ ^ (k + 1) := by
      rw [Matrix.transpose_pow, SimpleGraph.transpose_adjMatrix]
    simpa [Matrix.transpose_apply] using congrFun (congrFun ht j) v
  rw [hsymm]

/-- Number of inbound directed walks of length `i` ending at `v` (Section 2.1). -/
noncomputable def inboundWalkCount (G : Digraph V) (i : ℕ) (v : V) : ℕ :=
  ∑ x : V, walkCountTo G i x v

/-- Inbound Katz centrality of `v`, weighting walks of length `i` ending at `v` by `α^i`
(Section 2.1). -/
noncomputable def inboundKatzCentrality (G : Digraph V) (α : ℝ) (v : V) : ℝ :=
  ∑' i : ℕ, α ^ (i + 1) * (inboundWalkCount G (i + 1) v : ℝ)

/-- Inbound walk counts in `G` equal outbound walk counts in `G.reverse`. -/
theorem inboundWalkCount_eq_walkCount_reverse (G : Digraph V) (i : ℕ) (v : V) :
    inboundWalkCount G i v = walkCount G.reverse i v := by
  unfold inboundWalkCount walkCount
  refine Finset.sum_congr rfl fun x _ ↦ (walkCountTo_reverse G i v x).symm

/-- Inbound Katz centrality in `G` coincides with outbound Katz centrality in `G.reverse`
(Section 2.1). -/
theorem inboundKatzCentrality_eq_katzCentrality_reverse (G : Digraph V) (α : ℝ) (v : V) :
    inboundKatzCentrality G α v = katzCentrality G.reverse α v := by
  unfold inboundKatzCentrality katzCentrality
  refine tsum_congr fun i ↦ ?_
  rw [inboundWalkCount_eq_walkCount_reverse]

end KatzCentrality

section LinearAlgebraFormulation

variable {V : Type*} [Fintype V]

/-- Entrywise Neumann series matrix `Z = ∑_{k=0}^∞ α^k A^k` representing `(I - α A)⁻¹`
(Section 1, Eq. (2)). -/
noncomputable def neumannMatrix (G : Digraph V) (α : ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ ∑' k : ℕ, α ^ k * (walkCountTo G k u v : ℝ)

/-- Each entry series `k ↦ α^k · ω_k(u, v)` of `neumannMatrix` is summable for `0 ≤ α` and
`α · deg_max < 1`. -/
theorem summable_neumannEntry (G : Digraph V) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α * (maxOutDegree G : ℝ) < 1) (u v : V) :
    Summable (fun k : ℕ ↦ α ^ k * (walkCountTo G k u v : ℝ)) := by
  let q : ℝ := α * (maxOutDegree G : ℝ)
  have hq0 : 0 ≤ q := mul_nonneg hα0 (Nat.cast_nonneg _)
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hα0 _) (Nat.cast_nonneg _))
    (fun k ↦ ?_) (summable_geometric_of_lt_one hq0 hα)
  have hle : walkCountTo G k u v ≤ maxOutDegree G ^ k := by
    calc walkCountTo G k u v
        ≤ walkCount G k u :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
      _ ≤ maxOutDegree G ^ k := walkCount_le_maxOutDegree_pow G k u
  have hle' : (walkCountTo G k u v : ℝ) ≤ (maxOutDegree G : ℝ) ^ k := by exact_mod_cast hle
  calc α ^ k * (walkCountTo G k u v : ℝ)
      ≤ α ^ k * (maxOutDegree G : ℝ) ^ k := mul_le_mul_of_nonneg_left hle' (pow_nonneg hα0 _)
    _ = q ^ k := (mul_pow α (maxOutDegree G : ℝ) k).symm

/-- Left inverse identity `(I - α A) · Z = I` for the Neumann series matrix `Z` (Eq. (2)). -/
theorem one_sub_smul_adjMatrix_mul_neumannMatrix [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 ≤ α) (hα : α * (maxOutDegree G : ℝ) < 1) :
    (1 - α • G.adjMatrix ℝ) * neumannMatrix G α = 1 := by
  ext u v
  rw [sub_mul, one_mul, Matrix.sub_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  have hsum : ∑ w : V, G.adjMatrix ℝ u w * neumannMatrix G α w v =
      ∑' k : ℕ, ∑ w : V, G.adjMatrix ℝ u w * (α ^ k * (walkCountTo G k w v : ℝ)) := by
    have h1 : ∀ w : V, G.adjMatrix ℝ u w * neumannMatrix G α w v =
        ∑' k : ℕ, G.adjMatrix ℝ u w * (α ^ k * (walkCountTo G k w v : ℝ)) := fun w ↦ by
      rw [neumannMatrix, Matrix.of_apply, tsum_mul_left]
    simp_rw [h1]
    exact (Summable.tsum_finsetSum fun w _ ↦
      (summable_neumannEntry G hα0 hα w v).mul_left _).symm
  rw [hsum, ← tsum_mul_left]
  have hshift :
      ∑' k : ℕ, α * ∑ w : V, G.adjMatrix ℝ u w * (α ^ k * (walkCountTo G k w v : ℝ)) =
        ∑' k : ℕ, α ^ (k + 1) * (walkCountTo G (k + 1) u v : ℝ) := by
    refine tsum_congr fun k ↦ ?_
    rw [walkCountTo_cast_eq_adjMatrix_pow, pow_succ' (G.adjMatrix ℝ) k, Matrix.mul_apply,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [walkCountTo_cast_eq_adjMatrix_pow]
    ring
  rw [hshift, neumannMatrix, Matrix.of_apply]
  have hsplit := (summable_neumannEntry G hα0 hα u v).tsum_eq_zero_add
  rw [hsplit]
  have h0 : α ^ 0 * (walkCountTo G 0 u v : ℝ) = (1 : Matrix V V ℝ) u v := by
    rw [pow_zero, one_mul, walkCountTo_zero, Matrix.one_apply]
    split_ifs <;> simp
  linarith

/-- Right inverse identity `Z · (I - α A) = I` for the Neumann series matrix `Z` (Eq. (2)). -/
theorem neumannMatrix_mul_one_sub_smul_adjMatrix [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 ≤ α) (hα : α * (maxOutDegree G : ℝ) < 1) :
    neumannMatrix G α * (1 - α • G.adjMatrix ℝ) = 1 := by
  ext u v
  rw [mul_sub, mul_one, Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  have hsum : ∑ w : V, neumannMatrix G α u w * G.adjMatrix ℝ w v =
      ∑' k : ℕ, ∑ w : V, (α ^ k * (walkCountTo G k u w : ℝ)) * G.adjMatrix ℝ w v := by
    have h1 : ∀ w : V, neumannMatrix G α u w * G.adjMatrix ℝ w v =
        ∑' k : ℕ, (α ^ k * (walkCountTo G k u w : ℝ)) * G.adjMatrix ℝ w v := fun w ↦ by
      rw [neumannMatrix, Matrix.of_apply, tsum_mul_right]
    simp_rw [h1]
    exact (Summable.tsum_finsetSum fun w _ ↦
      (summable_neumannEntry G hα0 hα u w).mul_right _).symm
  rw [hsum, ← tsum_mul_left]
  have hshift :
      ∑' k : ℕ, α * ∑ w : V, (α ^ k * (walkCountTo G k u w : ℝ)) * G.adjMatrix ℝ w v =
        ∑' k : ℕ, α ^ (k + 1) * (walkCountTo G (k + 1) u v : ℝ) := by
    refine tsum_congr fun k ↦ ?_
    rw [walkCountTo_cast_eq_adjMatrix_pow, pow_succ (G.adjMatrix ℝ) k, Matrix.mul_apply,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [walkCountTo_cast_eq_adjMatrix_pow]
    ring
  rw [hshift, neumannMatrix, Matrix.of_apply]
  have hsplit := (summable_neumannEntry G hα0 hα u v).tsum_eq_zero_add
  rw [hsplit]
  have h0 : α ^ 0 * (walkCountTo G 0 u v : ℝ) = (1 : Matrix V V ℝ) u v := by
    rw [pow_zero, one_mul, walkCountTo_zero, Matrix.one_apply]
    split_ifs <;> simp
  linarith

/-- Whenever `0 ≤ α` and `α · deg_max < 1`, the matrix `I - α A` is invertible with inverse
`neumannMatrix G α`. -/
theorem isUnit_one_sub_smul_adjMatrix [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α * (maxOutDegree G : ℝ) < 1) :
    IsUnit (1 - α • G.adjMatrix ℝ) :=
  ⟨⟨1 - α • G.adjMatrix ℝ, neumannMatrix G α,
    one_sub_smul_adjMatrix_mul_neumannMatrix G hα0 hα,
    neumannMatrix_mul_one_sub_smul_adjMatrix G hα0 hα⟩, rfl⟩

/-- **Linear algebra formulation of Katz centrality** (Section 1, Eq. (2), ):
for `0 ≤ α` and `α · deg_max < 1`, the linear system `(I - α A) z = 1` has a unique solution
`z = (I - α A)⁻¹ · 1`, and `c = α A z`. -/
theorem katzCentrality_eq_linearSystem [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α * (maxOutDegree G : ℝ) < 1) :
    ∃! z : V → ℝ, (1 - α • G.adjMatrix ℝ) *ᵥ z = (fun _ ↦ 1) ∧
      (α • G.adjMatrix ℝ) *ᵥ z = katzCentrality G α := by
  let z₀ : V → ℝ := neumannMatrix G α *ᵥ (fun _ ↦ 1)
  have hz₀_lin : (1 - α • G.adjMatrix ℝ) *ᵥ z₀ = (fun _ ↦ 1) := by
    change (1 - α • G.adjMatrix ℝ) *ᵥ (neumannMatrix G α *ᵥ (fun _ ↦ 1)) = (fun _ ↦ 1)
    rw [Matrix.mulVec_mulVec, one_sub_smul_adjMatrix_mul_neumannMatrix G hα0 hα, Matrix.one_mulVec]
  have hz₀_katz : (α • G.adjMatrix ℝ) *ᵥ z₀ = katzCentrality G α := by
    funext v
    have h1 : ((1 - α • G.adjMatrix ℝ) *ᵥ z₀) v = 1 := congrFun hz₀_lin v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at h1
    have hzv : z₀ v = 1 + katzCentrality G α v := by
      change (neumannMatrix G α *ᵥ (fun _ ↦ 1)) v = 1 + katzCentrality G α v
      rw [Matrix.mulVec, dotProduct]
      simp_rw [mul_one, neumannMatrix, Matrix.of_apply]
      rw [← Summable.tsum_finsetSum fun w _ ↦ summable_neumannEntry G hα0 hα v w]
      have hsumm : Summable (fun k : ℕ ↦ ∑ w : V, α ^ k * (walkCountTo G k v w : ℝ)) := by
        have haux : ∀ s : Finset V,
            Summable (fun k : ℕ ↦ ∑ w ∈ s, α ^ k * (walkCountTo G k v w : ℝ)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            simpa [Finset.sum_insert ha] using (summable_neumannEntry G hα0 hα v a).add ih
        exact haux Finset.univ
      rw [hsumm.tsum_eq_zero_add]
      congr 1
      · simp_rw [pow_zero, one_mul, ← Nat.cast_sum]
        exact_mod_cast walkCount_zero G v
      · unfold katzCentrality walkCount
        refine tsum_congr fun k ↦ ?_
        rw [Nat.cast_sum, Finset.mul_sum]
    linarith
  refine ⟨z₀, ⟨hz₀_lin, hz₀_katz⟩, fun z ⟨hz_lin, _⟩ ↦ ?_⟩
  have hmul : neumannMatrix G α *ᵥ ((1 - α • G.adjMatrix ℝ) *ᵥ z) =
      neumannMatrix G α *ᵥ (fun _ ↦ 1) := congrArg (neumannMatrix G α *ᵥ ·) hz_lin
  rw [Matrix.mulVec_mulVec, neumannMatrix_mul_one_sub_smul_adjMatrix G hα0 hα,
    Matrix.one_mulVec] at hmul
  exact hmul

/-- Foster et al.'s vertex-centric recurrence `c_0 = 0`, `c_{i+1} = α A c_i + 1`
(Section 2.2). -/
noncomputable def fosterIter [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (α : ℝ) :
    ℕ → V → ℝ
  | 0 => 0
  | r + 1 => α • (G.adjMatrix ℝ *ᵥ fosterIter G α r) + (fun _ ↦ 1)

/-- After `r + 1` steps, Foster et al.'s recurrence yields `1 + c_r(v)` at every vertex
(Sections 2.2 and 3.2). -/
theorem fosterIter_succ_eq_one_add_partialKatz [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (α : ℝ) : ∀ (r : ℕ) (v : V), fosterIter G α (r + 1) v = 1 + partialKatz G α r v
  | 0, v => by
    simp [fosterIter]
  | r + 1, v => by
    rw [fosterIter, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    simp_rw [fosterIter_succ_eq_one_add_partialKatz G α r, mul_add, mul_one, Finset.sum_add_distrib]
    have hdeg : ∑ u : V, G.adjMatrix ℝ v u = (walkCount G 1 v : ℝ) := by
      rw [walkCount_one, outDegree_eq_sum_adjMatrix, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Digraph.adjMatrix_apply, Digraph.adjMatrix_apply]
      split_ifs <;> simp
    have hshift : ∑ u : V, G.adjMatrix ℝ v u * partialKatz G α r u =
        ∑ i ∈ Finset.range r, α ^ (i + 1) * (walkCount G (i + 2) v : ℝ) := by
      simp_rw [partialKatz, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [walkCount_succ_eq_sum_outNeighbors, Nat.cast_sum, Finset.mul_sum, outNeighbors,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Digraph.adjMatrix_apply]
      split_ifs <;> ring
    rw [hdeg, hshift, mul_add]
    have hsum : partialKatz G α (r + 1) v =
        α * (walkCount G 1 v : ℝ) +
          ∑ i ∈ Finset.range r, α * (α ^ (i + 1) * (walkCount G (i + 2) v : ℝ)) := by
      unfold partialKatz
      rw [Finset.sum_range_succ']
      simp only [pow_one, zero_add]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hsum, Finset.mul_sum]
    ring

end LinearAlgebraFormulation

end Papers.arxiv_1807_03847

end
