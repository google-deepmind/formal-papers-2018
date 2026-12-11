/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1802_10163.EdgeRemoval

/-!
# Directed mixed equivalence graphs

From Section 5.2 of arXiv:1802.10163v2: the directed mixed equivalence graph (DMEG) of a
maximal DMG (Definition 5.10), and the characterization of its dashed edges: an edge `e` of a
maximal DMG `N` is dashed if and only if `N - e` is Markov equivalent to `N`. Together with
Propositions 5.11 and 5.12 this gives graphical criteria for an edge to be dashed.
-/

namespace Papers.arxiv_1802_10163

public section

universe u

variable {V : Type u}

namespace DMG

variable {G N : DMG V}

/-- The graph `G - e`: the graph `G` with the edge `e` removed (Section 5.2). -/
@[expose] def delEdge (G : DMG V) (e : Edge V) : DMG V :=
  Sum.elim (fun p => G.delDir p.1 p.2) (fun p => G.delBi p.1 p.2) e

@[simp] theorem delEdge_inl {a b : V} : G.delEdge (Sum.inl (a, b)) = G.delDir a b := by rfl

@[simp] theorem delEdge_inr {a b : V} : G.delEdge (Sum.inr (a, b)) = G.delBi a b := by rfl

theorem delEdge_le (G : DMG V) (e : Edge V) : G.delEdge e ≤ G := by
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · rw [delEdge_inl]
    exact le_iff.2 ⟨fun _ _ h => (delDir_dir_iff.1 h).1, fun _ _ h => delDir_bi_iff.1 h⟩
  · rw [delEdge_inr]
    exact le_iff.2 ⟨fun _ _ h => delBi_dir_iff.1 h, fun _ _ h => (delBi_bi_iff.1 h).1⟩

theorem not_hasEdge_delEdge (G : DMG V) (e : Edge V) : ¬ (G.delEdge e).HasEdge e := by
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · rw [delEdge_inl, hasEdge_inl, delDir_dir_iff]
    exact fun h => h.2 ⟨rfl, rfl⟩
  · rw [delEdge_inr, hasEdge_inr, delBi_bi_iff]
    exact fun h => h.2.1 ⟨rfl, rfl⟩

/-- A subgraph of `H` that does not contain the edge `e` is a subgraph of `H - e`. -/
theorem le_delEdge {G H : DMG V} (h : G ≤ H) {e : Edge V} (he : ¬ G.HasEdge e) :
    G ≤ H.delEdge e := by
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · rw [delEdge_inl]
    refine le_iff.2 ⟨fun x y hxy => delDir_dir_iff.2 ⟨(le_iff.1 h).1 x y hxy, fun hh => he ?_⟩,
      fun x y hxy => delDir_bi_iff.2 ((le_iff.1 h).2 x y hxy)⟩
    obtain ⟨rfl, rfl⟩ := hh
    exact hasEdge_inl.2 hxy
  · rw [delEdge_inr]
    refine le_iff.2 ⟨fun x y hxy => delBi_dir_iff.2 ((le_iff.1 h).1 x y hxy),
      fun x y hxy => delBi_bi_iff.2 ⟨(le_iff.1 h).2 x y hxy, fun hh => he ?_, fun hh => he ?_⟩⟩
    · obtain ⟨rfl, rfl⟩ := hh
      exact hasEdge_inr.2 hxy
    · obtain ⟨rfl, rfl⟩ := hh
      exact hasEdge_inr.2 (G.bi_symm hxy)

/-- A maximal DMG `N` contains `N(I(N))`, and hence equals it. -/
theorem IsMaximal.maximalGraph_le (hN : N.IsMaximal) : N.indepModel.maximalGraph ≤ N :=
  le_iff.2 ⟨fun _ _ h => hN.dir_of_potentialParent (IndepModel.maximalGraph_dir_iff.1 h),
    fun _ _ h => hN.bi_of_potentialSiblings (IndepModel.maximalGraph_bi_iff.1 h)⟩

/-- Every DMG that is Markov equivalent to a maximal DMG `N` is a subgraph of `N`. -/
theorem IsMaximal.le_of_markovEquiv (hN : N.IsMaximal) (h : G.MarkovEquiv N) : G ≤ N :=
  le_trans' (le_maximalGraph_of_markovEquiv h) hN.maximalGraph_le

/-- The dashed edges `F̄` of the directed mixed equivalence graph (DMEG) of `N`
(Definition 5.10): an edge `e` of `N` is in `F̄` if and only if there is a DMG that is Markov
equivalent to `N` and does not contain `e`. In the source, `N` is a maximal DMG, and the DMEG
is `N` together with this set of edges. -/
def dashed (N : DMG V) : Set (Edge V) :=
  {e | N.HasEdge e ∧ ∃ G : DMG V, G.MarkovEquiv N ∧ ¬ G.HasEdge e}

theorem mem_dashed {e : Edge V} :
    e ∈ N.dashed ↔ N.HasEdge e ∧ ∃ G : DMG V, G.MarkovEquiv N ∧ ¬ G.HasEdge e := Iff.rfl

/-- The characterization of the dashed edges following Definition 5.10: for a maximal DMG `N`
on a finite node set, an edge `e` of `N` is dashed in the DMEG if and only if `N - e` is Markov
equivalent to `N`. -/
theorem IsMaximal.mem_dashed_iff [Finite V] (hN : N.IsMaximal) {e : Edge V} :
    e ∈ N.dashed ↔ N.HasEdge e ∧ (N.delEdge e).MarkovEquiv N := by
  rw [mem_dashed]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨_, h, not_hasEdge_delEdge N e⟩⟩
  rintro ⟨G, hG, hGe⟩
  have h1 : G ≤ N.delEdge e := le_delEdge (hN.le_of_markovEquiv hG) hGe
  have h2 : N.delEdge e ≤ G.indepModel.maximalGraph :=
    le_trans' (N.delEdge_le e)
      (le_maximalGraph_of_markovEquiv (markovEquiv_iff.2 (markovEquiv_iff.1 hG).symm))
  exact markovEquiv_iff.2
    ((indepModel_eq_of_le_of_le_maximalGraph h1 h2).trans (markovEquiv_iff.1 hG))

/-- Proposition 5.11 as a criterion for the DMEG: a directed edge `α → β` of a maximal DMG `N`
is dashed if and only if `α ∈ u(β, I(N - e))`. -/
theorem IsMaximal.inl_mem_dashed_iff [Finite V] (hN : N.IsMaximal) {α β : V}
    (he : N.dir α β) :
    (Sum.inl (α, β) : Edge V) ∈ N.dashed ↔ α ∈ (N.delDir α β).indepModel.u β := by
  rw [hN.mem_dashed_iff, delEdge_inl, hN.markovEquiv_delDir_iff he]
  exact and_iff_right (hasEdge_inl.2 he)

/-- Proposition 5.12 as a criterion for the DMEG: a bidirected edge `α ↔ β` of a maximal DMG
`N` is dashed if and only if `α ∈ u(β, I(N - e))` and `β ∈ u(α, I(N - e))`. -/
theorem IsMaximal.inr_mem_dashed_iff [Finite V] (hN : N.IsMaximal) {α β : V}
    (he : N.bi α β) :
    (Sum.inr (α, β) : Edge V) ∈ N.dashed ↔
      α ∈ (N.delBi α β).indepModel.u β ∧ β ∈ (N.delBi α β).indepModel.u α := by
  rw [hN.mem_dashed_iff, delEdge_inr, hN.markovEquiv_delBi_iff he]
  exact and_iff_right (hasEdge_inr.2 he)

end DMG

end

end Papers.arxiv_1802_10163
