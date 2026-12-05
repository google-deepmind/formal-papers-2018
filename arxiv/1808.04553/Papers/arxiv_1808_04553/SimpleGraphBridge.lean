module

/- Source paper attribution (adapted work):
Title: Spectral bounds for non-uniform hypergraphs using weighted clique expansion
Authors: Ashwin Guha, Ambedkar Dukkipati
Source: https://arxiv.org/abs/1808.04553 (arXiv:1808.04553v1, 2018-08-14)
Copyright: Copyright © 2018 Ashwin Guha and Ambedkar Dukkipati
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
Warranty: Provided without warranties (see CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original authors or licensors is implied. -/

public import PaperLib.Combinatorics.Hypergraph.TreeLike
public import Papers.arxiv_1808_04553.SpectralConnectivity

/-!
# Simple-Graph Bridge, Example 1.1, and Section 4 Laplacian Non-Uniqueness

This module formalizes the simple-graph (`2`-graph) specialization of the weighted clique
expansion (`cliqueAdjMatrix`, `cliqueLapDeg`, `cliqueLapMatrix`, `cliqueLapMaxEigenvalue`,
`cliqueLapSecondEigenvalue`), Example 1.1 (`exampleIntroG1`, `exampleIntroG2`) from Section 1,
and the Section 4 non-uniqueness witness (`singleEdgeFour` vs `K_4`) of Guha and Dukkipati
(`arXiv:1808.04553v1`).

## Main declarations

- **Simple-graph (`2`-graph) bridge**: `simpleGraph_toHypergraph_cliqueAdjMatrix`,
  `simpleGraph_toHypergraph_cliqueLapDeg`, `simpleGraph_toHypergraph_cliqueLapMatrix`,
  `simpleGraph_toHypergraph_cliqueLapMaxEigenvalue`,
  `simpleGraph_toHypergraph_cliqueLapSecondEigenvalue`.
- **Example 1.1**: `exampleIntroG1`, `exampleIntroG2`, `exampleIntroG1_isUniform`,
  `exampleIntroG2_isUniform`, `exampleIntroG1_primalGraph`, `exampleIntroG2_primalGraph`,
  `exampleIntroG1_primalGraph_eq`, `isEmpty_exampleIntroG1_iso_exampleIntroG2`,
  `exampleIntroG1_cliqueAdjMatrix_ne`.
- **Section 4 non-uniqueness**: `singleEdgeFour`, `singleEdgeFour_isUniform`,
  `singleEdgeFour_invariants`, `top_fin_four_toHypergraph_invariants`,
  `isEmpty_singleEdgeFour_iso_top_fin_four`, `singleEdgeFour_cliqueLapMatrix_eq_top`,
  `singleEdgeFour_cliqueLapEigenvalues_eq_top`,
  `exists_nonIso_same_cliqueLapMatrix_distinct_ranks`.

## Source correspondence

- `fs_conf_05.tex` (`arXiv:1808.04553v1`):
  - Section 1 (lines 66–72): `exampleIntroG1`, `exampleIntroG2`,
    `isEmpty_exampleIntroG1_iso_exampleIntroG2`, `exampleIntroG1_cliqueAdjMatrix_ne`.
  - Section 1 (line 85): `simpleGraph_toHypergraph_cliqueAdjMatrix`,
    `simpleGraph_toHypergraph_cliqueLapDeg`, `simpleGraph_toHypergraph_cliqueLapMatrix`.
  - Section 4 (line 341): `singleEdgeFour`,
    `isEmpty_singleEdgeFour_iso_top_fin_four`, `singleEdgeFour_cliqueLapMatrix_eq_top`,
    `singleEdgeFour_cliqueLapEigenvalues_eq_top`,
    `exists_nonIso_same_cliqueLapMatrix_distinct_ranks`.
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_1808_04553

open Hypergraph

/-! ### 1. Simple-Graph (`2`-Graph) Bridge -/

section SimpleGraphBridge

open SimpleGraph

variable {V : Type*} [Fintype V]

/-- For any simple graph `G`, the weighted clique adjacency matrix of `G.toHypergraph` coincides
with `G.adjMatrix R`. -/
theorem simpleGraph_toHypergraph_cliqueAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [AddMonoidWithOne R] :
    cliqueAdjMatrix G.toHypergraph R = G.adjMatrix R := by
  classical
  ext i j
  rw [cliqueAdjMatrix_apply, G.adjMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    by_cases hadj : G.Adj i j
    · have hcard : (G.toHypergraph.edgeFinset.filter fun e ↦ i ∈ e ∧ j ∈ e).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨{i, j}, ?_⟩
        ext e
        simp only [Finset.mem_filter, Hypergraph.mem_edgeFinset, toHypergraph_edgeSet,
          Set.mem_ofPred_eq, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨u, v, huv, he⟩, hi, hj⟩
          have heu : (e : Set V) = {u, v} := he
          have hiu : i ∈ ({u, v} : Set V) := heu ▸ Finset.mem_coe.mpr hi
          have hju : j ∈ ({u, v} : Set V) := heu ▸ Finset.mem_coe.mpr hj
          have hsub : ({i, j} : Set V) ⊆ {u, v} := Set.pair_subset hiu hju
          have huv' : ({u, v} : Set V) ⊆ {i, j} := by
            rcases hiu with rfl | rfl <;> rcases hju with rfl | rfl
            · exact absurd rfl hij
            · exact Set.Subset.rfl
            · simp [Set.pair_comm]
            · exact absurd rfl hij
          exact Finset.coe_injective (by simpa [heu] using Set.Subset.antisymm huv' hsub)
        · rintro rfl
          exact ⟨⟨i, j, hadj, by simp⟩, by simp, by simp⟩
      simp [hadj, hcard]
    · have hcard : (G.toHypergraph.edgeFinset.filter fun e ↦ i ∈ e ∧ j ∈ e).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        rintro e he
        simp only [Finset.mem_filter, Hypergraph.mem_edgeFinset, toHypergraph_edgeSet,
          Set.mem_ofPred_eq] at he
        rcases he with ⟨⟨u, v, huv, he⟩, hi, hj⟩
        have hiu : i ∈ ({u, v} : Set V) := he ▸ Finset.mem_coe.mpr hi
        have hju : j ∈ ({u, v} : Set V) := he ▸ Finset.mem_coe.mpr hj
        rcases hiu with rfl | rfl <;> rcases hju with rfl | rfl
        · exact hij rfl
        · exact hadj huv
        · exact hadj huv.symm
        · exact hij rfl
      simp [hadj, hcard]

/-- For any simple graph `G`, the Laplacian degree of `v` in `G.toHypergraph` equals
`(G.degree v : R)`. -/
theorem simpleGraph_toHypergraph_cliqueLapDeg {R : Type*} [AddCommMonoidWithOne R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    cliqueLapDeg G.toHypergraph R v = (G.degree v : R) := by
  rw [cliqueLapDeg_def, simpleGraph_toHypergraph_cliqueAdjMatrix G R, G.degree_eq_sum_if_adj]
  simp [adjMatrix_apply]

/-- For any simple graph `G`, the weighted clique Laplacian matrix of `G.toHypergraph` coincides
with `G.lapMatrix R`. -/
theorem simpleGraph_toHypergraph_cliqueLapMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Ring R] :
    cliqueLapMatrix G.toHypergraph R = G.lapMatrix R := by
  ext i j
  rw [cliqueLapMatrix_apply, lapMatrix, Matrix.sub_apply, degMatrix,
    Matrix.diagonal_apply, G.adjMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp [simpleGraph_toHypergraph_cliqueLapDeg]
  · simp [hij, simpleGraph_toHypergraph_cliqueAdjMatrix G R]

/-- For any simple graph `G`, `cliqueLapMaxEigenvalue G.toHypergraph` equals
`G.maxLapEigenvalue`. -/
theorem simpleGraph_toHypergraph_cliqueLapMaxEigenvalue [DecidableEq V] (G : SimpleGraph V) :
    cliqueLapMaxEigenvalue G.toHypergraph = G.maxLapEigenvalue := by
  classical
  by_cases hne : Nonempty V
  · have hpos : 0 < Fintype.card V := Fintype.card_pos
    rw [cliqueLapMaxEigenvalue_def, dite_eq_left hpos, cliqueLapEigenvalues_def,
      Matrix.IsHermitian.eigenvaluesInc_congr (simpleGraph_toHypergraph_cliqueLapMatrix G ℝ)
        (isHermitian_cliqueLapMatrix G.toHypergraph ℝ) (G.isHermitian_lapMatrix ℝ),
      Matrix.IsHermitian.eigenvaluesInc_def, G.maxLapEigenvalue_def, dite_eq_left hpos]
    congr 1; ext; simp; omega
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [cliqueLapMaxEigenvalue_def, dite_eq_right (by simp), G.maxLapEigenvalue_isEmpty]

/-- For any simple graph `G`, `cliqueLapSecondEigenvalue G.toHypergraph` equals
`G.algebraicConnectivity`. -/
theorem simpleGraph_toHypergraph_cliqueLapSecondEigenvalue [DecidableEq V] (G : SimpleGraph V) :
    cliqueLapSecondEigenvalue G.toHypergraph = G.algebraicConnectivity := by
  classical
  by_cases hcard : 2 ≤ Fintype.card V
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    rw [cliqueLapSecondEigenvalue_def, dite_eq_left hcard, cliqueLapEigenvalues_def,
      Matrix.IsHermitian.eigenvaluesInc_congr (simpleGraph_toHypergraph_cliqueLapMatrix G ℝ)
        (isHermitian_cliqueLapMatrix G.toHypergraph ℝ) (G.isHermitian_lapMatrix ℝ),
      Matrix.IsHermitian.eigenvaluesInc_def, ← G.ascLapEigenvalue_apply ⟨1, Fintype.one_lt_card⟩,
      G.ascLapEigenvalue_one_eq_algebraicConnectivity]
  · have : Subsingleton V :=
      not_nontrivial_iff_subsingleton.mp fun _ ↦ by have := Fintype.one_lt_card (α := V); omega
    rw [cliqueLapSecondEigenvalue_def, dite_eq_right hcard,
      G.algebraicConnectivity_of_subsingleton]

end SimpleGraphBridge

/-! ### 2. Example 1.1 and Section 4 Non-Uniqueness Witnesses -/

section Examples

/-- The `3`-uniform hypergraph `{{0, 1, 2}, {0, 1, 3}, {1, 2, 3}}` on `Fin 4`. -/
def exampleIntroG1 : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {0, 1, 3}, {1, 2, 3}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The `3`-uniform hypergraph `{{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}` on `Fin 4`. -/
def exampleIntroG2 : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma ncard_triple_fin_four {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set (Fin 4)).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]

/-- `exampleIntroG1` is `3`-uniform. -/
theorem exampleIntroG1_isUniform : exampleIntroG1.IsUniform 3 := by
  rintro e (rfl | rfl | rfl)
  · exact ⟨Set.toFinite _, ncard_triple_fin_four (by decide) (by decide) (by decide)⟩
  · exact ⟨Set.toFinite _, ncard_triple_fin_four (by decide) (by decide) (by decide)⟩
  · exact ⟨Set.toFinite _, ncard_triple_fin_four (by decide) (by decide) (by decide)⟩

/-- `exampleIntroG2` is `3`-uniform. -/
theorem exampleIntroG2_isUniform : exampleIntroG2.IsUniform 3 := by
  rintro e (rfl | rfl | rfl | rfl)
  · exact ⟨Set.toFinite _, ncard_triple_fin_four (by decide) (by decide) (by decide)⟩
  · exact ⟨Set.toFinite _, ncard_triple_fin_four (by decide) (by decide) (by decide)⟩
  · exact ⟨Set.toFinite _, ncard_triple_fin_four (by decide) (by decide) (by decide)⟩
  · exact ⟨Set.toFinite _, ncard_triple_fin_four (by decide) (by decide) (by decide)⟩

/-- The primal graph of `exampleIntroG1` is the complete graph `⊤` on `Fin 4`. -/
theorem exampleIntroG1_primalGraph : exampleIntroG1.primalGraph = ⊤ := by
  ext i j
  simp only [primalGraph_adj, Adj, exampleIntroG1, Set.mem_insert_iff, Set.mem_singleton_iff,
    SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.1, fun hij ↦ ⟨hij, ?_⟩⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- The primal graph of `exampleIntroG2` is the complete graph `⊤` on `Fin 4`. -/
theorem exampleIntroG2_primalGraph : exampleIntroG2.primalGraph = ⊤ := by
  ext i j
  simp only [primalGraph_adj, Adj, exampleIntroG2, Set.mem_insert_iff, Set.mem_singleton_iff,
    SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.1, fun hij ↦ ⟨hij, ?_⟩⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- `exampleIntroG1` and `exampleIntroG2` have the same primal graph (`⊤`). -/
theorem exampleIntroG1_primalGraph_eq :
    exampleIntroG1.primalGraph = exampleIntroG2.primalGraph :=
  exampleIntroG1_primalGraph.trans exampleIntroG2_primalGraph.symm

private lemma exampleIntroG1_edgeFinset :
    exampleIntroG1.edgeFinset = {{0, 1, 2}, {0, 1, 3}, {1, 2, 3}} := by
  ext s
  simp only [mem_edgeFinset, exampleIntroG1, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro (h | h | h)
    · left; exact Finset.coe_injective (by simpa using h)
    · right; left; exact Finset.coe_injective (by simpa using h)
    · right; right; exact Finset.coe_injective (by simpa using h)
  · rintro (rfl | rfl | rfl) <;> simp

private lemma exampleIntroG2_edgeFinset :
    exampleIntroG2.edgeFinset = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by
  ext s
  simp only [mem_edgeFinset, exampleIntroG2, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro (h | h | h | h)
    · left; exact Finset.coe_injective (by simpa using h)
    · right; left; exact Finset.coe_injective (by simpa using h)
    · right; right; left; exact Finset.coe_injective (by simpa using h)
    · right; right; right; exact Finset.coe_injective (by simpa using h)
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- `exampleIntroG1` and `exampleIntroG2` are not isomorphic. -/
theorem isEmpty_exampleIntroG1_iso_exampleIntroG2 :
    IsEmpty (exampleIntroG1.Iso exampleIntroG2) := by
  refine ⟨fun φ ↦ ?_⟩
  have hsz := φ.size_eq
  rw [← exampleIntroG1.card_edgeFinset, ← exampleIntroG2.card_edgeFinset,
    exampleIntroG1_edgeFinset, exampleIntroG2_edgeFinset] at hsz
  have h3 : (#({{0, 1, 2}, {0, 1, 3}, {1, 2, 3}} : Finset (Finset (Fin 4)))) = 3 := by decide
  have h4 : (#({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} :
      Finset (Finset (Fin 4)))) = 4 := by decide
  rw [h3, h4] at hsz
  omega

/-- Weighted clique expansion distinguishes `exampleIntroG1` and `exampleIntroG2`: their `(0, 2)`
entries are `1` and `2`, respectively. -/
theorem exampleIntroG1_cliqueAdjMatrix_ne :
    cliqueAdjMatrix exampleIntroG1 ℝ ≠ cliqueAdjMatrix exampleIntroG2 ℝ := by
  intro h
  have h02 := congrFun (congrFun h 0) 2
  rw [cliqueAdjMatrix_apply_eq_cliqueAdjCount, cliqueAdjMatrix_apply_eq_cliqueAdjCount,
    cliqueAdjCount_of_ne_decidable _ (by decide),
    cliqueAdjCount_of_ne_decidable _ (by decide),
    exampleIntroG1_edgeFinset, exampleIntroG2_edgeFinset] at h02
  have hc1 : (#({e ∈ ({{0, 1, 2}, {0, 1, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))) |
      (0 : Fin 4) ∈ e ∧ (2 : Fin 4) ∈ e})) = 1 := by decide
  have hc2 : (#({e ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))) |
      (0 : Fin 4) ∈ e ∧ (2 : Fin 4) ∈ e})) = 2 := by decide
  rw [hc1, hc2] at h02
  norm_num at h02

/-- The single `4`-edge hypergraph `{{0, 1, 2, 3}}` on `Fin 4`, witnessing non-uniqueness of the
weighted clique Laplacian representation across different ranks. -/
def singleEdgeFour : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2, 3}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma singleEdgeFour_edgeFinset : singleEdgeFour.edgeFinset = {Finset.univ} := by
  ext s
  simp only [mem_edgeFinset, singleEdgeFour, Set.mem_singleton_iff, Finset.mem_singleton]
  have huniv : ({0, 1, 2, 3} : Set (Fin 4)) = Set.univ := by
    ext x; fin_cases x <;> simp
  rw [huniv]
  exact ⟨fun h ↦ Finset.coe_injective (by simpa using h), fun h ↦ by subst h; simp⟩

/-- `singleEdgeFour` is `4`-uniform. -/
theorem singleEdgeFour_isUniform : singleEdgeFour.IsUniform 4 := by
  rintro e rfl
  have huniv : ({0, 1, 2, 3} : Set (Fin 4)) = Set.univ := by
    ext x; fin_cases x <;> simp
  rw [huniv]
  exact ⟨Set.finite_univ, by simp⟩

/-- `singleEdgeFour` has `minRank = 4`, `maxRank = 4`, and `size = 1`. -/
theorem singleEdgeFour_invariants :
    minRank singleEdgeFour = 4 ∧ singleEdgeFour.maxRank = 4 ∧ singleEdgeFour.size = 1 := by
  have hne : E(singleEdgeFour).Nonempty := ⟨{0, 1, 2, 3}, rfl⟩
  refine ⟨isUniform_minRank_eq singleEdgeFour_isUniform hne,
    singleEdgeFour_isUniform.maxRank_eq hne, ?_⟩
  rw [← singleEdgeFour.card_edgeFinset, singleEdgeFour_edgeFinset, Finset.card_singleton]

/-- `(⊤ : SimpleGraph (Fin 4)).toHypergraph` (`K_4`) has `minRank = 2`, `maxRank = 2`, and
`size = 6`. -/
theorem top_fin_four_toHypergraph_invariants :
    minRank (⊤ : SimpleGraph (Fin 4)).toHypergraph = 2 ∧
      (⊤ : SimpleGraph (Fin 4)).toHypergraph.maxRank = 2 ∧
      (⊤ : SimpleGraph (Fin 4)).toHypergraph.size = 6 := by
  have hU := (⊤ : SimpleGraph (Fin 4)).toHypergraph_isUniform
  have hne : E((⊤ : SimpleGraph (Fin 4)).toHypergraph).Nonempty :=
    ⟨{0, 1}, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (by decide)⟩
  refine ⟨isUniform_minRank_eq hU hne, hU.maxRank_eq hne, ?_⟩
  rw [← (⊤ : SimpleGraph (Fin 4)).toHypergraph.card_edgeFinset]
  have hedf : (⊤ : SimpleGraph (Fin 4)).toHypergraph.edgeFinset =
      Finset.univ.powersetCard 2 := by
    ext s
    simp only [mem_edgeFinset, SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨u, v, huv, hs⟩
      have hcard : ({u, v} : Set (Fin 4)).ncard = 2 := Set.ncard_pair huv.ne
      rw [← hs, Set.ncard_coe_finset] at hcard
      exact hcard
    · intro hcard
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      exact ⟨u, v, huv, by simp⟩
  rw [hedf, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

/-- `singleEdgeFour` and `(⊤ : SimpleGraph (Fin 4)).toHypergraph` are not isomorphic. -/
theorem isEmpty_singleEdgeFour_iso_top_fin_four :
    IsEmpty (singleEdgeFour.Iso (⊤ : SimpleGraph (Fin 4)).toHypergraph) := by
  refine ⟨fun φ ↦ ?_⟩
  have hsz := φ.size_eq
  rw [singleEdgeFour_invariants.2.2, top_fin_four_toHypergraph_invariants.2.2] at hsz
  omega

/-- `singleEdgeFour` and `(⊤ : SimpleGraph (Fin 4)).toHypergraph` have the exact same weighted
clique Laplacian matrix over any ring `R`. -/
theorem singleEdgeFour_cliqueLapMatrix_eq_top (R : Type*) [Ring R] :
    cliqueLapMatrix singleEdgeFour R =
      cliqueLapMatrix (⊤ : SimpleGraph (Fin 4)).toHypergraph R := by
  have hadj : cliqueAdjMatrix singleEdgeFour R =
      cliqueAdjMatrix (⊤ : SimpleGraph (Fin 4)).toHypergraph R := by
    rw [simpleGraph_toHypergraph_cliqueAdjMatrix (⊤ : SimpleGraph (Fin 4)) R,
      SimpleGraph.adjMatrix_top]
    ext i j
    rw [cliqueAdjMatrix_apply, Matrix.of_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, singleEdgeFour_edgeFinset, Finset.filter_singleton,
        Finset.mem_univ, and_self, ↓reduceIte, Finset.card_singleton, Nat.cast_one]
  ext i j
  simp only [cliqueLapMatrix_apply, cliqueLapDeg_def, hadj]

/-- `singleEdgeFour` and `(⊤ : SimpleGraph (Fin 4)).toHypergraph` have the exact same Laplacian
eigenvalue spectrum. -/
theorem singleEdgeFour_cliqueLapEigenvalues_eq_top :
    cliqueLapEigenvalues singleEdgeFour =
      cliqueLapEigenvalues (⊤ : SimpleGraph (Fin 4)).toHypergraph :=
  Matrix.IsHermitian.eigenvaluesInc_congr (singleEdgeFour_cliqueLapMatrix_eq_top ℝ)
    (isHermitian_cliqueLapMatrix singleEdgeFour ℝ)
    (isHermitian_cliqueLapMatrix (⊤ : SimpleGraph (Fin 4)).toHypergraph ℝ)

/-- Non-uniqueness of weighted clique Laplacians: there exist two non-isomorphic hypergraphs on
`Fin 4` sharing the exact same weighted clique Laplacian matrix and Laplacian spectrum while having
distinct minimum rank, maximum rank, and size. -/
theorem exists_nonIso_same_cliqueLapMatrix_distinct_ranks :
    ∃ H₁ H₂ : Hypergraph (Fin 4),
      IsEmpty (H₁.Iso H₂) ∧
      cliqueLapMatrix H₁ ℝ = cliqueLapMatrix H₂ ℝ ∧
      cliqueLapEigenvalues H₁ = cliqueLapEigenvalues H₂ ∧
      minRank H₁ ≠ minRank H₂ ∧
      H₁.maxRank ≠ H₂.maxRank ∧
      H₁.size ≠ H₂.size :=
  ⟨singleEdgeFour, (⊤ : SimpleGraph (Fin 4)).toHypergraph,
    isEmpty_singleEdgeFour_iso_top_fin_four,
    singleEdgeFour_cliqueLapMatrix_eq_top ℝ,
    singleEdgeFour_cliqueLapEigenvalues_eq_top,
    by rw [singleEdgeFour_invariants.1, top_fin_four_toHypergraph_invariants.1]; decide,
    by rw [singleEdgeFour_invariants.2.1, top_fin_four_toHypergraph_invariants.2.1]; decide,
    by rw [singleEdgeFour_invariants.2.2, top_fin_four_toHypergraph_invariants.2.2]; decide⟩

end Examples

end Papers.arxiv_1808_04553
