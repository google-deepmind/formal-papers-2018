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

public import Papers.arxiv_1808_04553.DegreeEigenBounds
public import Papers.arxiv_1808_04553.SimpleGraphBridge

/-!
# Counterexamples to Unadjusted Hypergraph Zhu-Degree Upper Bounds

This module defines the unadjusted hypergraph Zhu-type expression (`claimedZhuBound`,
`claimedZhuPairBound`, `avgNeighborDegree`) from Section 2 (line 203 and Theorem 2.8, lines
216–242) of Guha and Dukkipati (`arXiv:1808.04553v1`), and provides formal counterexamples on
connected uniform (`singleEdgeFour`) and non-uniform (`nonUniformZhuWitness`) hypergraphs with
`2 ≤ minRank`.

## Main declarations

- **Claimed hypergraph Zhu expression**: `avgNeighborDegree`, `avgNeighborDegree_def`,
  `avgNeighborDegree_eq_sum_if`, `claimedZhuPairBound`, `claimedZhuPairBound_def`,
  `claimedZhuPairBound_eq_sum_if`, `claimedZhuBound`, `claimedZhuBound_def`,
  `isUniform_claimedZhuBound_eq`.
- **Finite evaluation helpers**: `cliqueAdjCount_eq_of_edgeFinset_eq`, `claimedZhuPairBound_le_nat`,
  `claimedZhuBound_le_of_forall`, `claimedZhuBound_ge_of_adj`.
- **Counterexamples (`line 203`, `Theorem 2.8`)**: `not_claimedZhuBound_singleEdgeFour`,
  `nonUniformZhuWitness`, `nonUniformZhuWitness_vertexSet`, `nonUniformZhuWitness_isConnected`,
  `nonUniformZhuWitness_minRank`, `nonUniformZhuWitness_maxRank`,
  `nonUniformZhuWitness_claimedZhuBound_eq`,
  `nonUniformZhuWitness_seven_le_cliqueLapMaxEigenvalue`,
  `not_claimedZhuBound_nonUniformZhuWitness`.

## Source correspondence

- `fs_conf_05.tex` (`arXiv:1808.04553v1`), Section 2 (line 203 & Theorem 2.8, lines 216–242):
  `avgNeighborDegree`, `claimedZhuPairBound`, `claimedZhuBound`, `isUniform_claimedZhuBound_eq`,
  `not_claimedZhuBound_singleEdgeFour`, `nonUniformZhuWitness`,
  `not_claimedZhuBound_nonUniformZhuWitness`.

## Formalization notes

- **Line 203 and Theorem 2.8**: the paper states that the simple-graph Zhu bound extends unchanged
  to `k`-uniform hypergraphs (line 203) and with factor `(k_max - 1)/(k_min - 1)` to non-uniform
  hypergraphs (Theorem 2.8). Both claims fail even on connected hypergraphs with `2 ≤ minRank`,
  because the proof step `∑_{l ∈ N(i)} (δ_i + δ_l) ≤ (k_max - 1) d_i (d_i + m_i)` implicitly
  equates `|N(i)|` with `d_i` and treats weighted clique counts as unit weights. Here
  `not_claimedZhuBound_singleEdgeFour` (`2 < 4`) and `not_claimedZhuBound_nonUniformZhuWitness`
  (`4.5 < 7 ≤ λ_n`) refute both claims; `Papers.arxiv_1808_04553.EdgeDegreeCounterexample` adds
  the disproof on Example 2.9 (see `README.md`, `## Formalization Notes`).
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_1808_04553

open Hypergraph

private lemma bddAbove_pair_image {α : Type*} [Finite α] (P : α → α → Prop) (g : α → α → ℝ) :
    BddAbove {r : ℝ | ∃ i j : α, P i j ∧ r = g i j} := by
  refine BddAbove.mono (t := (fun p : α × α ↦ g p.1 p.2) '' Set.univ) ?_
    (Set.finite_univ.image _).bddAbove
  rintro r ⟨i, j, -, rfl⟩
  exact ⟨(i, j), Set.mem_univ _, rfl⟩

/-! ### 1. Claimed Hypergraph Zhu Expression -/

section ClaimedZhu

variable {V : Type*} [Fintype V]

/-- The average hypergraph degree of primal-graph neighbors of vertex `i` in `H`:
`m_i = (∑_{j ∈ N(i)} d_j) / d_i`. -/
noncomputable def avgNeighborDegree (H : Hypergraph V) (i : V) : ℝ := by
  classical
  exact (∑ j ∈ H.primalGraph.neighborFinset i, (H.degree j : ℝ)) / (H.degree i : ℝ)

/-- Definitional unfolding of `Papers.arxiv_1808_04553.avgNeighborDegree`. -/
lemma avgNeighborDegree_def (H : Hypergraph V) (i : V) :
    avgNeighborDegree H i = by
      classical
      exact (∑ j ∈ H.primalGraph.neighborFinset i, (H.degree j : ℝ)) / (H.degree i : ℝ) :=
  rfl

/-- Conditional-sum formula for `avgNeighborDegree` along a decidable adjacency predicate `P`. -/
theorem avgNeighborDegree_eq_sum_if {P : V → V → Prop} [DecidableRel P] {H : Hypergraph V}
    (hP : ∀ i j, H.primalGraph.Adj i j ↔ P i j) (i : V) :
    avgNeighborDegree H i =
      (∑ j : V, if P i j then (H.degree j : ℝ) else 0) / (H.degree i : ℝ) := by
  classical
  rw [avgNeighborDegree_def, ← Finset.sum_filter]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset, hP]

/-- The unscaled pairwise Zhu expression for an edge `(i, j)` of `H.primalGraph` using
hypergraph degrees `d` and neighbor-average degrees `m`. -/
noncomputable def claimedZhuPairBound (H : Hypergraph V) (i j : V) : ℝ := by
  classical
  exact ((H.degree i : ℝ) * ((H.degree i : ℝ) + avgNeighborDegree H i) +
      (H.degree j : ℝ) * ((H.degree j : ℝ) + avgNeighborDegree H j) -
      2 * ∑ l ∈ H.primalGraph.neighborFinset i ∩ H.primalGraph.neighborFinset j,
        (H.degree l : ℝ)) / ((H.degree i : ℝ) + (H.degree j : ℝ))

/-- Definitional unfolding of `Papers.arxiv_1808_04553.claimedZhuPairBound`. -/
lemma claimedZhuPairBound_def (H : Hypergraph V) (i j : V) :
    claimedZhuPairBound H i j = by
      classical
      exact ((H.degree i : ℝ) * ((H.degree i : ℝ) + avgNeighborDegree H i) +
          (H.degree j : ℝ) * ((H.degree j : ℝ) + avgNeighborDegree H j) -
          2 * ∑ l ∈ H.primalGraph.neighborFinset i ∩ H.primalGraph.neighborFinset j,
            (H.degree l : ℝ)) / ((H.degree i : ℝ) + (H.degree j : ℝ)) :=
  rfl

/-- Conditional-sum evaluation of `claimedZhuPairBound` on adjacent vertices `i ~ j`
along a decidable adjacency predicate `P`. -/
theorem claimedZhuPairBound_eq_sum_if {P : V → V → Prop} [DecidableRel P] {H : Hypergraph V}
    (hP : ∀ i j, H.primalGraph.Adj i j ↔ P i j) {i j : V} (hij : P i j) :
    claimedZhuPairBound H i j =
      ((H.degree i : ℝ) ^ 2 + (∑ l : V, if P i l then (H.degree l : ℝ) else 0) +
        (H.degree j : ℝ) ^ 2 + (∑ l : V, if P j l then (H.degree l : ℝ) else 0) -
        2 * ∑ l : V, if P i l ∧ P j l then (H.degree l : ℝ) else 0) /
        ((H.degree i : ℝ) + (H.degree j : ℝ)) := by
  classical
  obtain ⟨_, e, he, hi, hj⟩ := H.primalGraph_adj.mp ((hP i j).mpr hij)
  have hdi : (0 : ℝ) < (H.degree i : ℝ) :=
    Nat.cast_pos.mpr (H.degree_pos_of_mem_edge (Set.toFinite V(H)) he hi)
  have hdj : (0 : ℝ) < (H.degree j : ℝ) :=
    Nat.cast_pos.mpr (H.degree_pos_of_mem_edge (Set.toFinite V(H)) he hj)
  rw [claimedZhuPairBound_def, avgNeighborDegree_eq_sum_if hP, avgNeighborDegree_eq_sum_if hP,
    mul_add, mul_add, mul_div_cancel₀ _ hdi.ne', mul_div_cancel₀ _ hdj.ne', ← sq, ← sq]
  have hinter : ∑ l ∈ H.primalGraph.neighborFinset i ∩ H.primalGraph.neighborFinset j,
      (H.degree l : ℝ) = ∑ l : V, if P i l ∧ P j l then (H.degree l : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, hP]
  rw [hinter]
  ring_nf

/-- The `(k_max - 1)/(k_min - 1)`-scaled hypergraph Zhu-degree candidate upper bound for
`cliqueLapMaxEigenvalue H` (unscaled when `k_max = k_min`). -/
noncomputable def claimedZhuBound (H : Hypergraph V) : ℝ :=
  sSup {r : ℝ | ∃ i j : V, H.primalGraph.Adj i j ∧
    r = (((H.maxRank : ℝ) - 1) / ((minRank H : ℝ) - 1)) * claimedZhuPairBound H i j}

/-- Definitional unfolding of `Papers.arxiv_1808_04553.claimedZhuBound`. -/
lemma claimedZhuBound_def (H : Hypergraph V) :
    claimedZhuBound H = sSup {r : ℝ | ∃ i j : V, H.primalGraph.Adj i j ∧
      r = (((H.maxRank : ℝ) - 1) / ((minRank H : ℝ) - 1)) * claimedZhuPairBound H i j} :=
  rfl

/-- For a nonempty `k`-uniform hypergraph (`2 ≤ k`), `claimedZhuBound H` equals the unscaled
supremum of `claimedZhuPairBound H i j` over adjacent pairs. -/
theorem isUniform_claimedZhuBound_eq {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k)
    (hne : E(H).Nonempty) (hk : 2 ≤ k) :
    claimedZhuBound H =
      sSup {r : ℝ | ∃ i j : V, H.primalGraph.Adj i j ∧ r = claimedZhuPairBound H i j} := by
  have hne1 : ((k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [claimedZhuBound_def, hu.maxRank_eq hne, isUniform_minRank_eq hu hne, div_self hne1]
  simp only [one_mul]

end ClaimedZhu

/-! ### 2. Finite Evaluation Helpers -/

section FiniteHelpers

variable {V : Type*} [Fintype V]

private lemma degree_eq_card_filter_of_edgeFinset_eq [DecidableEq V] {H : Hypergraph V}
    {S : Finset (Finset V)} (hS : H.edgeFinset = S) (v : V) :
    H.degree v = (S.filter fun e ↦ v ∈ e).card := by
  rw [← H.card_incEdgeFinset v]
  congr 1; ext e
  rw [mem_incEdgeFinset, ← mem_edgeFinset, hS, Finset.mem_filter]

/-- Evaluates `cliqueAdjCount H i j` from an explicit `Finset (Finset V)` representation of
`H.edgeFinset`. -/
theorem cliqueAdjCount_eq_of_edgeFinset_eq [DecidableEq V] {H : Hypergraph V}
    {S : Finset (Finset V)} (hS : H.edgeFinset = S) (i j : V) :
    cliqueAdjCount H i j = if i = j then 0 else (S.filter fun e ↦ i ∈ e ∧ j ∈ e).card := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [cliqueAdjCount_of_ne_decidable H hij, hS, ite_eq_right hij]

private lemma primalGraph_adj_iff_of_edgeFinset_eq {H : Hypergraph V}
    {S : Finset (Finset V)} (hS : H.edgeFinset = S) (i j : V) :
    H.primalGraph.Adj i j ↔ i ≠ j ∧ ∃ e ∈ S, i ∈ e ∧ j ∈ e := by
  classical
  rw [← cliqueAdjMatrix_pos_iff_primalGraph_adj H, cliqueAdjMatrix_apply_eq_cliqueAdjCount,
    cliqueAdjCount_eq_of_edgeFinset_eq hS]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Finset.card_pos, Finset.Nonempty]

/-- Natural-number upper bound criterion for `claimedZhuPairBound H i j ≤ k`. -/
theorem claimedZhuPairBound_le_nat {P : V → V → Prop} [DecidableRel P] {H : Hypergraph V}
    (hP : ∀ i j, H.primalGraph.Adj i j ↔ P i j) {i j : V} (hij : P i j) (k : ℕ)
    (hle : H.degree i ^ 2 + (∑ l : V, if P i l then H.degree l else 0) +
        H.degree j ^ 2 + (∑ l : V, if P j l then H.degree l else 0) ≤
        k * (H.degree i + H.degree j) +
          2 * ∑ l : V, if P i l ∧ P j l then H.degree l else 0) :
    claimedZhuPairBound H i j ≤ (k : ℝ) := by
  obtain ⟨_, e, he, hi, hj⟩ := H.primalGraph_adj.mp ((hP i j).mpr hij)
  have hden : (0 : ℝ) < (H.degree i : ℝ) + (H.degree j : ℝ) := add_pos
    (Nat.cast_pos.mpr (H.degree_pos_of_mem_edge (Set.toFinite V(H)) he hi))
    (Nat.cast_pos.mpr (H.degree_pos_of_mem_edge (Set.toFinite V(H)) he hj))
  rw [claimedZhuPairBound_eq_sum_if hP hij, div_le_iff₀ hden]
  have hreal : ((H.degree i : ℝ) ^ 2 + (∑ l : V, if P i l then (H.degree l : ℝ) else 0) +
      (H.degree j : ℝ) ^ 2 + (∑ l : V, if P j l then (H.degree l : ℝ) else 0)) ≤
      (k : ℝ) * ((H.degree i : ℝ) + (H.degree j : ℝ)) +
        2 * ∑ l : V, if P i l ∧ P j l then (H.degree l : ℝ) else 0 := by
    have hc := Nat.cast_le (α := ℝ) |>.mpr hle
    push_cast at hc
    simpa only [apply_ite (Nat.cast (R := ℝ)), Nat.cast_zero] using hc
  linarith

/-- Upper bound criterion for `claimedZhuBound H ≤ B` when `H.primalGraph` is nonempty. -/
theorem claimedZhuBound_le_of_forall {H : Hypergraph V} {i₀ j₀ : V}
    (h0 : H.primalGraph.Adj i₀ j₀) {B : ℝ}
    (hle : ∀ i j : V, H.primalGraph.Adj i j →
      (((H.maxRank : ℝ) - 1) / ((minRank H : ℝ) - 1)) * claimedZhuPairBound H i j ≤ B) :
    claimedZhuBound H ≤ B := by
  rw [claimedZhuBound_def]
  refine csSup_le ⟨_, i₀, j₀, h0, rfl⟩ ?_
  rintro _ ⟨i, j, hij, rfl⟩
  exact hle i j hij

/-- Lower bound on `claimedZhuBound H` from any adjacent pair `(i₀, j₀)`. -/
theorem claimedZhuBound_ge_of_adj {H : Hypergraph V} {i₀ j₀ : V}
    (h0 : H.primalGraph.Adj i₀ j₀) :
    (((H.maxRank : ℝ) - 1) / ((minRank H : ℝ) - 1)) * claimedZhuPairBound H i₀ j₀ ≤
      claimedZhuBound H := by
  rw [claimedZhuBound_def]
  exact le_csSup (bddAbove_pair_image _ _) ⟨i₀, j₀, h0, rfl⟩

end FiniteHelpers

/-! ### 3. Counterexamples to Line 203 and Theorem 2.8 -/

section Disproofs

/-- Disproof of the unscaled uniform hypergraph Zhu-degree bound: `singleEdgeFour` is
connected, `4`-uniform, and has `V(singleEdgeFour) = Set.univ`, yet
`claimedZhuBound singleEdgeFour < cliqueLapMaxEigenvalue singleEdgeFour` (`2 < 4`). -/
theorem not_claimedZhuBound_singleEdgeFour :
    V(singleEdgeFour) = Set.univ ∧ singleEdgeFour.IsConnected ∧ singleEdgeFour.IsUniform 4 ∧
      claimedZhuBound singleEdgeFour < cliqueLapMaxEigenvalue singleEdgeFour := by
  have hV : V(singleEdgeFour) = Set.univ := rfl
  have hE : E(singleEdgeFour) = {{0, 1, 2, 3}} := rfl
  have hS : singleEdgeFour.edgeFinset = {({0, 1, 2, 3} : Finset (Fin 4))} := by
    ext s; rw [mem_edgeFinset, hE, Set.mem_singleton_iff, Finset.mem_singleton]
    have hcoe : (({0, 1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) = {0, 1, 2, 3} := by simp
    exact ⟨fun h ↦ Finset.coe_injective (h.trans hcoe.symm), fun h ↦ by subst h; exact hcoe⟩
  have hadj : ∀ i j : Fin 4, singleEdgeFour.primalGraph.Adj i j ↔ i ≠ j := fun i j ↦ by
    rw [primalGraph_adj_iff_of_edgeFinset_eq hS]
    fin_cases i <;> fin_cases j <;> decide
  have hprimal : singleEdgeFour.primalGraph = ⊤ := by
    ext i j; rw [hadj i j, SimpleGraph.top_adj]
  have hconn : singleEdgeFour.IsConnected :=
    (isConnected_iff_primalGraph_connected hV).mpr
      (by rw [hprimal]; exact SimpleGraph.connected_top_iff.mpr inferInstance)
  have hdeg : ∀ v : Fin 4, singleEdgeFour.degree v = 1 := fun v ↦ by
    rw [degree_eq_card_filter_of_edgeFinset_eq hS]; fin_cases v <;> decide
  have hclaimed_le : claimedZhuBound singleEdgeFour ≤ 2 := by
    refine claimedZhuBound_le_of_forall ((hadj 0 1).mpr (by decide)) fun i j hij ↦ ?_
    rw [singleEdgeFour_invariants.1, singleEdgeFour_invariants.2.1]
    have hfactor : (((4 : ℕ) : ℝ) - 1) / (((4 : ℕ) : ℝ) - 1) = 1 := by norm_num
    rw [hfactor, one_mul]
    refine claimedZhuPairBound_le_nat hadj ((hadj i j).mp hij) 2 ?_
    simp_rw [hdeg]
    fin_cases i <;> fin_cases j <;> decide
  have h4_le : (4 : ℝ) ≤ cliqueLapMaxEigenvalue singleEdgeFour := by
    let A_nat : Matrix (Fin 4) (Fin 4) ℕ := Matrix.of fun i j ↦ if i = j then 0 else 1
    have hA : ∀ i j : Fin 4, cliqueAdjCount singleEdgeFour i j = A_nat i j := by
      intro i j
      rw [cliqueAdjCount_eq_of_edgeFinset_eq hS]
      fin_cases i <;> fin_cases j <;> decide
    refine le_cliqueLapMaxEigenvalue_of_eigenvector singleEdgeFour (u := ![1, -1, 0, 0])
      (fun h0 ↦ by have := congrFun h0 0; norm_num at this) ?_
    ext i
    rw [cliqueLapMatrix_mulVec_apply]
    simp_rw [cliqueAdjMatrix_apply_eq_cliqueAdjCount, hA]
    fin_cases i <;> simp [A_nat, Fin.sum_univ_four] <;> norm_num
  exact ⟨hV, hconn, singleEdgeFour_isUniform,
    hclaimed_le.trans_lt (lt_of_lt_of_le (by norm_num) h4_le)⟩

/-- Connected strictly non-uniform hypergraph `{{0, 1, 2, 3}, {0, 1, 2}}` on `Fin 4` refuting
`claimedZhuBound` (`4.5 < 7 ≤ λ_n`). -/
def nonUniformZhuWitness : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2, 3}, {0, 1, 2}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- `V(nonUniformZhuWitness) = Set.univ`. -/
theorem nonUniformZhuWitness_vertexSet : V(nonUniformZhuWitness) = Set.univ := rfl

private lemma nonUniformZhuWitness_edgeFinset :
    nonUniformZhuWitness.edgeFinset =
      {({0, 1, 2, 3} : Finset (Fin 4)), ({0, 1, 2} : Finset (Fin 4))} := by
  ext s
  simp only [mem_edgeFinset, nonUniformZhuWitness, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_insert, Finset.mem_singleton]
  have h1 : (({0, 1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) = {0, 1, 2, 3} := by simp
  have h2 : (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) = {0, 1, 2} := by simp
  exact ⟨fun h ↦ h.elim (fun ha ↦ Or.inl (Finset.coe_injective (ha.trans h1.symm)))
      (fun hb ↦ Or.inr (Finset.coe_injective (hb.trans h2.symm))),
    fun h ↦ h.elim (fun ha ↦ Or.inl (ha ▸ h1)) (fun hb ↦ Or.inr (hb ▸ h2))⟩

private lemma nonUniformZhuWitness_primalGraph_adj (i j : Fin 4) :
    nonUniformZhuWitness.primalGraph.Adj i j ↔ i ≠ j := by
  rw [primalGraph_adj_iff_of_edgeFinset_eq nonUniformZhuWitness_edgeFinset]
  fin_cases i <;> fin_cases j <;> decide

/-- `nonUniformZhuWitness` is connected. -/
theorem nonUniformZhuWitness_isConnected : nonUniformZhuWitness.IsConnected := by
  refine (isConnected_iff_primalGraph_connected nonUniformZhuWitness_vertexSet).mpr ?_
  have htop : nonUniformZhuWitness.primalGraph = ⊤ := by
    ext i j; rw [nonUniformZhuWitness_primalGraph_adj i j, SimpleGraph.top_adj]
  rw [htop]
  exact SimpleGraph.connected_top_iff.mpr inferInstance

private lemma ncard_quad_fin_four : ({0, 1, 2, 3} : Set (Fin 4)).ncard = 4 := by
  rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
    Set.ncard_pair (by decide)]

private lemma ncard_triple_fin_four : ({0, 1, 2} : Set (Fin 4)).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]

/-- `minRank nonUniformZhuWitness = 3`. -/
theorem nonUniformZhuWitness_minRank : minRank nonUniformZhuWitness = 3 := by
  rw [minRank_def]
  have h3 : (3 : ℕ) ∈ Set.ncard '' E(nonUniformZhuWitness) :=
    ⟨{0, 1, 2}, Or.inr rfl, ncard_triple_fin_four⟩
  have hle : ∀ k ∈ Set.ncard '' E(nonUniformZhuWitness), 3 ≤ k := by
    rintro _ ⟨e, rfl | rfl, rfl⟩
    · rw [ncard_quad_fin_four]; omega
    · rw [ncard_triple_fin_four]
  exact le_antisymm (Nat.sInf_le h3) (le_csInf ⟨3, h3⟩ hle)

/-- `nonUniformZhuWitness.maxRank = 4`. -/
theorem nonUniformZhuWitness_maxRank : nonUniformZhuWitness.maxRank = 4 := by
  rw [maxRank_def]
  have h4 : (4 : ℕ) ∈ Set.ncard '' E(nonUniformZhuWitness) :=
    ⟨{0, 1, 2, 3}, Or.inl rfl, ncard_quad_fin_four⟩
  have hbdd : BddAbove (Set.ncard '' E(nonUniformZhuWitness)) :=
    ((nonUniformZhuWitness.finite_edgeSet_of_finite_vertexSet
      (Set.toFinite _)).image Set.ncard).bddAbove
  have hle : ∀ k ∈ Set.ncard '' E(nonUniformZhuWitness), k ≤ 4 := by
    rintro _ ⟨e, rfl | rfl, rfl⟩
    · rw [ncard_quad_fin_four]
    · rw [ncard_triple_fin_four]; omega
  exact le_antisymm (csSup_le ⟨4, h4⟩ hle) (le_csSup hbdd h4)

private lemma nonUniformZhuWitness_degree (v : Fin 4) :
    nonUniformZhuWitness.degree v = if v = 3 then 1 else 2 := by
  rw [degree_eq_card_filter_of_edgeFinset_eq nonUniformZhuWitness_edgeFinset]
  fin_cases v <;> decide

/-- `claimedZhuBound nonUniformZhuWitness = 9 / 2`. -/
theorem nonUniformZhuWitness_claimedZhuBound_eq :
    claimedZhuBound nonUniformZhuWitness = 9 / 2 := by
  have hadj01 : nonUniformZhuWitness.primalGraph.Adj 0 1 :=
    (nonUniformZhuWitness_primalGraph_adj 0 1).mpr (by decide)
  have hle : claimedZhuBound nonUniformZhuWitness ≤ 9 / 2 := by
    refine claimedZhuBound_le_of_forall hadj01 fun i j hij ↦ ?_
    rw [nonUniformZhuWitness_minRank, nonUniformZhuWitness_maxRank]
    have hpair : claimedZhuPairBound nonUniformZhuWitness i j ≤ 3 := by
      refine claimedZhuPairBound_le_nat nonUniformZhuWitness_primalGraph_adj
        ((nonUniformZhuWitness_primalGraph_adj i j).mp hij) 3 ?_
      simp_rw [nonUniformZhuWitness_degree]
      fin_cases i <;> fin_cases j <;> decide
    have hfac : (((4 : ℕ) : ℝ) - 1) / (((3 : ℕ) : ℝ) - 1) = 3 / 2 := by norm_num
    rw [hfac]; linarith
  have hge : 9 / 2 ≤ claimedZhuBound nonUniformZhuWitness := by
    have h := claimedZhuBound_ge_of_adj hadj01
    rw [nonUniformZhuWitness_minRank, nonUniformZhuWitness_maxRank,
      claimedZhuPairBound_eq_sum_if nonUniformZhuWitness_primalGraph_adj (by decide)] at h
    simp_rw [nonUniformZhuWitness_degree] at h
    have hsum : (∑ l : Fin 4, if (0 : Fin 4) ≠ l then
        ((if l = 3 then 1 else 2 : ℕ) : ℝ) else 0) = 5 := by
      simp [Fin.sum_univ_four]; norm_num
    have hsum1 : (∑ l : Fin 4, if (1 : Fin 4) ≠ l then
        ((if l = 3 then 1 else 2 : ℕ) : ℝ) else 0) = 5 := by
      simp [Fin.sum_univ_four]; norm_num
    have hinter : (∑ l : Fin 4, if (0 : Fin 4) ≠ l ∧ (1 : Fin 4) ≠ l then
        ((if l = 3 then 1 else 2 : ℕ) : ℝ) else 0) = 3 := by
      simp [Fin.sum_univ_four]; norm_num
    rw [hsum, hsum1, hinter] at h
    norm_num at h
    exact h
  exact le_antisymm hle hge

/-- `7 ≤ cliqueLapMaxEigenvalue nonUniformZhuWitness`, witnessed by the eigenvector
`![1, -1, 0, 0]`. -/
theorem nonUniformZhuWitness_seven_le_cliqueLapMaxEigenvalue :
    7 ≤ cliqueLapMaxEigenvalue nonUniformZhuWitness := by
  let A_nat : Matrix (Fin 4) (Fin 4) ℕ := Matrix.of ![
    ![0, 2, 2, 1],
    ![2, 0, 2, 1],
    ![2, 2, 0, 1],
    ![1, 1, 1, 0]]
  have hA : ∀ i j : Fin 4, cliqueAdjCount nonUniformZhuWitness i j = A_nat i j := by
    intro i j
    rw [cliqueAdjCount_eq_of_edgeFinset_eq nonUniformZhuWitness_edgeFinset]
    fin_cases i <;> fin_cases j <;> decide
  refine le_cliqueLapMaxEigenvalue_of_eigenvector nonUniformZhuWitness
    (u := ![1, -1, 0, 0]) (fun h0 ↦ by have := congrFun h0 0; norm_num at this) ?_
  ext i
  rw [cliqueLapMatrix_mulVec_apply]
  simp_rw [cliqueAdjMatrix_apply_eq_cliqueAdjCount, hA]
  fin_cases i <;> simp [A_nat, Fin.sum_univ_four] <;> norm_num

/-- Disproof of `claimedZhuBound` on connected strictly non-uniform hypergraphs:
`nonUniformZhuWitness` has `V = Set.univ`, is connected, has `minRank = 3` and `maxRank = 4`, yet
`claimedZhuBound nonUniformZhuWitness < cliqueLapMaxEigenvalue nonUniformZhuWitness`
(`4.5 < 7 ≤ λ_n`). -/
theorem not_claimedZhuBound_nonUniformZhuWitness :
    V(nonUniformZhuWitness) = Set.univ ∧ nonUniformZhuWitness.IsConnected ∧
      minRank nonUniformZhuWitness = 3 ∧ nonUniformZhuWitness.maxRank = 4 ∧
      claimedZhuBound nonUniformZhuWitness < cliqueLapMaxEigenvalue nonUniformZhuWitness := by
  refine ⟨nonUniformZhuWitness_vertexSet, nonUniformZhuWitness_isConnected,
    nonUniformZhuWitness_minRank, nonUniformZhuWitness_maxRank, ?_⟩
  rw [nonUniformZhuWitness_claimedZhuBound_eq]
  linarith [nonUniformZhuWitness_seven_le_cliqueLapMaxEigenvalue]

end Disproofs

end Papers.arxiv_1808_04553
