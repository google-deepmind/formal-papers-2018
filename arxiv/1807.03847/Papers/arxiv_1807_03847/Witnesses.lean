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

public import Papers.arxiv_1807_03847.DynamicAlgorithm

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Intended-Domain Witnesses and Degree-Growth Counterexample

Non-degenerate concrete instantiations verifying joint hypothesis satisfiability across all main
results of `arXiv:1807.03847`, together with a concrete counterexample documenting the scope of
Algorithm 2's local upper-bound recomputation when edge insertions increase `deg_max`.

## Main definitions

* `sampleDigraph`, `sampleInsert`, `sampleDelete`: 4-vertex asymmetric cyclic digraph (`Fin 4`,
  `deg_max = 2`, strictly ordered distinct Katz scores) with a simultaneous insertion/deletion
  batch preserving `deg_max = 2`.
* `dagBase`, `dagInsert`, `dagDelete`: 6-vertex directed acyclic graph (`Fin 6`, `deg_max = 1`)
  and 3-edge insertion batch increasing `deg_max` to `3`.

## Main results

* `sampleDigraph_katzCentrality`: exact rational Katz scores `![11/15, 41/60, 1/4, 0]` at
  `α = 1/4`.
* `sampleDigraph_joint_nonvacuity`: simultaneous non-vacuity witness for Theorem 1, Lemma 2,
  Algorithm 1 (`staticIter_terminates` / `staticIter_converged_sound`), and Algorithm 2
  (`dynamicRecomputeUpperLocal_eq_of_maxOutDegree_eq` / `dynamic_continue_sound_and_terminates`).
* `completeGraph_fin3_witness`: concrete sharpness witness on `K_3` (`SimpleGraph (Fin 3)`,
  `α = 1/4`) confirming `u_i(x) = c(x) = 1` for all `i : ℕ` and `x : Fin 3`, plus strict
  improvement of the undirected lower bound (`5/8 > 1/2`).
* `dynamic_local_upperBound_fails_of_maxOutDegree_increase`: compiling counterexample showing that
  when edge insertions increase `deg_max` from `1` to `3` at `α = 1/4` and `r = 1`, vertex
  `0 ∉ S_1` retains `u_1^old(0) = 1/3 < 23/64 = c_{G'}(0)`, whereas global recomputation restores
  the valid bound `u_1^new(0) = 1 ≥ 23/64`.
-/

public section

namespace Papers.arxiv_1807_03847

open Matrix

section SampleDigraphWitness

/-- A 4-vertex asymmetric cyclic digraph on `Fin 4` with arcs `0 → 1`, `0 → 2`, `1 → 0`, `1 → 3`,
and `2 → 3`. -/
@[expose]
def sampleDigraph : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨
    (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨
    (u = 2 ∧ v = 3)

/-- Decidable adjacency instance for `sampleDigraph`. -/
instance instDecidableRelSampleDigraph : DecidableRel sampleDigraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Single-edge insertion batch `{2 → 1}` disjoint from `sampleDigraph`. -/
@[expose]
def sampleInsert : Digraph (Fin 4) where
  Adj u v := u = 2 ∧ v = 1

/-- Decidable adjacency instance for `sampleInsert`. -/
instance instDecidableRelSampleInsert : DecidableRel sampleInsert.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Single-edge deletion batch `{1 → 3}` contained in `sampleDigraph`. -/
@[expose]
def sampleDelete : Digraph (Fin 4) where
  Adj u v := u = 1 ∧ v = 3

/-- Decidable adjacency instance for `sampleDelete`. -/
instance instDecidableRelSampleDelete : DecidableRel sampleDelete.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- `sampleDigraph` has maximum out-degree `2`. -/
theorem maxOutDegree_sampleDigraph : maxOutDegree sampleDigraph = 2 := by
  have hdeg : ∀ v : Fin 4, outDegree sampleDigraph v ≤ 2 := by
    intro v
    rw [outDegree_eq_sum_adjMatrix, Fin.sum_univ_four]
    simp_rw [Digraph.adjMatrix_apply]
    fin_cases v <;> simp [sampleDigraph]
  have h0 : outDegree sampleDigraph 0 = 2 := by
    rw [outDegree_eq_sum_adjMatrix, Fin.sum_univ_four]
    simp_rw [Digraph.adjMatrix_apply]
    simp [sampleDigraph]
  apply le_antisymm (maxOutDegree_le_iff.mpr hdeg)
  rw [← h0]
  exact outDegree_le_maxOutDegree sampleDigraph 0

/-- `sampleInsert` is disjoint from `sampleDigraph`. -/
theorem disjoint_sampleInsert_sampleDigraph : Disjoint sampleInsert sampleDigraph := by
  rw [disjoint_iff]
  ext u v
  simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false, not_and]
  fin_cases u <;> fin_cases v <;> decide

/-- `sampleDelete` is a subdigraph of `sampleDigraph`. -/
theorem sampleDelete_le_sampleDigraph : sampleDelete ≤ sampleDigraph := by
  intro u v
  fin_cases u <;> fin_cases v <;> decide

/-- The updated digraph `(sampleDigraph \ sampleDelete) ⊔ sampleInsert` preserves `deg_max = 2`. -/
theorem maxOutDegree_updated_sampleDigraph :
    maxOutDegree (updatedGraph sampleDigraph sampleInsert sampleDelete) = 2 := by
  have hdeg : ∀ v : Fin 4,
      outDegree (updatedGraph sampleDigraph sampleInsert sampleDelete) v ≤ 2 := by
    intro v
    rw [outDegree_eq_sum_adjMatrix, Fin.sum_univ_four]
    simp_rw [Digraph.adjMatrix_apply, updatedGraph_adj]
    fin_cases v <;> simp [sampleDigraph, sampleInsert, sampleDelete]
  have h0 : outDegree (updatedGraph sampleDigraph sampleInsert sampleDelete) 0 = 2 := by
    rw [outDegree_eq_sum_adjMatrix, Fin.sum_univ_four]
    simp_rw [Digraph.adjMatrix_apply, updatedGraph_adj]
    simp [sampleDigraph, sampleInsert, sampleDelete]
  apply le_antisymm (maxOutDegree_le_iff.mpr hdeg)
  rw [← h0]
  exact outDegree_le_maxOutDegree _ 0

/-- Exact rational Katz centrality vector of `sampleDigraph` at `α = 1/4`:
`c(0) = 11/15`, `c(1) = 41/60`, `c(2) = 1/4`, `c(3) = 0` (strictly ordered). -/
theorem sampleDigraph_katzCentrality :
    katzCentrality sampleDigraph (1 / 4 : ℝ) =
      ![(11 : ℝ) / 15, (41 : ℝ) / 60, (1 : ℝ) / 4, 0] := by
  have hα0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hα : (1 / 4 : ℝ) * (maxOutDegree sampleDigraph : ℝ) < 1 := by
    rw [maxOutDegree_sampleDigraph]; norm_num
  obtain ⟨z, ⟨hz_lin, hz_katz⟩, _⟩ :=
    katzCentrality_eq_linearSystem sampleDigraph hα0 hα
  let z' : Fin 4 → ℝ := ![(26 : ℝ) / 15, (101 : ℝ) / 60, (5 : ℝ) / 4, 1]
  have hz'_lin : (1 - (1 / 4 : ℝ) • sampleDigraph.adjMatrix ℝ) *ᵥ z' = (fun _ ↦ 1) := by
    funext v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp_rw [Digraph.adjMatrix_apply]
    fin_cases v <;> simp [z', sampleDigraph] <;> norm_num
  have hz_eq : z' = z := by
    have hmul : neumannMatrix sampleDigraph (1 / 4) *ᵥ
        ((1 - (1 / 4 : ℝ) • sampleDigraph.adjMatrix ℝ) *ᵥ z') =
        neumannMatrix sampleDigraph (1 / 4) *ᵥ
          ((1 - (1 / 4 : ℝ) • sampleDigraph.adjMatrix ℝ) *ᵥ z) := by
      rw [hz'_lin, hz_lin]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      neumannMatrix_mul_one_sub_smul_adjMatrix sampleDigraph hα0 hα,
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul
    exact hmul
  rw [← hz_katz, ← hz_eq]
  funext v
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  simp_rw [Digraph.adjMatrix_apply]
  fin_cases v <;> simp [z', sampleDigraph] <;> norm_num

/-- **Joint intended-domain non-vacuity witness**: `sampleDigraph` with `α = 1/4`, `ε = 1/10`,
`k = 2`, `r = 1`, `M = {0, 1, 2}`, and batch `(sampleInsert, sampleDelete)` simultaneously
inhabits all hypotheses of Theorem 1, Lemma 2, Algorithm 1 (`staticIter_terminates` /
`staticIter_converged_sound`), and Algorithm 2 (`dynamicRecomputeUpperLocal_eq_of_maxOutDegree_eq`
/ `dynamic_continue_sound_and_terminates`) on a non-degenerate cyclic asymmetric digraph with
four strictly distinct Katz scores. -/
theorem sampleDigraph_joint_nonvacuity :
    let α : ℝ := 1 / 4
    let ε : ℝ := 1 / 10
    let M : Finset (Fin 4) := {0, 1, 2}
    let G' := updatedGraph sampleDigraph sampleInsert sampleDelete
    0 < α ∧ α * (maxOutDegree sampleDigraph : ℝ) < 1 ∧
    α * (maxOutDegree G' : ℝ) < 1 ∧ 0 < ε ∧
    katzCentrality sampleDigraph α 3 < katzCentrality sampleDigraph α 2 ∧
    katzCentrality sampleDigraph α 2 < katzCentrality sampleDigraph α 1 ∧
    katzCentrality sampleDigraph α 1 < katzCentrality sampleDigraph α 0 ∧
    (∃ t : ℕ, 1 ≤ t ∧
      convergedCheck (staticIter sampleDigraph α ε 2 false t).lower
        (staticIter sampleDigraph α ε 2 false t).upper ε 2
        (staticIter sampleDigraph α ε 2 false t).active) ∧
    (∀ w : Fin 4,
      dynamicRecomputeUpperLocal sampleDigraph sampleInsert sampleDelete α 1 w =
        upperBound G' α 1 w) ∧
    (∃ t : ℕ,
      let ℓ' := dynamicRecomputeLower sampleDigraph sampleInsert sampleDelete α false 1
      let u' := dynamicRecomputeUpperAll sampleDigraph sampleInsert sampleDelete α 1
      let M' := reactivate ℓ' u' ε M (by simp [M])
      convergedCheck (staticIterFrom G' α ε 2 false 1 M' t).lower
        (staticIterFrom G' α ε 2 false 1 M' t).upper ε 2
        (staticIterFrom G' α ε 2 false 1 M' t).active) := by
  have hα0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hα : (1 / 4 : ℝ) * (maxOutDegree sampleDigraph : ℝ) < 1 := by
    rw [maxOutDegree_sampleDigraph]; norm_num
  have hα' : (1 / 4 : ℝ) * (maxOutDegree
      (updatedGraph sampleDigraph sampleInsert sampleDelete) : ℝ) < 1 := by
    rw [maxOutDegree_updated_sampleDigraph]; norm_num
  have hε : (0 : ℝ) < 1 / 10 := by norm_num
  have hMcard : 2 ≤ ({0, 1, 2} : Finset (Fin 4)).card := by decide
  have hdeg_eq : maxOutDegree (updatedGraph sampleDigraph sampleInsert sampleDelete) =
      maxOutDegree sampleDigraph := by
    rw [maxOutDegree_updated_sampleDigraph, maxOutDegree_sampleDigraph]
  refine ⟨hα0, hα, hα', hε, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sampleDigraph_katzCentrality]; norm_num
  · rw [sampleDigraph_katzCentrality]; norm_num
  · rw [sampleDigraph_katzCentrality]; norm_num
  · exact staticIter_terminates sampleDigraph 2 false hα0.le hα hε
  · intro w
    exact dynamicRecomputeUpperLocal_eq_of_maxOutDegree_eq
      disjoint_sampleInsert_sampleDigraph sampleDelete_le_sampleDigraph hdeg_eq (1 / 4) 1 w
  · exact (dynamic_continue_sound_and_terminates
      disjoint_sampleInsert_sampleDigraph sampleDelete_le_sampleDigraph false
      (fun h ↦ (Bool.false_ne_true h).elim) hα0.le hα' hε (by omega) (by omega)
      hMcard (by simp)).1

end SampleDigraphWitness

section CompleteGraphWitness

/-- Concrete sharpness witness on the complete graph `K_3`
(`ofSimpleGraph (⊤ : SimpleGraph (Fin 3))`) at `α = 1/4`: `c(x) = 1`, `u_i(x) = 1 = c(x)` for
all `i : ℕ` and `x : Fin 3`, and the improved undirected lower bound strictly tightens the
directed lower bound (`5/8 > 1/2`). -/
theorem completeGraph_fin3_witness (i : ℕ) (x : Fin 3) :
    let K3 := ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
    katzCentrality K3 (1 / 4 : ℝ) x = 1 ∧
    upperBound K3 (1 / 4 : ℝ) i x = katzCentrality K3 (1 / 4 : ℝ) x ∧
    lowerBound K3 (1 / 4 : ℝ) 1 x < undirectedLowerBound K3 (1 / 4 : ℝ) 1 x ∧
    undirectedLowerBound K3 (1 / 4 : ℝ) 1 x ≤ katzCentrality K3 (1 / 4 : ℝ) x := by
  have hα0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hα : (1 / 4 : ℝ) * ((Fintype.card (Fin 3) - 1 : ℕ) : ℝ) < 1 := by norm_num
  have hkatz : katzCentrality (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) (1 / 4 : ℝ) x = 1 := by
    rw [katzCentrality_completeGraph hα0 hα x]
    norm_num
  have hsharp := upperBound_eq_katzCentrality_completeGraph (V := Fin 3) hα0 hα i x
  have hmax : (1 / 4 : ℝ) * (maxOutDegree (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) : ℝ) < 1 := by
    rw [maxOutDegree_completeGraph]; norm_num
  have hlt : lowerBound (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) (1 / 4 : ℝ) 1 x <
      undirectedLowerBound (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) (1 / 4 : ℝ) 1 x := by
    rw [lowerBound_eq_partialKatz, undirectedLowerBound_eq, walkCount_completeGraph]
    norm_num
  have hle : undirectedLowerBound (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) (1 / 4 : ℝ) 1 x ≤
      katzCentrality (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) (1 / 4 : ℝ) x :=
    undirectedLowerBound_le_katzCentrality (fun _ _ h ↦ ofSimpleGraph_symm _ h) hα0 hmax le_rfl x
  exact ⟨hkatz, hsharp, hlt, hle⟩

end CompleteGraphWitness

section DegreeGrowthCounterexample

/-- Base 6-vertex DAG (`Fin 6`) with directed arcs `0 → 1` and `1 → 2` (`deg_max = 1`). -/
@[expose]
def dagBase : Digraph (Fin 6) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

/-- Decidable adjacency instance for `dagBase`. -/
instance instDecidableRelDagBase : DecidableRel dagBase.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Edge insertion batch `{2 → 3, 2 → 4, 2 → 5}` disjoint from `dagBase`, increasing `deg_max`
from `1` to `3`. -/
@[expose]
def dagInsert : Digraph (Fin 6) where
  Adj u v := (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 4) ∨ (u = 2 ∧ v = 5)

/-- Decidable adjacency instance for `dagInsert`. -/
instance instDecidableRelDagInsert : DecidableRel dagInsert.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Empty deletion batch `⊥` for the degree-growth counterexample. -/
@[expose]
def dagDelete : Digraph (Fin 6) := ⊥

/-- Decidable adjacency instance for `dagDelete`. -/
instance instDecidableRelDagDelete : DecidableRel dagDelete.Adj :=
  inferInstanceAs (DecidableRel (⊥ : Digraph (Fin 6)).Adj)

/-- `dagBase` has maximum out-degree `1`. -/
theorem maxOutDegree_dagBase : maxOutDegree dagBase = 1 := by
  have hle : ∀ v : Fin 6, outDegree dagBase v ≤ 1 := by
    intro v
    rw [outDegree_eq_sum_adjMatrix, Fin.sum_univ_six]
    simp_rw [Digraph.adjMatrix_apply]
    fin_cases v <;> simp [dagBase]
  have h0 : outDegree dagBase 0 = 1 := by
    rw [outDegree_eq_sum_adjMatrix, Fin.sum_univ_six]
    simp_rw [Digraph.adjMatrix_apply]
    simp [dagBase]
  apply le_antisymm (maxOutDegree_le_iff.mpr hle)
  rw [← h0]
  exact outDegree_le_maxOutDegree dagBase 0

/-- `updatedGraph dagBase dagInsert dagDelete` has maximum out-degree `3`. -/
theorem maxOutDegree_dagUpdated :
    maxOutDegree (updatedGraph dagBase dagInsert dagDelete) = 3 := by
  have hle : ∀ v : Fin 6,
      outDegree (updatedGraph dagBase dagInsert dagDelete) v ≤ 3 := by
    intro v
    rw [outDegree_eq_sum_adjMatrix, Fin.sum_univ_six]
    simp_rw [Digraph.adjMatrix_apply, updatedGraph_adj]
    fin_cases v <;> simp [dagBase, dagInsert, dagDelete]
  have h2 : outDegree (updatedGraph dagBase dagInsert dagDelete) 2 = 3 := by
    rw [outDegree_eq_sum_adjMatrix, Fin.sum_univ_six]
    simp_rw [Digraph.adjMatrix_apply, updatedGraph_adj]
    simp [dagBase, dagInsert, dagDelete]
  apply le_antisymm (maxOutDegree_le_iff.mpr hle)
  rw [← h2]
  exact outDegree_le_maxOutDegree _ 2

/-- `dagInsert` is disjoint from `dagBase`. -/
theorem disjoint_dagInsert_dagBase : Disjoint dagInsert dagBase := by
  rw [disjoint_iff]
  ext u v
  simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false, not_and]
  fin_cases u <;> fin_cases v <;> decide

/-- `dagDelete ≤ dagBase`. -/
theorem dagDelete_le_dagBase : dagDelete ≤ dagBase := bot_le

/-- Vertex `0` is NOT reached in `1` step of reverse BFS from `affectedSources dagInsert dagDelete`
(which is `{2}`, expanding to `{1, 2}` after `1` step). -/
theorem zero_not_mem_dagAffected :
    (0 : Fin 6) ∉ (dynamicRunLevels dagBase dagInsert dagDelete (1 / 4 : ℝ) 1 1).affected := by
  rw [(dynamicRunLevels_spec disjoint_dagInsert_dagBase dagDelete_le_dagBase (1 / 4 : ℝ) 1 1).2.1]
  rw [revBfsSet_succ, revBfsSet_zero, mem_revBfsStep]
  push Not
  constructor
  · rw [mem_affectedSources]
    push Not
    intro v
    fin_cases v <;> decide
  · intro v hv
    rw [mem_affectedSources] at hv
    have hv2 : v = 2 := by
      rcases hv with ⟨w, hw⟩
      fin_cases v <;> fin_cases w <;> simp_all [dagInsert, dagDelete]
    subst hv2
    decide

/-- Before the update, `upperBound dagBase (1/4) 1 0 = 1/3`. -/
theorem upperBound_dagBase_zero : upperBound dagBase (1 / 4 : ℝ) 1 0 = 1 / 3 := by
  have hw1 : walkCount dagBase 1 0 = 1 := by
    rw [walkCount_one, outDegree_eq_sum_adjMatrix, Fin.sum_univ_six]
    simp_rw [Digraph.adjMatrix_apply]
    simp [dagBase]
  rw [upperBound_eq_upperBoundWith, upperBoundWith_eq, partialKatz_succ, partialKatz_zero,
    zero_add, hw1, maxOutDegree_dagBase, gammaWith_eq]
  norm_num

/-- After the update,
`katzCentrality (updatedGraph dagBase dagInsert dagDelete) (1/4) 0 = 23/64`. -/
theorem katzCentrality_dagUpdated_zero :
    katzCentrality (updatedGraph dagBase dagInsert dagDelete) (1 / 4 : ℝ) 0 = 23 / 64 := by
  set G' := updatedGraph dagBase dagInsert dagDelete
  have hα0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hα : (1 / 4 : ℝ) * (maxOutDegree G' : ℝ) < 1 := by
    rw [maxOutDegree_dagUpdated]; norm_num
  obtain ⟨z, ⟨hz_lin, hz_katz⟩, _⟩ := katzCentrality_eq_linearSystem G' hα0 hα
  let z' : Fin 6 → ℝ := ![(87 : ℝ) / 64, (23 : ℝ) / 16, (7 : ℝ) / 4, 1, 1, 1]
  have hz'_lin : (1 - (1 / 4 : ℝ) • G'.adjMatrix ℝ) *ᵥ z' = (fun _ ↦ 1) := by
    funext v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    simp_rw [Digraph.adjMatrix_apply, G', updatedGraph_adj]
    fin_cases v <;> simp [z', dagBase, dagInsert, dagDelete] <;> norm_num
  have hz_eq : z' = z := by
    have hmul : neumannMatrix G' (1 / 4) *ᵥ ((1 - (1 / 4 : ℝ) • G'.adjMatrix ℝ) *ᵥ z') =
        neumannMatrix G' (1 / 4) *ᵥ ((1 - (1 / 4 : ℝ) • G'.adjMatrix ℝ) *ᵥ z) := by
      rw [hz'_lin, hz_lin]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      neumannMatrix_mul_one_sub_smul_adjMatrix G' hα0 hα,
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul
    exact hmul
  have h0 := congrFun hz_katz 0
  rw [← h0, ← hz_eq, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six]
  simp_rw [Digraph.adjMatrix_apply, G', updatedGraph_adj]
  simp [z', dagBase, dagInsert, dagDelete]
  norm_num

/-- **Formalization-Note counterexample (Algorithm 2 lines 628–630)**:
when edge insertions increase `deg_max` (here from `1` to `3` with `α = 1/4 < 1/3`, `r = 1`),
recomputing `u_r(w)` ONLY for `w ∈ S_r` leaves `0 ∉ S_1` with its stale upper bound
`1/3 < 23/64 = c_{G'}(0)`, violating upper-bound validity; by contrast, global recomputation
`dynamicRecomputeUpperAll` yields the valid upper bound `1 ≥ 23/64`. -/
theorem dynamic_local_upperBound_fails_of_maxOutDegree_increase :
    let α : ℝ := 1 / 4
    let G' := updatedGraph dagBase dagInsert dagDelete
    Disjoint dagInsert dagBase ∧
    dagDelete ≤ dagBase ∧
    0 < α ∧
    α * (maxOutDegree dagBase : ℝ) < 1 ∧
    α * (maxOutDegree G' : ℝ) < 1 ∧
    (0 : Fin 6) ∉ (dynamicRunLevels dagBase dagInsert dagDelete α 1 1).affected ∧
    dynamicRecomputeUpperLocal dagBase dagInsert dagDelete α 1 0 < katzCentrality G' α 0 ∧
    katzCentrality G' α 0 ≤ dynamicRecomputeUpperAll dagBase dagInsert dagDelete α 1 0 := by
  have hα0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hα1 : (1 / 4 : ℝ) * (maxOutDegree dagBase : ℝ) < 1 := by
    rw [maxOutDegree_dagBase]; norm_num
  have hα2 : (1 / 4 : ℝ) * (maxOutDegree (updatedGraph dagBase dagInsert dagDelete) : ℝ) < 1 := by
    rw [maxOutDegree_dagUpdated]; norm_num
  refine ⟨disjoint_dagInsert_dagBase, dagDelete_le_dagBase, hα0, hα1, hα2,
    zero_not_mem_dagAffected, ?_, ?_⟩
  · rw [dynamicRecomputeUpperLocal_of_not_mem _ _ _ _ _ zero_not_mem_dagAffected,
      upperBound_dagBase_zero, katzCentrality_dagUpdated_zero]
    norm_num
  · rw [dynamicRecomputeUpperAll_eq disjoint_dagInsert_dagBase dagDelete_le_dagBase]
    exact katzCentrality_le_upperBound _ hα0.le hα2 1 0

end DegreeGrowthCounterexample

end Papers.arxiv_1807_03847

end
