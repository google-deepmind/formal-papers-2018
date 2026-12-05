module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugene F. Dumitrescu, Allison L. Fisher,
   Timothy D. Goodrich, Travis S. Humble, Blair D. Sullivan, Andrew L. Wright, "Benchmarking
   treewidth as a practical component of tensor-network--based quantum simulation",
   arXiv:1807.04599, https://arxiv.org/abs/1807.04599, DOI:
   https://doi.org/10.1371/journal.pone.0207827. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork
public import Papers.arxiv_1807_04599.Elimination

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card

/-!
# Markov–Shi Theorem and Sequential Tensor-Network Contraction

This module proves the main theorem stated in the Background section (`main.tex:395-397`, citing
Markov and Shi 2008) of `arXiv:1807.04599` together with both directions of the conversion
between contraction sequences and tree decompositions of the line graph (`main.tex:405-406`),
isomorphism invariance (`main.tex:543`), and operational soundness for
`Cslib.Circuits.Frontier.TensorNetwork`:

1. **Operational state invariants**: after `k` contractions of `σ`, the remaining edges are
   `{e | k ≤ (σ.symm e).val}` and each vertex cluster is its connected component in
   `prefixGraph G σ k`. At every step `i`, the merged vertex's incident edge set satisfies the
   exact edge-index contraction law `(I(A) ∪ I(B)) \ {σ i}`.
2. **Exact step-by-step correspondence (`main.tex:403, 405`)**: for every contraction sequence `σ`
   and every step `i`, `mergedDegree G σ i = (higherNeighbors G.lineGraph σ i).card`, hence
   `contractionSeqComplexity G σ = elimWidth G.lineGraph σ`.
3. **Theorem (Markov and Shi, `main.tex:395-397`)**: for every finite simple graph `G`,
   `contractionComplexity G = G.lineGraph.treewidth`, with explicit forward and reverse
   conversions between contraction sequences and tree decompositions of `G.lineGraph`.
4. **Sequential tensor-network contraction (`Cslib.Circuits.Frontier.TensorNetwork`)**:
   executing an edge ordering `σ` on a tensor network over `G` maintains component tensors
   depending only on the `mergedDegree G σ i` open edges of each step, satisfies the binary
   merge / self-loop trace recurrences, and computes the exact network contraction `N.contraction`.

## Main results

* `Papers.arxiv_1807_04599.mergedDegree_eq_card_higherNeighbors`,
  `Papers.arxiv_1807_04599.contractionSeqComplexity_eq_elimWidth`
* `Papers.arxiv_1807_04599.contractionComplexity_eq_treewidth_lineGraph`
* `Papers.arxiv_1807_04599.hasTreewidthLe_lineGraph_of_contractionSequence`,
  `Papers.arxiv_1807_04599.exists_contractionSequence_of_treeDecomposition`
* `Papers.arxiv_1807_04599.Iso.contractionComplexity_eq`,
  `Papers.arxiv_1807_04599.contractionComplexity_mono`
* `Papers.arxiv_1807_04599.componentTensor_congr`,
  `Papers.arxiv_1807_04599.componentTensor_step_disjoint`,
  `Papers.arxiv_1807_04599.componentTensor_step_loop`,
  `Papers.arxiv_1807_04599.prod_componentTensor_eq_contraction`
-/

public section

namespace Papers.arxiv_1807_04599

open SimpleGraph

section StateInvariants

variable {V : Type*}

/-- After `k ≤ n` contraction steps along `σ`, the remaining uncontracted edges are precisely
those with `σ`-index at least `k`. -/
theorem contractionStateAfter_remaining (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet)
    {k : ℕ} (hk : k ≤ n) :
    (contractionStateAfter G σ k).remaining = {e : G.edgeSet | k ≤ (σ.symm e).val} := by
  induction k with
  | zero =>
    ext e
    simp
  | succ k ih =>
    have hklt : k < n := Nat.lt_of_succ_le hk
    rw [contractionStateAfter_succ_of_lt G σ hklt, contractEdgeStep_remaining,
      ih (Nat.le_of_lt hklt)]
    ext e
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hle, hne⟩
      have hne_val : (σ.symm e).val ≠ k := by
        intro heq
        apply hne
        have hfin : σ.symm e = ⟨k, hklt⟩ := Fin.ext heq
        simpa using congrArg σ hfin
      omega
    · intro hle
      refine ⟨by omega, ?_⟩
      intro heq
      have hval : (σ.symm e).val = k := by simp [heq]
      omega

/-- Every edge of `prefixGraph G σ (k + 1)` either already lies in `prefixGraph G σ k` or equals
the `k`-th edge `σ ⟨k, hk⟩`. -/
private lemma prefixGraph_succ_adj_iff (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet)
    {k : ℕ} (hk : k < n) {u v : V} :
    (prefixGraph G σ (k + 1)).Adj u v ↔
      (prefixGraph G σ k).Adj u v ∨ s(u, v) = (σ ⟨k, hk⟩ : Sym2 V) := by
  rw [prefixGraph_adj, prefixGraph_adj]
  constructor
  · rintro ⟨hadj, hlt⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
    · exact Or.inl ⟨hadj, hlt'⟩
    · right
      have hfin : σ.symm ⟨s(u, v), hadj⟩ = ⟨k, hk⟩ := Fin.ext heq
      exact congrArg Subtype.val ((Equiv.symm_apply_eq σ).mp hfin)
  · rintro (⟨hadj, hlt⟩ | heq)
    · exact ⟨hadj, Nat.lt_succ_of_lt hlt⟩
    · have hadj : G.Adj u v := by
        have hmem : s(u, v) ∈ G.edgeSet := heq ▸ (σ ⟨k, hk⟩).2
        exact G.mem_edgeSet.mp hmem
      refine ⟨hadj, ?_⟩
      have hsub : (⟨s(u, v), hadj⟩ : G.edgeSet) = σ ⟨k, hk⟩ := Subtype.ext heq
      simp [hsub]

/-- Walking in `prefixGraph G σ (k + 1)` starting inside the union of the `prefixGraph G σ k`-
components of the endpoints of `σ ⟨k, hk⟩` stays inside that union. -/
private lemma mem_endpoint_union_of_walk_succ (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet)
    {k : ℕ} (hk : k < n) {v w : V} (p : (prefixGraph G σ (k + 1)).Walk v w)
    (hv : ∃ u, u ∈ (σ ⟨k, hk⟩ : Sym2 V) ∧ (prefixGraph G σ k).Reachable u v) :
    ∃ u, u ∈ (σ ⟨k, hk⟩ : Sym2 V) ∧ (prefixGraph G σ k).Reachable u w := by
  induction p with
  | nil => exact hv
  | @cons x y z hadj q ih =>
    apply ih
    rcases (prefixGraph_succ_adj_iff G σ hk).mp hadj with hprev | heq
    · obtain ⟨u, hu, hux⟩ := hv
      exact ⟨u, hu, hux.trans hprev.reachable⟩
    · exact ⟨y, heq ▸ Sym2.mem_mk_right x y, Reachable.refl y⟩

/-- Walking in `prefixGraph G σ (k + 1)` starting outside the union of the `prefixGraph G σ k`-
components of the endpoints of `σ ⟨k, hk⟩` never uses `σ ⟨k, hk⟩`, hence stays in the same
`prefixGraph G σ k`-component. -/
private lemma reachable_of_walk_succ_of_notMem (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet)
    {k : ℕ} (hk : k < n) {v w : V} (p : (prefixGraph G σ (k + 1)).Walk v w)
    (hv : ¬ ∃ u, u ∈ (σ ⟨k, hk⟩ : Sym2 V) ∧ (prefixGraph G σ k).Reachable u v) :
    (prefixGraph G σ k).Reachable v w := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hadj q ih =>
    rcases (prefixGraph_succ_adj_iff G σ hk).mp hadj with hprev | heq
    · have hy : ¬ ∃ u, u ∈ (σ ⟨k, hk⟩ : Sym2 V) ∧ (prefixGraph G σ k).Reachable u y := by
        rintro ⟨u, hu, huy⟩
        exact hv ⟨u, hu, huy.trans hprev.symm.reachable⟩
      exact hprev.reachable.trans (ih hy)
    · exact (hv ⟨x, heq ▸ Sym2.mem_mk_left x y, Reachable.refl x⟩).elim

/-- After `k ≤ n` contraction steps along `σ`, the merged cluster containing `v` is precisely the
connected component of `v` in `prefixGraph G σ k`. -/
theorem contractionStateAfter_cluster (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet)
    {k : ℕ} (hk : k ≤ n) (v : V) :
    (contractionStateAfter G σ k).cluster v = {w : V | (prefixGraph G σ k).Reachable v w} := by
  induction k generalizing v with
  | zero =>
    ext w
    simp [prefixGraph_zero, eq_comm]
  | succ k ih =>
    have hklt : k < n := Nat.lt_of_succ_le hk
    have hkle : k ≤ n := Nat.le_of_lt hklt
    let e : G.edgeSet := σ ⟨k, hklt⟩
    rw [contractionStateAfter_succ_of_lt G σ hklt]
    have hmerged :
        mergedClusterOfEdge (contractionStateAfter G σ k) e =
          {w : V | ∃ u, u ∈ (e : Sym2 V) ∧ (prefixGraph G σ k).Reachable u w} := by
      ext w
      simp only [mem_mergedClusterOfEdge, ih hkle, Set.mem_ofPred_eq]
    have hadj_e : ∀ ⦃a b : V⦄, a ∈ (e : Sym2 V) → b ∈ (e : Sym2 V) →
        (prefixGraph G σ (k + 1)).Reachable a b := by
      intro a b ha hb
      by_cases hab : a = b
      · exact hab ▸ Reachable.refl a
      · have heq : s(a, b) = (e : Sym2 V) := by
          rcases e with ⟨e', he'⟩
          induction e' with
          | h x y =>
            simp only [Sym2.mem_iff] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact (hab rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (hab rfl).elim
        exact ((prefixGraph_succ_adj_iff G σ hklt).mpr (Or.inr heq)).reachable
    by_cases hv : v ∈ mergedClusterOfEdge (contractionStateAfter G σ k) e
    · rw [contractEdgeStep_cluster_of_mem _ _ hv, hmerged]
      rw [hmerged] at hv
      obtain ⟨u₀, hu₀, hu₀v⟩ := hv
      ext w
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u₁, hu₁, hu₁w⟩
        have h1 : (prefixGraph G σ (k + 1)).Reachable v u₀ :=
          hu₀v.symm.mono (prefixGraph_mono G σ (Nat.le_succ k))
        have h2 : (prefixGraph G σ (k + 1)).Reachable u₀ u₁ := hadj_e hu₀ hu₁
        have h3 : (prefixGraph G σ (k + 1)).Reachable u₁ w :=
          hu₁w.mono (prefixGraph_mono G σ (Nat.le_succ k))
        exact (h1.trans h2).trans h3
      · rintro ⟨p⟩
        exact mem_endpoint_union_of_walk_succ G σ hklt p ⟨u₀, hu₀, hu₀v⟩
    · rw [contractEdgeStep_cluster_of_notMem _ _ hv, ih hkle]
      rw [hmerged] at hv
      ext w
      simp only [Set.mem_ofPred_eq]
      constructor
      · exact fun h ↦ h.mono (prefixGraph_mono G σ (Nat.le_succ k))
      · rintro ⟨p⟩
        exact reachable_of_walk_succ_of_notMem G σ hklt p hv

/-- Explicit characterization of the merged super-vertex created at step `i`: the union of the
`prefixGraph G σ i.val`-components of the endpoints of `σ i`. -/
theorem mem_mergedVertex_iff {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ G.edgeSet} {i : Fin n}
    {w : V} :
    w ∈ mergedVertex G σ i ↔
      ∃ u, u ∈ (σ i : Sym2 V) ∧ (prefixGraph G σ i.val).Reachable u w := by
  rw [mergedVertex_eq, mem_mergedClusterOfEdge]
  simp only [contractionStateAfter_cluster G σ (Nat.le_of_lt i.isLt), Set.mem_ofPred_eq]

/-- Equivalent characterization of `mergedVertex G σ i` as the connected component of the
endpoints of `σ i` in `prefixGraph G σ (i.val + 1)`. -/
theorem mem_mergedVertex_iff_reachable_succ {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ G.edgeSet}
    {i : Fin n} {w : V} :
    w ∈ mergedVertex G σ i ↔
      ∃ u, u ∈ (σ i : Sym2 V) ∧ (prefixGraph G σ (i.val + 1)).Reachable u w := by
  constructor
  · intro hw
    obtain ⟨u, hu, huw⟩ := mem_mergedVertex_iff.mp hw
    exact ⟨u, hu, huw.mono (prefixGraph_mono G σ (Nat.le_succ i.val))⟩
  · rintro ⟨u, hu, ⟨p⟩⟩
    exact mem_mergedVertex_iff.mpr
      (mem_endpoint_union_of_walk_succ G σ i.isLt p ⟨u, hu, Reachable.refl u⟩)

/-- Every endpoint of `σ i` belongs to `mergedVertex G σ i`. -/
theorem mem_mergedVertex_of_mem_edge {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ G.edgeSet}
    {i : Fin n} {u : V} (hu : u ∈ (σ i : Sym2 V)) :
    u ∈ mergedVertex G σ i :=
  mem_mergedVertex_iff.mpr ⟨u, hu, Reachable.refl u⟩

/-- At step `i`, contracting `σ i = s(a, b)` gives open incident edges
`(I(C_a) ∪ I(C_b)) \ {σ i}`, matching the edge-index contraction law (`main.tex:366`). -/
theorem mergedIncidentEdges_eq_union_sdiff {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ G.edgeSet}
    {i : Fin n} {a b : V} (hab : (σ i : Sym2 V) = s(a, b)) :
    mergedIncidentEdges G σ i =
      (openIncidentEdges (contractionStateAfter G σ i.val).remaining
          ((contractionStateAfter G σ i.val).cluster a) ∪
        openIncidentEdges (contractionStateAfter G σ i.val).remaining
          ((contractionStateAfter G σ i.val).cluster b)) \ {σ i} := by
  have hmv : mergedVertex G σ i =
      (contractionStateAfter G σ i.val).cluster a ∪
        (contractionStateAfter G σ i.val).cluster b := by
    ext w
    rw [mergedVertex_eq, mem_mergedClusterOfEdge, hab]
    simp only [Sym2.mem_iff, Set.mem_union]
    exact ⟨fun ⟨u, hu, hw⟩ ↦ hu.elim (fun h ↦ Or.inl (h ▸ hw)) (fun h ↦ Or.inr (h ▸ hw)),
      fun h ↦ h.elim (fun hw ↦ ⟨a, Or.inl rfl, hw⟩) (fun hw ↦ ⟨b, Or.inr rfl, hw⟩)⟩
  rw [mergedIncidentEdges_eq, contractionStateAfter_succ_of_lt G σ i.isLt,
    contractEdgeStep_remaining, hmv, openIncidentEdges_union_sdiff]

/-- Closed-form membership characterization of `mergedIncidentEdges G σ i`: remaining edges
with index `> i` that have at least one endpoint in `mergedVertex G σ i`. -/
theorem mem_mergedIncidentEdges_iff {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ G.edgeSet}
    {i : Fin n} {e : G.edgeSet} :
    e ∈ mergedIncidentEdges G σ i ↔
      i < σ.symm e ∧ ∃ w ∈ mergedVertex G σ i, w ∈ (e : Sym2 V) := by
  rw [mergedIncidentEdges_eq, mem_openIncidentEdges,
    contractionStateAfter_remaining G σ (Nat.succ_le_of_lt i.isLt)]
  simp only [Set.mem_ofPred_eq, Fin.lt_def, Nat.succ_le_iff]

end StateInvariants

section MarkovShiEquivalence

variable {V W : Type*}

/-- Forward walk lifting: a walk in `prefixGraph G σ i.val` from an endpoint of `e_start`
(with `e_start = σ i` or `σ.symm e_start < i`) to an endpoint of `σ j` (`i < j`) lifts to a
walk in `G.lineGraph` from `e_start` to `σ j` whose internal vertices all precede `i`. -/
private lemma lift_prefixWalk_to_lineGraph {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ G.edgeSet}
    {i j : Fin n} (hij : i < j) {u w : V} (q : (prefixGraph G σ i.val).Walk u w)
    {e₀ : G.edgeSet} (hu : u ∈ (e₀ : Sym2 V)) (he₀ : e₀ = σ i ∨ σ.symm e₀ < i)
    (hw : w ∈ (σ j : Sym2 V)) :
    ∃ p : G.lineGraph.Walk e₀ (σ j),
      ∀ e ∈ p.support, e = σ i ∨ e = σ j ∨ σ.symm e < i := by
  induction q generalizing e₀ with
  | @nil a =>
    have hne : e₀ ≠ σ j := by
      intro heq
      subst heq
      rcases he₀ with h | h
      · exact (ne_of_lt hij) (σ.injective h).symm
      · rw [Equiv.symm_apply_apply] at h
        exact (not_lt_of_gt hij) h
    have hadj : G.lineGraph.Adj e₀ (σ j) :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, a, hu, hw⟩
    refine ⟨hadj.toWalk, fun e he ↦ ?_⟩
    simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact he₀.imp_right Or.inr
    · exact Or.inr (Or.inl rfl)
  | @cons a b c hadj q' ih =>
    obtain ⟨hadjG, hlt⟩ := prefixGraph_adj.mp hadj
    let e₁ : G.edgeSet := ⟨s(a, b), hadjG⟩
    have he₁_lt : σ.symm e₁ < i := Fin.lt_def.mpr hlt
    obtain ⟨p', hp'⟩ := ih (e₀ := e₁) (Sym2.mem_mk_right a b) (Or.inr he₁_lt) hw
    by_cases heq : e₀ = e₁
    · exact ⟨heq ▸ p', fun e he ↦ hp' e (by subst heq; exact he)⟩
    · have hadjL : G.lineGraph.Adj e₀ e₁ :=
        SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨heq, a, hu, Sym2.mem_mk_left a b⟩
      refine ⟨Walk.cons hadjL p', fun e he ↦ ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact he₀.imp_right Or.inr
      · exact hp' e he'

/-- Backward walk projection: along any walk in `G.lineGraph` from `e₁` to `e₂` whose non-final
vertices all have `σ`-index at most `i.val`, any endpoint of `e₁` reaches some endpoint of `e₂`
in `prefixGraph G σ (i.val + 1)`. -/
private lemma project_lineGraphWalk_to_prefix {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ G.edgeSet}
    {i : Fin n} {e₁ e₂ : G.edgeSet} (p : G.lineGraph.Walk e₁ e₂)
    (hp : ∀ e ∈ p.support.dropLast, (σ.symm e).val ≤ i.val)
    {a : V} (ha : a ∈ (e₁ : Sym2 V)) :
    ∃ w, w ∈ (e₂ : Sym2 V) ∧ (prefixGraph G σ (i.val + 1)).Reachable a w := by
  induction p generalizing a with
  | nil => exact ⟨a, ha, Reachable.refl a⟩
  | @cons x y z hadj r ih =>
    have hx_le : (σ.symm x).val ≤ i.val := by
      apply hp x
      rw [Walk.support_cons]
      cases hr : r.support with
      | nil => exact (Walk.support_ne_nil r hr).elim
      | cons hd tl =>
        simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil hd tl)]
    obtain ⟨_, u, hux, huy⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
    have hreach_au : (prefixGraph G σ (i.val + 1)).Reachable a u := by
      by_cases hau : a = u
      · exact hau ▸ Reachable.refl a
      · have heq : s(a, u) = (x : Sym2 V) := by
          rcases x with ⟨x', hx'⟩
          induction x' with
          | h s t =>
            simp only [Sym2.mem_iff] at ha hux
            rcases ha with rfl | rfl <;> rcases hux with rfl | rfl
            · exact (hau rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (hau rfl).elim
        have hadjG : G.Adj a u := G.mem_edgeSet.mp (heq ▸ x.2)
        have hsub : (⟨s(a, u), hadjG⟩ : G.edgeSet) = x := Subtype.ext heq
        exact (prefixGraph_adj.mpr ⟨hadjG, by rw [hsub]; omega⟩).reachable
    have hr_hp : ∀ e ∈ r.support.dropLast, (σ.symm e).val ≤ i.val := by
      intro e he
      apply hp e
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)]
      exact List.mem_cons_of_mem x he
    obtain ⟨w, hw, huw⟩ := ih hr_hp huy
    exact ⟨w, hw, hreach_au.trans huw⟩

/-- **Key Bridge Lemma**: for any edge ordering `σ : Fin n ≃ G.edgeSet` and `i < j`, edge `σ j`
is incident to the merged super-vertex created at step `i` if and only if `σ i` and `σ j` are
adjacent in the fill-in graph `(G.lineGraph)_σ` (`main.tex:403, 405`). -/
theorem mem_mergedIncidentEdges_iff_fillIn_lineGraph (G : SimpleGraph V) {n : ℕ}
    (σ : Fin n ≃ G.edgeSet) {i j : Fin n} (hij : i < j) :
    σ j ∈ mergedIncidentEdges G σ i ↔ (fillInGraph G.lineGraph σ).Adj (σ i) (σ j) := by
  rw [mem_mergedIncidentEdges_iff, Equiv.symm_apply_apply,
    fillInGraph_adj_of_lt_iff G.lineGraph σ hij]
  simp only [hij, true_and]
  constructor
  · rintro ⟨w, hw_mv, hw_ej⟩
    obtain ⟨u, hu_ei, ⟨q⟩⟩ := mem_mergedVertex_iff.mp hw_mv
    exact lift_prefixWalk_to_lineGraph hij q hu_ei (Or.inl rfl) hw_ej
  · rintro ⟨p, hp⟩
    classical
    let q := p.bypass
    have hq_path : q.IsPath := p.bypass_isPath
    have hq_supp : ∀ e ∈ q.support, e = σ i ∨ e = σ j ∨ σ.symm e < i := fun e he ↦
      hp e (p.support_bypass_subset_support he)
    have hq_drop : ∀ e ∈ q.support.dropLast, (σ.symm e).val ≤ i.val := by
      intro e he
      have he_mem : e ∈ q.support := List.dropLast_subset _ he
      have he_ne_last : e ≠ σ j := by
        intro heq
        subst heq
        have hnodup := hq_path.support_nodup
        have hlast : q.support.getLast (Walk.support_ne_nil q) = σ j := Walk.getLast_support q
        have hsplit := List.dropLast_append_getLast (Walk.support_ne_nil q)
        rw [hlast] at hsplit
        have hnd := List.nodup_append.mp (hsplit ▸ hnodup)
        exact hnd.2.2 (σ j) he (σ j) (List.mem_singleton_self _) rfl
      rcases hq_supp e he_mem with rfl | h | hlt
      · simp
      · exact (he_ne_last h).elim
      · exact Nat.le_of_lt hlt
    obtain ⟨a, ha⟩ : ∃ a : V, a ∈ (σ i : Sym2 V) := by
      rcases σ i with ⟨e', _⟩
      induction e' with
      | h x y => exact ⟨x, Sym2.mem_mk_left x y⟩
    obtain ⟨w, hw, haw⟩ := project_lineGraphWalk_to_prefix q hq_drop ha
    exact ⟨w, mem_mergedVertex_iff_reachable_succ.mpr ⟨a, ha, haw⟩, hw⟩

/-- At every step `i`, `mergedIncidentEdges G σ i` is the `σ`-image of
`higherNeighbors G.lineGraph σ i`. -/
theorem mergedIncidentEdges_eq_image_higherNeighbors (G : SimpleGraph V) {n : ℕ}
    (σ : Fin n ≃ G.edgeSet) (i : Fin n) :
    mergedIncidentEdges G σ i = σ '' (higherNeighbors G.lineGraph σ i : Set (Fin n)) := by
  ext e
  constructor
  · intro he
    have hij : i < σ.symm e := (mem_mergedIncidentEdges_iff.mp he).1
    have hadj : (fillInGraph G.lineGraph σ).Adj (σ i) (σ (σ.symm e)) :=
      (mem_mergedIncidentEdges_iff_fillIn_lineGraph G σ hij).mp (by simpa using he)
    exact ⟨σ.symm e, Finset.mem_coe.mpr (mem_higherNeighbors.mpr ⟨hij, hadj⟩),
      σ.apply_symm_apply e⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hij, hadj⟩ := mem_higherNeighbors.mp (Finset.mem_coe.mp hj)
    exact (mem_mergedIncidentEdges_iff_fillIn_lineGraph G σ hij).mpr hadj

/-- **Step-by-step degree identity**: at every step `i` of a contraction sequence `σ`, the degree
of the merged vertex equals the number of higher-numbered neighbors of `σ i` in the fill-in graph
`(G.lineGraph)_σ` (`main.tex:403, 405`). -/
theorem mergedDegree_eq_card_higherNeighbors (G : SimpleGraph V) {n : ℕ}
    (σ : Fin n ≃ G.edgeSet) (i : Fin n) :
    mergedDegree G σ i = (higherNeighbors G.lineGraph σ i).card := by
  rw [mergedDegree_eq_ncard, mergedIncidentEdges_eq_image_higherNeighbors G σ i,
    Set.ncard_image_of_injective _ σ.injective, Set.ncard_coe_finset]

/-- **Sequence complexity identity**: the contraction complexity of a contraction sequence `σ`
equals the elimination width of `σ` on the line graph `L(G)` (`main.tex:403, 405`). -/
theorem contractionSeqComplexity_eq_elimWidth (G : SimpleGraph V) {n : ℕ}
    (σ : Fin n ≃ G.edgeSet) :
    contractionSeqComplexity G σ = elimWidth G.lineGraph σ := by
  apply le_antisymm
  · rw [contractionSeqComplexity_le_iff]
    intro i
    rw [mergedDegree_eq_card_higherNeighbors]
    exact card_higherNeighbors_le_elimWidth G.lineGraph σ i
  · rw [elimWidth_le_iff]
    intro i
    rw [← mergedDegree_eq_card_higherNeighbors]
    exact mergedDegree_le_contractionSeqComplexity G σ i

/-- Bounded contraction complexity of `G` is equivalent to bounded elimination width of `L(G)`. -/
theorem hasContractionComplexityLe_iff_hasElimWidthLe (G : SimpleGraph V) (k : ℕ) :
    HasContractionComplexityLe G k ↔ HasElimWidthLe G.lineGraph k := by
  rw [hasContractionComplexityLe_iff, hasElimWidthLe_iff]
  constructor
  · rintro ⟨n, σ, hσ⟩
    exact ⟨n, σ, by rwa [← contractionSeqComplexity_eq_elimWidth]⟩
  · rintro ⟨n, σ, hσ⟩
    exact ⟨n, σ, by rwa [contractionSeqComplexity_eq_elimWidth]⟩

/-- On a finite graph `G`, `HasContractionComplexityLe G k` iff `G.lineGraph.HasTreewidthLe k`. -/
theorem hasContractionComplexityLe_iff_hasTreewidthLe [Finite V] (G : SimpleGraph V) (k : ℕ) :
    HasContractionComplexityLe G k ↔ G.lineGraph.HasTreewidthLe k :=
  (hasContractionComplexityLe_iff_hasElimWidthLe G k).trans
    (hasTreewidthLe_iff_hasElimWidthLe G.lineGraph k).symm

/-- **Theorem (Markov and Shi 2008, `main.tex:395-397`)**:
The contraction complexity of any finite graph `G` equals the treewidth of its line graph `L(G)`.
-/
theorem contractionComplexity_eq_treewidth_lineGraph [Finite V] (G : SimpleGraph V) :
    contractionComplexity G = G.lineGraph.treewidth := by
  apply le_antisymm
  · exact contractionComplexity_le_iff.mpr
      ((hasContractionComplexityLe_iff_hasTreewidthLe G _).mpr G.lineGraph.hasTreewidthLe_treewidth)
  · exact SimpleGraph.treewidth_le_iff.mpr
      ((hasContractionComplexityLe_iff_hasTreewidthLe G _).mp
        (hasContractionComplexityLe_contractionComplexity G))

/-- **Forward conversion (`main.tex:405`)**: every contraction sequence `σ` of a finite graph `G`
induces a tree decomposition of `G.lineGraph` of width at most `contractionSeqComplexity G σ`. -/
theorem hasTreewidthLe_lineGraph_of_contractionSequence [Finite V] (G : SimpleGraph V)
    {n : ℕ} (σ : Fin n ≃ G.edgeSet) :
    G.lineGraph.HasTreewidthLe (contractionSeqComplexity G σ) :=
  (hasContractionComplexityLe_iff_hasTreewidthLe G _).mp
    (hasContractionComplexityLe_iff.mpr ⟨n, σ, le_rfl⟩)

/-- **Reverse conversion (`main.tex:405-406`)**: every finite tree decomposition of `G.lineGraph`
of width at most `k` yields a contraction sequence `σ` of `G` with complexity at most `k`. -/
theorem exists_contractionSequence_of_treeDecomposition {I : Type*} [Finite V] [Finite I]
    {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set G.edgeSet} {k : ℕ}
    (hTD : G.lineGraph.IsTreeDecompositionOfWidthLe T X k) :
    ∃ (n : ℕ) (σ : Fin n ≃ G.edgeSet), contractionSeqComplexity G σ ≤ k :=
  hasContractionComplexityLe_iff.mp
    ((hasContractionComplexityLe_iff_hasTreewidthLe G k).mpr
      (SimpleGraph.HasTreewidthLe.of_finite hTD))

/-- **Isomorphism invariance (`main.tex:543`)**: isomorphic tensor-network graphs have identical
contraction complexity. -/
theorem Iso.contractionComplexity_eq [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    contractionComplexity G = contractionComplexity H := by
  rw [contractionComplexity_eq_treewidth_lineGraph, contractionComplexity_eq_treewidth_lineGraph]
  exact e.lineGraph.treewidth_eq

/-- Subgraph monotonicity of contraction complexity: if `G₁ ≤ G₂`, then
`contractionComplexity G₁ ≤ contractionComplexity G₂`. -/
theorem contractionComplexity_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    contractionComplexity G₁ ≤ contractionComplexity G₂ := by
  rw [contractionComplexity_eq_treewidth_lineGraph, contractionComplexity_eq_treewidth_lineGraph]
  let f : G₁.edgeSet → G₂.edgeSet := fun e ↦ ⟨e.1, by
    rcases e with ⟨e', he'⟩
    induction e' with
    | h u v => exact hle he'⟩
  have hfinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (by simpa [f] using congrArg Subtype.val h)
  have hfadj : ∀ ⦃e₁ e₂ : G₁.edgeSet⦄, G₁.lineGraph.Adj e₁ e₂ → G₂.lineGraph.Adj (f e₁) (f e₂) := by
    intro e₁ e₂ hadj
    obtain ⟨hne, v, hv₁, hv₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
    exact SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hfinj.ne hne, v, hv₁, hv₂⟩
  exact (SimpleGraph.IsMinor.of_injective_of_adj hfinj hfadj).treewidth_le

end MarkovShiEquivalence

section TensorNetworkContraction

open Cslib.Circuits.Frontier

variable {R U V : Type*}

/-- A `Cslib.Circuits.Frontier.TensorNetwork` whose underlying multigraph edges match `G.edgeSet`
(i.e., the unordered endpoint pair of every edge `e : G.edgeSet` equals `(e : Sym2 V)`). -/
def MatchesSimpleGraph {G : SimpleGraph V} (N : TensorNetwork R U V G.edgeSet) : Prop :=
  ∀ e : G.edgeSet, s(N.src e, N.tgt e) = (e : Sym2 V)

/-- Characterization of `MatchesSimpleGraph` by matching unordered endpoint pairs. -/
theorem matchesSimpleGraph_iff {G : SimpleGraph V} {N : TensorNetwork R U V G.edgeSet} :
    MatchesSimpleGraph N ↔ ∀ e : G.edgeSet, s(N.src e, N.tgt e) = (e : Sym2 V) := by
  rfl

/-- The internal contracted edges of a vertex set `C` at stage `k` of contraction sequence `σ`:
those edges with `σ`-index `< k` that have at least one endpoint in `C`. -/
def internalContractedEdges (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet) (k : ℕ)
    (C : Set V) : Set G.edgeSet :=
  {e : G.edgeSet | (σ.symm e).val < k ∧ ∃ w ∈ C, w ∈ (e : Sym2 V)}

/-- The finset of edge assignments agreeing with `y` outside a subset `S` of edges. -/
private noncomputable def assignFinset [Fintype U] {E : Type*} [Fintype E] [DecidableEq E]
    (S : Set E) (y : E → U) : Finset (E → U) := by
  classical
  exact Finset.univ.filter fun x : E → U ↦ ∀ e : E, e ∉ S → x e = y e

private lemma mem_assignFinset [Fintype U] {E : Type*} [Fintype E] [DecidableEq E]
    {S : Set E} {y x : E → U} :
    x ∈ assignFinset S y ↔ ∀ e : E, e ∉ S → x e = y e := by
  classical
  simp [assignFinset]

/-- The merged component tensor associated with a cluster `C` after contracting the first `k`
edges of `σ`: sum over all assignments agreeing with `y` outside the internal contracted edges of
`C`, of the product of vertex tensors in `C`. -/
noncomputable def componentTensor [CommSemiring R] [Fintype U] [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableEq G.edgeSet] (N : TensorNetwork R U V G.edgeSet) {n : ℕ}
    (σ : Fin n ≃ G.edgeSet) (k : ℕ) (C : Set V) (y : G.edgeSet → U) : R := by
  classical
  exact ∑ x ∈ assignFinset (internalContractedEdges G σ k C) y, ∏ v ∈ C.toFinset, N.tensor v x

/-- At stage `0` (before any edge contraction), the component tensor of a singleton cluster `{v}`
is the original vertex tensor `N.tensor v y`. -/
theorem componentTensor_zero_singleton [CommSemiring R] [Fintype U] [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableEq G.edgeSet] (N : TensorNetwork R U V G.edgeSet) {n : ℕ}
    (σ : Fin n ≃ G.edgeSet) (v : V) (y : G.edgeSet → U) :
    componentTensor N σ 0 ({v} : Set V) y = N.tensor v y := by
  classical
  have hS : internalContractedEdges G σ 0 ({v} : Set V) = ∅ := by
    ext e
    simp [internalContractedEdges]
  have hass : assignFinset (internalContractedEdges G σ 0 ({v} : Set V)) y = {y} := by
    ext x
    rw [hS, mem_assignFinset, Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun e ↦ h e (Set.notMem_empty e), fun h e _ ↦ h ▸ rfl⟩
  unfold componentTensor
  rw [hass, Finset.sum_singleton]
  calc _ = ∏ w ∈ ({v} : Finset V), N.tensor w y :=
        Finset.prod_congr (by ext w; simp) fun _ _ ↦ rfl
    _ = N.tensor v y := Finset.prod_singleton _ _

/-- **Locality / Rank Theorem**: for any tensor network `N` on `G`, any contraction sequence `σ`,
and any stage `k ≤ n`, the component tensor `componentTensor N σ k C y` depends only on the
values of `y` on `openIncidentEdges (contractionStateAfter G σ k).remaining C`. In particular,
at step `i`, the merged tensor created by contracting `σ i` has rank at most `mergedDegree G σ i`
(`≤ contractionSeqComplexity G σ`). -/
theorem componentTensor_congr [CommSemiring R] [Fintype U] [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableEq G.edgeSet] {N : TensorNetwork R U V G.edgeSet}
    (hN : MatchesSimpleGraph N) {n : ℕ} (σ : Fin n ≃ G.edgeSet) {k : ℕ} (hk : k ≤ n) (C : Set V)
    {y₁ y₂ : G.edgeSet → U}
    (hagree : ∀ e ∈ openIncidentEdges (contractionStateAfter G σ k).remaining C, y₁ e = y₂ e) :
    componentTensor N σ k C y₁ = componentTensor N σ k C y₂ := by
  classical
  let S := internalContractedEdges G σ k C
  unfold componentTensor
  refine Finset.sum_nbij' (fun x e ↦ if e ∈ S then x e else y₂ e)
    (fun x e ↦ if e ∈ S then x e else y₁ e) ?_ ?_ ?_ ?_ ?_
  · intro x _
    rw [mem_assignFinset]
    intro e he
    change e ∉ S at he
    simp [he]
  · intro x _
    rw [mem_assignFinset]
    intro e he
    change e ∉ S at he
    simp [he]
  · intro x hx
    rw [mem_assignFinset] at hx
    funext e
    by_cases hS : e ∈ S
    · simp [hS]
    · simp [hS, hx e hS]
  · intro x hx
    rw [mem_assignFinset] at hx
    funext e
    by_cases hS : e ∈ S
    · simp [hS]
    · simp [hS, hx e hS]
  · intro x hx
    rw [mem_assignFinset] at hx
    refine Finset.prod_congr rfl fun v hv ↦ N.tensor_congr v _ _ fun e he ↦ ?_
    have hvC : v ∈ C := Set.mem_toFinset.mp hv
    have hve : v ∈ (e : Sym2 V) := by
      rw [← hN e, Sym2.mem_iff]
      exact he.imp Eq.symm Eq.symm
    by_cases hS : e ∈ S
    · simp [hS]
    · simp only [hS, ↓reduceIte]
      rw [hx e hS]
      apply hagree e
      rw [mem_openIncidentEdges, contractionStateAfter_remaining G σ hk]
      refine ⟨?_, v, hvC, hve⟩
      change k ≤ (σ.symm e).val
      by_contra hlt
      exact hS ⟨Nat.lt_of_not_ge hlt, v, hvC, hve⟩

/-- Specialization of `componentTensor_congr` to the merged vertex created at step `i`: its
merged tensor reads only the `mergedDegree G σ i` open edges in `mergedIncidentEdges G σ i`. -/
theorem componentTensor_mergedVertex_congr [CommSemiring R] [Fintype U] [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    {N : TensorNetwork R U V G.edgeSet} (hN : MatchesSimpleGraph N) {n : ℕ}
    (σ : Fin n ≃ G.edgeSet) (i : Fin n) {y₁ y₂ : G.edgeSet → U}
    (hagree : ∀ e ∈ mergedIncidentEdges G σ i, y₁ e = y₂ e) :
    componentTensor N σ (i.val + 1) (mergedVertex G σ i) y₁ =
      componentTensor N σ (i.val + 1) (mergedVertex G σ i) y₂ :=
  componentTensor_congr hN σ (Nat.succ_le_of_lt i.isLt) (mergedVertex G σ i)
    (by rwa [← mergedIncidentEdges_eq])

/-- In `prefixGraph G σ k`, distinct clusters cannot share any edge of index `< k`. -/
private lemma disjoint_internalContractedEdges_of_disjoint_clusters {G : SimpleGraph V} {n : ℕ}
    (σ : Fin n ≃ G.edgeSet) {k : ℕ} (hk : k ≤ n) {a b : V}
    (hdisj : Disjoint ((contractionStateAfter G σ k).cluster a)
      ((contractionStateAfter G σ k).cluster b)) :
    Disjoint (internalContractedEdges G σ k ((contractionStateAfter G σ k).cluster a))
      (internalContractedEdges G σ k ((contractionStateAfter G σ k).cluster b)) := by
  rw [Set.disjoint_left]
  rintro e ⟨hlt, u, hua, hue⟩ ⟨_, v, hvb, hve⟩
  simp_rw [contractionStateAfter_cluster G σ hk] at hdisj hua hvb
  have huv_reach : (prefixGraph G σ k).Reachable u v := by
    by_cases huv : u = v
    · exact huv ▸ Reachable.refl u
    · have heq : s(u, v) = (e : Sym2 V) := by
        rcases e with ⟨e', he'⟩
        induction e' with
        | h s t =>
          simp only [Sym2.mem_iff] at hue hve
          rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
          · exact (huv rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (huv rfl).elim
      have hadjG : G.Adj u v := G.mem_edgeSet.mp (heq ▸ e.2)
      have hsub : (⟨s(u, v), hadjG⟩ : G.edgeSet) = e := Subtype.ext heq
      exact (prefixGraph_adj.mpr ⟨hadjG, hsub ▸ hlt⟩).reachable
  exact Set.disjoint_left.mp hdisj (hua.trans huv_reach) hvb

/-- **Binary-Merge Step Recurrence**: when the endpoints `a, b` of `σ i` belong to disjoint
clusters `A` and `B` at step `i`, the merged component tensor at step `i + 1` is obtained by
multiplying the tensors of `A` and `B` and summing over the single contracted index `σ i`. -/
theorem componentTensor_step_disjoint [CommSemiring R] [Fintype U] [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableEq G.edgeSet] {N : TensorNetwork R U V G.edgeSet}
    (hN : MatchesSimpleGraph N) {n : ℕ} (σ : Fin n ≃ G.edgeSet) (i : Fin n) {a b : V}
    (hab : (σ i : Sym2 V) = s(a, b))
    (hdisj : Disjoint ((contractionStateAfter G σ i.val).cluster a)
      ((contractionStateAfter G σ i.val).cluster b)) (y : G.edgeSet → U) :
    componentTensor N σ (i.val + 1) (mergedVertex G σ i) y =
      ∑ u : U,
        componentTensor N σ i.val ((contractionStateAfter G σ i.val).cluster a)
          (Function.update y (σ i) u) *
        componentTensor N σ i.val ((contractionStateAfter G σ i.val).cluster b)
          (Function.update y (σ i) u) := by
  classical
  let A := (contractionStateAfter G σ i.val).cluster a
  let B := (contractionStateAfter G σ i.val).cluster b
  have hmv : mergedVertex G σ i = A ∪ B := by
    ext w
    rw [mergedVertex_eq, mem_mergedClusterOfEdge, hab]
    simp only [Sym2.mem_iff, Set.mem_union]
    exact ⟨fun ⟨u, hu, hw⟩ ↦ hu.elim
        (fun h ↦ Or.inl (by
          change w ∈ (contractionStateAfter G σ i.val).cluster a; rw [← h]; exact hw))
        (fun h ↦ Or.inr (by
          change w ∈ (contractionStateAfter G σ i.val).cluster b; rw [← h]; exact hw)),
      fun h ↦ h.elim (fun hw ↦ ⟨a, Or.inl rfl, hw⟩) (fun hw ↦ ⟨b, Or.inr rfl, hw⟩)⟩
  let SA := internalContractedEdges G σ i.val A
  let SB := internalContractedEdges G σ i.val B
  let SAB := internalContractedEdges G σ (i.val + 1) (mergedVertex G σ i)
  have haA : a ∈ A := by
    rw [show A = (contractionStateAfter G σ i.val).cluster a from rfl,
      contractionStateAfter_cluster G σ (Nat.le_of_lt i.isLt)]
    exact Reachable.refl a
  have hSAB_eq : SAB = insert (σ i) (SA ∪ SB) := by
    ext e
    simp only [SAB, SA, SB, internalContractedEdges, hmv, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_union]
    constructor
    · rintro ⟨hlt, w, hwA | hwB, hwe⟩
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
        · exact Or.inr (Or.inl ⟨hlt', w, hwA, hwe⟩)
        · exact Or.inl (σ.symm.injective (by simpa using Fin.ext heq))
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
        · exact Or.inr (Or.inr ⟨hlt', w, hwB, hwe⟩)
        · exact Or.inl (σ.symm.injective (by simpa using Fin.ext heq))
    · rintro (rfl | ⟨hlt, w, hwA, hwe⟩ | ⟨hlt, w, hwB, hwe⟩)
      · exact ⟨by simp, a, Or.inl haA, by rw [hab]; exact Sym2.mem_mk_left a b⟩
      · exact ⟨Nat.lt_succ_of_lt hlt, w, Or.inl hwA, hwe⟩
      · exact ⟨Nat.lt_succ_of_lt hlt, w, Or.inr hwB, hwe⟩
  have hdisjS : Disjoint SA SB :=
    disjoint_internalContractedEdges_of_disjoint_clusters σ (Nat.le_of_lt i.isLt) hdisj
  have hnotA : σ i ∉ SA := fun h ↦ by simpa using h.1
  have hnotB : σ i ∉ SB := fun h ↦ by simpa using h.1
  have hdisj_fin : Disjoint A.toFinset B.toFinset := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    exact Set.disjoint_left.mp hdisj (Set.mem_toFinset.mp hvA) (Set.mem_toFinset.mp hvB)
  have hfin : (mergedVertex G σ i).toFinset = A.toFinset ∪ B.toFinset := by
    ext v; simp [hmv]
  let T : Finset (Σ u : U, (G.edgeSet → U) × (G.edgeSet → U)) :=
    Finset.univ.sigma fun u ↦
      assignFinset SA (Function.update y (σ i) u) ×ˢ assignFinset SB (Function.update y (σ i) u)
  have hrhs :
      (∑ u : U,
        componentTensor N σ i.val A (Function.update y (σ i) u) *
        componentTensor N σ i.val B (Function.update y (σ i) u)) =
      ∑ p ∈ T, (∏ v ∈ A.toFinset, N.tensor v p.2.1) * (∏ v ∈ B.toFinset, N.tensor v p.2.2) := by
    unfold componentTensor
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hrhs]
  unfold componentTensor
  let fwd : (G.edgeSet → U) → Σ u : U, (G.edgeSet → U) × (G.edgeSet → U) := fun x ↦
    ⟨x (σ i),
     (fun e ↦ if e ∈ SA then x e else Function.update y (σ i) (x (σ i)) e,
      fun e ↦ if e ∈ SB then x e else Function.update y (σ i) (x (σ i)) e)⟩
  let bwd : (Σ u : U, (G.edgeSet → U) × (G.edgeSet → U)) → (G.edgeSet → U) := fun p e ↦
    if e = σ i then p.1
    else if e ∈ SA then p.2.1 e
    else if e ∈ SB then p.2.2 e
    else y e
  refine Finset.sum_nbij' (fun x ↦ fwd x) (fun p ↦ bwd p) ?_ ?_ ?_ ?_ ?_
  · intro x _
    simp only [T, fwd, Finset.mem_sigma, Finset.mem_univ, Finset.mem_product, true_and,
      mem_assignFinset]
    exact ⟨fun e he ↦ by simp [he], fun e he ↦ by simp [he]⟩
  · intro p _
    rw [mem_assignFinset]
    intro e he
    change e ∉ SAB at he
    have h1 : e ≠ σ i := fun h ↦ he (by rw [hSAB_eq, h]; exact Set.mem_insert _ _)
    have h2 : e ∉ SA := fun h ↦ he (by rw [hSAB_eq]; exact Set.mem_insert_of_mem _ (.inl h))
    have h3 : e ∉ SB := fun h ↦ he (by rw [hSAB_eq]; exact Set.mem_insert_of_mem _ (.inr h))
    simp [bwd, h1, h2, h3]
  · intro x hx
    rw [mem_assignFinset] at hx
    funext e
    by_cases h1 : e = σ i
    · subst h1; simp [bwd, fwd]
    · by_cases h2 : e ∈ SA
      · simp [bwd, fwd, h1, h2]
      · by_cases h3 : e ∈ SB
        · simp [bwd, fwd, h1, h2, h3]
        · have he : e ∉ SAB := by
            rw [hSAB_eq]
            rintro (rfl | hA | hB)
            · exact h1 rfl
            · exact h2 hA
            · exact h3 hB
          simp [bwd, h1, h2, h3, hx e he]
  · intro p hp
    simp only [T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_product, true_and,
      mem_assignFinset] at hp
    rcases p with ⟨u, xA, xB⟩
    have hA_eq : (fun e ↦ if e ∈ SA then bwd ⟨u, xA, xB⟩ e else
        Function.update y (σ i) (bwd ⟨u, xA, xB⟩ (σ i)) e) = xA := by
      funext e
      by_cases hA : e ∈ SA
      · have hne : e ≠ σ i := fun h ↦ hnotA (h ▸ hA)
        simp [bwd, hne, hA]
      · simp only [bwd, hA, ↓reduceIte]
        exact (hp.1 e hA).symm
    have hB_eq : (fun e ↦ if e ∈ SB then bwd ⟨u, xA, xB⟩ e else
        Function.update y (σ i) (bwd ⟨u, xA, xB⟩ (σ i)) e) = xB := by
      funext e
      by_cases hB : e ∈ SB
      · have hne : e ≠ σ i := fun h ↦ hnotB (h ▸ hB)
        have hna : e ∉ SA := Set.disjoint_right.mp hdisjS hB
        simp [bwd, hne, hna, hB]
      · simp only [bwd, hB, ↓reduceIte]
        exact (hp.2 e hB).symm
    have hu_eq : bwd ⟨u, xA, xB⟩ (σ i) = u := by simp [bwd]
    simp only [fwd]
    ext
    · exact hu_eq
    · exact heq_of_eq (Prod.ext hA_eq hB_eq)
  · intro x hx
    rw [mem_assignFinset] at hx
    rw [hfin, Finset.prod_union hdisj_fin]
    congr 1
    · refine Finset.prod_congr rfl fun v hv ↦ N.tensor_congr v _ _ fun e he ↦ ?_
      have hvA : v ∈ A := Set.mem_toFinset.mp hv
      have hve : v ∈ (e : Sym2 V) := by rw [← hN e, Sym2.mem_iff]; exact he.imp Eq.symm Eq.symm
      by_cases hA : e ∈ SA
      · simp [fwd, hA]
      · by_cases h1 : e = σ i
        · subst h1; simp [fwd, hnotA]
        · have hnotAB : e ∉ SAB := by
            rw [hSAB_eq]
            rintro (rfl | hA' | hB')
            · exact h1 rfl
            · exact hA hA'
            · exact hA ⟨hB'.1, v, hvA, hve⟩
          simp [fwd, hA, h1, hx e hnotAB]
    · refine Finset.prod_congr rfl fun v hv ↦ N.tensor_congr v _ _ fun e he ↦ ?_
      have hvB : v ∈ B := Set.mem_toFinset.mp hv
      have hve : v ∈ (e : Sym2 V) := by rw [← hN e, Sym2.mem_iff]; exact he.imp Eq.symm Eq.symm
      by_cases hB : e ∈ SB
      · simp [fwd, hB]
      · by_cases h1 : e = σ i
        · subst h1; simp [fwd, hnotB]
        · have hnotAB : e ∉ SAB := by
            rw [hSAB_eq]
            rintro (rfl | hA' | hB')
            · exact h1 rfl
            · exact hB ⟨hA'.1, v, hvB, hve⟩
            · exact hB hB'
          simp [fwd, hB, h1, hx e hnotAB]

/-- **Self-Loop Trace Recurrence**: when both endpoints `a, b` of `σ i` already belong to the
same cluster `A` at step `i`, contracting `σ i` sums (traces) the component tensor of `A` over
the index `σ i`. -/
theorem componentTensor_step_loop [CommSemiring R] [Fintype U] [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableEq G.edgeSet] {N : TensorNetwork R U V G.edgeSet}
    {n : ℕ} (σ : Fin n ≃ G.edgeSet) (i : Fin n) {a b : V} (hab : (σ i : Sym2 V) = s(a, b))
    (hsame : (contractionStateAfter G σ i.val).cluster a =
      (contractionStateAfter G σ i.val).cluster b) (y : G.edgeSet → U) :
    componentTensor N σ (i.val + 1) (mergedVertex G σ i) y =
      ∑ u : U,
        componentTensor N σ i.val ((contractionStateAfter G σ i.val).cluster a)
          (Function.update y (σ i) u) := by
  classical
  let A := (contractionStateAfter G σ i.val).cluster a
  have hmv : mergedVertex G σ i = A := by
    ext w
    rw [mergedVertex_eq, mem_mergedClusterOfEdge, hab]
    simp only [Sym2.mem_iff]
    exact ⟨fun ⟨u, hu, hw⟩ ↦ hu.elim
        (fun h ↦ by change w ∈ (contractionStateAfter G σ i.val).cluster a; rw [← h]; exact hw)
        (fun h ↦ by
          change w ∈ (contractionStateAfter G σ i.val).cluster a; rw [hsame, ← h]; exact hw),
      fun hw ↦ ⟨a, Or.inl rfl, hw⟩⟩
  let SA := internalContractedEdges G σ i.val A
  let SA' := internalContractedEdges G σ (i.val + 1) (mergedVertex G σ i)
  have haA : a ∈ A := by
    rw [show A = (contractionStateAfter G σ i.val).cluster a from rfl,
      contractionStateAfter_cluster G σ (Nat.le_of_lt i.isLt)]
    exact Reachable.refl a
  have hSA'_eq : SA' = insert (σ i) SA := by
    ext e
    simp only [SA', SA, internalContractedEdges, hmv, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨hlt, w, hwA, hwe⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
      · exact Or.inr ⟨hlt', w, hwA, hwe⟩
      · exact Or.inl (σ.symm.injective (by simpa using Fin.ext heq))
    · rintro (rfl | ⟨hlt, w, hwA, hwe⟩)
      · exact ⟨by simp, a, haA, by rw [hab]; exact Sym2.mem_mk_left a b⟩
      · exact ⟨Nat.lt_succ_of_lt hlt, w, hwA, hwe⟩
  have hnotA : σ i ∉ SA := fun h ↦ by simpa using h.1
  let T : Finset (Σ u : U, G.edgeSet → U) :=
    Finset.univ.sigma fun u ↦ assignFinset SA (Function.update y (σ i) u)
  have hrhs :
      (∑ u : U, componentTensor N σ i.val A (Function.update y (σ i) u)) =
      ∑ p ∈ T, ∏ v ∈ A.toFinset, N.tensor v p.2 := by
    unfold componentTensor
    rw [Finset.sum_sigma]
  rw [hrhs]
  unfold componentTensor
  refine Finset.sum_nbij' (fun x ↦ ⟨x (σ i), x⟩) (fun p ↦ p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_assignFinset] at hx
    simp only [T, Finset.mem_sigma, Finset.mem_univ, true_and, mem_assignFinset]
    intro e he
    by_cases h1 : e = σ i
    · subst h1; simp
    · have he' : e ∉ SA' := by
        rw [hSA'_eq]
        rintro (rfl | hA)
        · exact h1 rfl
        · exact he hA
      simp [h1, hx e he']
  · intro p hp
    simp only [T, Finset.mem_sigma, Finset.mem_univ, true_and, mem_assignFinset] at hp
    rw [mem_assignFinset]
    intro e he
    change e ∉ SA' at he
    have h1 : e ≠ σ i := fun h ↦ he (by rw [hSA'_eq, h]; exact Set.mem_insert _ _)
    have h2 : e ∉ SA := fun h ↦ he (by rw [hSA'_eq]; exact Set.mem_insert_of_mem _ h)
    simpa [h1] using hp e h2
  · intro _ _; rfl
  · intro p hp
    simp only [T, Finset.mem_sigma, Finset.mem_univ, true_and, mem_assignFinset] at hp
    rcases p with ⟨u, x⟩
    have hu : x (σ i) = u := by simpa using hp (σ i) hnotA
    ext
    · exact hu
    · rfl
  · intro x _
    rw [hmv]

/-- **Global Soundness of Sequential Contraction**: after contracting all `n` edges of `G` in
order `σ`, the product of the final component tensors over all connected components of `G` equals
the exact tensor-network contraction `N.contraction = ∑ x, ∏ v, N.tensor v x`. -/
theorem prod_componentTensor_eq_contraction [CommSemiring R] [Fintype U] [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [Fintype G.ConnectedComponent] {N : TensorNetwork R U V G.edgeSet} (hN : MatchesSimpleGraph N)
    {n : ℕ} (σ : Fin n ≃ G.edgeSet) (y : G.edgeSet → U) :
    (∏ c : G.ConnectedComponent, componentTensor N σ n c.supp y) = N.contraction := by
  classical
  have hS_eq (c : G.ConnectedComponent) :
      internalContractedEdges G σ n c.supp =
        {e : G.edgeSet | ∃ w ∈ c.supp, w ∈ (e : Sym2 V)} := by
    ext e
    simp only [internalContractedEdges, Set.mem_ofPred_eq, Fin.is_lt, true_and]
  let compOf : G.edgeSet → G.ConnectedComponent := fun e ↦ G.connectedComponentMk (N.src e)
  have hmem_S_iff (c : G.ConnectedComponent) (e : G.edgeSet) :
      e ∈ internalContractedEdges G σ n c.supp ↔ compOf e = c := by
    rw [hS_eq c]
    simp only [Set.mem_ofPred_eq, compOf, ConnectedComponent.mem_supp_iff]
    constructor
    · rintro ⟨w, hw, hwe⟩
      rw [← hN e, Sym2.mem_iff] at hwe
      rcases hwe with rfl | rfl
      · exact hw
      · have hadj : G.Adj (N.src e) (N.tgt e) := G.mem_edgeSet.mp (hN e ▸ e.2)
        exact (ConnectedComponent.sound hadj.reachable).trans hw
    · intro h
      exact ⟨N.src e, h, by rw [← hN e]; exact Sym2.mem_mk_left _ _⟩
  change (∏ c : G.ConnectedComponent, componentTensor N σ n c.supp y) =
    ∑ x : G.edgeSet → U, ∏ v : V, N.tensor v x
  unfold componentTensor
  rw [Finset.prod_sum]
  let fwd : (∀ c ∈ (Finset.univ : Finset G.ConnectedComponent), G.edgeSet → U) →
      (G.edgeSet → U) := fun g e ↦ g (compOf e) (Finset.mem_univ _) e
  let bwd : (G.edgeSet → U) →
      (∀ c ∈ (Finset.univ : Finset G.ConnectedComponent), G.edgeSet → U) :=
    fun x c _ e ↦ if e ∈ internalContractedEdges G σ n c.supp then x e else y e
  refine Finset.sum_nbij' (fun g ↦ fwd g) (fun x ↦ bwd x) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x _
    rw [Finset.mem_pi]
    intro c _
    rw [mem_assignFinset]
    intro e he
    simp [bwd, he]
  · intro g hg
    rw [Finset.mem_pi] at hg
    funext c hc e
    by_cases hS : e ∈ internalContractedEdges G σ n c.supp
    · have hcomp : compOf e = c := (hmem_S_iff c e).mp hS
      simp only [bwd, fwd, hS, ↓reduceIte]
      subst hcomp
      rfl
    · have hg_c := mem_assignFinset.mp (hg c hc) e hS
      simp [bwd, hS, hg_c]
  · intro x _
    funext e
    have heS : e ∈ internalContractedEdges G σ n (compOf e).supp :=
      (hmem_S_iff (compOf e) e).mpr rfl
    simp [fwd, bwd, heS]
  · intro g _
    have hfib :
        (∏ c : G.ConnectedComponent,
            ∏ v ∈ Finset.univ.filter (fun v : V ↦ G.connectedComponentMk v = c),
              N.tensor v (fwd g)) =
          ∏ v : V, N.tensor v (fwd g) :=
      Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := G.connectedComponentMk) (f := fun v ↦ N.tensor v (fwd g))
        (fun _ _ ↦ Finset.mem_univ _)
    rw [← hfib, ← Finset.prod_attach (s := (Finset.univ : Finset G.ConnectedComponent))
      (f := fun c ↦ ∏ v ∈ Finset.univ.filter (fun v : V ↦ G.connectedComponentMk v = c),
        N.tensor v (fwd g))]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    have hsupp_fin :
        c.1.supp.toFinset = Finset.univ.filter (fun v : V ↦ G.connectedComponentMk v = c.1) := by
      ext v
      simp [ConnectedComponent.mem_supp_iff]
    rw [hsupp_fin]
    refine Finset.prod_congr rfl fun v hv ↦ N.tensor_congr v _ _ fun e he ↦ ?_
    have hvc : G.connectedComponentMk v = c.1 := (Finset.mem_filter.mp hv).2
    have hve : v ∈ (e : Sym2 V) := by rw [← hN e, Sym2.mem_iff]; exact he.imp Eq.symm Eq.symm
    have heS : e ∈ internalContractedEdges G σ n c.1.supp := by
      rw [hS_eq c.1]
      exact ⟨v, hvc, hve⟩
    have hcomp : compOf e = c.1 := (hmem_S_iff c.1 e).mp heS
    simp only [fwd]
    cases c with
    | mk c0 hc0 =>
      dsimp only at hcomp ⊢
      subst hcomp
      rfl

/-- For any connected graph `G`, contracting all `n` edges in order `σ` merges the entire graph
into a single cluster containing every vertex, whose component tensor equals `N.contraction`. -/
theorem componentTensor_final_cluster_eq_contraction [CommSemiring R] [Fintype U] [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet] (hG : G.Connected)
    (N : TensorNetwork R U V G.edgeSet) {n : ℕ} (σ : Fin n ≃ G.edgeSet) (v₀ : V)
    (y : G.edgeSet → U) :
    componentTensor N σ n ((contractionStateAfter G σ n).cluster v₀) y = N.contraction := by
  classical
  have hpref : prefixGraph G σ n = G := by
    ext u v
    rw [prefixGraph_adj]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (σ.symm ⟨s(u, v), h⟩).isLt⟩⟩
  have hcl : (contractionStateAfter G σ n).cluster v₀ = Set.univ := by
    rw [contractionStateAfter_cluster G σ le_rfl, hpref]
    ext w
    simp [hG v₀ w]
  have hS : internalContractedEdges G σ n Set.univ = Set.univ := by
    ext e
    simp only [internalContractedEdges, Set.mem_ofPred_eq, Set.mem_univ, true_and, iff_true,
      Fin.is_lt]
    rcases e with ⟨e', _⟩
    induction e' with
    | h u v => exact ⟨u, Sym2.mem_mk_left u v⟩
  rw [hcl]
  unfold componentTensor
  rw [hS]
  have hass : assignFinset (Set.univ : Set G.edgeSet) y = Finset.univ := by
    ext x
    simp [mem_assignFinset]
  rw [hass, TensorNetwork.contraction]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext v
  simp

end TensorNetworkContraction

end Papers.arxiv_1807_04599
