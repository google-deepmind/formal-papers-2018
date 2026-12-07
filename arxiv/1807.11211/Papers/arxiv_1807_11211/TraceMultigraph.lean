module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Gyárfás,
   "The Turán number of Berge-K_4 in triple systems", arXiv:1807.11211 (v1, 2018),
   https://arxiv.org/abs/1807.11211v1. Source dedicated to the public domain under CC0 1.0
   Universal (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_1807_11211.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trace Multigraph, Surplus Decomposition, and Proposition 7 (`arXiv:1807.11211v1`)

Formalizes the trace multigraph $G_H(A)$, vertex links, surplus subgraphs, label partitions $Z_I$,
and Proposition 7 from Section 1 and Section 2 of András Gyárfás,
*The Turán number of Berge-$K_4$ in triple systems* (`arXiv:1807.11211v1`):

1. **Explicit $6$-triple Berge-$K_4$ constructor**: `containsBoundedBergeK4_of_six_triples`.
2. **Trace multigraph $G_H(A)$ and surplus calculus (`main.tex:144, 216–230`)**: `traceEdges`,
   `traceLoops`, `loopMult`, `tracePairEdges`, `edgeMult`, `edgeMultSym2`, `traceEdgeLabel`,
   `vertexLabelUnion` ($Z_I$), `traceSimpleGraph` ($G^*$), `surplusGraph` ($S$), `traceSurplus`
   ($s(G[Q])$), exact $3$-vertex deletion decomposition, exact degree-sum identity, and
   $|E(G^*[Q])| = |E(G[Q])| - s(G[Q])$.
3. **$K_4$-free trace simple graph and Proposition 7 (`main.tex:220–240`)**:
   `cliqueFree_four_traceSimpleGraph`, `card_traceSubEdges_le_traceBound_of_good`, and
   `exists_bad_surplusBlock_of_isBadTraceSet`.
-/

public section

namespace Papers.arxiv_1807_11211

open Finset
open TauCeti
open TauCeti.UniformHypergraph

/-! ### 1. Reusable $6$-triple constructor for `ContainsBoundedBergeK4` -/

/-- Construct `ContainsBoundedBergeK4 H bound` from $4$ pairwise-distinct core vertices
`u₀, u₁, u₂, u₃ : V` and $6$ pairwise-distinct triples `e₀₁, e₀₂, e₀₃, e₁₂, e₁₃, e₂₃ ∈ H.edges`
covering the $6$ pairs of `{u₀, u₁, u₂, u₃}` inside a vertex set `S` of size `#S ≤ bound`. -/
theorem containsBoundedBergeK4_of_six_triples {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {bound : ℕ}
    {u₀ u₁ u₂ u₃ : V} (hdistinct_v : [u₀, u₁, u₂, u₃].Nodup)
    {e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ : Finset V}
    (he_mem : e₀₁ ∈ H.edges ∧ e₀₂ ∈ H.edges ∧ e₀₃ ∈ H.edges ∧
      e₁₂ ∈ H.edges ∧ e₁₃ ∈ H.edges ∧ e₂₃ ∈ H.edges)
    (he_nodup : [e₀₁, e₀₂, e₀₃, e₁₂, e₁₃, e₂₃].Nodup)
    (hcov : (u₀ ∈ e₀₁ ∧ u₁ ∈ e₀₁) ∧ (u₀ ∈ e₀₂ ∧ u₂ ∈ e₀₂) ∧ (u₀ ∈ e₀₃ ∧ u₃ ∈ e₀₃) ∧
      (u₁ ∈ e₁₂ ∧ u₂ ∈ e₁₂) ∧ (u₁ ∈ e₁₃ ∧ u₃ ∈ e₁₃) ∧ (u₂ ∈ e₂₃ ∧ u₃ ∈ e₂₃))
    {S : Finset V} (hS_sub : e₀₁ ⊆ S ∧ e₀₂ ⊆ S ∧ e₀₃ ⊆ S ∧ e₁₂ ⊆ S ∧ e₁₃ ⊆ S ∧ e₂₃ ⊆ S)
    (hS_card : #S ≤ bound) :
    ContainsBoundedBergeK4 H bound := by
  rcases he_mem with ⟨hm01, hm02, hm03, hm12, hm13, hm23⟩
  rcases hcov with ⟨hc01, hc02, hc03, hc12, hc13, hc23⟩
  rcases hS_sub with ⟨hs01, hs02, hs03, hs12, hs13, hs23⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hdistinct_v he_nodup
  rcases hdistinct_v with ⟨⟨hu01, hu02, hu03⟩, ⟨hu12, hu13⟩, hu23, -⟩
  rcases he_nodup with ⟨⟨hn01_02, hn01_03, hn01_12, hn01_13, hn01_23⟩,
    ⟨hn02_03, hn02_12, hn02_13, hn02_23⟩,
    ⟨hn03_12, hn03_13, hn03_23⟩,
    ⟨hn12_13, hn12_23⟩, hn13_23, -⟩
  let vFn : Fin 4 → V := ![u₀, u₁, u₂, u₃]
  have hvInj : Function.Injective vFn := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [vFn]
  let pairIdx : Sym2 (Fin 4) → Fin 6 :=
    Sym2.lift ⟨fun i j ↦
      if i.1 + j.1 = 1 then 0
      else if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0) then 1
      else if (i.1 = 0 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 0) then 2
      else if (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) then 3
      else if (i.1 = 1 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 1) then 4
      else 5,
      by decide⟩
  let edgeVec : Fin 6 → {e : Finset V // e ∈ H.edges} :=
    ![⟨e₀₁, hm01⟩, ⟨e₀₂, hm02⟩, ⟨e₀₃, hm03⟩, ⟨e₁₂, hm12⟩, ⟨e₁₃, hm13⟩, ⟨e₂₃, hm23⟩]
  have hedgeVecInj : Function.Injective edgeVec := by
    intro a b hab
    have hval : (edgeVec a).1 = (edgeVec b).1 := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b <;> simp_all [edgeVec]
  have hpairIdx_raw : ∀ p₁ p₂ : Sym2 (Fin 4),
      ¬ p₁.IsDiag → ¬ p₂.IsDiag → pairIdx p₁ = pairIdx p₂ → p₁ = p₂ := by
    decide
  have hnot_diag : ∀ e : completeGraphFour.edgeSet, ¬ e.1.IsDiag := by
    rintro ⟨p, hp⟩
    refine Sym2.ind (fun i j hij ↦ ?_) p hp
    simpa [Sym2.mk_isDiag_iff] using completeGraphFour.mem_edgeSet.mp hij
  have hpairIdxInj : ∀ e₁ e₂ : completeGraphFour.edgeSet,
      pairIdx e₁.1 = pairIdx e₂.1 → e₁ = e₂ :=
    fun e₁ e₂ hEq ↦ Subtype.ext (hpairIdx_raw e₁.1 e₂.1 (hnot_diag e₁) (hnot_diag e₂) hEq)
  let b : BergeCopy completeGraphFour H :=
    { toVert := ⟨vFn, hvInj⟩
      toEdge := ⟨fun e ↦ edgeVec (pairIdx e.1),
        fun e₁ e₂ hEq ↦ hpairIdxInj e₁ e₂ (hedgeVecInj hEq)⟩
      mem_toEdge := by
        rintro ⟨p, hp⟩ w hw
        refine Sym2.ind (fun i j hij hw' ↦ ?_) p hp hw
        have hne : i ≠ j := completeGraphFour.mem_edgeSet.mp hij
        have hmem_pair : vFn i ∈ (edgeVec (pairIdx s(i, j))).1 ∧
            vFn j ∈ (edgeVec (pairIdx s(i, j))).1 := by
          fin_cases i <;> fin_cases j <;> dsimp only
          · exact absurd rfl hne
          · exact ⟨hc01.1, hc01.2⟩
          · exact ⟨hc02.1, hc02.2⟩
          · exact ⟨hc03.1, hc03.2⟩
          · exact ⟨hc01.2, hc01.1⟩
          · exact absurd rfl hne
          · exact ⟨hc12.1, hc12.2⟩
          · exact ⟨hc13.1, hc13.2⟩
          · exact ⟨hc02.2, hc02.1⟩
          · exact ⟨hc12.2, hc12.1⟩
          · exact absurd rfl hne
          · exact ⟨hc23.1, hc23.2⟩
          · exact ⟨hc03.2, hc03.1⟩
          · exact ⟨hc13.2, hc13.1⟩
          · exact ⟨hc23.2, hc23.1⟩
          · exact absurd rfl hne
        rcases Sym2.mem_iff.mp hw' with rfl | rfl
        · exact hmem_pair.1
        · exact hmem_pair.2 }
  refine ⟨b, ?_⟩
  have hbi_sub :
      (univ : Finset completeGraphFour.edgeSet).biUnion (fun e ↦ (b.toEdge e).1) ⊆ S := by
    intro v hv
    rcases mem_biUnion.mp hv with ⟨e, _, hve⟩
    have hidx : ∀ k : Fin 6, (edgeVec k).1 ⊆ S := by
      intro k
      fin_cases k
      · exact hs01
      · exact hs02
      · exact hs03
      · exact hs12
      · exact hs13
      · exact hs23
    exact hidx (pairIdx e.1) hve
  exact (card_le_card hbi_sub).trans hS_card

/-! ### 2. Trace multigraph $G_H(A)$ and surplus decomposition (`main.tex:144, 216–230`) -/

section TraceMultigraph

variable {V : Type*} [DecidableEq V]

/-- The finset of hyperedges of `H` contributing loops or non-loop edges to the trace multigraph
$G_H(A)$ (`main.tex:144`): triples meeting `A` in $1$ or $2$ vertices. -/
@[expose]
def traceEdges (H : UniformHypergraph 3 V) (A : Finset V) : Finset (Finset V) :=
  H.edges.filter (fun e ↦ 1 ≤ #(e ∩ A) ∧ #(e ∩ A) ≤ 2)

/-- Membership characterization for `traceEdges H A`. -/
@[simp]
theorem mem_traceEdges_iff {H : UniformHypergraph 3 V} {A e : Finset V} :
    e ∈ traceEdges H A ↔ e ∈ H.edges ∧ 1 ≤ #(e ∩ A) ∧ #(e ∩ A) ≤ 2 := by
  simp [traceEdges]

/-- Exact $3$-way partition of `H.edges` with respect to `A : Finset V`. -/
theorem card_edges_eq_induce_add_traceEdges [Fintype V]
    (H : UniformHypergraph 3 V) (A : Finset V) :
    #H.edges = #(H.induce A).edges + #(traceEdges H A) + #(H.induce (univ \ A)).edges := by
  have hpart1 : H.edges =
      H.edges.filter (· ⊆ A) ∪ H.edges.filter (fun e ↦ ¬ e ⊆ A) :=
    (filter_union_filter_not_eq (· ⊆ A) H.edges).symm
  have hdisj1 : Disjoint (H.edges.filter (· ⊆ A)) (H.edges.filter (fun e ↦ ¬ e ⊆ A)) :=
    disjoint_filter_filter_not H.edges H.edges (· ⊆ A)
  have hpart2 : H.edges.filter (fun e ↦ ¬ e ⊆ A) =
      traceEdges H A ∪ (H.induce (univ \ A)).edges := by
    ext e
    simp only [mem_filter, mem_union, mem_traceEdges_iff, mem_induce_edges_iff]
    constructor
    · rintro ⟨heH, hnsub⟩
      have he3 : #e = 3 := H.edge_card e heH
      have hinter_lt : #(e ∩ A) < 3 := by
        by_contra hge
        have heq_e : e ∩ A = e := eq_of_subset_of_card_le inter_subset_left (by omega)
        exact hnsub (heq_e ▸ inter_subset_right)
      by_cases h0 : #(e ∩ A) = 0
      · right
        refine ⟨heH, fun v hv ↦ mem_sdiff.mpr ⟨mem_univ v, fun hvA ↦ ?_⟩⟩
        have hpos : 0 < #(e ∩ A) := card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, hvA⟩⟩
        omega
      · left
        exact ⟨heH, by omega, by omega⟩
    · rintro (⟨heH, _, h2⟩ | ⟨heH, hsub_compl⟩)
      · refine ⟨heH, fun hsubA ↦ ?_⟩
        rw [inter_eq_left.mpr hsubA, H.edge_card e heH] at h2
        omega
      · refine ⟨heH, fun hsubA ↦ ?_⟩
        rcases card_pos.mp (by rw [H.edge_card e heH]; decide) with ⟨v, hv⟩
        exact (mem_sdiff.mp (hsub_compl hv)).2 (hsubA hv)
  have hdisj2 : Disjoint (traceEdges H A) (H.induce (univ \ A)).edges := by
    refine disjoint_left.mpr fun e he1 he2 ↦ ?_
    rcases mem_traceEdges_iff.mp he1 with ⟨_, h1, _⟩
    rcases mem_induce_edges_iff.mp he2 with ⟨_, hsub⟩
    rcases card_pos.mp (by omega : 0 < #(e ∩ A)) with ⟨v, hv⟩
    rcases mem_inter.mp hv with ⟨hve, hvA⟩
    exact (mem_sdiff.mp (hsub hve)).2 hvA
  have hindA : (H.induce A).edges = H.edges.filter (· ⊆ A) := edges_induce H A
  rw [hpart1, card_union_of_disjoint hdisj1, hpart2, card_union_of_disjoint hdisj2, hindA,
    add_assoc]

/-- When `A ∈ H.edges`, `#H.edges = 1 + #(traceEdges H A) + #(H.induce (univ \ A)).edges`. -/
theorem card_edges_eq_one_add_traceEdges_of_mem [Fintype V]
    {H : UniformHypergraph 3 V} {A : Finset V} (hA : A ∈ H.edges) :
    #H.edges = 1 + #(traceEdges H A) + #(H.induce (univ \ A)).edges := by
  have hind_eq : (H.induce A).edges = {A} := by
    ext e
    simp only [mem_induce_edges_iff, mem_singleton]
    refine ⟨fun ⟨heH, heA⟩ ↦ eq_of_subset_of_card_le heA
      (by rw [H.edge_card e heH, H.edge_card A hA]),
      by rintro rfl; exact ⟨hA, Subset.rfl⟩⟩
  rw [card_edges_eq_induce_add_traceEdges H A, hind_eq, card_singleton]

/-- The loops of $G_H(A)$ at `v`: triples `e ∈ H.edges` with `e \ A = {v}` (`main.tex:144`). -/
@[expose]
def traceLoops (H : UniformHypergraph 3 V) (A : Finset V) (v : V) : Finset (Finset V) :=
  (traceEdges H A).filter (fun e ↦ e \ A = {v})

/-- Loop multiplicity $\mu(v, v)$ at `v` in $G_H(A)$ (`main.tex:144`). -/
@[expose]
def loopMult (H : UniformHypergraph 3 V) (A : Finset V) (v : V) : ℕ :=
  #(traceLoops H A v)

/-- Definitional equation for `loopMult`. -/
theorem loopMult_def (H : UniformHypergraph 3 V) (A : Finset V) (v : V) :
    loopMult H A v = #(traceLoops H A v) := rfl

/-- The parallel non-loop edges of $G_H(A)$ between `u` and `w`: triples `e ∈ H.edges` with
`e \ A = {u, w}` (`main.tex:144`). -/
@[expose]
def tracePairEdges (H : UniformHypergraph 3 V) (A : Finset V) (u w : V) : Finset (Finset V) :=
  (traceEdges H A).filter (fun e ↦ e \ A = {u, w})

/-- Edge multiplicity $\mu(uw)$ between `u` and `w` in $G_H(A)$ (`main.tex:144`). -/
@[expose]
def edgeMult (H : UniformHypergraph 3 V) (A : Finset V) (u w : V) : ℕ :=
  #(tracePairEdges H A u w)

/-- Symmetry of `tracePairEdges`. -/
theorem tracePairEdges_comm (H : UniformHypergraph 3 V) (A : Finset V) (u w : V) :
    tracePairEdges H A u w = tracePairEdges H A w u := by
  simp only [tracePairEdges, pair_comm]

/-- Symmetry of `edgeMult`. -/
theorem edgeMult_comm (H : UniformHypergraph 3 V) (A : Finset V) (u w : V) :
    edgeMult H A u w = edgeMult H A w u := by
  rw [edgeMult, edgeMult, tracePairEdges_comm]

/-- Label $\ell(e) = e \cap A$ of a trace edge `e` (`main.tex:144, 191`). -/
@[expose]
def traceEdgeLabel (A e : Finset V) : Finset V := e ∩ A

/-- Definitional equation for `traceEdgeLabel`. -/
theorem traceEdgeLabel_def (A e : Finset V) : traceEdgeLabel A e = e ∩ A := rfl

/-- Union of labels of trace edges containing `v`, defining the partition $Z_I$ for $I \subseteq A$
(`main.tex:185`). -/
@[expose]
def vertexLabelUnion (H : UniformHypergraph 3 V) (A : Finset V) (v : V) : Finset V :=
  ((traceEdges H A).filter (v ∈ ·)).biUnion (traceEdgeLabel A)

/-- Definitional equation for `vertexLabelUnion`. -/
theorem vertexLabelUnion_def (H : UniformHypergraph 3 V) (A : Finset V) (v : V) :
    vertexLabelUnion H A v =
      ((traceEdges H A).filter (v ∈ ·)).biUnion (traceEdgeLabel A) := rfl

/-- Characterization of `e ∈ traceLoops H A v` for `v ∉ A`. -/
theorem mem_traceLoops_iff {H : UniformHypergraph 3 V} {A : Finset V} {v : V} (hv : v ∉ A)
    {e : Finset V} :
    e ∈ traceLoops H A v ↔ e ∈ H.edges ∧ v ∈ e ∧ #(e ∩ A) = 2 := by
  simp only [traceLoops, mem_filter, mem_traceEdges_iff]
  constructor
  · rintro ⟨⟨heH, _, _⟩, hsdiff⟩
    have hv_mem : v ∈ e \ A := hsdiff ▸ mem_singleton_self v
    have hc := card_sdiff_add_card_inter e A
    rw [hsdiff, card_singleton, H.edge_card e heH] at hc
    exact ⟨heH, (mem_sdiff.mp hv_mem).1, by omega⟩
  · rintro ⟨heH, hve, hc2⟩
    refine ⟨⟨heH, by omega, by omega⟩, ?_⟩
    have hc := card_sdiff_add_card_inter e A
    rw [hc2, H.edge_card e heH] at hc
    have hsub : ({v} : Finset V) ⊆ e \ A := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hve, hv⟩)
    exact (eq_of_subset_of_card_le hsub (by rw [card_singleton]; omega)).symm

/-- Characterization of `e ∈ tracePairEdges H A u w` for distinct `u ≠ w` outside `A`. -/
theorem mem_tracePairEdges_iff {H : UniformHypergraph 3 V} {A : Finset V} {u w : V}
    (hu : u ∉ A) (hw : w ∉ A) (huw : u ≠ w) {e : Finset V} :
    e ∈ tracePairEdges H A u w ↔ e ∈ H.edges ∧ u ∈ e ∧ w ∈ e ∧ #(e ∩ A) = 1 := by
  simp only [tracePairEdges, mem_filter, mem_traceEdges_iff]
  constructor
  · rintro ⟨⟨heH, _, _⟩, hsdiff⟩
    have hu_mem : u ∈ e \ A := by rw [hsdiff]; simp
    have hw_mem : w ∈ e \ A := by rw [hsdiff]; simp
    have hc := card_sdiff_add_card_inter e A
    rw [hsdiff, card_pair huw, H.edge_card e heH] at hc
    exact ⟨heH, (mem_sdiff.mp hu_mem).1, (mem_sdiff.mp hw_mem).1, by omega⟩
  · rintro ⟨heH, hue, hwe, hc1⟩
    refine ⟨⟨heH, by omega, by omega⟩, ?_⟩
    have hc := card_sdiff_add_card_inter e A
    rw [hc1, H.edge_card e heH] at hc
    have hsub : ({u, w} : Finset V) ⊆ e \ A := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_sdiff.mpr ⟨hue, hu⟩
      · rw [mem_singleton.mp hx']
        exact mem_sdiff.mpr ⟨hwe, hw⟩
    exact (eq_of_subset_of_card_le hsub (by rw [card_pair huw]; omega)).symm

/-- Distinct loops at `v ∉ A` have distinct $2$-element labels `e ∩ A`. -/
theorem traceEdgeLabel_injOn_traceLoops {H : UniformHypergraph 3 V} {A : Finset V} {v : V} :
    Set.InjOn (traceEdgeLabel A) (traceLoops H A v : Set (Finset V)) := by
  intro e₁ he₁ e₂ he₂ hEq
  have hs1 : e₁ \ A = {v} := (mem_filter.mp he₁).2
  have hs2 : e₂ \ A = {v} := (mem_filter.mp he₂).2
  rw [← sdiff_union_inter e₁ A, ← sdiff_union_inter e₂ A, hs1, hs2]
  exact congrArg ({v} ∪ ·) hEq

/-- Distinct parallel edges between `u, w ∉ A` have distinct singleton labels `e ∩ A`. -/
theorem traceEdgeLabel_injOn_tracePairEdges {H : UniformHypergraph 3 V} {A : Finset V}
    {u w : V} :
    Set.InjOn (traceEdgeLabel A) (tracePairEdges H A u w : Set (Finset V)) := by
  intro e₁ he₁ e₂ he₂ hEq
  have hs1 : e₁ \ A = {u, w} := (mem_filter.mp he₁).2
  have hs2 : e₂ \ A = {u, w} := (mem_filter.mp he₂).2
  rw [← sdiff_union_inter e₁ A, ← sdiff_union_inter e₂ A, hs1, hs2]
  exact congrArg ({u, w} ∪ ·) hEq

/-- Every pair multiplicity `edgeMult H A u w` (`u ≠ w` outside `A`) is at most `#A`. -/
theorem edgeMult_le_card {H : UniformHypergraph 3 V} {A : Finset V} {u w : V}
    (hu : u ∉ A) (hw : w ∉ A) (huw : u ≠ w) :
    edgeMult H A u w ≤ #A := by
  rw [edgeMult]
  have hinj : ∀ e₁ ∈ tracePairEdges H A u w, ∀ e₂ ∈ tracePairEdges H A u w,
      traceEdgeLabel A e₁ = traceEdgeLabel A e₂ → e₁ = e₂ :=
    fun e₁ h₁ e₂ h₂ hEq ↦ traceEdgeLabel_injOn_tracePairEdges h₁ h₂ hEq
  have hsub : (tracePairEdges H A u w).image (traceEdgeLabel A) ⊆ A.powersetCard 1 := by
    intro L hL
    rcases mem_image.mp hL with ⟨e, he, rfl⟩
    rcases (mem_tracePairEdges_iff hu hw huw).mp he with ⟨_, _, _, hc1⟩
    exact mem_powersetCard.mpr ⟨inter_subset_right, hc1⟩
  calc #(tracePairEdges H A u w)
      = #((tracePairEdges H A u w).image (traceEdgeLabel A)) := (card_image_of_injOn hinj).symm
    _ ≤ #(A.powersetCard 1) := card_le_card hsub
    _ = #A := by rw [card_powersetCard, Nat.choose_one_right]

/-- Exact vertex-degree sum over `A : Finset V` in terms of internal edges, loops (counted twice),
and non-loop trace edges. -/
theorem sum_degree_eq_three_mul_induce_add_loops_add_traceEdges [Fintype V]
    (H : UniformHypergraph 3 V) (A : Finset V) :
    ∑ a ∈ A, H.degree a =
      3 * #(H.induce A).edges + #(traceEdges H A) +
        ∑ u : {v : V // v ∉ A}, loopMult H A u.1 := by
  have hdeg_sum : ∑ a ∈ A, H.degree a = ∑ e ∈ H.edges, #(e ∩ A) := by
    have h1 : ∀ a ∈ A, H.degree a = ∑ e ∈ H.edges, if a ∈ e then 1 else 0 := fun a _ ↦ by
      rw [degree_def, incEdges_def, card_eq_sum_ones, sum_filter]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [← sum_filter, ← card_eq_sum_ones]
    congr 1
    ext x
    simp [mem_inter, and_comm]
  rw [hdeg_sum]
  have hpart1 : H.edges =
      (H.induce A).edges ∪ (traceEdges H A ∪ (H.induce (univ \ A)).edges) := by
    ext e
    simp only [mem_union, mem_induce_edges_iff, mem_traceEdges_iff]
    constructor
    · intro heH
      by_cases hsubA : e ⊆ A
      · exact Or.inl ⟨heH, hsubA⟩
      · right
        have he3 : #e = 3 := H.edge_card e heH
        have hlt3 : #(e ∩ A) < 3 := by
          by_contra hge
          have heq : e ∩ A = e := eq_of_subset_of_card_le inter_subset_left (by omega)
          exact hsubA (heq ▸ inter_subset_right)
        by_cases h0 : #(e ∩ A) = 0
        · right
          refine ⟨heH, fun v hv ↦ mem_sdiff.mpr ⟨mem_univ v, fun hvA ↦ ?_⟩⟩
          have : 0 < #(e ∩ A) := card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, hvA⟩⟩
          omega
        · exact Or.inl ⟨heH, by omega, by omega⟩
    · rintro (⟨heH, _⟩ | ⟨heH, _, _⟩ | ⟨heH, _⟩) <;> exact heH
  have hd1 : Disjoint (H.induce A).edges (traceEdges H A ∪ (H.induce (univ \ A)).edges) := by
    refine disjoint_left.mpr fun e heA hrest ↦ ?_
    rcases mem_induce_edges_iff.mp heA with ⟨heH, hsubA⟩
    rcases mem_union.mp hrest with heT | heC
    · rcases mem_traceEdges_iff.mp heT with ⟨_, _, hle2⟩
      rw [inter_eq_left.mpr hsubA, H.edge_card e heH] at hle2
      omega
    · rcases mem_induce_edges_iff.mp heC with ⟨_, hsubC⟩
      rcases card_pos.mp (by rw [H.edge_card e heH]; decide) with ⟨v, hv⟩
      exact (mem_sdiff.mp (hsubC hv)).2 (hsubA hv)
  have hd2 : Disjoint (traceEdges H A) (H.induce (univ \ A)).edges := by
    refine disjoint_left.mpr fun e heT heC ↦ ?_
    rcases mem_traceEdges_iff.mp heT with ⟨_, h1, _⟩
    rcases mem_induce_edges_iff.mp heC with ⟨_, hsubC⟩
    rcases card_pos.mp (by omega : 0 < #(e ∩ A)) with ⟨v, hv⟩
    rcases mem_inter.mp hv with ⟨hve, hvA⟩
    exact (mem_sdiff.mp (hsubC hve)).2 hvA
  rw [hpart1, sum_union hd1, sum_union hd2]
  have hsA : ∑ e ∈ (H.induce A).edges, #(e ∩ A) = 3 * #(H.induce A).edges := by
    have h3 : ∀ e ∈ (H.induce A).edges, #(e ∩ A) = 3 := fun e he ↦ by
      rcases mem_induce_edges_iff.mp he with ⟨heH, hsubA⟩
      rw [inter_eq_left.mpr hsubA, H.edge_card e heH]
    rw [sum_congr rfl h3, sum_const, smul_eq_mul, mul_comm]
  have hsC : ∑ e ∈ (H.induce (univ \ A)).edges, #(e ∩ A) = 0 := by
    refine sum_eq_zero fun e he ↦ card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_)
    rcases mem_inter.mp hv with ⟨hve, hvA⟩
    exact (mem_sdiff.mp ((mem_induce_edges_iff.mp he).2 hve)).2 hvA
  have hsT : ∑ e ∈ traceEdges H A, #(e ∩ A) =
      #(traceEdges H A) + ∑ u : {v : V // v ∉ A}, loopMult H A u.1 := by
    have hloops_eq : (univ : Finset {v : V // v ∉ A}).biUnion (fun u ↦ traceLoops H A u.1) =
        (traceEdges H A).filter (fun e ↦ #(e ∩ A) = 2) := by
      ext e
      simp only [mem_biUnion, mem_univ, true_and, traceLoops, mem_filter]
      constructor
      · rintro ⟨u, heT, hsdiff⟩
        rcases mem_traceEdges_iff.mp heT with ⟨heH, _, _⟩
        have hc := card_sdiff_add_card_inter e A
        rw [hsdiff, card_singleton, H.edge_card e heH] at hc
        exact ⟨heT, by omega⟩
      · rintro ⟨heT, hc2⟩
        rcases mem_traceEdges_iff.mp heT with ⟨heH, _, _⟩
        have hc := card_sdiff_add_card_inter e A
        rw [hc2, H.edge_card e heH] at hc
        rcases card_eq_one.mp (by omega : #(e \ A) = 1) with ⟨v, hv_eq⟩
        have hvA : v ∉ A := (mem_sdiff.mp (hv_eq ▸ mem_singleton_self v)).2
        exact ⟨⟨v, hvA⟩, heT, hv_eq⟩
    have hdisjL :
        ((univ : Finset {v : V // v ∉ A}) : Set {v : V // v ∉ A}).PairwiseDisjoint
          (fun u ↦ traceLoops H A u.1) := by
      intro u₁ _ u₂ _ hne
      refine disjoint_left.mpr fun e he1 he2 ↦ hne ?_
      have hs1 : e \ A = {u₁.1} := (mem_filter.mp he1).2
      have hs2 : e \ A = {u₂.1} := (mem_filter.mp he2).2
      exact Subtype.ext (singleton_injective (hs1.symm.trans hs2))
    have hLsum : ∑ u : {v : V // v ∉ A}, loopMult H A u.1 =
        #((traceEdges H A).filter (fun e ↦ #(e ∩ A) = 2)) := by
      rw [← hloops_eq, card_biUnion hdisjL]
      rfl
    rw [hLsum, card_eq_sum_ones (traceEdges H A), card_eq_sum_ones, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun e heT ↦ ?_
    rcases mem_traceEdges_iff.mp heT with ⟨_, h1, h2⟩
    by_cases hc2 : #(e ∩ A) = 2 <;> simp [hc2]; omega
  rw [hsA, hsC, hsT]
  omega

/-- The underlying simple graph $G^*$ of the trace multigraph $G_H(A)$ on `V \ A`
(`main.tex:216`). -/
@[expose]
def traceSimpleGraph (H : UniformHypergraph 3 V) (A : Finset V) :
    SimpleGraph {v : V // v ∉ A} where
  Adj u w := u ≠ w ∧ 1 ≤ edgeMult H A u.1 w.1
  symm := ⟨fun u w h ↦ ⟨h.1.symm, edgeMult_comm H A u.1 w.1 ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `traceSimpleGraph H A`. -/
local instance instDecidableRelTraceSimpleGraphAdj (H : UniformHypergraph 3 V) (A : Finset V) :
    DecidableRel (traceSimpleGraph H A).Adj :=
  fun u w ↦ inferInstanceAs (Decidable (u ≠ w ∧ 1 ≤ edgeMult H A u.1 w.1))

/-- Adjacency characterization for `traceSimpleGraph H A`. -/
@[simp]
theorem traceSimpleGraph_adj {H : UniformHypergraph 3 V} {A : Finset V}
    {u w : {v : V // v ∉ A}} :
    (traceSimpleGraph H A).Adj u w ↔ u ≠ w ∧ 1 ≤ edgeMult H A u.1 w.1 := Iff.rfl

/-- Explicit witness characterization of adjacency in `traceSimpleGraph H A`. -/
theorem traceSimpleGraph_adj_iff_exists {H : UniformHypergraph 3 V} {A : Finset V}
    {u w : {v : V // v ∉ A}} :
    (traceSimpleGraph H A).Adj u w ↔
      u ≠ w ∧ ∃ e ∈ H.edges, u.1 ∈ e ∧ w.1 ∈ e ∧ #(e ∩ A) = 1 := by
  rw [traceSimpleGraph_adj, edgeMult, Nat.one_le_iff_ne_zero, card_ne_zero]
  refine and_congr_right fun huw ↦ ?_
  have hval : u.1 ≠ w.1 := fun h ↦ huw (Subtype.ext h)
  simp only [Finset.Nonempty, mem_tracePairEdges_iff u.2 w.2 hval]

/-- The surplus multiedge graph on `V \ A`, whose connected components are the blocks of the
surplus subgraph $S$ (`main.tex:220–225`). -/
@[expose]
def surplusGraph (H : UniformHypergraph 3 V) (A : Finset V) :
    SimpleGraph {v : V // v ∉ A} where
  Adj u w := u ≠ w ∧ 2 ≤ edgeMult H A u.1 w.1
  symm := ⟨fun u w h ↦ ⟨h.1.symm, edgeMult_comm H A u.1 w.1 ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `surplusGraph H A`. -/
local instance instDecidableRelSurplusGraphAdj (H : UniformHypergraph 3 V) (A : Finset V) :
    DecidableRel (surplusGraph H A).Adj :=
  fun u w ↦ inferInstanceAs (Decidable (u ≠ w ∧ 2 ≤ edgeMult H A u.1 w.1))

/-- Adjacency characterization for `surplusGraph H A`. -/
@[simp]
theorem surplusGraph_adj {H : UniformHypergraph 3 V} {A : Finset V}
    {u w : {v : V // v ∉ A}} :
    (surplusGraph H A).Adj u w ↔ u ≠ w ∧ 2 ≤ edgeMult H A u.1 w.1 := Iff.rfl

/-- Every edge of `surplusGraph H A` is an edge of `traceSimpleGraph H A`. -/
theorem surplusGraph_le_traceSimpleGraph (H : UniformHypergraph 3 V) (A : Finset V) :
    surplusGraph H A ≤ traceSimpleGraph H A :=
  fun _ _ ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩

/-- Unordered-pair multiplicity lift on `{v : V // v ∉ A}` (`0` on diagonals). -/
@[expose]
def edgeMultSym2 (H : UniformHypergraph 3 V) (A : Finset V) :
    Sym2 {v : V // v ∉ A} → ℕ :=
  Sym2.lift ⟨fun u w ↦ if u = w then 0 else edgeMult H A u.1 w.1,
    fun u w ↦ by
      by_cases h : u = w
      · subst h; rfl
      · have h' : w ≠ u := Ne.symm h
        simp [h, h', edgeMult_comm]⟩

@[simp]
theorem edgeMultSym2_mk (H : UniformHypergraph 3 V) (A : Finset V)
    (u w : {v : V // v ∉ A}) :
    edgeMultSym2 H A s(u, w) = if u = w then 0 else edgeMult H A u.1 w.1 := rfl

/-- The trace edges of $G_H(A)$ induced on a vertex subset `Q ⊆ V \ A`. -/
@[expose]
def traceSubEdges (H : UniformHypergraph 3 V) (A : Finset V)
    (Q : Finset {v : V // v ∉ A}) : Finset (Finset V) :=
  (traceEdges H A).filter (fun e ↦ e \ A ⊆ Q.image Subtype.val)

/-- On the full trace vertex set `univ`, `traceSubEdges H A univ = traceEdges H A`. -/
@[simp]
theorem traceSubEdges_univ [Fintype V] (H : UniformHypergraph 3 V) (A : Finset V) :
    traceSubEdges H A univ = traceEdges H A := by
  rw [traceSubEdges, filter_true_of_mem]
  intro e _ v hv
  rcases mem_sdiff.mp hv with ⟨_, hvA⟩
  exact mem_image.mpr ⟨⟨v, hvA⟩, mem_univ _, rfl⟩

/-- The simple edges of $G^*[Q]$ represented as non-diagonal elements of `Q.sym2`. -/
@[expose]
def traceSimpleSubEdges (H : UniformHypergraph 3 V) (A : Finset V)
    (Q : Finset {v : V // v ∉ A}) : Finset (Sym2 {v : V // v ∉ A}) :=
  (Q.sym2.filter (fun p ↦ ¬ p.IsDiag)).filter (fun p ↦ 1 ≤ edgeMultSym2 H A p)

/-- Definitional equation for `traceSimpleSubEdges`. -/
theorem traceSimpleSubEdges_def (H : UniformHypergraph 3 V) (A : Finset V)
    (Q : Finset {v : V // v ∉ A}) :
    traceSimpleSubEdges H A Q =
      (Q.sym2.filter (fun p ↦ ¬ p.IsDiag)).filter (fun p ↦ 1 ≤ edgeMultSym2 H A p) := rfl

/-- The surplus $s(G[Q]) = \sum_{v \in Q} \mu(v, v) + \sum_{e \in E(G^*[Q])} (\mu(e) - 1)$
(`main.tex:217`). -/
@[expose]
def traceSurplus (H : UniformHypergraph 3 V) (A : Finset V)
    (Q : Finset {v : V // v ∉ A}) : ℕ :=
  ∑ u ∈ Q, loopMult H A u.1 +
    ∑ p ∈ Q.sym2.filter (fun p ↦ ¬ p.IsDiag), (edgeMultSym2 H A p - 1)

/-- Definitional equation for `traceSurplus`. -/
theorem traceSurplus_def (H : UniformHypergraph 3 V) (A : Finset V)
    (Q : Finset {v : V // v ∉ A}) :
    traceSurplus H A Q =
      ∑ u ∈ Q, loopMult H A u.1 +
        ∑ p ∈ Q.sym2.filter (fun p ↦ ¬ p.IsDiag), (edgeMultSym2 H A p - 1) := rfl

/-- `Q` is a **bad** vertex subset (block or component) if `traceSurplus H A Q > #Q`, and **good**
if `traceSurplus H A Q ≤ #Q` (`main.tex:222–230`). -/
@[expose]
def IsBadTraceSet (H : UniformHypergraph 3 V) (A : Finset V)
    (Q : Finset {v : V // v ∉ A}) : Prop :=
  #Q < traceSurplus H A Q

/-- Definitional characterization of `IsBadTraceSet`. -/
theorem isBadTraceSet_iff (H : UniformHypergraph 3 V) (A : Finset V)
    (Q : Finset {v : V // v ∉ A}) :
    IsBadTraceSet H A Q ↔ #Q < traceSurplus H A Q := Iff.rfl

/-- Exact cardinality decomposition $|E(G[Q])| = |E(G^*[Q])| + s(G[Q])$ (`main.tex:216–217`). -/
theorem card_traceSubEdges_eq_simple_add_surplus (H : UniformHypergraph 3 V) (A : Finset V)
    (Q : Finset {v : V // v ∉ A}) :
    #(traceSubEdges H A Q) = #(traceSimpleSubEdges H A Q) + traceSurplus H A Q := by
  set Lset := (traceSubEdges H A Q).filter (fun e ↦ #(e \ A) = 1)
  set NLset := (traceSubEdges H A Q).filter (fun e ↦ #(e \ A) ≠ 1)
  have hpart : traceSubEdges H A Q = Lset ∪ NLset :=
    (filter_union_filter_not_eq (fun e ↦ #(e \ A) = 1) (traceSubEdges H A Q)).symm
  have hdisj : Disjoint Lset NLset :=
    disjoint_filter_filter_not _ _ (fun e ↦ #(e \ A) = 1)
  have hL_eq : Lset = Q.biUnion (fun u ↦ traceLoops H A u.1) := by
    ext e
    simp only [Lset, traceSubEdges, traceLoops, mem_filter, mem_biUnion]
    constructor
    · rintro ⟨⟨heT, hsubQ⟩, hc1⟩
      rcases card_eq_one.mp hc1 with ⟨v, hv_eq⟩
      have hvQ : v ∈ Q.image Subtype.val := hsubQ (hv_eq ▸ mem_singleton_self v)
      rcases mem_image.mp hvQ with ⟨u, huQ, rfl⟩
      exact ⟨u, huQ, heT, hv_eq⟩
    · rintro ⟨u, huQ, heT, hv_eq⟩
      refine ⟨⟨heT, ?_⟩, by rw [hv_eq, card_singleton]⟩
      rw [hv_eq, singleton_subset_iff]
      exact mem_image.mpr ⟨u, huQ, rfl⟩
  have hL_disj : (Q : Set {v : V // v ∉ A}).PairwiseDisjoint (fun u ↦ traceLoops H A u.1) := by
    intro u₁ _ u₂ _ hne
    refine disjoint_left.mpr fun e he1 he2 ↦ hne ?_
    have hs1 : e \ A = {u₁.1} := (mem_filter.mp he1).2
    have hs2 : e \ A = {u₂.1} := (mem_filter.mp he2).2
    exact Subtype.ext (singleton_injective (hs1.symm.trans hs2))
  have hL_card : #Lset = ∑ u ∈ Q, loopMult H A u.1 := by
    rw [hL_eq, card_biUnion hL_disj]
    rfl
  set Pset := Q.sym2.filter (fun p ↦ ¬ p.IsDiag)
  let pairEdgesSym2 : Sym2 {v : V // v ∉ A} → Finset (Finset V) :=
    Sym2.lift ⟨fun u w ↦ if u = w then ∅ else tracePairEdges H A u.1 w.1,
      fun u w ↦ by
        by_cases h : u = w
        · subst h; rfl
        · have h' : w ≠ u := Ne.symm h
          simp [h, h', tracePairEdges_comm]⟩
  have hNL_eq : NLset = Pset.biUnion pairEdgesSym2 := by
    ext e
    simp only [NLset, Pset, traceSubEdges, mem_filter, mem_sym2_iff, mem_biUnion]
    constructor
    · rintro ⟨⟨heT, hsubQ⟩, hne1⟩
      rcases mem_traceEdges_iff.mp heT with ⟨heH, h1, h2⟩
      have hc_sum := card_sdiff_add_card_inter e A
      rw [H.edge_card e heH] at hc_sum
      have hc2 : #(e \ A) = 2 := by omega
      rcases card_eq_two.mp hc2 with ⟨x, y, hxy, hsdiff⟩
      have hxQ : x ∈ Q.image Subtype.val := by apply hsubQ; rw [hsdiff]; simp
      have hyQ : y ∈ Q.image Subtype.val := by apply hsubQ; rw [hsdiff]; simp
      rcases mem_image.mp hxQ with ⟨u, huQ, rfl⟩
      rcases mem_image.mp hyQ with ⟨w, hwQ, rfl⟩
      have huw : u ≠ w := fun h ↦ hxy (congrArg Subtype.val h)
      refine ⟨s(u, w), ⟨?_, by simp [huw]⟩, ?_⟩
      · intro z hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
      · simp [pairEdgesSym2, huw, tracePairEdges, heT, hsdiff]
    · rintro ⟨p, ⟨hpQ, hndiag⟩, hep⟩
      refine Sym2.ind (fun u w hpQ' hndiag' hep' ↦ ?_) p hpQ hndiag hep
      have huw : u ≠ w := by simpa using hndiag'
      simp only [pairEdgesSym2, Sym2.lift_mk, huw, ↓reduceIte, tracePairEdges, mem_filter] at hep'
      rcases hep' with ⟨heT, hsdiff⟩
      have huQ : u ∈ Q := hpQ' u (Sym2.mem_mk_left u w)
      have hwQ : w ∈ Q := hpQ' w (Sym2.mem_mk_right u w)
      have hval : u.1 ≠ w.1 := fun h ↦ huw (Subtype.ext h)
      refine ⟨⟨heT, ?_⟩, by rw [hsdiff, card_pair hval]; decide⟩
      rw [hsdiff]
      intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_image.mpr ⟨u, huQ, rfl⟩
      · rw [mem_singleton.mp hz']
        exact mem_image.mpr ⟨w, hwQ, rfl⟩
  have hNL_disj : (Pset : Set (Sym2 {v : V // v ∉ A})).PairwiseDisjoint pairEdgesSym2 := by
    intro p₁ hp₁ p₂ hp₂ hpne
    refine disjoint_left.mpr fun e he1 he2 ↦ hpne ?_
    refine Sym2.ind (fun u₁ w₁ h₁ e₁' ↦
      Sym2.ind (fun u₂ w₂ h₂ e₂' ↦ ?_) p₂ hp₂ he2) p₁ hp₁ he1
    have hne1 : u₁ ≠ w₁ := by simpa using (mem_filter.mp h₁).2
    have hne2 : u₂ ≠ w₂ := by simpa using (mem_filter.mp h₂).2
    simp only [pairEdgesSym2, Sym2.lift_mk, hne1, hne2, ↓reduceIte, tracePairEdges,
      mem_filter] at e₁' e₂'
    have hpair : ({u₁.1, w₁.1} : Finset V) = {u₂.1, w₂.1} := e₁'.2.symm.trans e₂'.2
    have hu1_mem : u₁.1 ∈ ({u₂.1, w₂.1} : Finset V) := by rw [← hpair]; simp
    have hw1_mem : w₁.1 ∈ ({u₂.1, w₂.1} : Finset V) := by rw [← hpair]; simp
    rcases mem_insert.mp hu1_mem with hu12 | hu12 <;>
      rcases mem_insert.mp hw1_mem with hw12 | hw12
    · exact absurd (Subtype.ext (hu12.trans hw12.symm)) hne1
    · rw [Subtype.ext hu12, Subtype.ext (mem_singleton.mp hw12)]
    · rw [Subtype.ext (mem_singleton.mp hu12), Subtype.ext hw12, Sym2.eq_swap]
    · exact absurd (Subtype.ext ((mem_singleton.mp hu12).trans (mem_singleton.mp hw12).symm)) hne1
  have hNL_card : #NLset = ∑ p ∈ Pset, edgeMultSym2 H A p := by
    rw [hNL_eq, card_biUnion hNL_disj]
    refine sum_congr rfl fun p hp ↦ ?_
    refine Sym2.ind (fun u w hp' ↦ ?_) p hp
    have huw : u ≠ w := by simpa using (mem_filter.mp hp').2
    simp [pairEdgesSym2, huw, edgeMult]
  have hsplit_sum :
      ∑ p ∈ Pset, edgeMultSym2 H A p =
        #(traceSimpleSubEdges H A Q) + ∑ p ∈ Pset, (edgeMultSym2 H A p - 1) := by
    have hts : #(traceSimpleSubEdges H A Q) =
        ∑ p ∈ Pset, if 1 ≤ edgeMultSym2 H A p then 1 else 0 := by
      change #(Pset.filter (fun p ↦ 1 ≤ edgeMultSym2 H A p)) = _
      rw [card_eq_sum_ones, sum_filter]
    rw [hts, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : 1 ≤ edgeMultSym2 H A p <;> simp [h1]; omega
  have hsurp_def : traceSurplus H A Q =
      (∑ u ∈ Q, loopMult H A u.1) + ∑ p ∈ Pset, (edgeMultSym2 H A p - 1) := rfl
  rw [hpart, card_union_of_disjoint hdisj, hL_card, hNL_card, hsplit_sum, hsurp_def]
  omega

/-- Cardinality of `traceSimpleSubEdges H A Q` equals
`#((traceSimpleGraph H A).induce Q).edgeFinset`. -/
theorem card_traceSimpleSubEdges_eq_card_edgeFinset_induce
    (H : UniformHypergraph 3 V) (A : Finset V) (Q : Finset {v : V // v ∉ A}) :
    #(traceSimpleSubEdges H A Q) =
      #((traceSimpleGraph H A).induce (Q : Set {v : V // v ∉ A})).edgeFinset := by
  classical
  let G_Q := (traceSimpleGraph H A).induce (Q : Set {v : V // v ∉ A})
  symm
  refine card_bij (fun p _ ↦ Sym2.map Subtype.val p) ?_ ?_ ?_
  · intro p hp
    refine Sym2.ind (fun u w hp' ↦ ?_) p hp
    have hadj : G_Q.Adj u w := G_Q.mem_edgeFinset.mp hp'
    rcases hadj with ⟨huw_val, hmult⟩
    have huw : u.1 ≠ w.1 := huw_val
    simp only [Sym2.map_mk, traceSimpleSubEdges, mem_filter, mem_sym2_iff,
      Sym2.mk_isDiag_iff, edgeMultSym2_mk, huw, ↓reduceIte, not_false_eq_true, and_true]
    refine ⟨?_, hmult⟩
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact u.2
    · exact w.2
  · intro p₁ _ p₂ _ hEq
    exact Sym2.map.injective Subtype.val_injective hEq
  · intro p hp
    refine Sym2.ind (fun u w hp' ↦ ?_) p hp
    simp only [traceSimpleSubEdges, mem_filter, mem_sym2_iff, Sym2.mk_isDiag_iff] at hp'
    rcases hp' with ⟨⟨huwQ, huw⟩, hmult⟩
    simp only [edgeMultSym2_mk, huw, ↓reduceIte] at hmult
    let u' : ↥(Q : Set {v : V // v ∉ A}) := ⟨u, huwQ u (Sym2.mem_mk_left u w)⟩
    let w' : ↥(Q : Set {v : V // v ∉ A}) := ⟨w, huwQ w (Sym2.mem_mk_right u w)⟩
    refine ⟨s(u', w'), G_Q.mem_edgeFinset.mpr ⟨huw, hmult⟩, rfl⟩

/-- Additivity of `traceSurplus` across disjoint subsets with no crossing multiedges. -/
theorem traceSurplus_union_of_no_cross_multiedge (H : UniformHypergraph 3 V) (A : Finset V)
    {Q₁ Q₂ : Finset {v : V // v ∉ A}} (hdisj : Disjoint Q₁ Q₂)
    (hcross : ∀ u ∈ Q₁, ∀ w ∈ Q₂, ¬ (surplusGraph H A).Adj u w) :
    traceSurplus H A (Q₁ ∪ Q₂) = traceSurplus H A Q₁ + traceSurplus H A Q₂ := by
  set P12 := (Q₁ ∪ Q₂).sym2.filter (fun p ↦ ¬ p.IsDiag)
  set P1 := Q₁.sym2.filter (fun p ↦ ¬ p.IsDiag)
  set P2 := Q₂.sym2.filter (fun p ↦ ¬ p.IsDiag)
  have hPdisj : Disjoint P1 P2 := by
    refine disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    refine Sym2.ind (fun u _ h1 h2 ↦ ?_) p hp1 hp2
    have hu1 : u ∈ Q₁ := (mem_sym2_iff.mp (mem_filter.mp h1).1) u (Sym2.mem_mk_left u _)
    have hu2 : u ∈ Q₂ := (mem_sym2_iff.mp (mem_filter.mp h2).1) u (Sym2.mem_mk_left u _)
    exact Finset.disjoint_left.mp hdisj hu1 hu2
  have hPsub : P1 ∪ P2 ⊆ P12 := by
    intro p hp
    rcases mem_union.mp hp with hp1 | hp2
    · exact mem_filter.mpr
        ⟨mem_sym2_iff.mpr fun z hz ↦ mem_union_left _
          ((mem_sym2_iff.mp (mem_filter.mp hp1).1) z hz),
         (mem_filter.mp hp1).2⟩
    · exact mem_filter.mpr
        ⟨mem_sym2_iff.mpr fun z hz ↦ mem_union_right _
          ((mem_sym2_iff.mp (mem_filter.mp hp2).1) z hz),
         (mem_filter.mp hp2).2⟩
  have hzero_outside : ∀ p ∈ P12 \ (P1 ∪ P2), edgeMultSym2 H A p - 1 = 0 := by
    intro p hp
    rcases mem_sdiff.mp hp with ⟨hp12, hnot⟩
    refine Sym2.ind (fun u w h12 hn ↦ ?_) p hp12 hnot
    have huw : u ≠ w := by simpa using (mem_filter.mp h12).2
    have hmem12 := mem_sym2_iff.mp (mem_filter.mp h12).1
    rcases mem_union.mp (hmem12 u (Sym2.mem_mk_left u w)) with hu1 | hu2 <;>
      rcases mem_union.mp (hmem12 w (Sym2.mem_mk_right u w)) with hw1 | hw2
    · exfalso
      apply hn
      refine mem_union_left _ (mem_filter.mpr ⟨mem_sym2_iff.mpr ?_, by simp [huw]⟩)
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    · have hna : ¬ (u ≠ w ∧ 2 ≤ edgeMult H A u.1 w.1) := hcross u hu1 w hw2
      have hlt : edgeMult H A u.1 w.1 < 2 := not_le.mp fun h2 ↦ hna ⟨huw, h2⟩
      simp only [edgeMultSym2_mk, huw, ↓reduceIte]
      omega
    · have hna : ¬ (w ≠ u ∧ 2 ≤ edgeMult H A w.1 u.1) := hcross w hw1 u hu2
      have hlt : edgeMult H A w.1 u.1 < 2 := not_le.mp fun h2 ↦ hna ⟨Ne.symm huw, h2⟩
      simp only [edgeMultSym2_mk, huw, ↓reduceIte, edgeMult_comm H A u.1 w.1]
      omega
    · exfalso
      apply hn
      refine mem_union_right _ (mem_filter.mpr ⟨mem_sym2_iff.mpr ?_, by simp [huw]⟩)
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
  have hsumP : ∑ p ∈ P12, (edgeMultSym2 H A p - 1) =
      ∑ p ∈ P1, (edgeMultSym2 H A p - 1) + ∑ p ∈ P2, (edgeMultSym2 H A p - 1) := by
    rw [← union_sdiff_of_subset hPsub,
      sum_union disjoint_sdiff_self_right, sum_eq_zero hzero_outside, add_zero,
      sum_union hPdisj]
  have hs12 : traceSurplus H A (Q₁ ∪ Q₂) =
      (∑ u ∈ Q₁ ∪ Q₂, loopMult H A u.1) + ∑ p ∈ P12, (edgeMultSym2 H A p - 1) := rfl
  have hs1 : traceSurplus H A Q₁ =
      (∑ u ∈ Q₁, loopMult H A u.1) + ∑ p ∈ P1, (edgeMultSym2 H A p - 1) := rfl
  have hs2 : traceSurplus H A Q₂ =
      (∑ u ∈ Q₂, loopMult H A u.1) + ∑ p ∈ P2, (edgeMultSym2 H A p - 1) := rfl
  rw [hs12, hs1, hs2, sum_union hdisj, hsumP]
  omega

/-- Additivity of `traceSubEdges` across disjoint subsets with no crossing edges in $G^*$. -/
theorem card_traceSubEdges_union_of_no_cross_edge (H : UniformHypergraph 3 V) (A : Finset V)
    {Q₁ Q₂ : Finset {v : V // v ∉ A}} (hdisj : Disjoint Q₁ Q₂)
    (hcross : ∀ u ∈ Q₁, ∀ w ∈ Q₂, ¬ (traceSimpleGraph H A).Adj u w) :
    #(traceSubEdges H A (Q₁ ∪ Q₂)) = #(traceSubEdges H A Q₁) + #(traceSubEdges H A Q₂) := by
  have hdisj_edges : Disjoint (traceSubEdges H A Q₁) (traceSubEdges H A Q₂) := by
    refine disjoint_left.mpr fun e he1 he2 ↦ ?_
    rcases mem_filter.mp he1 with ⟨heT, hsub1⟩
    rcases mem_filter.mp he2 with ⟨_, hsub2⟩
    rcases mem_traceEdges_iff.mp heT with ⟨heH, _, h2⟩
    have hc := card_sdiff_add_card_inter e A
    rw [H.edge_card e heH] at hc
    rcases card_pos.mp (by omega : 0 < #(e \ A)) with ⟨v, hv⟩
    rcases mem_image.mp (hsub1 hv) with ⟨u₁, hu₁, hval1⟩
    rcases mem_image.mp (hsub2 hv) with ⟨u₂, hu₂, hval2⟩
    have heq : u₁ = u₂ := Subtype.ext (hval1.trans hval2.symm)
    exact Finset.disjoint_left.mp hdisj hu₁ (heq ▸ hu₂)
  have hunion : traceSubEdges H A (Q₁ ∪ Q₂) = traceSubEdges H A Q₁ ∪ traceSubEdges H A Q₂ := by
    ext e
    simp only [traceSubEdges, mem_filter, mem_union]
    constructor
    · rintro ⟨heT, hsub12⟩
      rcases mem_traceEdges_iff.mp heT with ⟨heH, h1, h2⟩
      have hc := card_sdiff_add_card_inter e A
      rw [H.edge_card e heH] at hc
      by_cases hc1 : #(e \ A) = 1
      · rcases card_eq_one.mp hc1 with ⟨v, hv_eq⟩
        rcases mem_image.mp (hsub12 (hv_eq ▸ mem_singleton_self v)) with ⟨u, hu12, rfl⟩
        rcases mem_union.mp hu12 with hu1 | hu2
        · left
          refine ⟨heT, ?_⟩
          rw [hv_eq, singleton_subset_iff]
          exact mem_image.mpr ⟨u, hu1, rfl⟩
        · right
          refine ⟨heT, ?_⟩
          rw [hv_eq, singleton_subset_iff]
          exact mem_image.mpr ⟨u, hu2, rfl⟩
      · have hc2 : #(e \ A) = 2 := by omega
        rcases card_eq_two.mp hc2 with ⟨x, y, hxy, hsdiff⟩
        have hx_in : x ∈ e \ A := by rw [hsdiff]; exact mem_insert_self x {y}
        have hy_in : y ∈ e \ A := by rw [hsdiff]; exact mem_insert_of_mem (mem_singleton_self y)
        rcases mem_image.mp (hsub12 hx_in) with ⟨u, hu12, hux⟩
        rcases mem_image.mp (hsub12 hy_in) with ⟨w, hw12, hwy⟩
        subst hux hwy
        have huw : u ≠ w := fun h ↦ hxy (congrArg Subtype.val h)
        have hmem_pair : e ∈ tracePairEdges H A u.1 w.1 :=
          mem_filter.mpr ⟨heT, hsdiff⟩
        have hadj : (traceSimpleGraph H A).Adj u w :=
          ⟨huw, card_pos.mpr ⟨e, hmem_pair⟩⟩
        rcases mem_union.mp hu12 with hu1 | hu2 <;>
          rcases mem_union.mp hw12 with hw1 | hw2
        · left
          refine ⟨heT, ?_⟩
          rw [hsdiff]
          intro z hz
          rcases mem_insert.mp hz with rfl | hz'
          · exact mem_image.mpr ⟨u, hu1, rfl⟩
          · rw [mem_singleton.mp hz']
            exact mem_image.mpr ⟨w, hw1, rfl⟩
        · exact False.elim (hcross u hu1 w hw2 hadj)
        · exact False.elim (hcross w hw1 u hu2 hadj.symm)
        · right
          refine ⟨heT, ?_⟩
          rw [hsdiff]
          intro z hz
          rcases mem_insert.mp hz with rfl | hz'
          · exact mem_image.mpr ⟨u, hu2, rfl⟩
          · rw [mem_singleton.mp hz']
            exact mem_image.mpr ⟨w, hw2, rfl⟩
    · rintro (⟨heT, hsub1⟩ | ⟨heT, hsub2⟩)
      · exact ⟨heT, hsub1.trans (image_subset_image subset_union_left)⟩
      · exact ⟨heT, hsub2.trans (image_subset_image subset_union_right)⟩
  rw [hunion, card_union_of_disjoint hdisj_edges]

/-- **Key $K_4$-freeness of $G^*$ (`main.tex:372, 406`)**: if `#A = 3` and `H` contains no
Berge-$K_4$ spanning at most $9$ vertices, then `traceSimpleGraph H A` is `CliqueFree 4` (in fact
any $K_4$ in $G^*$ spans at most $7$ vertices in `H`). -/
theorem cliqueFree_four_traceSimpleGraph {H : UniformHypergraph 3 V} {A : Finset V}
    (hA : #A = 3) (hfree : ¬ ContainsBoundedBergeK4 H 9) :
    (traceSimpleGraph H A).CliqueFree 4 := by
  intro C hC
  rcases hC with ⟨hclique, hC4⟩
  let φ : Fin 4 ≃ ↥C := (C.equivFin.trans (finCongr hC4)).symm
  let u : Fin 4 → {v : V // v ∉ A} := fun i ↦ (φ i).1
  have hu_inj : Function.Injective u := fun i j hij ↦ φ.injective (Subtype.ext hij)
  have hadj : ∀ {i j : Fin 4}, i ≠ j → (traceSimpleGraph H A).Adj (u i) (u j) := fun {i j} hij ↦
    hclique (φ i).2 (φ j).2 (hu_inj.ne hij)
  have hex : ∀ (i j : Fin 4), i < j →
      ∃ e ∈ tracePairEdges H A (u i).1 (u j).1, True := fun i j hij ↦ by
    rcases (hadj (ne_of_lt hij)).2 |> card_pos.mp with ⟨e, he⟩
    exact ⟨e, he, trivial⟩
  rcases hex 0 1 (by decide) with ⟨e01, he01, -⟩
  rcases hex 0 2 (by decide) with ⟨e02, he02, -⟩
  rcases hex 0 3 (by decide) with ⟨e03, he03, -⟩
  rcases hex 1 2 (by decide) with ⟨e12, he12, -⟩
  rcases hex 1 3 (by decide) with ⟨e13, he13, -⟩
  rcases hex 2 3 (by decide) with ⟨e23, he23, -⟩
  have hsdiff : ∀ {i j : Fin 4} {e : Finset V},
      e ∈ tracePairEdges H A (u i).1 (u j).1 → e \ A = {(u i).1, (u j).1} :=
    fun he ↦ (mem_filter.mp he).2
  have hu_val_inj : ∀ {a b : Fin 4}, (u a).1 = (u b).1 → a = b :=
    fun h ↦ hu_inj (Subtype.ext h)
  have hpair_ne : ∀ {i₁ j₁ i₂ j₂ : Fin 4}, i₁ < j₁ → i₂ < j₂ → (i₁, j₁) ≠ (i₂, j₂) →
      ({(u i₁).1, (u j₁).1} : Finset V) ≠ {(u i₂).1, (u j₂).1} := by
    intro i₁ j₁ i₂ j₂ h1 h2 hne hEq
    have hm1 : (u i₁).1 ∈ ({(u i₂).1, (u j₂).1} : Finset V) := by rw [← hEq]; simp
    have hm2 : (u j₁).1 ∈ ({(u i₂).1, (u j₂).1} : Finset V) := by rw [← hEq]; simp
    rcases mem_insert.mp hm1 with hi | hi <;> rcases mem_insert.mp hm2 with hj | hj
    · exact absurd (hu_val_inj (hi.trans hj.symm)) (ne_of_lt h1)
    · have eq1 : i₁ = i₂ := hu_val_inj hi
      have eq2 : j₁ = j₂ := hu_val_inj (mem_singleton.mp hj)
      exact hne (Prod.ext eq1 eq2)
    · have eq1 : i₁ = j₂ := hu_val_inj (mem_singleton.mp hi)
      have eq2 : j₁ = i₂ := hu_val_inj hj
      omega
    · exact absurd (hu_val_inj ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm))
        (ne_of_lt h1)
  have he_ne : ∀ {i₁ j₁ i₂ j₂ : Fin 4} {e₁ e₂ : Finset V},
      i₁ < j₁ → i₂ < j₂ → (i₁, j₁) ≠ (i₂, j₂) →
      e₁ ∈ tracePairEdges H A (u i₁).1 (u j₁).1 →
      e₂ ∈ tracePairEdges H A (u i₂).1 (u j₂).1 → e₁ ≠ e₂ := by
    intro i₁ j₁ i₂ j₂ e₁ e₂ h1 h2 hne hm1 hm2 hEq
    apply hpair_ne h1 h2 hne
    rw [← hsdiff hm1, ← hsdiff hm2, hEq]
  let S : Finset V := A ∪ {(u 0).1, (u 1).1, (u 2).1, (u 3).1}
  have hsubS : ∀ {i j : Fin 4} {e : Finset V},
      i ∈ (univ : Finset (Fin 4)) → j ∈ (univ : Finset (Fin 4)) →
      e ∈ tracePairEdges H A (u i).1 (u j).1 → e ⊆ S := by
    intro i j e _ _ he v hv
    by_cases hvA : v ∈ A
    · exact mem_union_left _ hvA
    · have hvs : v ∈ e \ A := mem_sdiff.mpr ⟨hv, hvA⟩
      rw [hsdiff he] at hvs
      apply mem_union_right
      rcases mem_insert.mp hvs with rfl | hvs'
      · fin_cases i <;> simp
      · rw [mem_singleton.mp hvs']
        fin_cases j <;> simp
  have hS_le : #S ≤ 9 := by
    calc #S ≤ #A + #({(u 0).1, (u 1).1, (u 2).1, (u 3).1} : Finset V) := card_union_le _ _
      _ ≤ 3 + 4 := by
          rw [hA]
          have c4 : #({(u 0).1, (u 1).1, (u 2).1, (u 3).1} : Finset V) ≤ 4 := by
            calc #({(u 0).1, (u 1).1, (u 2).1, (u 3).1} : Finset V)
                ≤ #({(u 1).1, (u 2).1, (u 3).1} : Finset V) + 1 :=
                  card_insert_le (u 0).1 {(u 1).1, (u 2).1, (u 3).1}
              _ ≤ (#({(u 2).1, (u 3).1} : Finset V) + 1) + 1 := by
                  gcongr
                  exact card_insert_le (u 1).1 {(u 2).1, (u 3).1}
              _ ≤ ((#({(u 3).1} : Finset V) + 1) + 1) + 1 := by
                  gcongr
                  exact card_insert_le (u 2).1 {(u 3).1}
              _ = 4 := by simp
          omega
      _ ≤ 9 := by decide
  have hmem_cov : ∀ {i j : Fin 4} {e : Finset V}, i < j →
      e ∈ tracePairEdges H A (u i).1 (u j).1 →
      e ∈ H.edges ∧ (u i).1 ∈ e ∧ (u j).1 ∈ e := by
    intro i j e hij he
    have hval : (u i).1 ≠ (u j).1 := fun h ↦ (ne_of_lt hij) (hu_inj (Subtype.ext h))
    rcases (mem_tracePairEdges_iff (u i).2 (u j).2 hval).mp he with ⟨h1, h2, h3, _⟩
    exact ⟨h1, h2, h3⟩
  apply hfree
  refine containsBoundedBergeK4_of_six_triples
    (u₀ := (u 0).1) (u₁ := (u 1).1) (u₂ := (u 2).1) (u₃ := (u 3).1)
    ?hv_nd
    (e₀₁ := e01) (e₀₂ := e02) (e₀₃ := e03) (e₁₂ := e12) (e₁₃ := e13) (e₂₃ := e23)
    ⟨(hmem_cov (by decide) he01).1, (hmem_cov (by decide) he02).1,
     (hmem_cov (by decide) he03).1, (hmem_cov (by decide) he12).1,
     (hmem_cov (by decide) he13).1, (hmem_cov (by decide) he23).1⟩
    ?he_nd
    ⟨⟨(hmem_cov (by decide) he01).2.1, (hmem_cov (by decide) he01).2.2⟩,
     ⟨(hmem_cov (by decide) he02).2.1, (hmem_cov (by decide) he02).2.2⟩,
     ⟨(hmem_cov (by decide) he03).2.1, (hmem_cov (by decide) he03).2.2⟩,
     ⟨(hmem_cov (by decide) he12).2.1, (hmem_cov (by decide) he12).2.2⟩,
     ⟨(hmem_cov (by decide) he13).2.1, (hmem_cov (by decide) he13).2.2⟩,
     ⟨(hmem_cov (by decide) he23).2.1, (hmem_cov (by decide) he23).2.2⟩⟩
    ⟨hsubS (mem_univ _) (mem_univ _) he01, hsubS (mem_univ _) (mem_univ _) he02,
     hsubS (mem_univ _) (mem_univ _) he03, hsubS (mem_univ _) (mem_univ _) he12,
     hsubS (mem_univ _) (mem_univ _) he13, hsubS (mem_univ _) (mem_univ _) he23⟩
    hS_le
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, not_false_eq_true, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      (intro h; exact absurd (hu_val_inj h) (by decide))
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, not_false_eq_true, and_true]
    refine ⟨⟨he_ne (by decide) (by decide) (by decide) he01 he02,
             he_ne (by decide) (by decide) (by decide) he01 he03,
             he_ne (by decide) (by decide) (by decide) he01 he12,
             he_ne (by decide) (by decide) (by decide) he01 he13,
             he_ne (by decide) (by decide) (by decide) he01 he23⟩,
            ⟨he_ne (by decide) (by decide) (by decide) he02 he03,
             he_ne (by decide) (by decide) (by decide) he02 he12,
             he_ne (by decide) (by decide) (by decide) he02 he13,
             he_ne (by decide) (by decide) (by decide) he02 he23⟩,
            ⟨he_ne (by decide) (by decide) (by decide) he03 he12,
             he_ne (by decide) (by decide) (by decide) he03 he13,
             he_ne (by decide) (by decide) (by decide) he03 he23⟩,
            ⟨he_ne (by decide) (by decide) (by decide) he12 he13,
             he_ne (by decide) (by decide) (by decide) he12 he23⟩,
            he_ne (by decide) (by decide) (by decide) he13 he23⟩

/-- On any induced subset `Q ⊆ V \ A`, `#(traceSimpleSubEdges H A Q) ≤ (#Q) ^ 2 / 3` whenever
`#A = 3` and `¬ ContainsBoundedBergeK4 H 9`. -/
theorem card_traceSimpleSubEdges_le_sq_div_three
    {H : UniformHypergraph 3 V} {A : Finset V} (hA : #A = 3)
    (hfree : ¬ ContainsBoundedBergeK4 H 9) (Q : Finset {v : V // v ∉ A}) :
    #(traceSimpleSubEdges H A Q) ≤ #Q ^ 2 / 3 := by
  classical
  rw [card_traceSimpleSubEdges_eq_card_edgeFinset_induce]
  have hcf_ind : ((traceSimpleGraph H A).induce (Q : Set {v : V // v ∉ A})).CliqueFree 4 := by
    intro C ⟨hclique, hC4⟩
    exact cliqueFree_four_traceSimpleGraph hA hfree
      (C.map (Function.Embedding.subtype _))
      ⟨fun a ha b hb hab ↦ by
        rcases mem_map.mp ha with ⟨a', ha', rfl⟩
        rcases mem_map.mp hb with ⟨b', hb', rfl⟩
        exact hclique ha' hb' (fun h ↦ hab (congrArg _ h)),
       by rw [card_map, hC4]⟩
  have hle := card_edgeFinset_le_sq_div_three_of_cliqueFree_four hcf_ind
  have hcardQ : Fintype.card ↥(Q : Set {v : V // v ∉ A}) = #Q := Fintype.card_coe Q
  exact hcardQ ▸ hle

/-- Every **good** subset `Q` (`¬ IsBadTraceSet H A Q`, i.e., `traceSurplus H A Q ≤ #Q`) satisfies
`#(traceSubEdges H A Q) ≤ traceBound #Q`. -/
theorem card_traceSubEdges_le_traceBound_of_good
    {H : UniformHypergraph 3 V} {A : Finset V} (hA : #A = 3)
    (hfree : ¬ ContainsBoundedBergeK4 H 9) {Q : Finset {v : V // v ∉ A}}
    (hgood : ¬ IsBadTraceSet H A Q) :
    #(traceSubEdges H A Q) ≤ traceBound #Q := by
  have hsurp : traceSurplus H A Q ≤ #Q := Nat.le_of_not_lt hgood
  have hsimp := card_traceSimpleSubEdges_le_sq_div_three hA hfree Q
  rw [card_traceSubEdges_eq_simple_add_surplus, traceBound_def]
  omega

/-- `IsSurplusBlock H A B` holds when `B` is the vertex finset of a connected component (**block**)
of `surplusGraph H A` (`main.tex:220–225`). -/
@[expose]
def IsSurplusBlock (H : UniformHypergraph 3 V) (A : Finset V)
    (B : Finset {v : V // v ∉ A}) : Prop :=
  B.Nonempty ∧ ∀ u ∈ B, ∀ w : {v : V // v ∉ A}, (surplusGraph H A).Reachable u w ↔ w ∈ B

/-- Helper: reachability in any simple graph preserves membership in an adjacency-closed finset. -/
theorem mem_of_reachable_of_adj_closed {W : Type*} {G : SimpleGraph W} {Q : Finset W}
    (hclosed : ∀ u ∈ Q, ∀ w, G.Adj u w → w ∈ Q) {u w : W} (hu : u ∈ Q)
    (hreach : G.Reachable u w) : w ∈ Q := by
  rcases hreach with ⟨p⟩
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hclosed _ hu _ hadj)

/-- **Proposition 7 (`main.tex:236–240`)**: if `C` is closed under multiedges of `surplusGraph H A`
(in particular, any connected component of `traceSimpleGraph H A`) and is a bad set
(`IsBadTraceSet H A C`), then `C` contains a subset `B ⊆ C` that is a connected component
(**block**) of `surplusGraph H A` and is itself bad (`IsBadTraceSet H A B`). -/
theorem exists_bad_surplusBlock_of_isBadTraceSet
    {H : UniformHypergraph 3 V} {A : Finset V} {C : Finset {v : V // v ∉ A}}
    (hclosed : ∀ u ∈ C, ∀ w : {v : V // v ∉ A}, (surplusGraph H A).Adj u w → w ∈ C)
    (hbad : IsBadTraceSet H A C) :
    ∃ B : Finset {v : V // v ∉ A},
      IsSurplusBlock H A B ∧ B ⊆ C ∧ IsBadTraceSet H A B := by
  classical
  suffices ∀ m (Q : Finset {v : V // v ∉ A}), #Q = m →
      (∀ u ∈ Q, ∀ w, (surplusGraph H A).Adj u w → w ∈ Q) →
      IsBadTraceSet H A Q →
      ∃ B : Finset {v : V // v ∉ A},
        IsSurplusBlock H A B ∧ B ⊆ Q ∧ IsBadTraceSet H A B from
    this #C C rfl hclosed hbad
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Q rfl hQclosed hQbad
    have hQne : Q.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty.mp hemp] at hQbad
      simp [IsBadTraceSet, traceSurplus] at hQbad
    rcases hQne with ⟨u₀, hu₀⟩
    set B := Q.filter (fun w ↦ (surplusGraph H A).Reachable u₀ w)
    have hu₀B : u₀ ∈ B := mem_filter.mpr ⟨hu₀, SimpleGraph.Reachable.refl u₀⟩
    have hBsub : B ⊆ Q := filter_subset _ Q
    have hBblock : IsSurplusBlock H A B := by
      refine ⟨⟨u₀, hu₀B⟩, fun u huB w ↦ ?_⟩
      have hu0u : (surplusGraph H A).Reachable u₀ u := (mem_filter.mp huB).2
      exact ⟨fun huw ↦ mem_filter.mpr
          ⟨mem_of_reachable_of_adj_closed hQclosed hu₀ (hu0u.trans huw), hu0u.trans huw⟩,
        fun hwB ↦ hu0u.symm.trans (mem_filter.mp hwB).2⟩
    by_cases hBbad : IsBadTraceSet H A B
    · exact ⟨B, hBblock, hBsub, hBbad⟩
    · set R := Q \ B
      have hdisj : Disjoint B R := disjoint_sdiff_self_right
      have hunion : B ∪ R = Q := union_sdiff_of_subset hBsub
      have hno_cross : ∀ u ∈ B, ∀ w ∈ R, ¬ (surplusGraph H A).Adj u w := by
        intro u huB w hwR hadj
        have hwB : w ∈ B := (hBblock.2 u huB w).mp hadj.reachable
        exact (mem_sdiff.mp hwR).2 hwB
      have hRclosed : ∀ u ∈ R, ∀ w, (surplusGraph H A).Adj u w → w ∈ R := by
        intro u huR w hadj
        rcases mem_sdiff.mp huR with ⟨huQ, _⟩
        refine mem_sdiff.mpr ⟨hQclosed u huQ w hadj, fun hwB ↦ ?_⟩
        exact hno_cross w hwB u huR hadj.symm
      have hsurp_eq := traceSurplus_union_of_no_cross_multiedge H A hdisj hno_cross
      rw [hunion] at hsurp_eq
      have hcard_eq : #Q = #B + #R := by rw [← hunion, card_union_of_disjoint hdisj]
      have hB_le : traceSurplus H A B ≤ #B := Nat.le_of_not_lt hBbad
      have hRbad : IsBadTraceSet H A R := by
        rw [IsBadTraceSet] at hQbad ⊢
        omega
      have hBpos : 0 < #B := card_pos.mpr ⟨u₀, hu₀B⟩
      rcases ih #R (by omega) R rfl hRclosed hRbad with ⟨B', hB'blk, hB'R, hB'bad⟩
      exact ⟨B', hB'blk, hB'R.trans sdiff_subset, hB'bad⟩

end TraceMultigraph

end Papers.arxiv_1807_11211
