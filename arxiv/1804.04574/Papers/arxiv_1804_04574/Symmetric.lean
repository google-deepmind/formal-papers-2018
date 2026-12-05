module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Berkolaiko, Nick Duffield, Mahmood Ettehad, and Kyriakos Manousakis,
"Graph Reconstruction from Path Correlation Data", arXiv:1804.04574v2,
https://arxiv.org/abs/1804.04574 (DOI 10.1088/1361-6420/aae798). Original paper copyright (c) 2018
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1804_04574.ReadOff
public import Papers.arxiv_1804_04574.Splitting
public import Papers.arxiv_1804_04574.Reconstruction
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Symmetric-Routing Reconstruction, Algorithm 2, and Symmetric Edge Weights

This module proves completeness and label uniqueness for Algorithm 1 (`alg1Run` with `symm = true`)
on symmetric-compliant network graphs (`IsSymmCompliant`), establishes the symmetric-routing
uniqueness theorem (`networkIso_of_samePCD_isSymmCompliant`), formalizes the specialized symmetric
reconstruction algorithm (`updatePathSymmAux`, `updatePathSymm`, `alg2Step`, `alg2Run`,
`alg2Reconstruct`) with soundness, junction coverage, exactness, read-off isomorphism, complexity
bound, and boundary-bijection naturality, and proves the distance-reversal and algorithm-equivalence
identities under symmetric edge weights (`HasSymmetricWeights`).

## Main declarations

- **Symmetric reconstruction with Algorithm 1 (`symm = true`)**:
  `alg1Run_symm_internal_exists_label`, `alg1Run_symm_complete`, `alg1Run_symm_unique_label`,
  `alg1Run_symm_isExactTable`, `alg1Reconstruct_symm_isExactTable`, `alg1Reconstruct_symm_iso`,
  `networkIso_of_samePCD_isSymmCompliant`.
- **Specialized Algorithm 2**:
  `updatePathSymmAux`, `updatePathSymm`, `alg2Step`, `alg2Run`, `alg2Reconstruct`,
  `alg2Run_symmSound`, `alg2Run_sourceJunction_mem`, `alg2Run_isExactTable`,
  `alg2Reconstruct_isExactTable`, `alg2Reconstruct_iso`, `alg2Run_internal_insertions_le`,
  `alg2Run_comap`.
- **Symmetric edge weights**:
  `NetworkGraph.HasSymmetricWeights.prefixLen_reverse_eq_routeLength_sub`,
  `alg2Step_symmWeights_eq`, `alg2Run_symmWeights_eq`.

## Source correspondence

- `section4.tex` (`arXiv:1804.04574v2`, Section 4):
  - Proof of unique reconstructability for symmetric routing (Equations (22), (23), and (26)):
    `alg1Run_symm_internal_exists_label`, `alg1Run_symm_complete`, `alg1Run_symm_unique_label`,
    `alg1Run_symm_isExactTable`, `alg1Reconstruct_symm_isExactTable`,
    `alg1Reconstruct_symm_iso`, `networkIso_of_samePCD_isSymmCompliant`.
  - Section 4.1, Algorithm 2 (specialized symmetric reconstruction algorithm):
    `updatePathSymmAux`, `updatePathSymm`, `alg2Step`, `alg2Run`, `alg2Reconstruct`,
    `alg2Run_symmSound`, `alg2Run_sourceJunction_mem`, `alg2Run_isExactTable`,
    `alg2Reconstruct_isExactTable`, `alg2Reconstruct_iso`, `alg2Run_internal_insertions_le`,
    `alg2Run_comap`.
  - Section 4.3 (effect of symmetric edge weights):
    `NetworkGraph.HasSymmetricWeights.prefixLen_reverse_eq_routeLength_sub`,
    `alg2Step_symmWeights_eq`, `alg2Run_symmWeights_eq`.
- `section2.tex` (Section 2.4):
  - Symmetric-weight optimization remark (Algorithm 1):
    `alg2Step_symmWeights_eq`, `alg2Run_symmWeights_eq`.

## Formalization notes

In `section4.tex` (Section 4.1, Algorithm 2, line 17), the second recursive guard writes
`PCD(v < u, z) ≥ γ'`; the unbound symbol `γ'` is the prefix distance `|P(v, u)| - δ'` from `v` to
the junction along `P(v, u)`, matching the third argument of the recursive call on line 17.
See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1804_04574

section InternalListHelpers

private lemma nodup_arc_right_unique {V : Type*} {l : List V} (hnd : l.Nodup) {x x₂ x₂' : V}
    (h₁ : ∃ p₁ s₁, l = p₁ ++ x :: x₂ :: s₁) (h₂ : ∃ p₂ s₂, l = p₂ ++ x :: x₂' :: s₂) :
    x₂ = x₂' := by
  obtain ⟨p₁, s₁, rfl⟩ := h₁; obtain ⟨p₂, s₂, h⟩ := h₂; classical
  have hx₁ : x ∉ p₁ := fun hx ↦ (List.nodup_append.1 hnd).2.2 x hx x List.mem_cons_self rfl
  have hx₂ : x ∉ p₂ :=
    fun hx ↦ (List.nodup_append.1 (h ▸ hnd)).2.2 x hx x List.mem_cons_self rfl
  have heq : x :: x₂ :: s₁ = x :: x₂' :: s₂ := (suffixFrom_append_cons hx₁).symm.trans
    ((congrArg (suffixFrom · x) h).trans (suffixFrom_append_cons hx₂))
  exact (List.cons.inj (List.cons.inj heq).2).1

private lemma internal_split_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    {N : NetworkGraph V} {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hne : b₁ ≠ b₂) {x : V} (hxI : x ∈ N.internalVertices)
    (hx : x ∈ (N.route hb₁ hb₂ hne).vertices) :
    ∃ p s : List V, ∃ x₁ x₂ : V,
      (N.route hb₁ hb₂ hne).vertices = p ++ x₁ :: x :: x₂ :: s := by
  obtain ⟨p', s', hl⟩ := List.append_of_mem hx
  have hxB : x ∉ N.boundary := N.mem_internalVertices_iff.1 hxI
  have hp_ne : p' ≠ [] := by
    rintro rfl; have hh := N.route_vertices_head? hb₁ hb₂ hne
    rw [hl] at hh; simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh
    exact hxB (hh ▸ hb₁)
  have hs_ne : s' ≠ [] := by
    rintro rfl; have hl' := N.route_vertices_getLast? hb₁ hb₂ hne
    rw [hl, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x []), List.getLast?_singleton,
      Option.some.injEq] at hl'
    exact hxB (hl' ▸ hb₂)
  cases hs' : s' with
  | nil => exact (hs_ne hs').elim
  | cons x₂ s'' =>
    refine ⟨p'.dropLast, s'', p'.getLast hp_ne, x₂, ?_⟩
    rw [hl, hs']; conv_lhs =>
      rw [← List.dropLast_append_getLast hp_ne, List.append_assoc, List.singleton_append]

private lemma prefixTo_before_after {V : Type*} [DecidableEq V] {l p s : List V} (hnd : l.Nodup)
    {u x v : V} (hl : l = p ++ u :: x :: v :: s) : prefixTo l x = (p ++ [u]) ++ [x] := by
  have hx : x ∉ p ++ [u] := by
    rw [hl, show p ++ u :: x :: v :: s = (p ++ [u]) ++ x :: v :: s by simp [List.append_assoc],
      List.nodup_append] at hnd
    exact fun hm ↦ hnd.2.2 x hm x List.mem_cons_self rfl
  rw [hl, show p ++ u :: x :: v :: s = (p ++ [u]) ++ x :: v :: s by simp [List.append_assoc]]
  exact prefixTo_append_cons hx

private lemma diverge_at_internal_of_shared_source {V : Type*} [Fintype V] [DecidableEq V]
    {N : NetworkGraph V} {b b₁ b₂ : V} (hb : b ∈ N.boundary) (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (h₁ : b ≠ b₁) (h₂ : b ≠ b₂) {x u₁ u₂ : V}
    (hxI : x ∈ N.internalVertices) {p₁ s₁ : List V}
    (hl₁ : (N.route hb hb₁ h₁).vertices = p₁ ++ u₁ :: x :: u₂ :: s₁)
    (hx₂ : x ∈ (N.route hb hb₂ h₂).vertices)
    (havoid : ∀ p s : List V, (N.route hb hb₂ h₂).vertices ≠ p ++ u₁ :: x :: u₂ :: s) :
    N.pcdSource b b₁ b₂ = prefixLen N.weight (N.route hb hb₁ h₁).vertices x := by
  obtain ⟨p₂, s₂, y₁, y₂, hl₂⟩ := internal_split_neighbors hb hb₂ h₂ hxI hx₂
  have hpre := eq_prefix_of_same_head (N.route_vertices_nodup hb hb₁ h₁)
    (N.route_vertices_nodup hb hb₂ h₂) (N.route_vertices_head? hb hb₁ h₁)
    (N.route_vertices_head? hb hb₂ h₂) (N.source_tree_consistent hb hb₁ hb₂ h₁ h₂)
    (hl₁ ▸ (by simp)) hx₂
  have hpeq : p₁ ++ [u₁] = p₂ ++ [y₁] := by
    have hp1 := prefixTo_before_after (N.route_vertices_nodup hb hb₁ h₁) hl₁
    have hp2 := prefixTo_before_after (N.route_vertices_nodup hb hb₂ h₂) hl₂
    simpa using congrArg List.dropLast (hp1.symm.trans (hpre.trans hp2))
  have hyx : y₁ = u₁ := by
    have hgl := congrArg List.getLast? hpeq
    simpa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] using hgl.symm
  have hp2_eq : p₂ = p₁ := by rw [hyx] at hpeq; exact (List.append_cancel_right hpeq).symm
  have hu2_ne : u₂ ≠ y₂ := fun heq ↦ havoid p₁ s₂ (by rw [hl₂, hyx, hp2_eq, heq])
  exact N.pcdSource_eq_prefixLen_of_diverge hb hb₁ hb₂ h₁ h₂
    (x := x) (y₁ := u₂) (y₂ := y₂) (p₁ := p₁ ++ [u₁]) (s₁ := s₁) (p₂ := p₂ ++ [y₁]) (s₂ := s₂)
    (by rw [hl₁]; simp [List.append_assoc]) (by rw [hl₂]; simp [List.append_assoc]) hu2_ne

end InternalListHelpers

section SharedSymmExactness

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma symm_internal_exists_label_of_table (N : NetworkGraph V) (hc : N.IsSymmCompliant)
    (R : ReconTable {b // b ∈ N.boundary})
    (hjunc : ∀ {b₁ b₂ b₃ : {b // b ∈ N.boundary}}, b₁ ≠ b₂ → b₁ ≠ b₃ →
      hasDist R b₁ b₂ (N.pcdSource b₁.1 b₂.1 b₃.1))
    {x : V} (hxI : x ∈ N.internalVertices) :
    ∃ (u v : {b // b ∈ N.boundary}) (huv : u ≠ v),
      x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices ∧ hasDist R u v
        (prefixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices x) := by
  rcases hc with ⟨hsym, hno, hnt, hns⟩
  have hiso := hsym.hasNoIsolatedInternal_of_not_isSymmTrivialInternal hnt
  obtain ⟨u₀, v₀, hu₀, hv₀, hne₀, hx₀⟩ := N.exists_mem_route_of_internal hno hiso hxI
  obtain ⟨p₀, s₀, x₁, x₂, hl₀⟩ := internal_split_neighbors hu₀ hv₀ hne₀ hxI hx₀
  let B : V → V → Prop := fun b₁ b₂ ↦ ∃ (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hne : b₁ ≠ b₂) (p s : List V),
    (N.route hb₁ hb₂ hne).vertices = p ++ x₁ :: x :: x₂ :: s ∨
    (N.route hb₁ hb₂ hne).vertices = p ++ x₂ :: x :: x₁ :: s
  have hB : ∀ b₁ b₂, B b₁ b₂ → B b₂ b₁ := by
    rintro b₁ b₂ ⟨hb₁, hb₂, hne, p, s, hl | hl⟩
    · refine ⟨hb₂, hb₁, hne.symm, s.reverse, p.reverse, Or.inr ?_⟩
      rw [hsym.2 hb₁ hb₂ hne, hl]; simp [List.reverse_append, List.reverse_cons, List.append_assoc]
    · refine ⟨hb₂, hb₁, hne.symm, s.reverse, p.reverse, Or.inl ?_⟩
      rw [hsym.2 hb₁ hb₂ hne, hl]; simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  have htrue : ∃ (b₁ b₁' : V) (hb₁ : b₁ ∈ N.boundary) (hb₁' : b₁' ∈ N.boundary) (hne₁ : b₁ ≠ b₁'),
      x ∈ (N.route hb₁ hb₁' hne₁).vertices ∧ B b₁ b₁' :=
    ⟨u₀, v₀, hu₀, hv₀, hne₀, hx₀, hu₀, hv₀, hne₀, p₀, s₀, Or.inl hl₀⟩
  have hfalse : ∃ (b₂ b₂' : V) (hb₂ : b₂ ∈ N.boundary) (hb₂' : b₂' ∈ N.boundary) (hne₂ : b₂ ≠ b₂'),
      x ∈ (N.route hb₂ hb₂' hne₂).vertices ∧ ¬ B b₂ b₂' := by
    have hdeg_gt : ¬ N.graph.outDegree x ≤ 2 :=
      mt (hsym.isSymmTrivialInternal_iff_outDegree_le_two hxI).2 (hnt x hxI)
    have ⟨x₃, hadj₃, hne₁, hne₂⟩ : ∃ x₃, N.graph.Adj x x₃ ∧ x₃ ≠ x₁ ∧ x₃ ≠ x₂ := by
      by_contra! h
      have hsub : N.graph.outNeighborSet x ⊆ {x₁, x₂} := fun w hw ↦ or_iff_not_imp_left.2 (h w hw)
      have hle : N.graph.outDegree x ≤ 2 := by
        rw [Digraph.outDegree_def]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by simp))
      exact hdeg_gt hle
    obtain ⟨b₂, b₂', hb₂, hb₂', hne, he⟩ := hno x x₃ hadj₃
    obtain ⟨p', s', hl'⟩ := mem_pathArcs_iff_exists_append.1 he
    refine ⟨b₂, b₂', hb₂, hb₂', hne, hl' ▸ (by simp), fun ⟨_, _, _, p, s, hB'⟩ ↦ ?_⟩
    rcases hB' with hlB | hlB
    · exact hne₂ (nodup_arc_right_unique (N.route_vertices_nodup hb₂ hb₂' hne)
        ⟨p', s', hl'⟩ ⟨p ++ [x₁], s, by simpa [List.append_assoc] using hlB⟩)
    · exact hne₁ (nodup_arc_right_unique (N.route_vertices_nodup hb₂ hb₂' hne)
        ⟨p', s', hl'⟩ ⟨p ++ [x₂], s, by simpa [List.append_assoc] using hlB⟩)
  obtain ⟨b, b₁, b₂, hb, hb₁, hb₂, h₁, h₂, hx₁, hx₂, hB₁, hnB₂⟩ :=
    exists_shared_source_opposite_symm hsym hxI (hns x hxI) hB htrue hfalse
  obtain ⟨_, _, _, p₁, s₁, hdisj⟩ := hB₁
  have hpcd : N.pcdSource b b₁ b₂ = prefixLen N.weight (N.route hb hb₁ h₁).vertices x := by
    rcases hdisj with hl₁ | hl₁
    · exact diverge_at_internal_of_shared_source hb hb₁ hb₂ h₁ h₂ hxI hl₁ hx₂
        (fun p s hl2 ↦ hnB₂ ⟨hb, hb₂, h₂, p, s, Or.inl hl2⟩)
    · exact diverge_at_internal_of_shared_source hb hb₁ hb₂ h₁ h₂ hxI hl₁ hx₂
        (fun p s hl2 ↦ hnB₂ ⟨hb, hb₂, h₂, p, s, Or.inr hl2⟩)
  have h12 : (⟨b, hb⟩ : {z // z ∈ N.boundary}) ≠ ⟨b₁, hb₁⟩ := fun h ↦ h₁ (congrArg Subtype.val h)
  have h13 : (⟨b, hb⟩ : {z // z ∈ N.boundary}) ≠ ⟨b₂, hb₂⟩ := fun h ↦ h₂ (congrArg Subtype.val h)
  exact ⟨⟨b, hb⟩, ⟨b₁, hb₁⟩, h12, hx₁, hpcd ▸ hjunc h12 h13⟩

private lemma hasDist_of_mem_boundary (N : NetworkGraph V)
    {R : ReconTable {b // b ∈ N.boundary}} (hS : IsSoundTable N R)
    {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) {x : V}
    (hx : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices) (hxB : x ∈ N.boundary) :
    hasDist R u v
      (prefixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices x) := by
  have hnd := N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv)
  rcases N.route_no_internal_boundary u.2 v.2 (Subtype.coe_ne_coe.2 huv) hx hxB with rfl | rfl
  · refine ⟨Sum.inl u, ?_⟩
    rw [(prefixLen_eq_zero_iff hnd
      (fun _ he ↦ N.route_arcs_weight_pos u.2 v.2 (Subtype.coe_ne_coe.2 huv) he) hx).2
      (N.route_vertices_head? _ _ _)]
    exact hS.start_mem huv
  · refine ⟨Sum.inl v, ?_⟩
    have hend := hS.end_mem huv
    rwa [N.routeLength_eq u.2 v.2 (Subtype.coe_ne_coe.2 huv),
      ← (prefixLen_eq_pathLength_iff hnd
        (fun _ he ↦ N.route_arcs_weight_pos u.2 v.2 (Subtype.coe_ne_coe.2 huv) he) hx).2
        (N.route_vertices_getLast? _ _ _)] at hend

private lemma symm_complete_of_table (N : NetworkGraph V) (hc : N.IsSymmCompliant)
    (R : ReconTable {b // b ∈ N.boundary}) (hSym : IsSymmSoundTable N R)
    (hjunc : ∀ {b₁ b₂ b₃ : {b // b ∈ N.boundary}}, b₁ ≠ b₂ → b₁ ≠ b₃ →
      hasDist R b₁ b₂ (N.pcdSource b₁.1 b₂.1 b₃.1))
    {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) {x : V}
    (hx : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices) :
    hasDist R u v (prefixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices x) := by
  have hS := hSym.toIsSoundTable
  by_cases hxB : x ∈ N.boundary
  · exact hasDist_of_mem_boundary N hS huv hx hxB
  · have hxI : x ∈ N.internalVertices := N.mem_internalVertices_iff.2 hxB
    by_contra hmiss
    obtain ⟨u₁, v₁, h₁, hx₁, a₀, ha₀⟩ := symm_internal_exists_label_of_table N hc R hjunc hxI
    let B : V → V → Prop := fun b₁ b₂ ↦ ∃ (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
      (hne : b₁ ≠ b₂) (a : AlgLabel {b // b ∈ N.boundary}),
      (a, prefixLen N.weight (N.route hb₁ hb₂ hne).vertices x) ∈ R ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ ∧
      (a, prefixLen N.weight (N.route hb₂ hb₁ hne.symm).vertices x) ∈ R ⟨b₂, hb₂⟩ ⟨b₁, hb₁⟩
    obtain ⟨b, b₁, b₂, hb, hb₁, hb₂, hbb₁, hbb₂, hxb₁, hxb₂, hB₁, hnB₂⟩ :=
      exists_shared_source_opposite_symm (B := B) hc.1 hxI (hc.2.2.2 x hxI)
        (fun _ _ ⟨hb₁, hb₂, hne, a, h12, h21⟩ ↦ ⟨hb₂, hb₁, hne.symm, a, h21, h12⟩)
        ⟨u₁.1, v₁.1, u₁.2, v₁.2, Subtype.coe_ne_coe.2 h₁, hx₁,
          u₁.2, v₁.2, Subtype.coe_ne_coe.2 h₁, a₀, ha₀, hSym.rev_closed h₁ hxI hx₁ ha₀⟩
        ⟨u.1, v.1, u.2, v.2, Subtype.coe_ne_coe.2 huv, hx, fun ⟨_, _, _, a, ha, _⟩ ↦ hmiss ⟨a, ha⟩⟩
    obtain ⟨_, _, _, a, ha₁₂, _⟩ := hB₁
    have hc1 : (⟨b, hb⟩ : {z // z ∈ N.boundary}) ≠ ⟨b₁, hb₁⟩ := Subtype.coe_ne_coe.1 hbb₁
    have hc2 : (⟨b, hb⟩ : {z // z ∈ N.boundary}) ≠ ⟨b₂, hb₂⟩ := Subtype.coe_ne_coe.1 hbb₂
    have ha_b_b2 := hS.source_closed hc1 hc2 hxI hxb₁ hxb₂ ha₁₂
    exact hnB₂ ⟨hb, hb₂, hbb₂, a, ha_b_b2, hSym.rev_closed hc2 hxI hxb₂ ha_b_b2⟩

private lemma symm_unique_label_of_table (N : NetworkGraph V) (hc : N.IsSymmCompliant)
    (R : ReconTable {b // b ∈ N.boundary}) (hSym : IsSymmSoundTable N R)
    {u₁ v₁ u₂ v₂ : {b // b ∈ N.boundary}} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂)
    {x : V} {a₁ a₂ : AlgLabel {b // b ∈ N.boundary}} (hxI : x ∈ N.internalVertices)
    (hx₁ : x ∈ (N.route u₁.2 v₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices)
    (hx₂ : x ∈ (N.route u₂.2 v₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices)
    (hm₁ : (a₁, prefixLen N.weight (N.route u₁.2 v₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices x) ∈
      R u₁ v₁)
    (hm₂ : (a₂, prefixLen N.weight (N.route u₂.2 v₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices x) ∈
      R u₂ v₂) : a₁ = a₂ := by
  have hS := hSym.toIsSoundTable
  by_contra hne_a
  let B : V → V → Prop := fun b₁ b₂ ↦ ∃ (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hne : b₁ ≠ b₂), x ∈ (N.route hb₁ hb₂ hne).vertices ∧
      (a₁, prefixLen N.weight (N.route hb₁ hb₂ hne).vertices x) ∈ R ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
  have hB : ∀ b₁ b₂, B b₁ b₂ → B b₂ b₁ := by
    rintro b₁ b₂ ⟨hb₁, hb₂, hne, hxmem, hm⟩
    refine ⟨hb₂, hb₁, hne.symm, ?_, hSym.rev_closed (Subtype.coe_ne_coe.1 hne) hxI hxmem hm⟩
    rw [hc.1.2 hb₁ hb₂ hne, List.mem_reverse]; exact hxmem
  obtain ⟨b, b₁, b₂, hb, hb₁, hb₂, hbb₁, hbb₂, hxb₁, hxb₂, hB₁, hnB₂⟩ :=
    exists_shared_source_opposite_symm hc.1 hxI (hc.2.2.2 x hxI) hB
      ⟨u₁.1, v₁.1, u₁.2, v₁.2, Subtype.coe_ne_coe.2 h₁, hx₁,
        u₁.2, v₁.2, Subtype.coe_ne_coe.2 h₁, hx₁, hm₁⟩
      ⟨u₂.1, v₂.1, u₂.2, v₂.2, Subtype.coe_ne_coe.2 h₂, hx₂, fun ⟨_, _, _, _, hm⟩ ↦
        hne_a (hS.dist_unique hm hm₂)⟩
  obtain ⟨_, _, _, _, ha⟩ := hB₁
  have hc1 : (⟨b, hb⟩ : {z // z ∈ N.boundary}) ≠ ⟨b₁, hb₁⟩ := Subtype.coe_ne_coe.1 hbb₁
  have hc2 : (⟨b, hb⟩ : {z // z ∈ N.boundary}) ≠ ⟨b₂, hb₂⟩ := Subtype.coe_ne_coe.1 hbb₂
  exact hnB₂ ⟨hb, hb₂, hbb₂, hxb₂, hS.source_closed hc1 hc2 hxI hxb₁ hxb₂ ha⟩

private lemma symm_isExactTable_of_table (N : NetworkGraph V) (hc : N.IsSymmCompliant)
    (R : ReconTable {b // b ∈ N.boundary}) (hSym : IsSymmSoundTable N R)
    (hjunc : ∀ {b₁ b₂ b₃ : {b // b ∈ N.boundary}}, b₁ ≠ b₂ → b₁ ≠ b₃ →
      hasDist R b₁ b₂ (N.pcdSource b₁.1 b₂.1 b₃.1)) : IsExactTable N R where
  sound := hSym.toIsSoundTable
  complete := fun {_ _} huv {_} hx ↦ symm_complete_of_table N hc R hSym hjunc huv hx
  unique_label := fun {_ _ _ _} h₁ h₂ {_ _ _} hxI hx₁ hx₂ hm₁ hm₂ ↦
    symm_unique_label_of_table N hc R hSym h₁ h₂ hxI hx₁ hx₂ hm₁ hm₂

end SharedSymmExactness

section SymmetricAlgorithm1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every internal vertex of a symmetric-compliant network graph receives at least one label along
some route passing through it during `alg1Run` with `symm = true`. -/
theorem alg1Run_symm_internal_exists_label (N : NetworkGraph V) (hc : N.IsSymmCompliant)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})}
    (htriples : ∀ t, t ∈ triples) {x : V} (hxI : x ∈ N.internalVertices) :
    ∃ (u v : {b // b ∈ N.boundary}) (huv : u ≠ v),
      x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices ∧
      hasDist (alg1Run N.toPCD true zs triples) u v
        (prefixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices x) :=
  symm_internal_exists_label_of_table N hc (alg1Run N.toPCD true zs triples)
    (fun h₁₂ h₁₃ ↦ alg1Run_sourceJunction_mem N true (fun _ ↦ hc.1) hzs htriples h₁₂ h₁₃) hxI

/-- Completeness of `alg1Run` with `symm = true` on symmetric-compliant network graphs: every vertex
on every routing path appears at its prefix distance in the reconstructed table. -/
theorem alg1Run_symm_complete (N : NetworkGraph V) (hc : N.IsSymmCompliant)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})}
    (htriples : ∀ t, t ∈ triples) {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) {x : V}
    (hx : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices) :
    hasDist (alg1Run N.toPCD true zs triples) u v
      (prefixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices x) :=
  symm_complete_of_table N hc (alg1Run N.toPCD true zs triples)
    (alg1Run_symmSound N hc.1 hzs triples)
    (fun h₁₂ h₁₃ ↦ alg1Run_sourceJunction_mem N true (fun _ ↦ hc.1) hzs htriples h₁₂ h₁₃) huv hx

/-- Uniqueness of labels per internal vertex in `alg1Run` with `symm = true` on symmetric-compliant
network graphs. -/
theorem alg1Run_symm_unique_label (N : NetworkGraph V) (hc : N.IsSymmCompliant)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})}
    {u₁ v₁ u₂ v₂ : {b // b ∈ N.boundary}} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) {x : V}
    {a₁ a₂ : AlgLabel {b // b ∈ N.boundary}} (hxI : x ∈ N.internalVertices)
    (hx₁ : x ∈ (N.route u₁.2 v₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices)
    (hx₂ : x ∈ (N.route u₂.2 v₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices)
    (hm₁ : (a₁, prefixLen N.weight (N.route u₁.2 v₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices x) ∈
      alg1Run N.toPCD true zs triples u₁ v₁)
    (hm₂ : (a₂, prefixLen N.weight (N.route u₂.2 v₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices x) ∈
      alg1Run N.toPCD true zs triples u₂ v₂) : a₁ = a₂ :=
  symm_unique_label_of_table N hc (alg1Run N.toPCD true zs triples)
    (alg1Run_symmSound N hc.1 hzs triples) h₁ h₂ hxI hx₁ hx₂ hm₁ hm₂

/-- Exactness of `alg1Run` with `symm = true` on any symmetric-compliant network graph. -/
theorem alg1Run_symm_isExactTable (N : NetworkGraph V) (hc : N.IsSymmCompliant)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})}
    (htriples : ∀ t, t ∈ triples) :
    IsExactTable N (alg1Run N.toPCD true zs triples) :=
  symm_isExactTable_of_table N hc (alg1Run N.toPCD true zs triples)
    (alg1Run_symmSound N hc.1 hzs triples)
    (fun h₁₂ h₁₃ ↦ alg1Run_sourceJunction_mem N true (fun _ ↦ hc.1) hzs htriples h₁₂ h₁₃)

/-- Exactness of canonical `alg1Reconstruct N.toPCD true` on any symmetric-compliant network
graph. -/
theorem alg1Reconstruct_symm_isExactTable (N : NetworkGraph V) (hc : N.IsSymmCompliant) :
    IsExactTable N (alg1Reconstruct N.toPCD true) :=
  alg1Run_symm_isExactTable N hc (fun _ ↦ Finset.mem_toList.2 (Finset.mem_univ _))
    (fun _ ↦ Finset.mem_toList.2 (Finset.mem_univ _))

/-- Reading off `alg1Reconstruct N.toPCD true` reconstructs any symmetric-compliant network graph
`N` up to a `NetworkIso` fixing all boundary vertices. -/
theorem alg1Reconstruct_symm_iso (N : NetworkGraph V) (hc : N.IsSymmCompliant) :
    ∃ (NR : NetworkGraph {a // a ∈ activeLabels (alg1Reconstruct N.toPCD true)})
      (φ : NetworkIso N NR),
      NR.graph = readOffGraph (alg1Reconstruct N.toPCD true) ∧
      NR.weight = readOffWeight (alg1Reconstruct N.toPCD true) ∧
      NR.boundary = readOffBoundary (alg1Reconstruct N.toPCD true) ∧
      (∀ b : {b // b ∈ N.boundary}, (φ.boundaryEquiv b).1.1 = Sum.inl b) :=
  let ⟨NR, φ, hG, hW, hB, _, hBnd⟩ := exact_readOff_iso N (alg1Reconstruct N.toPCD true)
    (alg1Reconstruct_symm_isExactTable N hc) hc.2.1
    (hc.1.hasNoIsolatedInternal_of_not_isSymmTrivialInternal hc.2.2.1)
  ⟨NR, φ, hG, hW, hB, hBnd⟩

/-- Symmetric-routing uniqueness clause of Theorem 2.1 (Main Theorem): any two
symmetric-compliant network graphs with the same Path Correlation Data along `eB` are isomorphic via
a `NetworkIso` extending `eB`. -/
theorem networkIso_of_samePCD_isSymmCompliant {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (N₁ : NetworkGraph V₁) (N₂ : NetworkGraph V₂)
    (hc₁ : N₁.IsSymmCompliant) (hc₂ : N₂.IsSymmCompliant)
    {eB : {b // b ∈ N₁.boundary} ≃ {b // b ∈ N₂.boundary}} (hsame : N₁.SamePCD N₂ eB) :
    ∃ φ : NetworkIso N₁ N₂, φ.boundaryEquiv = eB := by
  let zs₁ := (Finset.univ : Finset {b // b ∈ N₁.boundary}).toList
  let triples₁ := (Finset.univ : Finset ({b // b ∈ N₁.boundary} × {b // b ∈ N₁.boundary} ×
    {b // b ∈ N₁.boundary})).toList
  have hzs₁ : ∀ z, z ∈ zs₁ := fun z ↦ Finset.mem_toList.2 (Finset.mem_univ z)
  have htr₁ : ∀ t, t ∈ triples₁ := fun t ↦ Finset.mem_toList.2 (Finset.mem_univ t)
  have hzs₂ : ∀ z, z ∈ zs₁.map eB := fun z ↦
    List.mem_map.2 ⟨eB.symm z, hzs₁ _, eB.apply_symm_apply z⟩
  have htr₂ : ∀ t, t ∈ triples₁.map fun t ↦ (eB t.1, eB t.2.1, eB t.2.2) := fun ⟨a, b, c⟩ ↦
    List.mem_map.2 ⟨(eB.symm a, eB.symm b, eB.symm c), htr₁ _, by simp⟩
  have hpcd : N₁.toPCD = N₂.toPCD.comap eB := (samePCD_iff_toPCD_eq_comap N₁ N₂ eB).1 hsame
  refine readOff_iso_of_table_map N₁ N₂ _ _ (alg1Run_symm_isExactTable N₁ hc₁ hzs₁ htr₁) hc₁.2.1
    (hc₁.1.hasNoIsolatedInternal_of_not_isSymmTrivialInternal hc₁.2.2.1)
    (alg1Run_symm_isExactTable N₂ hc₂ hzs₂ htr₂) hc₂.2.1
    (hc₂.1.hasNoIsolatedInternal_of_not_isSymmTrivialInternal hc₂.2.2.1) eB ?_
  intro u v a δ; rw [hpcd]; exact alg1Run_comap eB N₂.toPCD true zs₁ triples₁ u v a δ

end SymmetricAlgorithm1

/-! ### Specialized Symmetric Reconstruction Algorithm (Algorithm 2) -/

section Algorithm2Defs

/-- Fuel-bounded depth-first search implementing `UpdatePath(R(u, v), a, δ, δ')` of
Algorithm 2 over a boundary enumeration `zs`, inserting `(a, δ)` into `R u v` and
`(a, pcd.routeLen v u - δ')` into `R v u` and propagating along both source trees. -/
noncomputable def updatePathSymmAux {B : Type*} (pcd : PCDData B) (zs : List B) :
    ℕ → ReconTable B → B → B → AlgLabel B → ℝ → ℝ → ReconTable B
  | 0, R, _, _, _, _, _ => R
  | fuel + 1, R, u, v, a, δ, δ' => by
    classical
    exact if u = v ∨ hasDist R u v δ then R
      else
        let R₁ := insertEntry (insertEntry R u v a δ) v u a (pcd.routeLen v u - δ')
        zs.foldl (fun acc z ↦
          let acc₁ := if u ≠ z ∧ δ ≤ pcd.pcdSrc u v z then
            updatePathSymmAux pcd zs fuel acc u z a δ δ' else acc
          if v ≠ z ∧ pcd.routeLen v u - δ' ≤ pcd.pcdSrc v u z then
            updatePathSymmAux pcd zs fuel acc₁ v z a
              (pcd.routeLen v u - δ') (pcd.routeLen u v - δ) else acc₁) R₁
lemma updatePathSymmAux_zero {B : Type*} (pcd : PCDData B) (zs : List B) (R : ReconTable B)
    (u v : B) (a : AlgLabel B) (δ δ' : ℝ) : updatePathSymmAux pcd zs 0 R u v a δ δ' = R := rfl
lemma updatePathSymmAux_succ {B : Type*} (pcd : PCDData B) (zs : List B) (fuel : ℕ)
    (R : ReconTable B) (u v : B) (a : AlgLabel B) (δ δ' : ℝ) :
    updatePathSymmAux pcd zs (fuel + 1) R u v a δ δ' = by
      classical
      exact if u = v ∨ hasDist R u v δ then R
        else
          let R₁ := insertEntry (insertEntry R u v a δ) v u a (pcd.routeLen v u - δ')
          zs.foldl (fun acc z ↦
            let acc₁ := if u ≠ z ∧ δ ≤ pcd.pcdSrc u v z then
              updatePathSymmAux pcd zs fuel acc u z a δ δ' else acc
            if v ≠ z ∧ pcd.routeLen v u - δ' ≤ pcd.pcdSrc v u z then
              updatePathSymmAux pcd zs fuel acc₁ v z a
                (pcd.routeLen v u - δ') (pcd.routeLen u v - δ) else acc₁) R₁ := rfl

/-- Specialized symmetric depth-first search `UpdatePath(R(u, v), a, δ, δ')` with fuel
`|B|² + 1`. -/
noncomputable def updatePathSymm {B : Type*} [Fintype B] (pcd : PCDData B) (zs : List B)
    (R : ReconTable B) (u v : B) (a : AlgLabel B) (δ δ' : ℝ) : ReconTable B :=
  updatePathSymmAux pcd zs (Fintype.card B * Fintype.card B + 1) R u v a δ δ'
lemma updatePathSymm_def {B : Type*} [Fintype B] (pcd : PCDData B) (zs : List B)
    (R : ReconTable B) (u v : B) (a : AlgLabel B) (δ δ' : ℝ) : updatePathSymm pcd zs R u v a δ δ' =
      updatePathSymmAux pcd zs (Fintype.card B * Fintype.card B + 1) R u v a δ δ' := rfl

/-- Single main-loop iteration of Algorithm 2 on a boundary triple
`(b₁, b₂, b₃)`, calling `updatePathSymm` once with `δ = pcd.pcdSrc b₁ b₂ b₃` and
`δ' = pcd.pcdRcv b₂ b₃ b₁`. -/
noncomputable def alg2Step {B : Type*} [Fintype B] (pcd : PCDData B) (zs : List B)
    (state : ReconTable B × ℕ) (t : B × B × B) : ReconTable B × ℕ := by
  classical
  exact if t.1 = t.2.1 ∨ t.1 = t.2.2 then state
    else
      (updatePathSymm pcd zs state.1 t.1 t.2.1 (Sum.inr state.2)
        (pcd.pcdSrc t.1 t.2.1 t.2.2) (pcd.pcdRcv t.2.1 t.2.2 t.1), state.2 + 1)
lemma alg2Step_def {B : Type*} [Fintype B] (pcd : PCDData B) (zs : List B)
    (state : ReconTable B × ℕ) (t : B × B × B) : alg2Step pcd zs state t = by
      classical
      exact if t.1 = t.2.1 ∨ t.1 = t.2.2 then state
        else
          (updatePathSymm pcd zs state.1 t.1 t.2.1 (Sum.inr state.2)
            (pcd.pcdSrc t.1 t.2.1 t.2.2) (pcd.pcdRcv t.2.1 t.2.2 t.1), state.2 + 1) := rfl

/-- Run Algorithm 2 over explicit boundary enumeration `zs` and triple list `triples`. -/
noncomputable def alg2Run {B : Type*} [Fintype B] (pcd : PCDData B) (zs : List B)
    (triples : List (B × B × B)) : ReconTable B :=
  (triples.foldl (alg2Step pcd zs) (initReconTable pcd, 0)).1
lemma alg2Run_def {B : Type*} [Fintype B] (pcd : PCDData B) (zs : List B)
    (triples : List (B × B × B)) : alg2Run pcd zs triples =
      (triples.foldl (alg2Step pcd zs) (initReconTable pcd, 0)).1 := rfl

/-- Canonical execution of Algorithm 2 using `Finset.univ.toList` for both boundary vertices and
boundary triples. -/
noncomputable def alg2Reconstruct {B : Type*} [Fintype B] (pcd : PCDData B) : ReconTable B :=
  alg2Run pcd (Finset.univ : Finset B).toList (Finset.univ : Finset (B × B × B)).toList
lemma alg2Reconstruct_def {B : Type*} [Fintype B] (pcd : PCDData B) : alg2Reconstruct pcd =
      alg2Run pcd (Finset.univ : Finset B).toList (Finset.univ : Finset (B × B × B)).toList := rfl

end Algorithm2Defs

section Algorithm2Proofs

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma insertEntry_subset {B : Type*} (R : ReconTable B) (u v : B) (a : AlgLabel B)
    (δ : ℝ) (p q : B) : R p q ⊆ insertEntry R u v a δ p q := fun e he ↦
  (mem_insertEntry_iff R u v p q a δ e).2 (Or.inr he)

private lemma foldl_updatePathSymmStep_subset {B : Type*} (pcd : PCDData B)
    (zs : List B) (fuel : ℕ)
    (ih : ∀ (R : ReconTable B) (u v : B) (a : AlgLabel B) (δ δ' : ℝ) (p q : B),
      R p q ⊆ updatePathSymmAux pcd zs fuel R u v a δ δ' p q)
    (u v : B) (a : AlgLabel B) (δ δ' : ℝ) (p q : B)
    {dec₁ : ∀ z, Decidable (u ≠ z ∧ δ ≤ pcd.pcdSrc u v z)}
    {dec₂ : ∀ z, Decidable (v ≠ z ∧ pcd.routeLen v u - δ' ≤ pcd.pcdSrc v u z)} :
    ∀ (l : List B) (acc : ReconTable B), acc p q ⊆ (l.foldl (fun acc z ↦
      let acc₁ := @ite _ (u ≠ z ∧ δ ≤ pcd.pcdSrc u v z) (dec₁ z)
        (updatePathSymmAux pcd zs fuel acc u z a δ δ') acc
      @ite _ (v ≠ z ∧ pcd.routeLen v u - δ' ≤ pcd.pcdSrc v u z) (dec₂ z)
        (updatePathSymmAux pcd zs fuel acc₁ v z a
          (pcd.routeLen v u - δ') (pcd.routeLen u v - δ)) acc₁) acc) p q := by
  intro l; induction l with
  | nil => intro _; exact Finset.Subset.refl _
  | cons z rest ih' =>
    intro acc
    set acc₁ := @ite _ (u ≠ z ∧ δ ≤ pcd.pcdSrc u v z) (dec₁ z)
      (updatePathSymmAux pcd zs fuel acc u z a δ δ') acc
    have h1 : acc p q ⊆ acc₁ p q := by
      dsimp only [acc₁]; split_ifs
      · exact ih acc u z a δ δ' p q
      · exact Finset.Subset.refl _
    have h2 : acc₁ p q ⊆ (@ite _ (v ≠ z ∧ pcd.routeLen v u - δ' ≤ pcd.pcdSrc v u z) (dec₂ z)
        (updatePathSymmAux pcd zs fuel acc₁ v z a
          (pcd.routeLen v u - δ') (pcd.routeLen u v - δ)) acc₁) p q := by
      split_ifs
      · exact ih acc₁ v z a _ _ p q
      · exact Finset.Subset.refl _
    exact h1.trans (h2.trans (ih' _))

private lemma updatePathSymmAux_subset {B : Type*} (pcd : PCDData B) (zs : List B) :
    ∀ (fuel : ℕ) (R : ReconTable B) (u v : B) (a : AlgLabel B) (δ δ' : ℝ) (p q : B),
      R p q ⊆ updatePathSymmAux pcd zs fuel R u v a δ δ' p q
  | 0, _, _, _, _, _, _, _, _ => Finset.Subset.refl _
  | fuel + 1, R, u, v, a, δ, δ', p, q => by
    classical
    rw [updatePathSymmAux_succ]; split_ifs
    · exact Finset.Subset.refl _
    · exact (insertEntry_subset R u v a δ p q).trans
        ((insertEntry_subset _ v u a (pcd.routeLen v u - δ') p q).trans
          (foldl_updatePathSymmStep_subset pcd zs fuel
            (updatePathSymmAux_subset pcd zs fuel) u v a δ δ' p q zs _))

private lemma updatePathSymm_subset {B : Type*} [Fintype B] (pcd : PCDData B)
    (zs : List B) (R : ReconTable B) (u v : B) (a : AlgLabel B) (δ δ' : ℝ) (p q : B) :
    R p q ⊆ updatePathSymm pcd zs R u v a δ δ' p q :=
  updatePathSymmAux_subset pcd zs _ R u v a δ δ' p q

private lemma alg2Step_subset {B : Type*} [Fintype B] (pcd : PCDData B)
    (zs : List B) (state : ReconTable B × ℕ) (t : B × B × B) (p q : B) :
    state.1 p q ⊆ (alg2Step pcd zs state t).1 p q := by
  classical
  rw [alg2Step_def]; by_cases h : t.1 = t.2.1 ∨ t.1 = t.2.2
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; exact updatePathSymm_subset pcd zs _ _ _ _ _ _ p q

private lemma foldl_alg2Step_subset {B : Type*} [Fintype B] (pcd : PCDData B)
    (zs : List B) (triples : List (B × B × B)) (state : ReconTable B × ℕ) (p q : B) :
    state.1 p q ⊆ (triples.foldl (alg2Step pcd zs) state).1 p q := by
  induction triples generalizing state with
  | nil => exact Finset.Subset.refl _
  | cons t rest ih => exact (alg2Step_subset pcd zs state t p q).trans (ih _)

private lemma hasDist_mono {B : Type*} {R₁ R₂ : ReconTable B} {u v : B} {δ : ℝ}
    (hsub : R₁ u v ⊆ R₂ u v) (h : hasDist R₁ u v δ) : hasDist R₂ u v δ :=
  let ⟨a, ha⟩ := h; ⟨a, hsub ha⟩

private lemma hasDist_updatePathSymm_self {B : Type*} [Fintype B] (pcd : PCDData B)
    (zs : List B) (R : ReconTable B) {u v : B} (huv : u ≠ v) (a : AlgLabel B) (δ δ' : ℝ) :
    hasDist (updatePathSymm pcd zs R u v a δ δ') u v δ := by
  classical
  rw [updatePathSymm_def, updatePathSymmAux_succ]
  by_cases h : u = v ∨ hasDist R u v δ
  · rw [ite_eq_left h]; exact h.resolve_left huv
  · rw [ite_eq_right h]; dsimp only
    set R₁ := insertEntry (insertEntry R u v a δ) v u a (pcd.routeLen v u - δ')
    have hmem₁ : (a, δ) ∈ R₁ u v := (mem_insertEntry_iff _ v u u v a _ _).2
      (Or.inr ((mem_insertEntry_iff R u v u v a δ _).2 (Or.inl ⟨rfl, rfl, rfl⟩)))
    exact ⟨a, foldl_updatePathSymmStep_subset pcd zs (Fintype.card B * Fintype.card B)
      (updatePathSymmAux_subset pcd zs _) u v a δ δ' u v zs R₁ hmem₁⟩

private def routeDist (N : NetworkGraph V) {u v : {b // b ∈ N.boundary}} (hne : u ≠ v) (x : V) :
    ℝ := prefixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 hne)).vertices x

private def routeSufDist (N : NetworkGraph V) {u v : {b // b ∈ N.boundary}} (hne : u ≠ v)
    (x : V) : ℝ := suffixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 hne)).vertices x

private lemma route_wt_pos (N : NetworkGraph V) {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) :
    ∀ e ∈ pathArcs (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices, 0 < N.weight e.1 e.2 :=
  fun _ he ↦ N.route_arcs_weight_pos u.2 v.2 (Subtype.coe_ne_coe.2 huv) he

private lemma route_prefixLen_eq_of_source (N : NetworkGraph V)
    {u v z : {b // b ∈ N.boundary}} (huv : u ≠ v) (huz : u ≠ z) {x : V}
    (hxv : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices)
    (hxz : x ∈ (N.route u.2 z.2 (Subtype.coe_ne_coe.2 huz)).vertices) :
    routeDist N huz x = routeDist N huv x := by
  have hpre := eq_prefix_of_same_head (N.route_vertices_nodup u.2 z.2 (Subtype.coe_ne_coe.2 huz))
    (N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv))
    (N.route_vertices_head? u.2 z.2 (Subtype.coe_ne_coe.2 huz))
    (N.route_vertices_head? u.2 v.2 (Subtype.coe_ne_coe.2 huv))
    (N.source_tree_consistent u.2 z.2 v.2 (Subtype.coe_ne_coe.2 huz) (Subtype.coe_ne_coe.2 huv))
    hxz hxv
  simp only [routeDist, prefixLen_def, hpre]

private lemma route_suffixLen_eq_of_receiver (N : NetworkGraph V)
    {u v z : {b // b ∈ N.boundary}} (huv : u ≠ v) (hzv : z ≠ v) {x : V}
    (hxu : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices)
    (hxz : x ∈ (N.route z.2 v.2 (Subtype.coe_ne_coe.2 hzv)).vertices) :
    routeSufDist N hzv x = routeSufDist N huv x := by
  have hsuf := eq_suffix_of_same_getLast (N.route_vertices_nodup z.2 v.2 (Subtype.coe_ne_coe.2 hzv))
    (N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv))
    (N.route_vertices_getLast? z.2 v.2 (Subtype.coe_ne_coe.2 hzv))
    (N.route_vertices_getLast? u.2 v.2 (Subtype.coe_ne_coe.2 huv))
    (N.receiver_tree_consistent v.2 z.2 u.2 (Subtype.coe_ne_coe.2 hzv)
      (Subtype.coe_ne_coe.2 huv)) hxz hxu
  simp only [routeSufDist, suffixLen_def, hsuf]

private lemma routeDist_add_routeSufDist (N : NetworkGraph V)
    {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) {x : V}
    (hx : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices) :
    routeDist N huv x + routeSufDist N huv x = N.routeLength u.1 v.1 :=
  (prefixLen_add_suffixLen N.weight (N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv))
    hx).trans (N.routeLength_eq u.2 v.2 (Subtype.coe_ne_coe.2 huv)).symm

private lemma routeDist_inj (N : NetworkGraph V) {u v : {b // b ∈ N.boundary}} (huv : u ≠ v)
    {x y : V} (hx : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices)
    (hy : y ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices)
    (heq : routeDist N huv x = routeDist N huv y) : x = y :=
  prefixLen_inj_of_nodup (N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv))
    (route_wt_pos N huv) hx hy heq

private lemma source_transfer_cond_iff (N : NetworkGraph V)
    {u v z : {b // b ∈ N.boundary}} (huv : u ≠ v) (huz : u ≠ z) {x : V}
    (hx : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices) :
    routeDist N huv x ≤ N.toPCD.pcdSrc u v z ↔
      x ∈ (N.route u.2 z.2 (Subtype.coe_ne_coe.2 huz)).vertices :=
  N.le_pcdSource_iff_mem_route u.2 v.2 z.2 (Subtype.coe_ne_coe.2 huv) (Subtype.coe_ne_coe.2 huz) hx

private noncomputable def missingPairs (N : NetworkGraph V)
    (R : ReconTable {b // b ∈ N.boundary}) (x : V) :
    Finset ({b // b ∈ N.boundary} × {b // b ∈ N.boundary}) := by
  classical
  exact Finset.univ.filter fun pq ↦
    ∃ h : pq.1 ≠ pq.2, x ∈ (N.route pq.1.2 pq.2.2 (Subtype.coe_ne_coe.2 h)).vertices ∧
      ¬ hasDist R pq.1 pq.2 (routeDist N h x)

private lemma missingPairs_card_le (N : NetworkGraph V) (R : ReconTable {b // b ∈ N.boundary})
    (x : V) : (missingPairs N R x).card ≤
      Fintype.card {b // b ∈ N.boundary} * Fintype.card {b // b ∈ N.boundary} := by
  classical exact (Finset.card_filter_le _ _).trans_eq (by simp [Fintype.card_prod])

private lemma missingPairs_anti (N : NetworkGraph V) {R₁ R₂ : ReconTable {b // b ∈ N.boundary}}
    (hsub : ∀ p q, R₁ p q ⊆ R₂ p q) (x : V) : missingPairs N R₂ x ⊆ missingPairs N R₁ x := by
  classical
  intro pq hpq; simp only [missingPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
  exact ⟨hpq.1, hpq.2.1, fun hd ↦ hpq.2.2 (hasDist_mono (hsub pq.1 pq.2) hd)⟩

private lemma missingPairs_insertEntry_card_lt (N : NetworkGraph V)
    (R : ReconTable {b // b ∈ N.boundary}) {u v : {b // b ∈ N.boundary}} (huv : u ≠ v)
    {x : V} (hx : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices)
    (hnot : ¬ hasDist R u v (routeDist N huv x)) (a : AlgLabel {b // b ∈ N.boundary}) :
    (missingPairs N (insertEntry R u v a (routeDist N huv x)) x).card <
      (missingPairs N R x).card := by
  classical
  refine Finset.card_lt_card ⟨missingPairs_anti N (insertEntry_subset R u v a _) x, fun hsub ↦ ?_⟩
  have hmem' := @hsub (u, v) (by
    simp only [missingPairs, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨huv, hx, hnot⟩)
  simp only [missingPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem'
  exact hmem'.2.2 ⟨a, (mem_insertEntry_iff R u v u v a _ _).2 (Or.inl ⟨rfl, rfl, rfl⟩)⟩

private theorem updatePathSymmAux_spec (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {x : V} (a : AlgLabel {b // b ∈ N.boundary}) :
    ∀ (fuel : ℕ) (R : ReconTable {b // b ∈ N.boundary}),
      (∀ (p q : {b // b ∈ N.boundary}) (hpq : p ≠ q),
        x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
        hasDist R q p (routeDist N hpq.symm x) → hasDist R p q (routeDist N hpq x)) →
      ∀ {u v : {b // b ∈ N.boundary}} (huv : u ≠ v),
        x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices →
        (missingPairs N R x).card ≤ fuel →
        let R' := updatePathSymmAux N.toPCD zs fuel R u v a
          (routeDist N huv x) (routeSufDist N huv.symm x)
        (∀ p q e, e ∈ R' p q → e ∈ R p q ∨
          ∃ (hpq : p ≠ q), x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices ∧
            e = (a, routeDist N hpq x) ∧ ¬ hasDist R p q (routeDist N hpq x)) ∧
        (¬ hasDist R u v (routeDist N huv x) →
          (a, routeDist N huv x) ∈ R' u v ∧ (a, routeDist N huv.symm x) ∈ R' v u) ∧
        (∀ (p q : {b // b ∈ N.boundary}) (hpq : p ≠ q),
          x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
          (a, routeDist N hpq x) ∈ R' p q → (a, routeDist N hpq x) ∉ R p q →
          (a, routeDist N hpq.symm x) ∈ R' q p) ∧
        (∀ (p q w : {b // b ∈ N.boundary}) (hpq : p ≠ q) (hpw : p ≠ w),
          x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
          x ∈ (N.route p.2 w.2 (Subtype.coe_ne_coe.2 hpw)).vertices →
          (a, routeDist N hpq x) ∈ R' p q → (a, routeDist N hpq x) ∉ R p q →
          hasDist R' p w (routeDist N hpw x)) := by
  intro fuel; induction fuel with
  | zero =>
    intro R _ u v huv hxv hfuel
    have hhas : hasDist R u v (routeDist N huv x) := by
      by_contra hnot
      have hmem : (u, v) ∈ missingPairs N R x := by
        classical simp only [missingPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨huv, hxv, hnot⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hfuel)] at hmem; exact Finset.notMem_empty _ hmem
    exact ⟨fun _ _ _ he ↦ Or.inl he, fun hnot ↦ (hnot hhas).elim,
      fun _ _ _ _ h1 h2 ↦ (h2 h1).elim, fun _ _ _ _ _ _ _ h1 h2 ↦ (h2 h1).elim⟩
  | succ fuel ih =>
    intro R hrev u v huv hxv hfuel; classical
    dsimp only; rw [updatePathSymmAux_succ]
    by_cases hstop : u = v ∨ hasDist R u v (routeDist N huv x)
    · rw [ite_eq_left hstop]
      exact ⟨fun _ _ _ he ↦ Or.inl he, fun hnot ↦ (hstop.elim huv hnot).elim,
        fun _ _ _ _ h1 h2 ↦ (h2 h1).elim, fun _ _ _ _ _ _ _ h1 h2 ↦ (h2 h1).elim⟩
    · rw [ite_eq_right hstop]
      have hnot : ¬ hasDist R u v (routeDist N huv x) := fun h ↦ hstop (Or.inr h)
      have hxvu : x ∈ (N.route v.2 u.2 (Subtype.coe_ne_coe.2 huv.symm)).vertices := by
        rw [hsym.2 u.2 v.2 (Subtype.coe_ne_coe.2 huv), List.mem_reverse]; exact hxv
      have hnot_rev : ¬ hasDist R v u (routeDist N huv.symm x) := fun hd ↦
        hnot (hrev u v huv hxv hd)
      set δ := routeDist N huv x
      set δ' := routeSufDist N huv.symm x
      have hlen_vu : N.toPCD.routeLen v u - δ' = routeDist N huv.symm x := by
        have hsum := routeDist_add_routeSufDist N huv.symm hxvu
        rw [NetworkGraph.toPCD_routeLen]; dsimp only [δ']; linarith
      have hlen_uv : N.toPCD.routeLen u v - δ = routeSufDist N huv x := by
        have hsum := routeDist_add_routeSufDist N huv hxv
        rw [NetworkGraph.toPCD_routeLen]; dsimp only [δ]; linarith
      set R₀ := insertEntry R u v a δ
      set R₁ := insertEntry R₀ v u a (N.toPCD.routeLen v u - δ')
      have hfuel₁ : (missingPairs N R₁ x).card ≤ fuel := by
        have hsub01 : ∀ p q, R₀ p q ⊆ R₁ p q := insertEntry_subset R₀ v u a _
        exact Nat.le_of_lt_succ ((Finset.card_le_card (missingPairs_anti N hsub01 x)).trans_lt
          (missingPairs_insertEntry_card_lt N R huv hxv hnot a) |>.trans_le hfuel)
      set step : ReconTable {b // b ∈ N.boundary} → {b // b ∈ N.boundary} →
          ReconTable {b // b ∈ N.boundary} := fun acc z ↦
        let acc₁ := if u ≠ z ∧ δ ≤ N.toPCD.pcdSrc u v z then
          updatePathSymmAux N.toPCD zs fuel acc u z a δ δ' else acc
        if v ≠ z ∧ N.toPCD.routeLen v u - δ' ≤ N.toPCD.pcdSrc v u z then
          updatePathSymmAux N.toPCD zs fuel acc₁ v z a
            (N.toPCD.routeLen v u - δ') (N.toPCD.routeLen u v - δ) else acc₁
      let Inv : ReconTable {b // b ∈ N.boundary} → Prop := fun acc ↦
        (∀ p q, R₁ p q ⊆ acc p q) ∧
        (∀ p q e, e ∈ acc p q → e ∈ R p q ∨
          ∃ (hpq : p ≠ q), x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices ∧
            e = (a, routeDist N hpq x) ∧ ¬ hasDist R p q (routeDist N hpq x)) ∧
        (∀ (p q : _) (hpq : p ≠ q), x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
          (a, routeDist N hpq x) ∈ acc p q → (a, routeDist N hpq x) ∉ R p q →
          (a, routeDist N hpq.symm x) ∈ acc q p) ∧
        (∀ (p q w : _) (hpq : p ≠ q) (hpw : p ≠ w),
          x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
          x ∈ (N.route p.2 w.2 (Subtype.coe_ne_coe.2 hpw)).vertices →
          (a, routeDist N hpq x) ∈ acc p q → (a, routeDist N hpq x) ∉ R₁ p q →
          hasDist acc p w (routeDist N hpw x))
      have hrev_of_Inv : ∀ acc, Inv acc → ∀ (p q : _) (hpq : p ≠ q),
          x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
          hasDist acc q p (routeDist N hpq.symm x) → hasDist acc p q (routeDist N hpq x) := by
        intro acc ⟨hsubR₁, hnew, hpair, _⟩ p q hpq hxp ⟨c, hc⟩
        by_cases hcR : (c, routeDist N hpq.symm x) ∈ R q p
        · obtain ⟨b, hb⟩ := hrev p q hpq hxp ⟨c, hcR⟩
          exact ⟨b, hsubR₁ p q ((insertEntry_subset R₀ v u a _ p q)
            (insertEntry_subset R u v a δ p q hb))⟩
        · rcases hnew q p _ hc with hold | ⟨_, hxq, heq, _⟩
          · exact (hcR hold).elim
          · obtain ⟨hca, _⟩ := Prod.mk.inj heq
            exact ⟨a, hpair q p hpq.symm hxq (hca ▸ hc) (hca ▸ hcR)⟩
      have hcall : ∀ (acc : ReconTable _) (u₀ v₀ : _) (h₀ : u₀ ≠ v₀)
          (hx₀ : x ∈ (N.route u₀.2 v₀.2 (Subtype.coe_ne_coe.2 h₀)).vertices), Inv acc →
          let acc' := updatePathSymmAux N.toPCD zs fuel acc u₀ v₀ a
            (routeDist N h₀ x) (routeSufDist N h₀.symm x)
          Inv acc' ∧ hasDist acc' u₀ v₀ (routeDist N h₀ x) := by
        intro acc u₀ v₀ h₀ hx₀ hInv
        obtain ⟨hsubR₁, hnew, hpair, hsrc⟩ := hInv
        have hsp := ih acc (hrev_of_Inv acc ⟨hsubR₁, hnew, hpair, hsrc⟩) h₀ hx₀
          ((Finset.card_le_card (missingPairs_anti N hsubR₁ x)).trans hfuel₁)
        set acc' := updatePathSymmAux N.toPCD zs fuel acc u₀ v₀ a
          (routeDist N h₀ x) (routeSufDist N h₀.symm x)
        have hs : ∀ p q, acc p q ⊆ acc' p q :=
          fun p q ↦ updatePathSymmAux_subset N.toPCD zs fuel acc u₀ v₀ a _ _ p q
        refine ⟨⟨fun p q ↦ (hsubR₁ p q).trans (hs p q), fun p q e he ↦ ?_,
          fun p q hpq hxp hm hnotR ↦ ?_, fun p q w hpq hpw hxp hxw hm hnoR₁ ↦ ?_⟩, ?_⟩
        · rcases hsp.1 p q e he with hold | ⟨hpq, hxp, heq, hno⟩
          · exact hnew p q e hold
          · exact Or.inr ⟨hpq, hxp, heq, fun hd ↦ hno (hasDist_mono
              ((insertEntry_subset R u v a δ p q).trans
                ((insertEntry_subset R₀ v u a _ p q).trans (hsubR₁ p q))) hd)⟩
        · by_cases hin : (a, routeDist N hpq x) ∈ acc p q
          · exact hs q p (hpair p q hpq hxp hin hnotR)
          · exact hsp.2.2.1 p q hpq hxp hm hin
        · by_cases hin : (a, routeDist N hpq x) ∈ acc p q
          · exact hasDist_mono (hs p w) (hsrc p q w hpq hpw hxp hxw hin hnoR₁)
          · exact hsp.2.2.2 p q w hpq hpw hxp hxw hm hin
        · by_cases hd : hasDist acc u₀ v₀ (routeDist N h₀ x)
          · exact hasDist_mono (hs u₀ v₀) hd
          · exact ⟨a, (hsp.2.1 hd).1⟩
      have hstep_inv : ∀ acc, Inv acc → ∀ z, Inv (step acc z) ∧
          (∀ (huz : u ≠ z), x ∈ (N.route u.2 z.2 (Subtype.coe_ne_coe.2 huz)).vertices →
            hasDist (step acc z) u z (routeDist N huz x)) ∧
          (∀ (hvz : v ≠ z), x ∈ (N.route v.2 z.2 (Subtype.coe_ne_coe.2 hvz)).vertices →
            hasDist (step acc z) v z (routeDist N hvz x)) := by
        intro acc hInv z
        set acc₁ := if u ≠ z ∧ δ ≤ N.toPCD.pcdSrc u v z then
          updatePathSymmAux N.toPCD zs fuel acc u z a δ δ' else acc
        have hacc₁ : Inv acc₁ ∧ (∀ (huz : u ≠ z),
            x ∈ (N.route u.2 z.2 (Subtype.coe_ne_coe.2 huz)).vertices →
            hasDist acc₁ u z (routeDist N huz x)) := by
          by_cases hc₁ : u ≠ z ∧ δ ≤ N.toPCD.pcdSrc u v z
          · have huz : u ≠ z := hc₁.1
            have hxuz := (source_transfer_cond_iff N huv huz hxv).1 hc₁.2
            have hxzu : x ∈ (N.route z.2 u.2 (Subtype.coe_ne_coe.2 huz.symm)).vertices := by
              rw [hsym.2 u.2 z.2 (Subtype.coe_ne_coe.2 huz), List.mem_reverse]; exact hxuz
            have heq : acc₁ = updatePathSymmAux N.toPCD zs fuel acc u z a
                (routeDist N huz x) (routeSufDist N huz.symm x) := by
              dsimp only [acc₁]
              rw [ite_eq_left hc₁, route_prefixLen_eq_of_source N huv huz hxv hxuz,
                route_suffixLen_eq_of_receiver N huv.symm huz.symm hxvu hxzu]
            rw [heq]; obtain ⟨hI₁, hd₁⟩ := hcall acc u z huz hxuz hInv; exact ⟨hI₁, fun _ _ ↦ hd₁⟩
          · rw [show acc₁ = acc from ite_eq_right hc₁]
            exact ⟨hInv, fun huz hxuz ↦
              (hc₁ ⟨huz, (source_transfer_cond_iff N huv huz hxv).2 hxuz⟩).elim⟩
        have hsub₁₂ : ∀ p q, acc₁ p q ⊆ step acc z p q := by
          intro p q; dsimp only [step]
          change acc₁ p q ⊆ (if v ≠ z ∧ N.toPCD.routeLen v u - δ' ≤ N.toPCD.pcdSrc v u z then
            updatePathSymmAux N.toPCD zs fuel acc₁ v z a _ _ else acc₁) p q
          split_ifs
          · exact updatePathSymmAux_subset N.toPCD zs fuel acc₁ v z a _ _ p q
          · exact Finset.Subset.refl _
        by_cases hc₂ : v ≠ z ∧ N.toPCD.routeLen v u - δ' ≤ N.toPCD.pcdSrc v u z
        · have hvz : v ≠ z := hc₂.1
          have hxvz := (source_transfer_cond_iff N huv.symm hvz hxvu).1 (hlen_vu ▸ hc₂.2)
          have hxzv : x ∈ (N.route z.2 v.2 (Subtype.coe_ne_coe.2 hvz.symm)).vertices := by
            rw [hsym.2 v.2 z.2 (Subtype.coe_ne_coe.2 hvz), List.mem_reverse]; exact hxvz
          have heq : step acc z = updatePathSymmAux N.toPCD zs fuel acc₁ v z a
              (routeDist N hvz x) (routeSufDist N hvz.symm x) := by
            dsimp only [step]
            change (if v ≠ z ∧ N.toPCD.routeLen v u - δ' ≤ N.toPCD.pcdSrc v u z then
              updatePathSymmAux N.toPCD zs fuel acc₁ v z a
                (N.toPCD.routeLen v u - δ') (N.toPCD.routeLen u v - δ) else acc₁) = _
            rw [ite_eq_left hc₂, hlen_vu, hlen_uv,
              route_prefixLen_eq_of_source N huv.symm hvz hxvu hxvz,
              route_suffixLen_eq_of_receiver N huv hvz.symm hxv hxzv]
          obtain ⟨hI₂, hd₂⟩ := hcall acc₁ v z hvz hxvz hacc₁.1
          exact ⟨heq ▸ hI₂, fun huz hxuz ↦ hasDist_mono (hsub₁₂ u z) (hacc₁.2 huz hxuz),
            fun _ _ ↦ heq ▸ hd₂⟩
        · have heq : step acc z = acc₁ := by
            dsimp only [step]
            change (if v ≠ z ∧ N.toPCD.routeLen v u - δ' ≤ N.toPCD.pcdSrc v u z then _ else acc₁) =
              acc₁
            exact ite_eq_right hc₂
          rw [heq]; refine ⟨hacc₁.1, hacc₁.2, fun hvz hxvz ↦ (hc₂ ⟨hvz, ?_⟩).elim⟩
          rw [hlen_vu]; exact (source_transfer_cond_iff N huv.symm hvz hxvu).2 hxvz
      have hfold_inv : ∀ (l : List _) acc, Inv acc → Inv (l.foldl step acc) ∧
          (∀ z ∈ l, ∀ (huz : u ≠ z), x ∈ (N.route u.2 z.2 (Subtype.coe_ne_coe.2 huz)).vertices →
            hasDist (l.foldl step acc) u z (routeDist N huz x)) ∧
          (∀ z ∈ l, ∀ (hvz : v ≠ z), x ∈ (N.route v.2 z.2 (Subtype.coe_ne_coe.2 hvz)).vertices →
            hasDist (l.foldl step acc) v z (routeDist N hvz x)) := by
        intro l; induction l with
        | nil => intro acc hI; exact ⟨hI, fun _ h ↦ (List.not_mem_nil h).elim,
            fun _ h ↦ (List.not_mem_nil h).elim⟩
        | cons z rest ih' =>
          intro acc hI
          obtain ⟨hIz, hdz₁, hdz₂⟩ := hstep_inv acc hI z
          obtain ⟨hIf, hdf₁, hdf₂⟩ := ih' (step acc z) hIz
          refine ⟨hIf, fun w hw huw hxw ↦ ?_, fun w hw hvw hxw ↦ ?_⟩
          · rcases List.mem_cons.1 hw with rfl | hwr
            · exact hasDist_mono (foldl_updatePathSymmStep_subset N.toPCD zs fuel
                (updatePathSymmAux_subset N.toPCD zs fuel) u v a δ δ' u w rest _) (hdz₁ huw hxw)
            · exact hdf₁ w hwr huw hxw
          · rcases List.mem_cons.1 hw with rfl | hwr
            · exact hasDist_mono (foldl_updatePathSymmStep_subset N.toPCD zs fuel
                (updatePathSymmAux_subset N.toPCD zs fuel) u v a δ δ' v w rest _) (hdz₂ hvw hxw)
            · exact hdf₂ w hwr hvw hxw
      have hInv₁ : Inv R₁ := by
        refine ⟨fun _ _ ↦ Finset.Subset.refl _, fun p q e he ↦ ?_, fun p q hpq _ hm hno ↦ ?_,
          fun _ _ _ _ _ _ _ h1 h2 ↦ (h2 h1).elim⟩
        · rcases (mem_insertEntry_iff R₀ v u p q a _ e).1 he with ⟨rfl, rfl, rfl⟩ | he₀
          · exact Or.inr ⟨huv.symm, hxvu, by rw [hlen_vu], hnot_rev⟩
          · rcases (mem_insertEntry_iff R u v p q a δ e).1 he₀ with ⟨rfl, rfl, rfl⟩ | hold
            · exact Or.inr ⟨huv, hxv, rfl, hnot⟩
            · exact Or.inl hold
        · rcases (mem_insertEntry_iff R₀ v u p q a _ _).1 hm with ⟨hp, hq, _⟩ | hm₀
          · subst p q; exact (mem_insertEntry_iff R₀ v u u v a _ _).2
              (Or.inr ((mem_insertEntry_iff R u v u v a δ _).2 (Or.inl ⟨rfl, rfl, rfl⟩)))
          · rcases (mem_insertEntry_iff R u v p q a δ _).1 hm₀ with ⟨hp, hq, _⟩ | hold
            · subst p q; exact (mem_insertEntry_iff R₀ v u v u a _ _).2
                (Or.inl ⟨rfl, rfl, by rw [hlen_vu]⟩)
            · exact (hno hold).elim
      obtain ⟨⟨_, hfnew, hfpair, hfsrc⟩, hfu, hfv⟩ := hfold_inv zs R₁ hInv₁
      let P : ReconTable {b // b ∈ N.boundary} → Prop := fun T ↦
        (∀ p q, ∀ e ∈ T p q, e ∈ R p q ∨
          ∃ (hpq : p ≠ q), x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices ∧
            e = (a, routeDist N hpq x) ∧ ¬ hasDist R p q (routeDist N hpq x)) ∧
        (¬ hasDist R u v δ → (a, δ) ∈ T u v ∧ (a, routeDist N huv.symm x) ∈ T v u) ∧
        (∀ (p q : _) (hpq : p ≠ q), x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
          (a, routeDist N hpq x) ∈ T p q → (a, routeDist N hpq x) ∉ R p q →
          (a, routeDist N hpq.symm x) ∈ T q p) ∧
        (∀ (p q w : _) (hpq : p ≠ q) (hpw : p ≠ w),
          x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
          x ∈ (N.route p.2 w.2 (Subtype.coe_ne_coe.2 hpw)).vertices →
          (a, routeDist N hpq x) ∈ T p q → (a, routeDist N hpq x) ∉ R p q →
          hasDist T p w (routeDist N hpw x))
      have hres : P (zs.foldl step R₁) := by
        refine ⟨hfnew, fun _ ↦ ⟨foldl_updatePathSymmStep_subset N.toPCD zs fuel
              (updatePathSymmAux_subset N.toPCD zs fuel) u v a δ δ' u v zs R₁
              ((mem_insertEntry_iff R₀ v u u v a _ _).2
                (Or.inr ((mem_insertEntry_iff R u v u v a δ _).2 (Or.inl ⟨rfl, rfl, rfl⟩)))),
            foldl_updatePathSymmStep_subset N.toPCD zs fuel
              (updatePathSymmAux_subset N.toPCD zs fuel) u v a δ δ' v u zs R₁
              ((mem_insertEntry_iff R₀ v u v u a _ _).2 (Or.inl ⟨rfl, rfl, by rw [hlen_vu]⟩))⟩,
          hfpair, fun p q w hpq hpw hxp hxw hm hnotR ↦ ?_⟩
        by_cases hin : (a, routeDist N hpq x) ∈ R₁ p q
        · rcases (mem_insertEntry_iff R₀ v u p q a _ _).1 hin with ⟨hp, hq, _⟩ | hm₀
          · subst p q; exact hfv w (hzs w) hpw hxw
          · rcases (mem_insertEntry_iff R u v p q a δ _).1 hm₀ with ⟨hp, hq, _⟩ | hold
            · subst p q; exact hfu w (hzs w) hpw hxw
            · exact (hnotR hold).elim
        · exact hfsrc p q w hpq hpw hxp hxw hm hin
      change P _; convert (id hres : P (zs.foldl step R₁)) using 1
      congr 1; funext acc z; dsimp only [step]; split_ifs <;> rfl

private def LabelsBounded {B : Type*} (R : ReconTable B) (bound : ℕ) : Prop :=
  ∀ u v k δ, (Sum.inr k, δ) ∈ R u v → k < bound
private lemma initReconTable_symmSound (N : NetworkGraph V) (hsym : N.HasSymmetricRouting) :
    IsSymmSoundTable N (initReconTable N.toPCD) :=
  alg1Run_symmSound N hsym (fun z ↦ Finset.mem_toList.2 (Finset.mem_univ z)) []
private lemma initReconTable_labelsBounded (N : NetworkGraph V) :
    LabelsBounded (initReconTable N.toPCD) 0 := fun u v k δ hm ↦ by
  rcases (mem_initReconTable_iff N.toPCD u v _).1 hm with ⟨_, h | h⟩ <;>
    exact absurd (Prod.mk.inj h).1 Sum.inr_ne_inl

private lemma updatePathSymm_preserves_symmSound_of_coherent (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {R : ReconTable {b // b ∈ N.boundary}} (hS : IsSymmSoundTable N R)
    {k : ℕ} {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) {x : V}
    (hxv : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices)
    (hcoh : ∀ {p q : {b // b ∈ N.boundary}} (hpq : p ≠ q) {y : V},
      y ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
      (Sum.inr k, routeDist N hpq y) ∈ R p q → y = x) :
    let R' := updatePathSymm N.toPCD zs R u v (Sum.inr k)
      (routeDist N huv x) (routeSufDist N huv.symm x)
    IsSymmSoundTable N R' ∧
      (∀ p q e, e ∈ R' p q → e ∈ R p q ∨
        ∃ (hpq : p ≠ q), x ∈ N.internalVertices ∧
          x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices ∧
          e = (Sum.inr k, routeDist N hpq x) ∧ ¬ hasDist R p q (routeDist N hpq x)) := by
  by_cases hxB : x ∈ N.boundary
  · have hhas : hasDist R u v (routeDist N huv x) :=
      hasDist_of_mem_boundary N hS.toIsSoundTable huv hxv hxB
    have heq : updatePathSymm N.toPCD zs R u v (Sum.inr k)
        (routeDist N huv x) (routeSufDist N huv.symm x) = R := by
      classical rw [updatePathSymm_def, updatePathSymmAux_succ, ite_eq_left (Or.inr hhas)]
    dsimp only; rw [heq]; exact ⟨hS, fun _ _ _ he ↦ Or.inl he⟩
  · have hxI : x ∈ N.internalVertices := N.mem_internalVertices_iff.2 hxB
    have hrev_R : ∀ (p q : {b // b ∈ N.boundary}) (hpq : p ≠ q),
        x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
        hasDist R q p (routeDist N hpq.symm x) → hasDist R p q (routeDist N hpq x) := by
      intro p q hpq hxp ⟨c, hc⟩
      have hxq : x ∈ (N.route q.2 p.2 (Subtype.coe_ne_coe.2 hpq.symm)).vertices := by
        rw [hsym.2 p.2 q.2 (Subtype.coe_ne_coe.2 hpq), List.mem_reverse]; exact hxp
      exact ⟨c, hS.rev_closed hpq.symm hxI hxq hc⟩
    have hspec := updatePathSymmAux_spec N hsym hzs (Sum.inr k)
      (Fintype.card {b // b ∈ N.boundary} * Fintype.card {b // b ∈ N.boundary} + 1)
      R hrev_R huv hxv ((missingPairs_card_le N R x).trans (Nat.le_succ _))
    set R' := updatePathSymm N.toPCD zs R u v (Sum.inr k)
      (routeDist N huv x) (routeSufDist N huv.symm x)
    have hsub : ∀ p q, R p q ⊆ R' p q := fun p q ↦ updatePathSymm_subset N.toPCD zs R u v _ _ _ p q
    have hnew : ∀ p q e, e ∈ R' p q → e ∈ R p q ∨ ∃ (hpq : p ≠ q), x ∈ N.internalVertices ∧
          x ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices ∧
          e = (Sum.inr k, routeDist N hpq x) ∧ ¬ hasDist R p q (routeDist N hpq x) :=
      fun p q e he ↦ (hspec.1 p q e he).imp id fun ⟨hpq, hxp, heq, hno⟩ ↦ ⟨hpq, hxI, hxp, heq, hno⟩
    have hrev' : ∀ {p q : {b // b ∈ N.boundary}} (hpq : p ≠ q) {a y}, y ∈ N.internalVertices →
        y ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
        (a, routeDist N hpq y) ∈ R' p q → (a, routeDist N hpq.symm y) ∈ R' q p := by
      intro p q hpq a y hyI hyp hmem
      rcases hnew p q _ hmem with hold | ⟨_, _, hxp, heq, hno⟩
      · exact hsub q p (hS.rev_closed hpq hyI hyp hold)
      · obtain ⟨rfl, hdy⟩ := Prod.mk.inj heq
        have hyx : y = x := routeDist_inj N hpq hyp hxp hdy; subst hyx
        exact hspec.2.2.1 p q hpq hxp hmem fun hm ↦ hno ⟨_, hm⟩
    have hsrc' : ∀ {p q w : {b // b ∈ N.boundary}} (hpq : p ≠ q) (hpw : p ≠ w) {a y},
        y ∈ N.internalVertices → y ∈ (N.route p.2 q.2 (Subtype.coe_ne_coe.2 hpq)).vertices →
        y ∈ (N.route p.2 w.2 (Subtype.coe_ne_coe.2 hpw)).vertices →
        (a, routeDist N hpq y) ∈ R' p q → (a, routeDist N hpw y) ∈ R' p w := by
      intro p q w hpq hpw a y hyI hyq hyw hmem
      rcases hnew p q _ hmem with hold | ⟨_, _, hxp, heq, hno⟩
      · exact hsub p w (hS.source_closed hpq hpw hyI hyq hyw hold)
      · obtain ⟨rfl, hdy⟩ := Prod.mk.inj heq
        have hyx : y = x := routeDist_inj N hpq hyq hxp hdy; subst hyx
        obtain ⟨b, hb⟩ := hspec.2.2.2 p q w hpq hpw hxp hyw hmem (fun h ↦ hno ⟨_, h⟩)
        rcases hnew p w (b, routeDist N hpw y) hb with hbold | ⟨_, _, _, hbeq, _⟩
        · exact (hno ⟨b, hS.source_closed hpw hpq hyI hyw hxp hbold⟩).elim
        · rwa [(Prod.mk.inj hbeq).1] at hb
    refine ⟨{
      diag_empty := fun p ↦ by
        ext e; simp only [Finset.notMem_empty, iff_false]; intro he
        rcases hnew p p e he with hold | ⟨hpp, _⟩
        · rw [hS.diag_empty p] at hold; exact Finset.notMem_empty _ hold
        · exact hpp rfl
      mem_exists_vertex := fun {p q} hpq {a δ} he ↦ (hnew p q (a, δ) he).elim
        (fun hold ↦ hS.mem_exists_vertex hpq hold)
        fun ⟨_, _, hxp, heq, _⟩ ↦ ⟨x, hxp, (Prod.mk.inj heq).2⟩
      start_mem := fun hpq ↦ hsub _ _ (hS.start_mem hpq)
      end_mem := fun hpq ↦ hsub _ _ (hS.end_mem hpq)
      inl_eq_endpoints := fun {p q b} hpq {δ} he ↦ (hnew p q (Sum.inl b, δ) he).elim
        (fun hold ↦ hS.inl_eq_endpoints hpq hold) fun ⟨_, _, _, heq, _⟩ ↦
          absurd (Prod.mk.inj heq).1 Sum.inl_ne_inr
      dist_unique := fun {p q a₁ a₂ δ} h1 h2 ↦ by
        rcases hnew p q (a₁, δ) h1 with h1old | ⟨_, _, _, h1eq, h1no⟩ <;>
        rcases hnew p q (a₂, δ) h2 with h2old | ⟨_, _, _, h2eq, h2no⟩
        · exact hS.dist_unique h1old h2old
        · exact (h2no ⟨a₁, (Prod.mk.inj h2eq).2 ▸ h1old⟩).elim
        · exact (h1no ⟨a₂, (Prod.mk.inj h1eq).2 ▸ h2old⟩).elim
        · exact (Prod.mk.inj h1eq).1.trans (Prod.mk.inj h2eq).1.symm
      label_coherence := fun {p₁ q₁ p₂ q₂} h₁ h₂ {m x₁ x₂} hx₁ hx₂ hm₁ hm₂ ↦ by
        rcases hnew p₁ q₁ _ hm₁ with h1old | ⟨_, _, hxp₁, h1eq, _⟩ <;>
        rcases hnew p₂ q₂ _ hm₂ with h2old | ⟨_, _, hxp₂, h2eq, _⟩
        · exact hS.label_coherence h₁ h₂ hx₁ hx₂ h1old h2old
        · have he₁ := hcoh h₁ hx₁ (Sum.inr.inj (Prod.mk.inj h2eq).1 ▸ h1old)
          exact ⟨he₁.trans (routeDist_inj N h₂ hx₂ hxp₂ (Prod.mk.inj h2eq).2).symm, he₁ ▸ hxI⟩
        · have he₁ := routeDist_inj N h₁ hx₁ hxp₁ (Prod.mk.inj h1eq).2
          have he₂ := hcoh h₂ hx₂ (Sum.inr.inj (Prod.mk.inj h1eq).1 ▸ h2old)
          exact ⟨he₁.trans he₂.symm, he₁ ▸ hxI⟩
        · have he₁ := routeDist_inj N h₁ hx₁ hxp₁ (Prod.mk.inj h1eq).2
          exact ⟨he₁.trans (routeDist_inj N h₂ hx₂ hxp₂ (Prod.mk.inj h2eq).2).symm, he₁ ▸ hxI⟩
      source_closed := fun {p q w} hpq hpw {a y} hyI hyq hyw hmem ↦
        hsrc' hpq hpw hyI hyq hyw hmem
      receiver_closed := fun {p q w} hpq hwq {a y} hyI hyq hyw hmem ↦ by
        have hqp : y ∈ (N.route q.2 p.2 (Subtype.coe_ne_coe.2 hpq.symm)).vertices := by
          rw [hsym.2 p.2 q.2 (Subtype.coe_ne_coe.2 hpq), List.mem_reverse]; exact hyq
        have hqw : y ∈ (N.route q.2 w.2 (Subtype.coe_ne_coe.2 hwq.symm)).vertices := by
          rw [hsym.2 w.2 q.2 (Subtype.coe_ne_coe.2 hwq), List.mem_reverse]; exact hyw
        exact hrev' hwq.symm hyI hqw (hsrc' hpq.symm hwq.symm hyI hqp hqw (hrev' hpq hyI hyq hmem))
      rev_closed := fun {p q} hpq {a y} hyI hyp hmem ↦ hrev' hpq hyI hyp hmem
    }, hnew⟩

private lemma sourceJunction_eq_receiverJunction (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) {b₁ b₂ b₃ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hb₃ : b₃ ∈ N.boundary) (h₁₂ : b₁ ≠ b₂) (h₁₃ : b₁ ≠ b₃) :
    N.sourceJunction hb₁ hb₂ hb₃ h₁₂ h₁₃ =
      N.receiverJunction hb₂ hb₃ hb₁ h₁₂.symm h₁₃.symm := by
  have hcs : commonSuffix (N.route hb₂ hb₁ h₁₂.symm).vertices (N.route hb₃ hb₁ h₁₃.symm).vertices =
      (commonPrefix (N.route hb₁ hb₂ h₁₂).vertices (N.route hb₁ hb₃ h₁₃).vertices).reverse := by
    rw [commonSuffix_def, hsym.2 hb₁ hb₂ h₁₂, hsym.2 hb₁ hb₃ h₁₃,
      List.reverse_reverse, List.reverse_reverse]
  rw [NetworkGraph.sourceJunction_def, NetworkGraph.receiverJunction_def]
  have hne := (commonPrefix_ne_nil_of_head? (N.route_vertices_head? hb₁ hb₂ h₁₂)
    (N.route_vertices_head? hb₁ hb₃ h₁₃)).1
  have hhead : ∀ {l₁ l₂ : List V} (hl : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
      l₁.head h1 = l₂.head h2 := by rintro _ _ rfl _ _; rfl
  rw [hhead hcs _ (by simpa [List.reverse_eq_nil_iff] using hne), List.head_reverse]

private lemma alg2Step_preserves_symmSound (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {state : ReconTable {b // b ∈ N.boundary} × ℕ}
    (hS : IsSymmSoundTable N state.1) (hB : LabelsBounded state.1 state.2)
    (t : {b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary}) :
    let st' := alg2Step N.toPCD zs state t
    IsSymmSoundTable N st'.1 ∧ LabelsBounded st'.1 st'.2 := by
  classical
  rcases state with ⟨R, nextId⟩; rcases t with ⟨b₁, b₂, b₃⟩
  dsimp only; rw [alg2Step_def]
  by_cases hskip : b₁ = b₂ ∨ b₁ = b₃
  · rw [ite_eq_left hskip]; exact ⟨hS, hB⟩
  · rw [ite_eq_right hskip]
    have h₁₂ : b₁ ≠ b₂ := fun h ↦ hskip (Or.inl h)
    have h₁₃ : b₁ ≠ b₃ := fun h ↦ hskip (Or.inr h)
    set x := N.sourceJunction b₁.2 b₂.2 b₃.2 (Subtype.coe_ne_coe.2 h₁₂) (Subtype.coe_ne_coe.2 h₁₃)
    have hx₁ := N.sourceJunction_mem_left b₁.2 b₂.2 b₃.2
      (Subtype.coe_ne_coe.2 h₁₂) (Subtype.coe_ne_coe.2 h₁₃)
    have hδ₁ : N.toPCD.pcdSrc b₁ b₂ b₃ = routeDist N h₁₂ x :=
      (N.prefixLen_sourceJunction_eq_pcdSource _ _ _ _ _).symm
    have hxy := sourceJunction_eq_receiverJunction N hsym b₁.2 b₂.2 b₃.2
      (Subtype.coe_ne_coe.2 h₁₂) (Subtype.coe_ne_coe.2 h₁₃)
    have hδ₂ : N.toPCD.pcdRcv b₂ b₃ b₁ = routeSufDist N h₁₂.symm x := by
      rw [NetworkGraph.toPCD_pcdRcv, routeSufDist]; dsimp only [x]; rw [hxy]
      exact (N.suffixLen_receiverJunction_eq_pcdReceiver b₂.2 b₃.2 b₁.2
        (Subtype.coe_ne_coe.2 h₁₂.symm) (Subtype.coe_ne_coe.2 h₁₃.symm)).symm
    rw [hδ₁, hδ₂]
    obtain ⟨hS', hnew⟩ := updatePathSymm_preserves_symmSound_of_coherent N hsym hzs hS h₁₂ hx₁
      (fun {p q} _ {_} _ hm ↦ (Nat.lt_irrefl nextId (hB p q nextId _ hm)).elim)
    refine ⟨hS', fun p q m δ hm ↦ ?_⟩
    rcases hnew p q _ hm with hold | ⟨_, _, _, heq, _⟩
    · exact (hB p q m δ hold).trans (Nat.lt_succ_self _)
    · rw [Sum.inr.inj (Prod.mk.inj heq).1]; exact Nat.lt_succ_self _

/-- Symmetric-routing soundness (including reversal closure) of Algorithm 2 (`alg2Run`). -/
theorem alg2Run_symmSound (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    (triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})) :
    IsSymmSoundTable N (alg2Run N.toPCD zs triples) := by
  suffices h : ∀ (st : ReconTable _ × ℕ), IsSymmSoundTable N st.1 → LabelsBounded st.1 st.2 →
      IsSymmSoundTable N (triples.foldl (alg2Step N.toPCD zs) st).1 ∧
      LabelsBounded (triples.foldl (alg2Step N.toPCD zs) st).1
        (triples.foldl (alg2Step N.toPCD zs) st).2 from
    (h (initReconTable N.toPCD, 0) (initReconTable_symmSound N hsym)
      (initReconTable_labelsBounded N)).1
  induction triples with
  | nil => intro st hS hB; exact ⟨hS, hB⟩
  | cons t rest ih =>
    intro st hS hB
    obtain ⟨hS', hB'⟩ := alg2Step_preserves_symmSound N hsym hzs hS hB t
    exact ih _ hS' hB'

/-- Every `(b₁ ≺ b₂, b₃)`-junction distance is recorded on `(b₁, b₂)` in the output of Algorithm 2
whenever `(b₁, b₂, b₃) ∈ triples` and `b₁ ≠ b₂`, `b₁ ≠ b₃`. -/
theorem alg2Run_sourceJunction_mem (N : NetworkGraph V) (zs : List {b // b ∈ N.boundary})
    {triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})}
    {b₁ b₂ b₃ : {b // b ∈ N.boundary}} (ht : (b₁, b₂, b₃) ∈ triples)
    (h₁₂ : b₁ ≠ b₂) (h₁₃ : b₁ ≠ b₃) :
    hasDist (alg2Run N.toPCD zs triples) b₁ b₂ (N.pcdSource b₁.1 b₂.1 b₃.1) := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem ht
  rw [alg2Run_def, List.foldl_append, List.foldl_cons]
  have hstep : hasDist (alg2Step N.toPCD zs
      (pre.foldl (alg2Step N.toPCD zs) (initReconTable N.toPCD, 0)) (b₁, b₂, b₃)).1 b₁ b₂
      (N.pcdSource b₁.1 b₂.1 b₃.1) := by
    rw [alg2Step_def]
    have hnot : ¬ (b₁ = b₂ ∨ b₁ = b₃) := fun h ↦ h.elim h₁₂ h₁₃
    rw [ite_eq_right hnot]
    exact hasDist_updatePathSymm_self N.toPCD zs _ h₁₂ _ _ _
  exact hasDist_mono (foldl_alg2Step_subset N.toPCD zs suf _ b₁ b₂) hstep

/-- Exactness of Algorithm 2 (`alg2Run`) on any symmetric-compliant network graph. -/
theorem alg2Run_isExactTable (N : NetworkGraph V) (hc : N.IsSymmCompliant)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})}
    (htriples : ∀ t, t ∈ triples) :
    IsExactTable N (alg2Run N.toPCD zs triples) :=
  symm_isExactTable_of_table N hc (alg2Run N.toPCD zs triples)
    (alg2Run_symmSound N hc.1 hzs triples)
    (fun h₁₂ h₁₃ ↦ alg2Run_sourceJunction_mem N zs (htriples _) h₁₂ h₁₃)

/-- Exactness of canonical `alg2Reconstruct N.toPCD` on any symmetric-compliant network graph. -/
theorem alg2Reconstruct_isExactTable (N : NetworkGraph V) (hc : N.IsSymmCompliant) :
    IsExactTable N (alg2Reconstruct N.toPCD) :=
  alg2Run_isExactTable N hc (fun _ ↦ Finset.mem_toList.2 (Finset.mem_univ _))
    (fun _ ↦ Finset.mem_toList.2 (Finset.mem_univ _))

/-- Reading off `alg2Reconstruct N.toPCD` reconstructs any symmetric-compliant network graph `N` up
to a `NetworkIso` fixing all boundary vertices. -/
theorem alg2Reconstruct_iso (N : NetworkGraph V) (hc : N.IsSymmCompliant) :
    ∃ (NR : NetworkGraph {a // a ∈ activeLabels (alg2Reconstruct N.toPCD)})
      (φ : NetworkIso N NR),
      NR.graph = readOffGraph (alg2Reconstruct N.toPCD) ∧
      NR.weight = readOffWeight (alg2Reconstruct N.toPCD) ∧
      NR.boundary = readOffBoundary (alg2Reconstruct N.toPCD) ∧
      (∀ b : {b // b ∈ N.boundary}, (φ.boundaryEquiv b).1.1 = Sum.inl b) :=
  let ⟨NR, φ, hG, hW, hB, _, hBnd⟩ := exact_readOff_iso N (alg2Reconstruct N.toPCD)
    (alg2Reconstruct_isExactTable N hc) hc.2.1
    (hc.1.hasNoIsolatedInternal_of_not_isSymmTrivialInternal hc.2.2.1)
  ⟨NR, φ, hG, hW, hB, hBnd⟩

/-- Upper bound `|V^I| * |V^B|²` on the total number of internal-vertex insertions performed by
Algorithm 2 across all boundary pairs. -/
theorem alg2Run_internal_insertions_le (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    (triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})) :
    ∑ u : {b // b ∈ N.boundary}, ∑ v : {b // b ∈ N.boundary},
      ((alg2Run N.toPCD zs triples u v).filter fun e ↦ e.1.isRight).card ≤
      N.internalVertices.card * N.boundary.card ^ 2 := by
  set R := alg2Run N.toPCD zs triples
  have hpair : ∀ u v : {b // b ∈ N.boundary},
      ((R u v).filter fun e ↦ e.1.isRight).card ≤ N.internalVertices.card := by
    classical
    have hS := (alg2Run_symmSound N hsym hzs triples).toIsSoundTable
    intro u v; by_cases huv : u = v
    · subst huv; dsimp only [R]; rw [hS.diag_empty u]; simp
    · let S := (R u v).filter fun e ↦ e.1.isRight
      have hex : ∀ e ∈ S, ∃ x ∈ N.internalVertices,
          x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices ∧
          e.2 = prefixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices x := by
        intro ⟨a, δ⟩ he; simp only [S, Finset.mem_filter] at he
        rcases a with b | k
        · simp at he
        · obtain ⟨x, hx, hδ⟩ := hS.mem_exists_vertex huv he.1
          exact ⟨x, (hS.label_coherence huv huv hx hx (hδ ▸ he.1) (hδ ▸ he.1)).2, hx, hδ⟩
      refine Finset.card_le_card_of_injOn (fun e ↦ if h : e ∈ S then (hex e h).choose else u.1)
        (fun e he ↦ by
          have he' : e ∈ S := Finset.mem_coe.1 he
          dsimp only; rw [dite_eq_left he']; exact (hex e he').choose_spec.1)
        (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
      have h1 : e₁ ∈ S := Finset.mem_coe.1 he₁
      have h2 : e₂ ∈ S := Finset.mem_coe.1 he₂
      dsimp only at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq
      have hs₁ := (hex e₁ h1).choose_spec; have hs₂ := (hex e₂ h2).choose_spec
      have hd : e₁.2 = e₂.2 := hs₁.2.2.trans ((congrArg _ heq).trans hs₂.2.2.symm)
      exact Prod.ext
        (hS.dist_unique (Finset.mem_filter.1 h1).1 (hd ▸ (Finset.mem_filter.1 h2).1)) hd
  exact (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpair u v).trans_eq
    (by simp [Finset.sum_const, smul_eq_mul]; ring)

end Algorithm2Proofs

section Algorithm2Naturality

private lemma sumMap_id_injective {B₁ B₂ : Type*} (e : B₁ ≃ B₂) :
    Function.Injective (Sum.map e (id : ℕ → ℕ)) :=
  e.injective.sumMap Function.injective_id

private lemma insertEntry_comap {B₁ B₂ : Type*} (e : B₁ ≃ B₂) (R₁ : ReconTable B₁)
    (R₂ : ReconTable B₂)
    (hR : ∀ u v a δ, (a, δ) ∈ R₁ u v ↔ (Sum.map e id a, δ) ∈ R₂ (e u) (e v))
    (u₀ v₀ : B₁) (a₀ : AlgLabel B₁) (δ₀ : ℝ) :
    ∀ u v a δ, (a, δ) ∈ insertEntry R₁ u₀ v₀ a₀ δ₀ u v ↔
      (Sum.map e id a, δ) ∈ insertEntry R₂ (e u₀) (e v₀) (Sum.map e id a₀) δ₀ (e u) (e v) := by
  intro u v a δ
  have hinj := sumMap_id_injective e
  simp only [mem_insertEntry_iff, e.apply_eq_iff_eq, Prod.mk.injEq, hinj.eq_iff, hR u v a δ]

private lemma updatePathSymmAux_comap {B₁ B₂ : Type*} (e : B₁ ≃ B₂) (D : PCDData B₂)
    (zs₁ : List B₁) :
    ∀ (fuel : ℕ) (R₁ : ReconTable B₁) (R₂ : ReconTable B₂),
      (∀ u v a δ, (a, δ) ∈ R₁ u v ↔ (Sum.map e id a, δ) ∈ R₂ (e u) (e v)) →
      ∀ (u₀ v₀ : B₁) (a₀ : AlgLabel B₁) (δ₀ δ₀' : ℝ) (u v : B₁) (a : AlgLabel B₁) (δ : ℝ),
        (a, δ) ∈ updatePathSymmAux (D.comap e) zs₁ fuel R₁ u₀ v₀ a₀ δ₀ δ₀' u v ↔
        (Sum.map e id a, δ) ∈ updatePathSymmAux D (zs₁.map e) fuel R₂
          (e u₀) (e v₀) (Sum.map e id a₀) δ₀ δ₀' (e u) (e v) := by
  intro fuel; induction fuel with
  | zero => intro R₁ R₂ hR _ _ _ _ _ u v a δ; exact hR u v a δ
  | succ fuel ih =>
    intro R₁ R₂ hR u₀ v₀ a₀ δ₀ δ₀' u v a δ
    classical
    have hhas : hasDist R₁ u₀ v₀ δ₀ ↔ hasDist R₂ (e u₀) (e v₀) δ₀ := by
      simp only [hasDist_iff]
      refine ⟨fun ⟨c, hc⟩ ↦ ⟨Sum.map e id c, (hR _ _ _ _).1 hc⟩, fun ⟨c', hc'⟩ ↦ ?_⟩
      rcases c' with b' | k
      · obtain ⟨b, rfl⟩ := e.surjective b'; exact ⟨Sum.inl b, (hR _ _ _ _).2 hc'⟩
      · exact ⟨Sum.inr k, (hR _ _ _ _).2 hc'⟩
    rw [updatePathSymmAux_succ, updatePathSymmAux_succ]
    by_cases hst : u₀ = v₀ ∨ hasDist R₁ u₀ v₀ δ₀
    · have hst' : e u₀ = e v₀ ∨ hasDist R₂ (e u₀) (e v₀) δ₀ := hst.imp (congrArg e) hhas.1
      rw [ite_eq_left hst, ite_eq_left hst']; exact hR u v a δ
    · have hst' : ¬ (e u₀ = e v₀ ∨ hasDist R₂ (e u₀) (e v₀) δ₀) := fun h ↦
        hst (h.imp (fun he ↦ e.injective he) hhas.2)
      rw [ite_eq_right hst, ite_eq_right hst']
      have hfold : ∀ (l : List B₁) (A₁ : ReconTable B₁) (A₂ : ReconTable B₂),
          (∀ p q c w, (c, w) ∈ A₁ p q ↔ (Sum.map e id c, w) ∈ A₂ (e p) (e q)) →
          ∀ p q c w, (c, w) ∈ (l.foldl (fun acc z ↦
              let acc₁ := if u₀ ≠ z ∧ δ₀ ≤ (D.comap e).pcdSrc u₀ v₀ z then
                updatePathSymmAux (D.comap e) zs₁ fuel acc u₀ z a₀ δ₀ δ₀' else acc
              if v₀ ≠ z ∧ (D.comap e).routeLen v₀ u₀ - δ₀' ≤ (D.comap e).pcdSrc v₀ u₀ z then
                updatePathSymmAux (D.comap e) zs₁ fuel acc₁ v₀ z a₀
                  ((D.comap e).routeLen v₀ u₀ - δ₀') ((D.comap e).routeLen u₀ v₀ - δ₀)
              else acc₁) A₁) p q ↔
            (Sum.map e id c, w) ∈ ((l.map e).foldl (fun acc z' ↦
              let acc₁ := if e u₀ ≠ z' ∧ δ₀ ≤ D.pcdSrc (e u₀) (e v₀) z' then
                updatePathSymmAux D (zs₁.map e) fuel acc (e u₀) z'
                  (Sum.map e id a₀) δ₀ δ₀' else acc
              if e v₀ ≠ z' ∧ D.routeLen (e v₀) (e u₀) - δ₀' ≤ D.pcdSrc (e v₀) (e u₀) z' then
                updatePathSymmAux D (zs₁.map e) fuel acc₁ (e v₀) z' (Sum.map e id a₀)
                  (D.routeLen (e v₀) (e u₀) - δ₀') (D.routeLen (e u₀) (e v₀) - δ₀)
              else acc₁) A₂) (e p) (e q) := by
        intro l; induction l with
        | nil => intro A₁ A₂ hA; exact hA
        | cons z rest ihl =>
          intro A₁ A₂ hA; refine ihl _ _ fun p' q' c' w' ↦ ?_
          set B₁' := if u₀ ≠ z ∧ δ₀ ≤ (D.comap e).pcdSrc u₀ v₀ z then
            updatePathSymmAux (D.comap e) zs₁ fuel A₁ u₀ z a₀ δ₀ δ₀' else A₁
          set B₂' := if e u₀ ≠ e z ∧ δ₀ ≤ D.pcdSrc (e u₀) (e v₀) (e z) then
            updatePathSymmAux D (zs₁.map e) fuel A₂ (e u₀) (e z)
              (Sum.map e id a₀) δ₀ δ₀' else A₂
          have hB' : ∀ x₁ x₂ y wy,
              (y, wy) ∈ B₁' x₁ x₂ ↔ (Sum.map e id y, wy) ∈ B₂' (e x₁) (e x₂) := by
            intro x₁ x₂ y wy; dsimp only [B₁', B₂']
            by_cases hc₁ : u₀ ≠ z ∧ δ₀ ≤ (D.comap e).pcdSrc u₀ v₀ z
            · have hc₁' : e u₀ ≠ e z ∧ δ₀ ≤ D.pcdSrc (e u₀) (e v₀) (e z) :=
                ⟨e.injective.ne hc₁.1, hc₁.2⟩
              rw [ite_eq_left hc₁, ite_eq_left hc₁']
              exact ih A₁ A₂ hA u₀ z a₀ δ₀ δ₀' x₁ x₂ y wy
            · have hc₁' : ¬ (e u₀ ≠ e z ∧ δ₀ ≤ D.pcdSrc (e u₀) (e v₀) (e z)) :=
                fun ⟨h1, h2⟩ ↦ hc₁ ⟨fun h ↦ h1 (congrArg e h), h2⟩
              rw [ite_eq_right hc₁, ite_eq_right hc₁']; exact hA x₁ x₂ y wy
          dsimp only
          by_cases hc₂ : v₀ ≠ z ∧ (D.comap e).routeLen v₀ u₀ - δ₀' ≤ (D.comap e).pcdSrc v₀ u₀ z
          · have hc₂' : e v₀ ≠ e z ∧
                D.routeLen (e v₀) (e u₀) - δ₀' ≤ D.pcdSrc (e v₀) (e u₀) (e z) :=
              ⟨e.injective.ne hc₂.1, hc₂.2⟩
            rw [ite_eq_left hc₂, ite_eq_left hc₂']
            simp only [PCDData.comap_routeLen]
            exact ih B₁' B₂' hB' v₀ z a₀
              ((D.comap e).routeLen v₀ u₀ - δ₀') ((D.comap e).routeLen u₀ v₀ - δ₀) p' q' c' w'
          · have hc₂' : ¬ (e v₀ ≠ e z ∧
                D.routeLen (e v₀) (e u₀) - δ₀' ≤ D.pcdSrc (e v₀) (e u₀) (e z)) :=
              fun ⟨h1, h2⟩ ↦ hc₂ ⟨fun h ↦ h1 (congrArg e h), h2⟩
            rw [ite_eq_right hc₂, ite_eq_right hc₂']; exact hB' p' q' c' w'
      have hins : ∀ p q c w, (c, w) ∈ insertEntry (insertEntry R₁ u₀ v₀ a₀ δ₀) v₀ u₀ a₀
            ((D.comap e).routeLen v₀ u₀ - δ₀') p q ↔
          (Sum.map e id c, w) ∈ insertEntry
            (insertEntry R₂ (e u₀) (e v₀) (Sum.map e id a₀) δ₀) (e v₀) (e u₀)
            (Sum.map e id a₀) (D.routeLen (e v₀) (e u₀) - δ₀') (e p) (e q) := by
        simpa [PCDData.comap_routeLen] using insertEntry_comap e
          (insertEntry R₁ u₀ v₀ a₀ δ₀) (insertEntry R₂ (e u₀) (e v₀) (Sum.map e id a₀) δ₀)
          (insertEntry_comap e R₁ R₂ hR u₀ v₀ a₀ δ₀) v₀ u₀ a₀ ((D.comap e).routeLen v₀ u₀ - δ₀')
      exact hfold zs₁ _ _ hins u v a δ

/-- Naturality of Algorithm 2 (`alg2Run`) with respect to boundary type bijections
`e : B₁ ≃ B₂`. -/
theorem alg2Run_comap {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂] (e : B₁ ≃ B₂) (D : PCDData B₂)
    (zs₁ : List B₁) (triples₁ : List (B₁ × B₁ × B₁)) :
    ∀ (u v : B₁) (a : AlgLabel B₁) (δ : ℝ),
      (a, δ) ∈ alg2Run (D.comap e) zs₁ triples₁ u v ↔
      (Sum.map e id a, δ) ∈ alg2Run D (zs₁.map e)
        (triples₁.map fun t ↦ (e t.1, e t.2.1, e t.2.2)) (e u) (e v) := by
  have hcard : Fintype.card B₁ = Fintype.card B₂ := Fintype.card_congr e
  have hinit : ∀ u v a δ, (a, δ) ∈ initReconTable (D.comap e) u v ↔
      (Sum.map e id a, δ) ∈ initReconTable D (e u) (e v) := by
    intro u v a δ; have hinj := sumMap_id_injective e
    simp only [mem_initReconTable_iff, ne_eq, e.apply_eq_iff_eq, Prod.mk.injEq]
    refine and_congr Iff.rfl (or_congr (and_congr ?_ Iff.rfl) (and_congr ?_ Iff.rfl))
    · change a = Sum.inl u ↔ Sum.map e id a = Sum.map e id (Sum.inl u); exact hinj.eq_iff.symm
    · change a = Sum.inl v ↔ Sum.map e id a = Sum.map e id (Sum.inl v); exact hinj.eq_iff.symm
  have hstep : ∀ (t : B₁ × B₁ × B₁) (st₁ : ReconTable B₁ × ℕ) (st₂ : ReconTable B₂ × ℕ),
      (∀ u v a δ, (a, δ) ∈ st₁.1 u v ↔ (Sum.map e id a, δ) ∈ st₂.1 (e u) (e v)) →
      st₁.2 = st₂.2 →
      (∀ u v a δ, (a, δ) ∈ (alg2Step (D.comap e) zs₁ st₁ t).1 u v ↔
        (Sum.map e id a, δ) ∈ (alg2Step D (zs₁.map e) st₂
          (e t.1, e t.2.1, e t.2.2)).1 (e u) (e v)) ∧
      (alg2Step (D.comap e) zs₁ st₁ t).2 =
        (alg2Step D (zs₁.map e) st₂ (e t.1, e t.2.1, e t.2.2)).2 := by
    intro ⟨b₁, b₂, b₃⟩ ⟨R₁, n₁⟩ ⟨R₂, n₂⟩ hR hn; dsimp only at hn; subst hn
    rw [alg2Step_def, alg2Step_def]
    by_cases hskip : b₁ = b₂ ∨ b₁ = b₃
    · have hskip' : e b₁ = e b₂ ∨ e b₁ = e b₃ := hskip.imp (congrArg e) (congrArg e)
      rw [ite_eq_left hskip, ite_eq_left hskip']; exact ⟨hR, rfl⟩
    · have hskip' : ¬ (e b₁ = e b₂ ∨ e b₁ = e b₃) :=
        fun h ↦ hskip (h.imp (fun h' ↦ e.injective h') (fun h' ↦ e.injective h'))
      rw [ite_eq_right hskip, ite_eq_right hskip']
      refine ⟨fun u v a δ ↦ ?_, rfl⟩
      simpa [updatePathSymm_def, hcard] using updatePathSymmAux_comap e D zs₁
        (Fintype.card B₁ * Fintype.card B₁ + 1) R₁ R₂ hR b₁ b₂ (Sum.inr n₁)
        ((D.comap e).pcdSrc b₁ b₂ b₃) ((D.comap e).pcdRcv b₂ b₃ b₁) u v a δ
  have hfold : ∀ (l : List (B₁ × B₁ × B₁)) (st₁ : ReconTable B₁ × ℕ) (st₂ : ReconTable B₂ × ℕ),
      (∀ u v a δ, (a, δ) ∈ st₁.1 u v ↔ (Sum.map e id a, δ) ∈ st₂.1 (e u) (e v)) →
      st₁.2 = st₂.2 → ∀ u v a δ, (a, δ) ∈ (l.foldl (alg2Step (D.comap e) zs₁) st₁).1 u v ↔
        (Sum.map e id a, δ) ∈ ((l.map fun t ↦ (e t.1, e t.2.1, e t.2.2)).foldl
          (alg2Step D (zs₁.map e)) st₂).1 (e u) (e v) := by
    intro l; induction l with
    | nil => intro _ _ hR _ u v a δ; exact hR u v a δ
    | cons t rest ih =>
      intro st₁ st₂ hR hn; obtain ⟨hR', hn'⟩ := hstep t st₁ st₂ hR hn; exact ih _ _ hR' hn'
  exact hfold triples₁ (initReconTable (D.comap e), 0) (initReconTable D, 0) hinit rfl

end Algorithm2Naturality

/-! ### Symmetric Edge Weights -/

section SymmetricWeights

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under symmetric routing and symmetric edge weights, the prefix distance to `x` along the
reversed route `P(b₂, b₁)` equals `|P(b₁, b₂)| - d(b₁, b₂, x)`. -/
theorem NetworkGraph.HasSymmetricWeights.prefixLen_reverse_eq_routeLength_sub
    {N : NetworkGraph V} (hr : N.HasSymmetricRouting) (hw : N.HasSymmetricWeights)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) {x : V}
    (hx : x ∈ (N.route hb₁ hb₂ hne).vertices) :
    prefixLen N.weight (N.route hb₂ hb₁ hne.symm).vertices x =
      N.routeLength b₁ b₂ - prefixLen N.weight (N.route hb₁ hb₂ hne).vertices x := by
  have hnd := N.route_vertices_nodup hb₁ hb₂ hne
  have hsum := prefixLen_add_suffixLen N.weight hnd hx
  have hsuf := prefixLen_reverse_eq_suffixLen hnd
    (fun e he ↦ hw (N.route_arcs_adj hb₁ hb₂ hne he)) hx
  rw [hr.2 hb₁ hb₂ hne, hsuf, N.routeLength_eq hb₁ hb₂ hne]; linarith

/-- Under symmetric routing and symmetric edge weights, replacing `δ' = pcd.pcdRcv b₂ b₃ b₁` with
`δ' = δ = pcd.pcdSrc b₁ b₂ b₃` in `alg2Step` produces the identical step on `N.toPCD`. -/
theorem alg2Step_symmWeights_eq (N : NetworkGraph V) (hr : N.HasSymmetricRouting)
    (hw : N.HasSymmetricWeights) (zs : List {b // b ∈ N.boundary})
    (state : ReconTable {b // b ∈ N.boundary} × ℕ)
    (t : {b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary}) :
    alg2Step N.toPCD zs state t =
      if t.1 = t.2.1 ∨ t.1 = t.2.2 then state
      else
        (updatePathSymm N.toPCD zs state.1 t.1 t.2.1 (Sum.inr state.2)
          (N.toPCD.pcdSrc t.1 t.2.1 t.2.2) (N.toPCD.pcdSrc t.1 t.2.1 t.2.2), state.2 + 1) := by
  classical
  rw [alg2Step_def]; split_ifs with hskip
  · rfl
  · have h₁₂ : t.1.1 ≠ t.2.1.1 := fun h ↦ hskip (Or.inl (Subtype.ext h))
    have h₁₃ : t.1.1 ≠ t.2.2.1 := fun h ↦ hskip (Or.inr (Subtype.ext h))
    rw [NetworkGraph.toPCD_pcdRcv, NetworkGraph.toPCD_pcdSrc,
      hw.pcdReceiver_eq_pcdSource hr t.2.1.2 t.2.2.2 t.1.2 h₁₂.symm h₁₃.symm]

/-- Under symmetric routing and symmetric edge weights, running Algorithm 2 with
`δ' = δ = pcd.pcdSrc b₁ b₂ b₃` produces the identical table to `alg2Run N.toPCD zs triples`. -/
theorem alg2Run_symmWeights_eq (N : NetworkGraph V) (hr : N.HasSymmetricRouting)
    (hw : N.HasSymmetricWeights) (zs : List {b // b ∈ N.boundary})
    (triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})) :
    alg2Run N.toPCD zs triples =
      (triples.foldl (fun state t ↦
        if t.1 = t.2.1 ∨ t.1 = t.2.2 then state
        else
          (updatePathSymm N.toPCD zs state.1 t.1 t.2.1 (Sum.inr state.2)
            (N.toPCD.pcdSrc t.1 t.2.1 t.2.2) (N.toPCD.pcdSrc t.1 t.2.1 t.2.2), state.2 + 1))
        (initReconTable N.toPCD, 0)).1 := by
  rw [alg2Run_def]; congr 1; congr 1; funext state t
  exact alg2Step_symmWeights_eq N hr hw zs state t

end SymmetricWeights

end Papers.arxiv_1804_04574
