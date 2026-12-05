module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Berkolaiko, Nick Duffield, Mahmood Ettehad, and Kyriakos Manousakis,
"Graph Reconstruction from Path Correlation Data", arXiv:1804.04574v2,
https://arxiv.org/abs/1804.04574 (DOI 10.1088/1361-6420/aae798). Original paper copyright (c) 2018
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1804_04574.Defs

/-!
# Non-Disjointness Lemmas, Dual Splitting Equivalences, and Bipartite Double Cover

This module formalizes the non-disjointness lemmas for non-separable internal vertices under
general and symmetric routing, together with the dual equivalence relations governing maximal
vertex splitting and the bipartite double cover connecting general and symmetric path-pair
equivalence.

## Main declarations

- **Predicate-induced source/receiver subsets and non-disjointness**:
  `sourcesTrue`, `sourcesFalse`, `receiversTrue`, `receiversFalse`,
  `exists_mem_inter_sources_or_receivers`, `exists_shared_endpoint_opposite_of_not_isSeparable`,
  `exists_mem_inter_sources_symm`, `exists_shared_source_opposite_symm`.
- **Dual equivalence relations and finest separation**:
  `sourceStep`, `receiverStep`, `sourceRel`, `receiverRel`, `sourceSetoid`, `receiverSetoid`,
  `sourceRel_iff_receiverRel`, `sourceReceiverQuotEquiv`, `sourceReceiverQuotEquiv_mk`,
  `pairStep`, `pairRel`, `pairRel_iff_sourceRel`, `not_isSeparable_iff_sourceRel_all`,
  `sourceRel_respects_separation`, `receiverRel_respects_separation`.
- **Symmetric-routing splitting and bipartite double cover**:
  `symmEndpointStep`, `symmEndpointRel`, `symmEndpointSetoid`, `symmPairStep`, `symmPairRel`,
  `symmPairRel_iff_symmEndpointRel`, `pairRel_or_pairRel_swap_of_symmEndpointRel`,
  `not_isSymmSeparable_iff_symmEndpointRel_all`, `symmEndpointRel_respects_symmSeparation`.

## Source correspondence

- `section3.tex` (`arXiv:1804.04574v2`, Section 3):
  - Lemma 3.1 (Equations (11) and (12)):
    `sourcesTrue`, `sourcesFalse`, `receiversTrue`, `receiversFalse`,
    `exists_mem_inter_sources_or_receivers`, `exists_shared_endpoint_opposite_of_not_isSeparable`.
  - Remark 3.2 (Equations (16) and (18)):
    `sourceStep`, `receiverStep`, `sourceRel`, `receiverRel`, `sourceSetoid`, `receiverSetoid`,
    `sourceRel_iff_receiverRel`, `sourceReceiverQuotEquiv`, `sourceReceiverQuotEquiv_mk`,
    `not_isSeparable_iff_sourceRel_all`, `sourceRel_respects_separation`,
    `receiverRel_respects_separation`.
- `section4.tex` (Section 4):
  - Lemma 4.1 (Equation (21)):
    `exists_mem_inter_sources_symm`, `exists_shared_source_opposite_symm`.
  - Symmetric-routing splitting equivalence and bipartite double cover (supporting symmetric vertex
    splitting and reconstruction):
    `symmEndpointStep`, `symmEndpointRel`, `symmEndpointSetoid`, `symmPairStep`, `symmPairRel`,
    `symmPairRel_iff_symmEndpointRel`, `pairRel_or_pairRel_swap_of_symmEndpointRel`,
    `not_isSymmSeparable_iff_symmEndpointRel_all`, `symmEndpointRel_respects_symmSeparation`.

## Formalization notes

None. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1804_04574

section RouteVerticesAPI

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex `x` lies in `N.routeVertices b₁ b₂` iff `b₁, b₂` are distinct boundary vertices and
`x` lies on the routing path from `b₁` to `b₂`. -/
theorem mem_routeVertices_iff {N : NetworkGraph V} {b₁ b₂ x : V} :
    x ∈ N.routeVertices b₁ b₂ ↔
      ∃ (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂),
        x ∈ (N.route hb₁ hb₂ hne).vertices := by
  rw [N.routeVertices_def]
  split_ifs with h
  · exact ⟨fun hx ↦ ⟨h.1, h.2.1, h.2.2, hx⟩, fun ⟨_, _, _, hx⟩ ↦ hx⟩
  · exact ⟨by simp, fun ⟨hb₁, hb₂, hne, _⟩ ↦ (h ⟨hb₁, hb₂, hne⟩).elim⟩

/-- If `x` lies on `N.routeVertices b b'`, then `b` belongs to `N.sourcesOf x`. -/
theorem mem_sourcesOf_of_mem_routeVertices {N : NetworkGraph V} {b b' x : V}
    (hx : x ∈ N.routeVertices b b') : b ∈ N.sourcesOf x := by
  obtain ⟨hb, hb', hne, hmem⟩ := mem_routeVertices_iff.1 hx
  exact N.mem_sourcesOf_iff.2 ⟨hb, b', hb', hne, hmem⟩

/-- If `x` lies on `N.routeVertices b b'`, then `b'` belongs to `N.receiversOf x`. -/
theorem mem_receiversOf_of_mem_routeVertices {N : NetworkGraph V} {b b' x : V}
    (hx : x ∈ N.routeVertices b b') : b' ∈ N.receiversOf x := by
  obtain ⟨hb, hb', hne, hmem⟩ := mem_routeVertices_iff.1 hx
  exact N.mem_receiversOf_iff.2 ⟨b, hb, hb', hne, hmem⟩

/-- Every source in `N.sourcesOf x` admits a boundary receiver whose route from it visits `x`. -/
theorem exists_routeVertices_of_mem_sourcesOf {N : NetworkGraph V} {x b : V}
    (hb : b ∈ N.sourcesOf x) : ∃ b', x ∈ N.routeVertices b b' := by
  obtain ⟨hbB, b', hb'B, hne, hx⟩ := N.mem_sourcesOf_iff.1 hb
  exact ⟨b', mem_routeVertices_iff.2 ⟨hbB, hb'B, hne, hx⟩⟩

/-- Every receiver in `N.receiversOf x` admits a boundary source whose route to it visits `x`. -/
theorem exists_routeVertices_of_mem_receiversOf {N : NetworkGraph V} {x b' : V}
    (hb' : b' ∈ N.receiversOf x) : ∃ b, x ∈ N.routeVertices b b' := by
  obtain ⟨b, hbB, hb'B, hne, hx⟩ := N.mem_receiversOf_iff.1 hb'
  exact ⟨b, mem_routeVertices_iff.2 ⟨hbB, hb'B, hne, hx⟩⟩

/-- Under symmetric routing, a vertex lies on `N.routeVertices b₁ b₂` iff it lies on the reversed
route `N.routeVertices b₂ b₁`. -/
theorem mem_routeVertices_symm {N : NetworkGraph V} (hsym : N.HasSymmetricRouting)
    {b₁ b₂ x : V} : x ∈ N.routeVertices b₁ b₂ ↔ x ∈ N.routeVertices b₂ b₁ := by
  rw [N.hasSymmetricRouting_def] at hsym
  simp only [mem_routeVertices_iff]
  exact ⟨fun ⟨hb₁, hb₂, hne, hx⟩ ↦ ⟨hb₂, hb₁, hne.symm, by rw [hsym.2 hb₁ hb₂ hne]; simpa⟩,
    fun ⟨hb₂, hb₁, hne, hx⟩ ↦ ⟨hb₁, hb₂, hne.symm, by rw [hsym.2 hb₂ hb₁ hne]; simpa⟩⟩

end RouteVerticesAPI

section NonDisjointness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sources of routing paths through `x` on which the predicate `A` holds (`S_x^1`). -/
noncomputable def sourcesTrue (N : NetworkGraph V) (x : V) (A : V → V → Prop) : Finset V :=
  @Finset.filter V (fun b ↦ ∃ b' ∈ N.receiversOf x, x ∈ N.routeVertices b b' ∧ A b b')
    (Classical.decPred _) (N.sourcesOf x)
lemma sourcesTrue_def (N : NetworkGraph V) (x : V) (A : V → V → Prop) :
    sourcesTrue N x A =
      @Finset.filter V (fun b ↦ ∃ b' ∈ N.receiversOf x, x ∈ N.routeVertices b b' ∧ A b b')
        (Classical.decPred _) (N.sourcesOf x) := rfl

/-- Sources of routing paths through `x` on which the predicate `A` fails (`S_x^2`). -/
noncomputable def sourcesFalse (N : NetworkGraph V) (x : V) (A : V → V → Prop) : Finset V :=
  @Finset.filter V (fun b ↦ ∃ b' ∈ N.receiversOf x, x ∈ N.routeVertices b b' ∧ ¬ A b b')
    (Classical.decPred _) (N.sourcesOf x)
lemma sourcesFalse_def (N : NetworkGraph V) (x : V) (A : V → V → Prop) :
    sourcesFalse N x A =
      @Finset.filter V (fun b ↦ ∃ b' ∈ N.receiversOf x, x ∈ N.routeVertices b b' ∧ ¬ A b b')
        (Classical.decPred _) (N.sourcesOf x) := rfl

/-- Receivers of routing paths through `x` on which the predicate `A` holds (`R_x^1`). -/
noncomputable def receiversTrue (N : NetworkGraph V) (x : V) (A : V → V → Prop) : Finset V :=
  @Finset.filter V (fun b' ↦ ∃ b ∈ N.sourcesOf x, x ∈ N.routeVertices b b' ∧ A b b')
    (Classical.decPred _) (N.receiversOf x)
lemma receiversTrue_def (N : NetworkGraph V) (x : V) (A : V → V → Prop) :
    receiversTrue N x A =
      @Finset.filter V (fun b' ↦ ∃ b ∈ N.sourcesOf x, x ∈ N.routeVertices b b' ∧ A b b')
        (Classical.decPred _) (N.receiversOf x) := rfl

/-- Receivers of routing paths through `x` on which the predicate `A` fails (`R_x^2`). -/
noncomputable def receiversFalse (N : NetworkGraph V) (x : V) (A : V → V → Prop) : Finset V :=
  @Finset.filter V (fun b' ↦ ∃ b ∈ N.sourcesOf x, x ∈ N.routeVertices b b' ∧ ¬ A b b')
    (Classical.decPred _) (N.receiversOf x)
lemma receiversFalse_def (N : NetworkGraph V) (x : V) (A : V → V → Prop) :
    receiversFalse N x A =
      @Finset.filter V (fun b' ↦ ∃ b ∈ N.sourcesOf x, x ∈ N.routeVertices b b' ∧ ¬ A b b')
        (Classical.decPred _) (N.receiversOf x) := rfl

@[simp, grind =] theorem mem_sourcesTrue_iff {N : NetworkGraph V} {x b : V} {A : V → V → Prop} :
    b ∈ sourcesTrue N x A ↔ ∃ b', x ∈ N.routeVertices b b' ∧ A b b' := by
  rw [sourcesTrue_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun ⟨_, b', _, hx, hA⟩ ↦ ⟨b', hx, hA⟩, fun ⟨b', hx, hA⟩ ↦
    ⟨mem_sourcesOf_of_mem_routeVertices hx, b', mem_receiversOf_of_mem_routeVertices hx, hx, hA⟩⟩

@[simp, grind =] theorem mem_sourcesFalse_iff {N : NetworkGraph V} {x b : V} {A : V → V → Prop} :
    b ∈ sourcesFalse N x A ↔ ∃ b', x ∈ N.routeVertices b b' ∧ ¬ A b b' := by
  rw [sourcesFalse_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun ⟨_, b', _, hx, hA⟩ ↦ ⟨b', hx, hA⟩, fun ⟨b', hx, hA⟩ ↦
    ⟨mem_sourcesOf_of_mem_routeVertices hx, b', mem_receiversOf_of_mem_routeVertices hx, hx, hA⟩⟩

@[simp, grind =] theorem mem_receiversTrue_iff {N : NetworkGraph V} {x b' : V} {A : V → V → Prop} :
    b' ∈ receiversTrue N x A ↔ ∃ b, x ∈ N.routeVertices b b' ∧ A b b' := by
  rw [receiversTrue_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun ⟨_, b, _, hx, hA⟩ ↦ ⟨b, hx, hA⟩, fun ⟨b, hx, hA⟩ ↦
    ⟨mem_receiversOf_of_mem_routeVertices hx, b, mem_sourcesOf_of_mem_routeVertices hx, hx, hA⟩⟩

@[simp, grind =] theorem mem_receiversFalse_iff {N : NetworkGraph V} {x b' : V} {A : V → V → Prop} :
    b' ∈ receiversFalse N x A ↔ ∃ b, x ∈ N.routeVertices b b' ∧ ¬ A b b' := by
  rw [receiversFalse_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun ⟨_, b, _, hx, hA⟩ ↦ ⟨b, hx, hA⟩, fun ⟨b, hx, hA⟩ ↦
    ⟨mem_receiversOf_of_mem_routeVertices hx, b, mem_sourcesOf_of_mem_routeVertices hx, hx, hA⟩⟩

/-- `sourcesTrue N x A` and `sourcesFalse N x A` cover `N.sourcesOf x`. -/
theorem sourcesTrue_union_sourcesFalse (N : NetworkGraph V) (x : V) (A : V → V → Prop) :
    sourcesTrue N x A ∪ sourcesFalse N x A = N.sourcesOf x := by
  ext b
  simp only [Finset.mem_union, mem_sourcesTrue_iff, mem_sourcesFalse_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨_, hx, _⟩ ↦ mem_sourcesOf_of_mem_routeVertices hx)
      (fun ⟨_, hx, _⟩ ↦ mem_sourcesOf_of_mem_routeVertices hx), fun hb ↦ ?_⟩
  obtain ⟨b', hx⟩ := exists_routeVertices_of_mem_sourcesOf hb
  exact (em (A b b')).elim (fun hA ↦ Or.inl ⟨b', hx, hA⟩) (fun hA ↦ Or.inr ⟨b', hx, hA⟩)

/-- `receiversTrue N x A` and `receiversFalse N x A` cover `N.receiversOf x`. -/
theorem receiversTrue_union_receiversFalse (N : NetworkGraph V) (x : V) (A : V → V → Prop) :
    receiversTrue N x A ∪ receiversFalse N x A = N.receiversOf x := by
  ext b'
  simp only [Finset.mem_union, mem_receiversTrue_iff, mem_receiversFalse_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨_, hx, _⟩ ↦ mem_receiversOf_of_mem_routeVertices hx)
      (fun ⟨_, hx, _⟩ ↦ mem_receiversOf_of_mem_routeVertices hx), fun hb' ↦ ?_⟩
  obtain ⟨b, hx⟩ := exists_routeVertices_of_mem_receiversOf hb'
  exact (em (A b b')).elim (fun hA ↦ Or.inl ⟨b, hx, hA⟩) (fun hA ↦ Or.inr ⟨b, hx, hA⟩)

/-- For a non-separable internal vertex `x` and a predicate `A` that is non-constant on routing
paths passing through `x`, either `sourcesTrue N x A ∩ sourcesFalse N x A` or
`receiversTrue N x A ∩ receiversFalse N x A` is nonempty. -/
theorem exists_mem_inter_sources_or_receivers {N : NetworkGraph V} {x : V}
    (hx : x ∈ N.internalVertices) (hns : ¬ N.IsSeparable x) {A : V → V → Prop}
    (htrue : ∃ (b₁ b₁' : V) (hb₁ : b₁ ∈ N.boundary) (hb₁' : b₁' ∈ N.boundary) (hne₁ : b₁ ≠ b₁'),
      x ∈ (N.route hb₁ hb₁' hne₁).vertices ∧ A b₁ b₁')
    (hfalse : ∃ (b₂ b₂' : V) (hb₂ : b₂ ∈ N.boundary) (hb₂' : b₂' ∈ N.boundary) (hne₂ : b₂ ≠ b₂'),
      x ∈ (N.route hb₂ hb₂' hne₂).vertices ∧ ¬ A b₂ b₂') :
    (sourcesTrue N x A ∩ sourcesFalse N x A).Nonempty ∨
      (receiversTrue N x A ∩ receiversFalse N x A).Nonempty := by
  by_contra h
  push Not at h
  have hdisjS := Finset.disjoint_iff_inter_eq_empty.2 h.1
  have hdisjR := Finset.disjoint_iff_inter_eq_empty.2 h.2
  obtain ⟨b₁, b₁', hb₁, hb₁', hne₁, hx₁, hA₁⟩ := htrue
  obtain ⟨b₂, b₂', hb₂, hb₂', hne₂, hx₂, hA₂⟩ := hfalse
  have hrv₁ : x ∈ N.routeVertices b₁ b₁' := mem_routeVertices_iff.2 ⟨hb₁, hb₁', hne₁, hx₁⟩
  have hrv₂ : x ∈ N.routeVertices b₂ b₂' := mem_routeVertices_iff.2 ⟨hb₂, hb₂', hne₂, hx₂⟩
  apply hns; rw [N.isSeparable_def]
  refine ⟨hx, sourcesTrue N x A, sourcesFalse N x A, receiversTrue N x A, receiversFalse N x A,
    ⟨b₁, mem_sourcesTrue_iff.2 ⟨b₁', hrv₁, hA₁⟩⟩, ⟨b₂, mem_sourcesFalse_iff.2 ⟨b₂', hrv₂, hA₂⟩⟩,
    ⟨b₁', mem_receiversTrue_iff.2 ⟨b₁, hrv₁, hA₁⟩⟩,
    ⟨b₂', mem_receiversFalse_iff.2 ⟨b₂, hrv₂, hA₂⟩⟩, hdisjS, hdisjR,
    sourcesTrue_union_sourcesFalse N x A, receiversTrue_union_receiversFalse N x A, ?_, ?_⟩
  · intro b hbS b' hb'R hb hb' hne hxmem
    have hrv : x ∈ N.routeVertices b b' := mem_routeVertices_iff.2 ⟨hb, hb', hne, hxmem⟩
    by_cases hA : A b b'
    · exact Finset.disjoint_left.1 hdisjR (mem_receiversTrue_iff.2 ⟨b, hrv, hA⟩) hb'R
    · exact Finset.disjoint_left.1 hdisjS hbS (mem_sourcesFalse_iff.2 ⟨b', hrv, hA⟩)
  · intro b hbS b' hb'R hb hb' hne hxmem
    have hrv : x ∈ N.routeVertices b b' := mem_routeVertices_iff.2 ⟨hb, hb', hne, hxmem⟩
    by_cases hA : A b b'
    · exact Finset.disjoint_left.1 hdisjS (mem_sourcesTrue_iff.2 ⟨b', hrv, hA⟩) hbS
    · exact Finset.disjoint_left.1 hdisjR hb'R (mem_receiversFalse_iff.2 ⟨b, hrv, hA⟩)

/-- Witness form of non-disjointness for a non-separable internal vertex: a non-constant predicate
`A` on routing paths through `x` takes opposite truth values either on two paths sharing a source
or on two paths sharing a receiver. -/
theorem exists_shared_endpoint_opposite_of_not_isSeparable {N : NetworkGraph V} {x : V}
    (hx : x ∈ N.internalVertices) (hns : ¬ N.IsSeparable x) {A : V → V → Prop}
    (htrue : ∃ (b₁ b₁' : V) (hb₁ : b₁ ∈ N.boundary) (hb₁' : b₁' ∈ N.boundary) (hne₁ : b₁ ≠ b₁'),
      x ∈ (N.route hb₁ hb₁' hne₁).vertices ∧ A b₁ b₁')
    (hfalse : ∃ (b₂ b₂' : V) (hb₂ : b₂ ∈ N.boundary) (hb₂' : b₂' ∈ N.boundary) (hne₂ : b₂ ≠ b₂'),
      x ∈ (N.route hb₂ hb₂' hne₂).vertices ∧ ¬ A b₂ b₂') :
    (∃ (b b₁ b₂ : V) (hb : b ∈ N.boundary) (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
        (h₁ : b ≠ b₁) (h₂ : b ≠ b₂),
      x ∈ (N.route hb hb₁ h₁).vertices ∧ x ∈ (N.route hb hb₂ h₂).vertices ∧
        A b b₁ ∧ ¬ A b b₂) ∨
    (∃ (b' b₁ b₂ : V) (hb' : b' ∈ N.boundary) (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
        (h₁ : b₁ ≠ b') (h₂ : b₂ ≠ b'),
      x ∈ (N.route hb₁ hb' h₁).vertices ∧ x ∈ (N.route hb₂ hb' h₂).vertices ∧
        A b₁ b' ∧ ¬ A b₂ b') := by
  rcases exists_mem_inter_sources_or_receivers hx hns htrue hfalse with ⟨b, hb⟩ | ⟨b', hb'⟩
  · rw [Finset.mem_inter, mem_sourcesTrue_iff, mem_sourcesFalse_iff] at hb
    obtain ⟨⟨b₁, hrv₁, hA₁⟩, ⟨b₂, hrv₂, hA₂⟩⟩ := hb
    obtain ⟨hbB, hb₁B, h₁, hx₁⟩ := mem_routeVertices_iff.1 hrv₁
    obtain ⟨_, hb₂B, h₂, hx₂⟩ := mem_routeVertices_iff.1 hrv₂
    exact Or.inl ⟨b, b₁, b₂, hbB, hb₁B, hb₂B, h₁, h₂, hx₁, hx₂, hA₁, hA₂⟩
  · rw [Finset.mem_inter, mem_receiversTrue_iff, mem_receiversFalse_iff] at hb'
    obtain ⟨⟨b₁, hrv₁, hA₁⟩, ⟨b₂, hrv₂, hA₂⟩⟩ := hb'
    obtain ⟨hb₁B, hb'B, h₁, hx₁⟩ := mem_routeVertices_iff.1 hrv₁
    obtain ⟨hb₂B, _, h₂, hx₂⟩ := mem_routeVertices_iff.1 hrv₂
    exact Or.inr ⟨b', b₁, b₂, hb'B, hb₁B, hb₂B, h₁, h₂, hx₁, hx₂, hA₁, hA₂⟩

/-- For a symmetric-routing network, a symmetric-non-separable internal vertex `x`, and a
non-constant symmetric predicate `B` on routing paths through `x`, the intersection
`sourcesTrue N x B ∩ sourcesFalse N x B` is nonempty. -/
theorem exists_mem_inter_sources_symm {N : NetworkGraph V} (hsym : N.HasSymmetricRouting) {x : V}
    (hx : x ∈ N.internalVertices) (hns : ¬ N.IsSymmSeparable x) {B : V → V → Prop}
    (hB : ∀ b₁ b₂, B b₁ b₂ → B b₂ b₁)
    (htrue : ∃ (b₁ b₁' : V) (hb₁ : b₁ ∈ N.boundary) (hb₁' : b₁' ∈ N.boundary) (hne₁ : b₁ ≠ b₁'),
      x ∈ (N.route hb₁ hb₁' hne₁).vertices ∧ B b₁ b₁')
    (hfalse : ∃ (b₂ b₂' : V) (hb₂ : b₂ ∈ N.boundary) (hb₂' : b₂' ∈ N.boundary) (hne₂ : b₂ ≠ b₂'),
      x ∈ (N.route hb₂ hb₂' hne₂).vertices ∧ ¬ B b₂ b₂') :
    (sourcesTrue N x B ∩ sourcesFalse N x B).Nonempty := by
  by_contra h
  have hdisj := Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 h)
  obtain ⟨b₁, b₁', hb₁, hb₁', hne₁, hx₁, hB₁⟩ := htrue
  obtain ⟨b₂, b₂', hb₂, hb₂', hne₂, hx₂, hB₂⟩ := hfalse
  have hrv₁ : x ∈ N.routeVertices b₁ b₁' := mem_routeVertices_iff.2 ⟨hb₁, hb₁', hne₁, hx₁⟩
  have hrv₂ : x ∈ N.routeVertices b₂ b₂' := mem_routeVertices_iff.2 ⟨hb₂, hb₂', hne₂, hx₂⟩
  apply hns; rw [N.isSymmSeparable_def]
  refine ⟨hx, sourcesTrue N x B, sourcesFalse N x B,
    ⟨b₁, mem_sourcesTrue_iff.2 ⟨b₁', hrv₁, hB₁⟩⟩, ⟨b₂, mem_sourcesFalse_iff.2 ⟨b₂', hrv₂, hB₂⟩⟩,
    hdisj, sourcesTrue_union_sourcesFalse N x B, ?_⟩
  intro c hcS d hdS hc hd hne hxmem
  have hrv : x ∈ N.routeVertices c d := mem_routeVertices_iff.2 ⟨hc, hd, hne, hxmem⟩
  by_cases hBcd : B c d
  · exact Finset.disjoint_left.1 hdisj
      (mem_sourcesTrue_iff.2 ⟨c, (mem_routeVertices_symm hsym).1 hrv, hB c d hBcd⟩) hdS
  · exact Finset.disjoint_left.1 hdisj hcS (mem_sourcesFalse_iff.2 ⟨d, hrv, hBcd⟩)

/-- Witness form of symmetric non-disjointness: a non-constant symmetric predicate `B` on routing
paths through a symmetric-non-separable internal vertex `x` takes opposite truth values on two
paths sharing a source. -/
theorem exists_shared_source_opposite_symm {N : NetworkGraph V} (hsym : N.HasSymmetricRouting)
    {x : V} (hx : x ∈ N.internalVertices) (hns : ¬ N.IsSymmSeparable x) {B : V → V → Prop}
    (hB : ∀ b₁ b₂, B b₁ b₂ → B b₂ b₁)
    (htrue : ∃ (b₁ b₁' : V) (hb₁ : b₁ ∈ N.boundary) (hb₁' : b₁' ∈ N.boundary) (hne₁ : b₁ ≠ b₁'),
      x ∈ (N.route hb₁ hb₁' hne₁).vertices ∧ B b₁ b₁')
    (hfalse : ∃ (b₂ b₂' : V) (hb₂ : b₂ ∈ N.boundary) (hb₂' : b₂' ∈ N.boundary) (hne₂ : b₂ ≠ b₂'),
      x ∈ (N.route hb₂ hb₂' hne₂).vertices ∧ ¬ B b₂ b₂') :
    ∃ (b b₁ b₂ : V) (hb : b ∈ N.boundary) (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
        (h₁ : b ≠ b₁) (h₂ : b ≠ b₂),
      x ∈ (N.route hb hb₁ h₁).vertices ∧ x ∈ (N.route hb hb₂ h₂).vertices ∧
        B b b₁ ∧ ¬ B b b₂ := by
  obtain ⟨b, hb⟩ := exists_mem_inter_sources_symm hsym hx hns hB htrue hfalse
  rw [Finset.mem_inter, mem_sourcesTrue_iff, mem_sourcesFalse_iff] at hb
  obtain ⟨⟨b₁, hrv₁, hB₁⟩, ⟨b₂, hrv₂, hB₂⟩⟩ := hb
  obtain ⟨hbB, hb₁B, h₁, hx₁⟩ := mem_routeVertices_iff.1 hrv₁
  obtain ⟨_, hb₂B, h₂, hx₂⟩ := mem_routeVertices_iff.1 hrv₂
  exact ⟨b, b₁, b₂, hbB, hb₁B, hb₂B, h₁, h₂, hx₁, hx₂, hB₁, hB₂⟩

end NonDisjointness

section DualSplitting

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem reflTransGen_symm {α : Type*} {r : α → α → Prop}
    (hsym : ∀ a b, r a b → r b a) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hsym _ _ hbc) ih

/-- Single-step relation on boundary sources through `x`: two sources `b₁, b₂` are linked if they
both route through `x` to a common boundary receiver `b'`. -/
def sourceStep (N : NetworkGraph V) (x : V) (b₁ b₂ : V) : Prop :=
  ∃ b' ∈ N.boundary, b₁ ∈ N.boundary ∧ b₂ ∈ N.boundary ∧ b₁ ≠ b' ∧ b₂ ≠ b' ∧
    x ∈ N.routeVertices b₁ b' ∧ x ∈ N.routeVertices b₂ b'
lemma sourceStep_def (N : NetworkGraph V) (x : V) (b₁ b₂ : V) :
    sourceStep N x b₁ b₂ =
      (∃ b' ∈ N.boundary, b₁ ∈ N.boundary ∧ b₂ ∈ N.boundary ∧ b₁ ≠ b' ∧ b₂ ≠ b' ∧
        x ∈ N.routeVertices b₁ b' ∧ x ∈ N.routeVertices b₂ b') := rfl
@[simp, grind =] theorem sourceStep_iff {N : NetworkGraph V} {x b₁ b₂ : V} :
    sourceStep N x b₁ b₂ ↔ ∃ b', x ∈ N.routeVertices b₁ b' ∧ x ∈ N.routeVertices b₂ b' := by
  rw [sourceStep_def]
  refine ⟨fun ⟨b', _, _, _, _, _, h₁, h₂⟩ ↦ ⟨b', h₁, h₂⟩, fun ⟨b', h₁, h₂⟩ ↦ ?_⟩
  obtain ⟨hb₁, hb', hne₁, _⟩ := mem_routeVertices_iff.1 h₁
  obtain ⟨hb₂, _, hne₂, _⟩ := mem_routeVertices_iff.1 h₂
  exact ⟨b', hb', hb₁, hb₂, hne₁, hne₂, h₁, h₂⟩

/-- Single-step relation on boundary receivers through `x`: two receivers `b₁', b₂'` are linked if
a common boundary source `b` routes through `x` to both of them. -/
def receiverStep (N : NetworkGraph V) (x : V) (b₁' b₂' : V) : Prop :=
  ∃ b ∈ N.boundary, b₁' ∈ N.boundary ∧ b₂' ∈ N.boundary ∧ b ≠ b₁' ∧ b ≠ b₂' ∧
    x ∈ N.routeVertices b b₁' ∧ x ∈ N.routeVertices b b₂'
lemma receiverStep_def (N : NetworkGraph V) (x : V) (b₁' b₂' : V) :
    receiverStep N x b₁' b₂' =
      (∃ b ∈ N.boundary, b₁' ∈ N.boundary ∧ b₂' ∈ N.boundary ∧ b ≠ b₁' ∧ b ≠ b₂' ∧
        x ∈ N.routeVertices b b₁' ∧ x ∈ N.routeVertices b b₂') := rfl
@[simp, grind =] theorem receiverStep_iff {N : NetworkGraph V} {x b₁' b₂' : V} :
    receiverStep N x b₁' b₂' ↔ ∃ b, x ∈ N.routeVertices b b₁' ∧ x ∈ N.routeVertices b b₂' := by
  rw [receiverStep_def]
  refine ⟨fun ⟨b, _, _, _, _, _, h₁, h₂⟩ ↦ ⟨b, h₁, h₂⟩, fun ⟨b, h₁, h₂⟩ ↦ ?_⟩
  obtain ⟨hb, hb₁', hne₁, _⟩ := mem_routeVertices_iff.1 h₁
  obtain ⟨_, hb₂', hne₂, _⟩ := mem_routeVertices_iff.1 h₂
  exact ⟨b, hb, hb₁', hb₂', hne₁, hne₂, h₁, h₂⟩

/-- Reflexive-transitive closure of `sourceStep N x` (the source splitting equivalence relation). -/
def sourceRel (N : NetworkGraph V) (x : V) : V → V → Prop :=
  Relation.ReflTransGen (sourceStep N x)
lemma sourceRel_def (N : NetworkGraph V) (x : V) :
    sourceRel N x = Relation.ReflTransGen (sourceStep N x) := rfl

/-- Reflexive-transitive closure of `receiverStep N x` (the receiver splitting equivalence
relation). -/
def receiverRel (N : NetworkGraph V) (x : V) : V → V → Prop :=
  Relation.ReflTransGen (receiverStep N x)
lemma receiverRel_def (N : NetworkGraph V) (x : V) :
    receiverRel N x = Relation.ReflTransGen (receiverStep N x) := rfl

/-- Symmetry of `sourceStep`. -/
theorem sourceStep_symm {N : NetworkGraph V} {x b₁ b₂ : V} (h : sourceStep N x b₁ b₂) :
    sourceStep N x b₂ b₁ := by
  obtain ⟨b', h₁, h₂⟩ := sourceStep_iff.1 h; exact sourceStep_iff.2 ⟨b', h₂, h₁⟩
/-- Symmetry of `receiverStep`. -/
theorem receiverStep_symm {N : NetworkGraph V} {x b₁' b₂' : V} (h : receiverStep N x b₁' b₂') :
    receiverStep N x b₂' b₁' := by
  obtain ⟨b, h₁, h₂⟩ := receiverStep_iff.1 h; exact receiverStep_iff.2 ⟨b, h₂, h₁⟩
/-- Reflexivity of `sourceRel`. -/
@[refl, simp] theorem sourceRel_refl (N : NetworkGraph V) (x b : V) : sourceRel N x b b :=
  Relation.ReflTransGen.refl
/-- Symmetry of `sourceRel`. -/
theorem sourceRel_symm {N : NetworkGraph V} {x b₁ b₂ : V} (h : sourceRel N x b₁ b₂) :
    sourceRel N x b₂ b₁ := reflTransGen_symm (fun _ _ hs ↦ sourceStep_symm hs) h
/-- Transitivity of `sourceRel`. -/
theorem sourceRel_trans {N : NetworkGraph V} {x b₁ b₂ b₃ : V}
    (h₁ : sourceRel N x b₁ b₂) (h₂ : sourceRel N x b₂ b₃) : sourceRel N x b₁ b₃ :=
  Relation.ReflTransGen.trans h₁ h₂
/-- Reflexivity of `receiverRel`. -/
@[refl, simp] theorem receiverRel_refl (N : NetworkGraph V) (x b' : V) : receiverRel N x b' b' :=
  Relation.ReflTransGen.refl
/-- Symmetry of `receiverRel`. -/
theorem receiverRel_symm {N : NetworkGraph V} {x b₁' b₂' : V} (h : receiverRel N x b₁' b₂') :
    receiverRel N x b₂' b₁' := reflTransGen_symm (fun _ _ hs ↦ receiverStep_symm hs) h
/-- Transitivity of `receiverRel`. -/
theorem receiverRel_trans {N : NetworkGraph V} {x b₁' b₂' b₃' : V}
    (h₁ : receiverRel N x b₁' b₂') (h₂ : receiverRel N x b₂' b₃') : receiverRel N x b₁' b₃' :=
  Relation.ReflTransGen.trans h₁ h₂

/-- The setoid induced by `sourceRel N x` on the subtype `{b // b ∈ N.sourcesOf x}`. -/
def sourceSetoid (N : NetworkGraph V) (x : V) : Setoid {b // b ∈ N.sourcesOf x} where
  r a b := sourceRel N x a.1 b.1
  iseqv := ⟨fun _ ↦ sourceRel_refl N x _, fun h ↦ sourceRel_symm h,
    fun h₁ h₂ ↦ sourceRel_trans h₁ h₂⟩
lemma sourceSetoid_def (N : NetworkGraph V) (x : V) :
    (sourceSetoid N x).r = fun a b ↦ sourceRel N x a.1 b.1 := rfl
@[simp] theorem sourceSetoid_r {N : NetworkGraph V} {x : V} {a b : {b // b ∈ N.sourcesOf x}} :
    (sourceSetoid N x).r a b ↔ sourceRel N x a.1 b.1 := Iff.rfl

/-- The setoid induced by `receiverRel N x` on the subtype `{b' // b' ∈ N.receiversOf x}`. -/
def receiverSetoid (N : NetworkGraph V) (x : V) : Setoid {b' // b' ∈ N.receiversOf x} where
  r a b := receiverRel N x a.1 b.1
  iseqv := ⟨fun _ ↦ receiverRel_refl N x _, fun h ↦ receiverRel_symm h,
    fun h₁ h₂ ↦ receiverRel_trans h₁ h₂⟩
lemma receiverSetoid_def (N : NetworkGraph V) (x : V) :
    (receiverSetoid N x).r = fun a b ↦ receiverRel N x a.1 b.1 := rfl
@[simp] theorem receiverSetoid_r {N : NetworkGraph V} {x : V}
    {a b : {b' // b' ∈ N.receiversOf x}} :
    (receiverSetoid N x).r a b ↔ receiverRel N x a.1 b.1 := Iff.rfl

/-- Duality between `sourceRel` and `receiverRel` in `routeVertices` form: for any two routes
through `x`, their sources are `sourceRel`-equivalent iff their receivers are
`receiverRel`-equivalent. -/
theorem sourceRel_iff_receiverRel_of_routeVertices {N : NetworkGraph V} {x b₁ b₁' b₂ b₂' : V}
    (h₁ : x ∈ N.routeVertices b₁ b₁') (h₂ : x ∈ N.routeVertices b₂ b₂') :
    sourceRel N x b₁ b₂ ↔ receiverRel N x b₁' b₂' := by
  constructor
  · intro hs
    induction hs generalizing b₂' with
    | refl => exact Relation.ReflTransGen.single (receiverStep_iff.2 ⟨b₁, h₁, h₂⟩)
    | @tail c d _ hcd ih =>
      obtain ⟨c', hc', hd'⟩ := sourceStep_iff.1 hcd
      exact Relation.ReflTransGen.tail (ih hc') (receiverStep_iff.2 ⟨d, hd', h₂⟩)
  · intro hr
    induction hr generalizing b₂ with
    | refl => exact Relation.ReflTransGen.single (sourceStep_iff.2 ⟨b₁', h₁, h₂⟩)
    | @tail c' d' _ hcd' ih =>
      obtain ⟨c, hc, hd⟩ := receiverStep_iff.1 hcd'
      exact Relation.ReflTransGen.tail (ih hc) (sourceStep_iff.2 ⟨d', hd, h₂⟩)

/-- Duality between `sourceRel` and `receiverRel` for explicit routing paths through `x`. -/
theorem sourceRel_iff_receiverRel {N : NetworkGraph V} {x b₁ b₁' b₂ b₂' : V}
    (hb₁ : b₁ ∈ N.boundary) (hb₁' : b₁' ∈ N.boundary) (hne₁ : b₁ ≠ b₁')
    (hb₂ : b₂ ∈ N.boundary) (hb₂' : b₂' ∈ N.boundary) (hne₂ : b₂ ≠ b₂')
    (h₁ : x ∈ (N.route hb₁ hb₁' hne₁).vertices) (h₂ : x ∈ (N.route hb₂ hb₂' hne₂).vertices) :
    sourceRel N x b₁ b₂ ↔ receiverRel N x b₁' b₂' :=
  sourceRel_iff_receiverRel_of_routeVertices
    (mem_routeVertices_iff.2 ⟨hb₁, hb₁', hne₁, h₁⟩)
    (mem_routeVertices_iff.2 ⟨hb₂, hb₂', hne₂, h₂⟩)

/-- Natural bijection between equivalence classes of sources (`sourceSetoid N x`) and equivalence
classes of receivers (`receiverSetoid N x`) at a vertex `x`. -/
noncomputable def sourceReceiverQuotEquiv (N : NetworkGraph V) (x : V) :
    Quotient (sourceSetoid N x) ≃ Quotient (receiverSetoid N x) where
  toFun := Quotient.lift
    (fun b ↦
      let h := exists_routeVertices_of_mem_sourcesOf b.2
      Quotient.mk (receiverSetoid N x)
        ⟨Classical.choose h, mem_receiversOf_of_mem_routeVertices (Classical.choose_spec h)⟩)
    (fun a b hab ↦ Quotient.sound <|
      (sourceRel_iff_receiverRel_of_routeVertices
        (Classical.choose_spec (exists_routeVertices_of_mem_sourcesOf a.2))
        (Classical.choose_spec (exists_routeVertices_of_mem_sourcesOf b.2))).1 hab)
  invFun := Quotient.lift
    (fun b' ↦
      let h := exists_routeVertices_of_mem_receiversOf b'.2
      Quotient.mk (sourceSetoid N x)
        ⟨Classical.choose h, mem_sourcesOf_of_mem_routeVertices (Classical.choose_spec h)⟩)
    (fun a' b' hab' ↦ Quotient.sound <|
      (sourceRel_iff_receiverRel_of_routeVertices
        (Classical.choose_spec (exists_routeVertices_of_mem_receiversOf a'.2))
        (Classical.choose_spec (exists_routeVertices_of_mem_receiversOf b'.2))).2 hab')
  left_inv := Quotient.ind fun b ↦ Quotient.sound <| by
    have h₁ := Classical.choose_spec (exists_routeVertices_of_mem_sourcesOf b.2)
    set b' : {b' // b' ∈ N.receiversOf x} :=
      ⟨Classical.choose (exists_routeVertices_of_mem_sourcesOf b.2),
        mem_receiversOf_of_mem_routeVertices h₁⟩
    have h₂ := Classical.choose_spec (exists_routeVertices_of_mem_receiversOf b'.2)
    exact Relation.ReflTransGen.single (sourceStep_iff.2 ⟨b'.1, h₂, h₁⟩)
  right_inv := Quotient.ind fun b' ↦ Quotient.sound <| by
    have h₁ := Classical.choose_spec (exists_routeVertices_of_mem_receiversOf b'.2)
    set b : {b // b ∈ N.sourcesOf x} :=
      ⟨Classical.choose (exists_routeVertices_of_mem_receiversOf b'.2),
        mem_sourcesOf_of_mem_routeVertices h₁⟩
    have h₂ := Classical.choose_spec (exists_routeVertices_of_mem_sourcesOf b.2)
    exact Relation.ReflTransGen.single (receiverStep_iff.2 ⟨b.1, h₂, h₁⟩)

/-- For any routing path `P(b, b')` through `x`, `sourceReceiverQuotEquiv N x` sends the class of
`b` to the class of `b'`. -/
theorem sourceReceiverQuotEquiv_mk {N : NetworkGraph V} {x b b' : V}
    (hb : b ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b ≠ b')
    (hx : x ∈ (N.route hb hb' hne).vertices) :
    sourceReceiverQuotEquiv N x
        (Quotient.mk (sourceSetoid N x) ⟨b, N.mem_sourcesOf_iff.2 ⟨hb, b', hb', hne, hx⟩⟩) =
      Quotient.mk (receiverSetoid N x) ⟨b', N.mem_receiversOf_iff.2 ⟨b, hb, hb', hne, hx⟩⟩ := by
  change Quotient.mk (receiverSetoid N x) _ = Quotient.mk (receiverSetoid N x) _
  apply Quotient.sound
  have h₁ := Classical.choose_spec
    (exists_routeVertices_of_mem_sourcesOf (N.mem_sourcesOf_iff.2 ⟨hb, b', hb', hne, hx⟩))
  exact Relation.ReflTransGen.single
    (receiverStep_iff.2 ⟨b, h₁, mem_routeVertices_iff.2 ⟨hb, hb', hne, hx⟩⟩)

/-- Inverse evaluation of `sourceReceiverQuotEquiv` on a routing path `P(b, b')` through `x`. -/
theorem sourceReceiverQuotEquiv_symm_mk {N : NetworkGraph V} {x b b' : V}
    (hb : b ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b ≠ b')
    (hx : x ∈ (N.route hb hb' hne).vertices) :
    (sourceReceiverQuotEquiv N x).symm
        (Quotient.mk (receiverSetoid N x) ⟨b', N.mem_receiversOf_iff.2 ⟨b, hb, hb', hne, hx⟩⟩) =
      Quotient.mk (sourceSetoid N x) ⟨b, N.mem_sourcesOf_iff.2 ⟨hb, b', hb', hne, hx⟩⟩ := by
  rw [← sourceReceiverQuotEquiv_mk hb hb' hne hx, Equiv.symm_apply_apply]

/-- No routing path through `x` crosses between non-corresponding `sourceSetoid` and
`receiverSetoid` equivalence classes. -/
theorem not_mem_routeVertices_of_sourceReceiverQuotEquiv_ne {N : NetworkGraph V} {x : V}
    {b : {b // b ∈ N.sourcesOf x}} {b' : {b' // b' ∈ N.receiversOf x}}
    (hne : sourceReceiverQuotEquiv N x (Quotient.mk (sourceSetoid N x) b) ≠
      Quotient.mk (receiverSetoid N x) b') : x ∉ N.routeVertices b.1 b'.1 := by
  intro hx
  obtain ⟨hbB, hb'B, hbb', hmem⟩ := mem_routeVertices_iff.1 hx
  exact hne (sourceReceiverQuotEquiv_mk hbB hb'B hbb' hmem)

/-- Single-step path-pair transfer relation at `x`: two endpoint pairs are adjacent if their
routing paths pass through `x` and share either their source or their receiver. -/
def pairStep (N : NetworkGraph V) (x : V) (p q : V × V) : Prop :=
  (p.1 = q.1 ∧ x ∈ N.routeVertices p.1 p.2 ∧ x ∈ N.routeVertices q.1 q.2) ∨
    (p.2 = q.2 ∧ x ∈ N.routeVertices p.1 p.2 ∧ x ∈ N.routeVertices q.1 q.2)
lemma pairStep_def (N : NetworkGraph V) (x : V) (p q : V × V) :
    pairStep N x p q =
      ((p.1 = q.1 ∧ x ∈ N.routeVertices p.1 p.2 ∧ x ∈ N.routeVertices q.1 q.2) ∨
        (p.2 = q.2 ∧ x ∈ N.routeVertices p.1 p.2 ∧ x ∈ N.routeVertices q.1 q.2)) := rfl
@[simp, grind =] theorem pairStep_iff {N : NetworkGraph V} {x : V} {p q : V × V} :
    pairStep N x p q ↔
      (p.1 = q.1 ∧ x ∈ N.routeVertices p.1 p.2 ∧ x ∈ N.routeVertices q.1 q.2) ∨
        (p.2 = q.2 ∧ x ∈ N.routeVertices p.1 p.2 ∧ x ∈ N.routeVertices q.1 q.2) := Iff.rfl

/-- Symmetry of `pairStep`. -/
theorem pairStep_symm {N : NetworkGraph V} {x : V} {p q : V × V} (h : pairStep N x p q) :
    pairStep N x q p := by
  rcases pairStep_iff.1 h with ⟨h1, hp, hq⟩ | ⟨h2, hp, hq⟩
  · exact pairStep_iff.2 (Or.inl ⟨h1.symm, hq, hp⟩)
  · exact pairStep_iff.2 (Or.inr ⟨h2.symm, hq, hp⟩)

/-- Reflexive-transitive closure of `pairStep N x`. -/
def pairRel (N : NetworkGraph V) (x : V) : V × V → V × V → Prop :=
  Relation.ReflTransGen (pairStep N x)
lemma pairRel_def (N : NetworkGraph V) (x : V) :
    pairRel N x = Relation.ReflTransGen (pairStep N x) := rfl
/-- Reflexivity of `pairRel`. -/
@[refl, simp] theorem pairRel_refl (N : NetworkGraph V) (x : V) (p : V × V) : pairRel N x p p :=
  Relation.ReflTransGen.refl
/-- Symmetry of `pairRel`. -/
theorem pairRel_symm {N : NetworkGraph V} {x : V} {p q : V × V} (h : pairRel N x p q) :
    pairRel N x q p := reflTransGen_symm (fun _ _ hs ↦ pairStep_symm hs) h
/-- Transitivity of `pairRel`. -/
theorem pairRel_trans {N : NetworkGraph V} {x : V} {p q r : V × V}
    (h₁ : pairRel N x p q) (h₂ : pairRel N x q r) : pairRel N x p r :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Two routing paths through `x` are linked by `pairRel N x` iff their sources are linked by
`sourceRel N x`. -/
theorem pairRel_iff_sourceRel {N : NetworkGraph V} {x b₁ b₁' b₂ b₂' : V}
    (h₁ : x ∈ N.routeVertices b₁ b₁') (h₂ : x ∈ N.routeVertices b₂ b₂') :
    pairRel N x (b₁, b₁') (b₂, b₂') ↔ sourceRel N x b₁ b₂ := by
  constructor
  · intro hp
    have haux : ∀ {p q : V × V}, pairRel N x p q → sourceRel N x p.1 q.1 := by
      intro p q hrel
      induction hrel with
      | refl => exact sourceRel_refl N x _
      | @tail r s _ hrs ih =>
        rcases pairStep_iff.1 hrs with ⟨h1, _, _⟩ | ⟨h2, hr, hs⟩
        · exact h1 ▸ ih
        · exact sourceRel_trans ih
            (Relation.ReflTransGen.single (sourceStep_iff.2 ⟨r.2, hr, h2 ▸ hs⟩))
    exact haux hp
  · intro hs
    induction hs generalizing b₂' with
    | refl => exact Relation.ReflTransGen.single (pairStep_iff.2 (Or.inl ⟨rfl, h₁, h₂⟩))
    | @tail c d _ hcd ih =>
      obtain ⟨c', hc', hd'⟩ := sourceStep_iff.1 hcd
      have hp₂ : pairStep N x (c, c') (d, c') := pairStep_iff.2 (Or.inr ⟨rfl, hc', hd'⟩)
      have hp₃ : pairStep N x (d, c') (d, b₂') := pairStep_iff.2 (Or.inl ⟨rfl, hd', h₂⟩)
      exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (ih hc') hp₂) hp₃

private theorem separation_mem_iff_of_routeVertices {N : NetworkGraph V} {x : V}
    {S₁ S₂ R₁ R₂ : Finset V} (hS : S₁ ∪ S₂ = N.sourcesOf x) (hR : R₁ ∪ R₂ = N.receiversOf x)
    (h12 : ∀ b ∈ S₁, ∀ b' ∈ R₂, ∀ (hb : b ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b ≠ b'),
      x ∉ (N.route hb hb' hne).vertices)
    (h21 : ∀ b ∈ S₂, ∀ b' ∈ R₁, ∀ (hb : b ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b ≠ b'),
      x ∉ (N.route hb hb' hne).vertices)
    {b b' : V} (hx : x ∈ N.routeVertices b b') :
    (b ∈ S₁ ↔ b' ∈ R₁) ∧ (b ∈ S₂ ↔ b' ∈ R₂) := by
  obtain ⟨hbB, hb'B, hne, hmem⟩ := mem_routeVertices_iff.1 hx
  have hbS := Finset.mem_union.1 (hS.symm ▸ mem_sourcesOf_of_mem_routeVertices hx)
  have hb'R := Finset.mem_union.1 (hR.symm ▸ mem_receiversOf_of_mem_routeVertices hx)
  refine ⟨⟨fun hb₁ ↦ hb'R.resolve_right (fun hb₂' ↦ h12 b hb₁ b' hb₂' hbB hb'B hne hmem),
      fun hb₁' ↦ hbS.resolve_right (fun hb₂ ↦ h21 b hb₂ b' hb₁' hbB hb'B hne hmem)⟩,
    ⟨fun hb₂ ↦ hb'R.resolve_left (fun hb₁' ↦ h21 b hb₂ b' hb₁' hbB hb'B hne hmem),
      fun hb₂' ↦ hbS.resolve_left (fun hb₁ ↦ h12 b hb₁ b' hb₂' hbB hb'B hne hmem)⟩⟩

/-- Universality of `sourceRel`: any separation `(S₁, S₂, R₁, R₂)` of `x` is constant on
`sourceRel N x`-equivalence classes. -/
theorem sourceRel_respects_separation {N : NetworkGraph V} {x : V} {S₁ S₂ R₁ R₂ : Finset V}
    (hS : S₁ ∪ S₂ = N.sourcesOf x) (hR : R₁ ∪ R₂ = N.receiversOf x)
    (h12 : ∀ b ∈ S₁, ∀ b' ∈ R₂, ∀ (hb : b ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b ≠ b'),
      x ∉ (N.route hb hb' hne).vertices)
    (h21 : ∀ b ∈ S₂, ∀ b' ∈ R₁, ∀ (hb : b ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b ≠ b'),
      x ∉ (N.route hb hb' hne).vertices)
    {b₁ b₂ : V} (hrel : sourceRel N x b₁ b₂) :
    (b₁ ∈ S₁ ↔ b₂ ∈ S₁) ∧ (b₁ ∈ S₂ ↔ b₂ ∈ S₂) := by
  induction hrel with
  | refl => exact ⟨Iff.rfl, Iff.rfl⟩
  | @tail c d _ hcd ih =>
    obtain ⟨b', hc, hd⟩ := sourceStep_iff.1 hcd
    have hcb' := separation_mem_iff_of_routeVertices hS hR h12 h21 hc
    have hdb' := separation_mem_iff_of_routeVertices hS hR h12 h21 hd
    exact ⟨ih.1.trans (hcb'.1.trans hdb'.1.symm), ih.2.trans (hcb'.2.trans hdb'.2.symm)⟩

/-- Universality of `receiverRel`: any separation `(S₁, S₂, R₁, R₂)` of `x` is constant on
`receiverRel N x`-equivalence classes. -/
theorem receiverRel_respects_separation {N : NetworkGraph V} {x : V} {S₁ S₂ R₁ R₂ : Finset V}
    (hS : S₁ ∪ S₂ = N.sourcesOf x) (hR : R₁ ∪ R₂ = N.receiversOf x)
    (h12 : ∀ b ∈ S₁, ∀ b' ∈ R₂, ∀ (hb : b ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b ≠ b'),
      x ∉ (N.route hb hb' hne).vertices)
    (h21 : ∀ b ∈ S₂, ∀ b' ∈ R₁, ∀ (hb : b ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b ≠ b'),
      x ∉ (N.route hb hb' hne).vertices)
    {b₁' b₂' : V} (hrel : receiverRel N x b₁' b₂') :
    (b₁' ∈ R₁ ↔ b₂' ∈ R₁) ∧ (b₁' ∈ R₂ ↔ b₂' ∈ R₂) := by
  induction hrel with
  | refl => exact ⟨Iff.rfl, Iff.rfl⟩
  | @tail c' d' _ hcd' ih =>
    obtain ⟨b, hc', hd'⟩ := receiverStep_iff.1 hcd'
    have hbc' := separation_mem_iff_of_routeVertices hS hR h12 h21 hc'
    have hbd' := separation_mem_iff_of_routeVertices hS hR h12 h21 hd'
    exact ⟨ih.1.trans (hbc'.1.symm.trans hbd'.1), ih.2.trans (hbc'.2.symm.trans hbd'.2)⟩

/-- An internal vertex `x` is non-separable iff `sourceRel N x` relates all pairs of sources in
`N.sourcesOf x`. -/
theorem not_isSeparable_iff_sourceRel_all {N : NetworkGraph V} {x : V}
    (hx : x ∈ N.internalVertices) :
    ¬ N.IsSeparable x ↔
      ∀ b₁ ∈ N.sourcesOf x, ∀ b₂ ∈ N.sourcesOf x, sourceRel N x b₁ b₂ := by
  classical
  constructor
  · intro hns b₁ hb₁ b₂ hb₂
    by_contra hnr
    let S₁ : Finset V := (N.sourcesOf x).filter fun b ↦ sourceRel N x b₁ b
    let S₂ : Finset V := (N.sourcesOf x).filter fun b ↦ ¬ sourceRel N x b₁ b
    let R₁ : Finset V := (N.receiversOf x).filter fun b' ↦
      ∃ b ∈ N.sourcesOf x, x ∈ N.routeVertices b b' ∧ sourceRel N x b₁ b
    let R₂ : Finset V := (N.receiversOf x).filter fun b' ↦
      ∀ b ∈ N.sourcesOf x, x ∈ N.routeVertices b b' → ¬ sourceRel N x b₁ b
    obtain ⟨b₁', hrv₁⟩ := exists_routeVertices_of_mem_sourcesOf hb₁
    obtain ⟨b₂', hrv₂⟩ := exists_routeVertices_of_mem_sourcesOf hb₂
    apply hns; rw [N.isSeparable_def]
    refine ⟨hx, S₁, S₂, R₁, R₂,
      ⟨b₁, Finset.mem_filter.2 ⟨hb₁, sourceRel_refl N x b₁⟩⟩,
      ⟨b₂, Finset.mem_filter.2 ⟨hb₂, hnr⟩⟩,
      ⟨b₁', Finset.mem_filter.2 ⟨mem_receiversOf_of_mem_routeVertices hrv₁,
        b₁, hb₁, hrv₁, sourceRel_refl N x b₁⟩⟩,
      ⟨b₂', Finset.mem_filter.2 ⟨mem_receiversOf_of_mem_routeVertices hrv₂, fun b _ hrb hrel ↦
        hnr (sourceRel_trans hrel
          (Relation.ReflTransGen.single (sourceStep_iff.2 ⟨b₂', hrb, hrv₂⟩)))⟩⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_left.2 fun b h1 h2 ↦
        (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    · exact Finset.disjoint_left.2 fun b' h1 h2 ↦ by
        obtain ⟨_, b, hbS, hrb, hrel⟩ := Finset.mem_filter.1 h1
        exact (Finset.mem_filter.1 h2).2 b hbS hrb hrel
    · ext b; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun h ↦ by by_cases hr : sourceRel N x b₁ b <;> simp [h, hr]⟩
    · ext b'; simp only [R₁, R₂, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
      by_cases hex : ∃ b ∈ N.sourcesOf x, x ∈ N.routeVertices b b' ∧ sourceRel N x b₁ b
      · exact Or.inl ⟨h, hex⟩
      · push Not at hex; exact Or.inr ⟨h, hex⟩
    · intro b hbS b' hb'R hbB hb'B hne hxmem
      exact (Finset.mem_filter.1 hb'R).2 b (Finset.mem_filter.1 hbS).1
        (mem_routeVertices_iff.2 ⟨hbB, hb'B, hne, hxmem⟩) (Finset.mem_filter.1 hbS).2
    · intro b hbS b' hb'R hbB hb'B hne hxmem
      have hrv : x ∈ N.routeVertices b b' := mem_routeVertices_iff.2 ⟨hbB, hb'B, hne, hxmem⟩
      obtain ⟨_, c, _, hrc, hrel⟩ := Finset.mem_filter.1 hb'R
      exact (Finset.mem_filter.1 hbS).2
        (sourceRel_trans hrel (Relation.ReflTransGen.single (sourceStep_iff.2 ⟨b', hrc, hrv⟩)))
  · intro hall hsep
    rw [N.isSeparable_def] at hsep
    obtain ⟨_, S₁, S₂, R₁, R₂, ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, _, _, hdisjS, _, hS, hR, h12, h21⟩ := hsep
    have hrel : sourceRel N x b₁ b₂ :=
      hall b₁ (hS ▸ Finset.mem_union_left S₂ hb₁) b₂ (hS ▸ Finset.mem_union_right S₁ hb₂)
    exact Finset.disjoint_left.1 hdisjS
      ((sourceRel_respects_separation hS hR h12 h21 hrel).1.1 hb₁) hb₂

end DualSplitting

section SymmetricSplitting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-step endpoint relation at `x` for symmetric routing: boundary vertices `b₁, b₂` are
adjacent if the route from `b₁` to `b₂` passes through `x`. -/
def symmEndpointStep (N : NetworkGraph V) (x : V) (b₁ b₂ : V) : Prop :=
  x ∈ N.routeVertices b₁ b₂
lemma symmEndpointStep_def (N : NetworkGraph V) (x : V) (b₁ b₂ : V) :
    symmEndpointStep N x b₁ b₂ = (x ∈ N.routeVertices b₁ b₂) := rfl
@[simp, grind =] theorem symmEndpointStep_iff {N : NetworkGraph V} {x b₁ b₂ : V} :
    symmEndpointStep N x b₁ b₂ ↔ x ∈ N.routeVertices b₁ b₂ := Iff.rfl

/-- Reflexive-transitive closure of `symmEndpointStep N x`. -/
def symmEndpointRel (N : NetworkGraph V) (x : V) : V → V → Prop :=
  Relation.ReflTransGen (symmEndpointStep N x)
lemma symmEndpointRel_def (N : NetworkGraph V) (x : V) :
    symmEndpointRel N x = Relation.ReflTransGen (symmEndpointStep N x) := rfl

/-- Single-step symmetric path-pair transfer relation at `x`: extends `pairStep N x` with
endpoint reversal of a routing path through `x`. -/
def symmPairStep (N : NetworkGraph V) (x : V) (p q : V × V) : Prop :=
  pairStep N x p q ∨
    (p.1 = q.2 ∧ p.2 = q.1 ∧ x ∈ N.routeVertices p.1 p.2 ∧ x ∈ N.routeVertices q.1 q.2)
lemma symmPairStep_def (N : NetworkGraph V) (x : V) (p q : V × V) :
    symmPairStep N x p q =
      (pairStep N x p q ∨
        (p.1 = q.2 ∧ p.2 = q.1 ∧ x ∈ N.routeVertices p.1 p.2 ∧ x ∈ N.routeVertices q.1 q.2)) :=
  rfl
@[simp, grind =] theorem symmPairStep_iff {N : NetworkGraph V} {x : V} {p q : V × V} :
    symmPairStep N x p q ↔
      pairStep N x p q ∨
        (p.1 = q.2 ∧ p.2 = q.1 ∧ x ∈ N.routeVertices p.1 p.2 ∧ x ∈ N.routeVertices q.1 q.2) :=
  Iff.rfl

/-- Reflexive-transitive closure of `symmPairStep N x`. -/
def symmPairRel (N : NetworkGraph V) (x : V) : V × V → V × V → Prop :=
  Relation.ReflTransGen (symmPairStep N x)
lemma symmPairRel_def (N : NetworkGraph V) (x : V) :
    symmPairRel N x = Relation.ReflTransGen (symmPairStep N x) := rfl

/-- Symmetry of `symmEndpointStep` under symmetric routing. -/
theorem symmEndpointStep_symm {N : NetworkGraph V} (hsym : N.HasSymmetricRouting)
    {x b₁ b₂ : V} (h : symmEndpointStep N x b₁ b₂) : symmEndpointStep N x b₂ b₁ :=
  (mem_routeVertices_symm hsym).1 h
/-- Reflexivity of `symmEndpointRel`. -/
@[refl, simp] theorem symmEndpointRel_refl (N : NetworkGraph V) (x b : V) :
    symmEndpointRel N x b b := Relation.ReflTransGen.refl
/-- Symmetry of `symmEndpointRel` under symmetric routing. -/
theorem symmEndpointRel_symm {N : NetworkGraph V} (hsym : N.HasSymmetricRouting)
    {x b₁ b₂ : V} (h : symmEndpointRel N x b₁ b₂) : symmEndpointRel N x b₂ b₁ :=
  reflTransGen_symm (fun _ _ hs ↦ symmEndpointStep_symm hsym hs) h
/-- Transitivity of `symmEndpointRel`. -/
theorem symmEndpointRel_trans {N : NetworkGraph V} {x b₁ b₂ b₃ : V}
    (h₁ : symmEndpointRel N x b₁ b₂) (h₂ : symmEndpointRel N x b₂ b₃) :
    symmEndpointRel N x b₁ b₃ := Relation.ReflTransGen.trans h₁ h₂

/-- The setoid induced by `symmEndpointRel N x` on `{b // b ∈ N.sourcesOf x}` under symmetric
routing. -/
def symmEndpointSetoid (N : NetworkGraph V) (hsym : N.HasSymmetricRouting) (x : V) :
    Setoid {b // b ∈ N.sourcesOf x} where
  r a b := symmEndpointRel N x a.1 b.1
  iseqv := ⟨fun _ ↦ symmEndpointRel_refl N x _, fun h ↦ symmEndpointRel_symm hsym h,
    fun h₁ h₂ ↦ symmEndpointRel_trans h₁ h₂⟩
lemma symmEndpointSetoid_def (N : NetworkGraph V) (hsym : N.HasSymmetricRouting) (x : V) :
    (symmEndpointSetoid N hsym x).r = fun a b ↦ symmEndpointRel N x a.1 b.1 := rfl
@[simp] theorem symmEndpointSetoid_r {N : NetworkGraph V} (hsym : N.HasSymmetricRouting) {x : V}
    {a b : {b // b ∈ N.sourcesOf x}} :
    (symmEndpointSetoid N hsym x).r a b ↔ symmEndpointRel N x a.1 b.1 := Iff.rfl

/-- Symmetry of `symmPairStep`. -/
theorem symmPairStep_symm {N : NetworkGraph V} {x : V} {p q : V × V}
    (h : symmPairStep N x p q) : symmPairStep N x q p := by
  rcases symmPairStep_iff.1 h with hp | ⟨h1, h2, hrp, hrq⟩
  · exact symmPairStep_iff.2 (Or.inl (pairStep_symm hp))
  · exact symmPairStep_iff.2 (Or.inr ⟨h2.symm, h1.symm, hrq, hrp⟩)
/-- Reflexivity of `symmPairRel`. -/
@[refl, simp] theorem symmPairRel_refl (N : NetworkGraph V) (x : V) (p : V × V) :
    symmPairRel N x p p := Relation.ReflTransGen.refl
/-- Symmetry of `symmPairRel`. -/
theorem symmPairRel_symm {N : NetworkGraph V} {x : V} {p q : V × V}
    (h : symmPairRel N x p q) : symmPairRel N x q p :=
  reflTransGen_symm (fun _ _ hs ↦ symmPairStep_symm hs) h
/-- Transitivity of `symmPairRel`. -/
theorem symmPairRel_trans {N : NetworkGraph V} {x : V} {p q r : V × V}
    (h₁ : symmPairRel N x p q) (h₂ : symmPairRel N x q r) : symmPairRel N x p r :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Under symmetric routing, two routing paths through `x` are linked by `symmPairRel N x` iff
their sources are linked by `symmEndpointRel N x`. -/
theorem symmPairRel_iff_symmEndpointRel {N : NetworkGraph V} (hsym : N.HasSymmetricRouting)
    {x b₁ b₁' b₂ b₂' : V} (h₁ : x ∈ N.routeVertices b₁ b₁') (h₂ : x ∈ N.routeVertices b₂ b₂') :
    symmPairRel N x (b₁, b₁') (b₂, b₂') ↔ symmEndpointRel N x b₁ b₂ := by
  constructor
  · intro hp
    have haux : ∀ {p q : V × V}, symmPairRel N x p q → symmEndpointRel N x p.1 q.1 := by
      intro p q hrel
      induction hrel with
      | refl => exact symmEndpointRel_refl N x _
      | @tail r s _ hrs ih =>
        rcases symmPairStep_iff.1 hrs with hps | ⟨_, h2, hr, _⟩
        · rcases pairStep_iff.1 hps with ⟨h1, _, _⟩ | ⟨h2, hr, hs⟩
          · exact h1 ▸ ih
          · exact Relation.ReflTransGen.tail
              (Relation.ReflTransGen.tail ih (symmEndpointStep_iff.2 hr))
              (symmEndpointStep_iff.2 ((mem_routeVertices_symm hsym).1 (h2 ▸ hs)))
        · exact Relation.ReflTransGen.tail ih (symmEndpointStep_iff.2 (h2 ▸ hr))
    exact haux hp
  · intro he
    induction he generalizing b₂' with
    | refl =>
      exact Relation.ReflTransGen.single
        (symmPairStep_iff.2 (Or.inl (pairStep_iff.2 (Or.inl ⟨rfl, h₁, h₂⟩))))
    | @tail c d _ hcd ih =>
      have hcd' : x ∈ N.routeVertices c d := symmEndpointStep_iff.1 hcd
      have hdc' : x ∈ N.routeVertices d c := (mem_routeVertices_symm hsym).1 hcd'
      have hp₂ : symmPairStep N x (c, d) (d, c) :=
        symmPairStep_iff.2 (Or.inr ⟨rfl, rfl, hcd', hdc'⟩)
      have hp₃ : symmPairStep N x (d, c) (d, b₂') :=
        symmPairStep_iff.2 (Or.inl (pairStep_iff.2 (Or.inl ⟨rfl, hdc', h₂⟩)))
      exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (ih hcd') hp₂) hp₃

/-- Under symmetric routing, swapping the endpoints of both pairs preserves `pairRel`. -/
theorem pairRel_swap {N : NetworkGraph V} (hsym : N.HasSymmetricRouting) {x : V} {p q : V × V}
    (h : pairRel N x p q) : pairRel N x p.swap q.swap := by
  induction h with
  | refl => exact pairRel_refl N x _
  | @tail r s _ hrs ih =>
    refine Relation.ReflTransGen.tail ih ?_
    rcases pairStep_iff.1 hrs with ⟨h1, hr, hs⟩ | ⟨h2, hr, hs⟩
    · exact pairStep_iff.2
        (Or.inr ⟨h1, (mem_routeVertices_symm hsym).1 hr, (mem_routeVertices_symm hsym).1 hs⟩)
    · exact pairStep_iff.2
        (Or.inl ⟨h2, (mem_routeVertices_symm hsym).1 hr, (mem_routeVertices_symm hsym).1 hs⟩)

/-- Bipartite double cover theorem: under symmetric routing, if `b₁` and `b₂` are linked by
`symmEndpointRel N x`, then any route `(b₂, b₂')` through `x` is linked by `pairRel N x` either to
`(b₁, b₁')` or to its reversal `(b₁', b₁)`. -/
theorem pairRel_or_pairRel_swap_of_symmEndpointRel {N : NetworkGraph V}
    (hsym : N.HasSymmetricRouting) {x b₁ b₁' b₂ b₂' : V}
    (h₁ : x ∈ N.routeVertices b₁ b₁') (h₂ : x ∈ N.routeVertices b₂ b₂')
    (hrel : symmEndpointRel N x b₁ b₂) :
    pairRel N x (b₁, b₁') (b₂, b₂') ∨ pairRel N x (b₁', b₁) (b₂, b₂') := by
  induction hrel generalizing b₂' with
  | refl => exact Or.inl (Relation.ReflTransGen.single (pairStep_iff.2 (Or.inl ⟨rfl, h₁, h₂⟩)))
  | @tail c d _ hcd ih =>
    have hcd' : x ∈ N.routeVertices c d := symmEndpointStep_iff.1 hcd
    have hstep : pairStep N x (d, c) (d, b₂') :=
      pairStep_iff.2 (Or.inl ⟨rfl, (mem_routeVertices_symm hsym).1 hcd', h₂⟩)
    rcases ih hcd' with hp | hp
    · exact Or.inr (Relation.ReflTransGen.tail (pairRel_swap hsym hp) hstep)
    · exact Or.inl (Relation.ReflTransGen.tail (pairRel_swap hsym hp) hstep)

/-- Universality of `symmEndpointRel`: under symmetric routing, any symmetric separation
`(S₁, S₂)` of `x` is constant on `symmEndpointRel N x`-equivalence classes. -/
theorem symmEndpointRel_respects_symmSeparation {N : NetworkGraph V}
    (hsym : N.HasSymmetricRouting) {x : V} {S₁ S₂ : Finset V} (hS : S₁ ∪ S₂ = N.sourcesOf x)
    (hcross : ∀ b₁ ∈ S₁, ∀ b₂ ∈ S₂,
      ∀ (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂),
        x ∉ (N.route hb₁ hb₂ hne).vertices)
    {b₁ b₂ : V} (hrel : symmEndpointRel N x b₁ b₂) :
    (b₁ ∈ S₁ ↔ b₂ ∈ S₁) ∧ (b₁ ∈ S₂ ↔ b₂ ∈ S₂) := by
  induction hrel with
  | refl => exact ⟨Iff.rfl, Iff.rfl⟩
  | @tail c d _ hcd ih =>
    have hcd' : x ∈ N.routeVertices c d := symmEndpointStep_iff.1 hcd
    have hdc' : x ∈ N.routeVertices d c := (mem_routeVertices_symm hsym).1 hcd'
    obtain ⟨hcB, hdB, hcdne, hmemcd⟩ := mem_routeVertices_iff.1 hcd'
    obtain ⟨_, _, hdcne, hmemdc⟩ := mem_routeVertices_iff.1 hdc'
    have hcS := Finset.mem_union.1 (hS.symm ▸ mem_sourcesOf_of_mem_routeVertices hcd')
    have hdS := Finset.mem_union.1 (hS.symm ▸ mem_sourcesOf_of_mem_routeVertices hdc')
    exact ⟨ih.1.trans
        ⟨fun hc₁ ↦ hdS.resolve_right (fun hd₂ ↦ hcross c hc₁ d hd₂ hcB hdB hcdne hmemcd),
         fun hd₁ ↦ hcS.resolve_right (fun hc₂ ↦ hcross d hd₁ c hc₂ hdB hcB hdcne hmemdc)⟩,
      ih.2.trans
        ⟨fun hc₂ ↦ hdS.resolve_left (fun hd₁ ↦ hcross d hd₁ c hc₂ hdB hcB hdcne hmemdc),
         fun hd₂ ↦ hcS.resolve_left (fun hc₁ ↦ hcross c hc₁ d hd₂ hcB hdB hcdne hmemcd)⟩⟩

/-- Under symmetric routing, an internal vertex `x` is symmetric-non-separable iff
`symmEndpointRel N x` relates all pairs of sources in `N.sourcesOf x`. -/
theorem not_isSymmSeparable_iff_symmEndpointRel_all {N : NetworkGraph V}
    (hsym : N.HasSymmetricRouting) {x : V} (hx : x ∈ N.internalVertices) :
    ¬ N.IsSymmSeparable x ↔
      ∀ b₁ ∈ N.sourcesOf x, ∀ b₂ ∈ N.sourcesOf x, symmEndpointRel N x b₁ b₂ := by
  classical
  constructor
  · intro hns b₁ hb₁ b₂ hb₂
    by_contra hnr
    let S₁ : Finset V := (N.sourcesOf x).filter fun b ↦ symmEndpointRel N x b₁ b
    let S₂ : Finset V := (N.sourcesOf x).filter fun b ↦ ¬ symmEndpointRel N x b₁ b
    apply hns; rw [N.isSymmSeparable_def]
    refine ⟨hx, S₁, S₂,
      ⟨b₁, Finset.mem_filter.2 ⟨hb₁, symmEndpointRel_refl N x b₁⟩⟩,
      ⟨b₂, Finset.mem_filter.2 ⟨hb₂, hnr⟩⟩, ?_, ?_, ?_⟩
    · exact Finset.disjoint_left.2 fun b h1 h2 ↦
        (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    · ext b; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun h ↦ by by_cases hr : symmEndpointRel N x b₁ b <;> simp [h, hr]⟩
    · intro c hcS d hdS hcB hdB hne hxmem
      exact (Finset.mem_filter.1 hdS).2 (Relation.ReflTransGen.tail (Finset.mem_filter.1 hcS).2
        (symmEndpointStep_iff.2 (mem_routeVertices_iff.2 ⟨hcB, hdB, hne, hxmem⟩)))
  · intro hall hsep
    rw [N.isSymmSeparable_def] at hsep
    obtain ⟨_, S₁, S₂, ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, hdisj, hS, hcross⟩ := hsep
    have hrel : symmEndpointRel N x b₁ b₂ :=
      hall b₁ (hS ▸ Finset.mem_union_left S₂ hb₁) b₂ (hS ▸ Finset.mem_union_right S₁ hb₂)
    exact Finset.disjoint_left.1 hdisj
      ((symmEndpointRel_respects_symmSeparation hsym hS hcross hrel).1.1 hb₁) hb₂

end SymmetricSplitting

end Papers.arxiv_1804_04574
