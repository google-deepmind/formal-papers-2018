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
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

/-!
# Completeness and Uniqueness of Non-Symmetric Reconstruction

This module proves completeness and label uniqueness of Algorithm 1 (`alg1Run` / `alg1Reconstruct`)
on compliant network graphs under general (non-symmetric) routing, establishing the uniqueness
clause of the Main Theorem (`networkIso_of_samePCD_isCompliant`) via
`ReadOff.readOff_iso_of_table_map`.

## Main declarations

- **Algorithm 1 completeness, unique labeling, and exactness**:
  `alg1Run_internal_exists_label`, `alg1Run_complete`, `alg1Run_unique_label`,
  `alg1Run_isExactTable`, `alg1Reconstruct_isExactTable`, `alg1Reconstruct_iso`.
- **Naturality of `alg1Run` and non-symmetric uniqueness**:
  `alg1Run_comap`, `networkIso_of_samePCD_isCompliant`.

## Source correspondence

All references are to `section3.tex` (`arXiv:1804.04574v2`, Section 3):
- Proof of Theorem 2.1 (unique reconstructability under non-symmetric paths,
  Equations (13), (14), and (15)):
  `alg1Run_internal_exists_label`, `alg1Run_complete`, `alg1Run_unique_label`,
  `alg1Run_isExactTable`, `alg1Reconstruct_iso`, `networkIso_of_samePCD_isCompliant`.

## Formalization notes

None (non-symmetric uniqueness uses only shared-source and shared-receiver tree consistency).
See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1804_04574

section ArcListUniqueness

variable {V : Type*}

private lemma nodup_arc_left_unique {l : List V} (hnd : l.Nodup) {x₁ x₁' x : V}
    (h₁ : ∃ p₁ s₁, l = p₁ ++ x₁ :: x :: s₁) (h₂ : ∃ p₂ s₂, l = p₂ ++ x₁' :: x :: s₂) :
    x₁ = x₁' := by
  obtain ⟨p₁, s₁, rfl⟩ := h₁; obtain ⟨p₂, s₂, h⟩ := h₂
  classical
  have hx₂ : x ∉ p₂ ++ [x₁'] := by
    have hnd' : ((p₂ ++ [x₁']) ++ x :: s₂).Nodup := by simpa [List.append_assoc] using h ▸ hnd
    exact fun hx ↦ (List.nodup_append.1 hnd').2.2 x hx x List.mem_cons_self rfl
  have hx₁ : x ∉ p₁ ++ [x₁] := by
    have hnd' : ((p₁ ++ [x₁]) ++ x :: s₁).Nodup := by simpa [List.append_assoc] using hnd
    exact fun hx ↦ (List.nodup_append.1 hnd').2.2 x hx x List.mem_cons_self rfl
  have hpre : prefixTo (p₁ ++ x₁ :: x :: s₁) x = p₁ ++ [x₁, x] := by
    rw [show p₁ ++ x₁ :: x :: s₁ = (p₁ ++ [x₁]) ++ x :: s₁ by simp [List.append_assoc]]
    simpa [List.append_assoc] using prefixTo_append_cons hx₁
  have hpre' : prefixTo (p₁ ++ x₁ :: x :: s₁) x = p₂ ++ [x₁', x] := by
    rw [h, show p₂ ++ x₁' :: x :: s₂ = (p₂ ++ [x₁']) ++ x :: s₂ by simp [List.append_assoc]]
    simpa [List.append_assoc] using prefixTo_append_cons hx₂
  have hlast : (p₁ ++ [x₁, x]).dropLast.getLast? = (p₂ ++ [x₁', x]).dropLast.getLast? := by
    rw [hpre.symm.trans hpre']
  simp only [show ∀ (p : List V) (a b : V), (p ++ [a, b]).dropLast = p ++ [a] from
    fun p a b ↦ by rw [← List.singleton_append, ← List.append_assoc, List.dropLast_concat],
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
    Option.some.injEq] at hlast
  exact hlast

private lemma nodup_arc_right_unique {l : List V} (hnd : l.Nodup) {x x₂ x₂' : V}
    (h₁ : ∃ p₁ s₁, l = p₁ ++ x :: x₂ :: s₁) (h₂ : ∃ p₂ s₂, l = p₂ ++ x :: x₂' :: s₂) :
    x₂ = x₂' := by
  obtain ⟨p₁, s₁, rfl⟩ := h₁; obtain ⟨p₂, s₂, h⟩ := h₂
  classical
  have hx₁ : x ∉ p₁ := fun hx ↦ (List.nodup_append.1 hnd).2.2 x hx x List.mem_cons_self rfl
  have hx₂ : x ∉ p₂ := fun hx ↦
    (List.nodup_append.1 (h ▸ hnd)).2.2 x hx x List.mem_cons_self rfl
  have hsuf1 := suffixFrom_append_cons (s := x₂ :: s₁) hx₁
  have hsuf2 := suffixFrom_append_cons (s := x₂' :: s₂) hx₂
  have heq : x :: x₂ :: s₁ = x :: x₂' :: s₂ :=
    hsuf1.symm.trans ((congrArg (suffixFrom · x) h).trans hsuf2)
  exact (List.cons.inj (List.cons.inj heq).2).1

end ArcListUniqueness

section NonSymmetricReconstruction

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma internal_split_neighbors {N : NetworkGraph V} {b₁ b₂ : V}
    (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂)
    {x : V} (hxI : x ∈ N.internalVertices) (hx : x ∈ (N.route hb₁ hb₂ hne).vertices) :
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
    have hsp := (List.dropLast_append_getLast hp_ne).symm
    refine ⟨p'.dropLast, s'', p'.getLast hp_ne, x₂, ?_⟩
    rw [hl, hs']; conv_lhs => rw [hsp, List.append_assoc, List.singleton_append]

/-- Every internal vertex of a compliant network graph receives at least one label along some route
passing through it during `alg1Run`. -/
theorem alg1Run_internal_exists_label (N : NetworkGraph V) (hc : N.IsCompliant)
    (symm : Bool) (hsym_req : symm = true → N.HasSymmetricRouting)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})}
    (htriples : ∀ t, t ∈ triples) {x : V} (hxI : x ∈ N.internalVertices) :
    ∃ (u v : {b // b ∈ N.boundary}) (huv : u ≠ v),
      x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices ∧
      hasDist (alg1Run N.toPCD symm zs triples) u v
        (prefixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices x) := by
  rcases hc with ⟨hno, hiso, hnt, hns⟩
  obtain ⟨u₀, v₀, hu₀, hv₀, hne₀, hx₀⟩ := N.exists_mem_route_of_internal hno hiso hxI
  obtain ⟨p₀, s₀, x₁, x₂, hl₀⟩ := internal_split_neighbors hu₀ hv₀ hne₀ hxI hx₀
  let A : V → V → Prop := fun b₁ b₂ ↦ ∃ (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hne : b₁ ≠ b₂) (p s : List V), (N.route hb₁ hb₂ hne).vertices = p ++ x₁ :: x :: x₂ :: s
  have htrue : ∃ (b₁ b₁' : V) (hb₁ : b₁ ∈ N.boundary) (hb₁' : b₁' ∈ N.boundary) (hne₁ : b₁ ≠ b₁'),
      x ∈ (N.route hb₁ hb₁' hne₁).vertices ∧ A b₁ b₁' :=
    ⟨u₀, v₀, hu₀, hv₀, hne₀, hx₀, hu₀, hv₀, hne₀, p₀, s₀, hl₀⟩
  have hdeg_ne : N.graph.inDegree x ≠ 1 ∨ N.graph.outDegree x ≠ 1 := by
    by_cases hin : N.graph.inDegree x = 1
    · exact Or.inr fun hout ↦ hnt x hxI ⟨hxI, hin, hout⟩
    · exact Or.inl hin
  have hfalse : ∃ (b₂ b₂' : V) (hb₂ : b₂ ∈ N.boundary) (hb₂' : b₂' ∈ N.boundary) (hne₂ : b₂ ≠ b₂'),
      x ∈ (N.route hb₂ hb₂' hne₂).vertices ∧ ¬ A b₂ b₂' := by
    rcases hdeg_ne with hin | hout
    · have h1 := hno.one_le_inDegree_of_internal hiso hxI
      have ⟨x₁', hadj', hxne⟩ : ∃ x₁', N.graph.Adj x₁' x ∧ x₁' ≠ x₁ := by
        by_contra! h
        have hsub : N.graph.inNeighborSet x ⊆ {x₁} := fun u hu ↦ h u hu
        have hle : N.graph.inDegree x ≤ 1 := by
          rw [Digraph.inDegree_def]
          exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
        omega
      obtain ⟨b₂, b₂', hb₂, hb₂', hne₂, he⟩ := hno x₁' x hadj'
      obtain ⟨p', s', hl'⟩ := mem_pathArcs_iff_exists_append.1 he
      refine ⟨b₂, b₂', hb₂, hb₂', hne₂, hl' ▸ (by simp), fun ⟨_, _, _, p, s, hlA⟩ ↦ hxne ?_⟩
      exact nodup_arc_left_unique (N.route_vertices_nodup hb₂ hb₂' hne₂)
        ⟨p', s', hl'⟩ ⟨p, x₂ :: s, hlA⟩
    · have h1 := hno.one_le_outDegree_of_internal hiso hxI
      have ⟨x₂', hadj', hxne⟩ : ∃ x₂', N.graph.Adj x x₂' ∧ x₂' ≠ x₂ := by
        by_contra! h
        have hsub : N.graph.outNeighborSet x ⊆ {x₂} := fun w hw ↦ h w hw
        have hle : N.graph.outDegree x ≤ 1 := by
          rw [Digraph.outDegree_def]
          exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
        omega
      obtain ⟨b₂, b₂', hb₂, hb₂', hne₂, he⟩ := hno x x₂' hadj'
      obtain ⟨p', s', hl'⟩ := mem_pathArcs_iff_exists_append.1 he
      refine ⟨b₂, b₂', hb₂, hb₂', hne₂, hl' ▸ (by simp), fun ⟨_, _, _, p, s, hlA⟩ ↦ hxne ?_⟩
      exact nodup_arc_right_unique (N.route_vertices_nodup hb₂ hb₂' hne₂)
        ⟨p', s', hl'⟩ ⟨p ++ [x₁], s, by simpa [List.append_assoc] using hlA⟩
  rcases exists_shared_endpoint_opposite_of_not_isSeparable hxI (hns x hxI) htrue hfalse with
    ⟨b, b₁, b₂, hb, hb₁, hb₂, h₁, h₂, hx₁, hx₂, hA₁, hnA₂⟩ |
    ⟨b', b₁, b₂, hb', hb₁, hb₂, h₁, h₂, hx₁, hx₂, hA₁, hnA₂⟩
  · obtain ⟨_, _, _, p₁, s₁, hl₁⟩ := hA₁
    obtain ⟨p₂, s₂, y₁, y₂, hl₂⟩ := internal_split_neighbors hb hb₂ h₂ hxI hx₂
    have hpre := eq_prefix_of_same_head (N.route_vertices_nodup hb hb₁ h₁)
      (N.route_vertices_nodup hb hb₂ h₂) (N.route_vertices_head? hb hb₁ h₁)
      (N.route_vertices_head? hb hb₂ h₂) (N.source_tree_consistent hb hb₁ hb₂ h₁ h₂) hx₁ hx₂
    have hx_np1 : x ∉ p₁ ++ [x₁] := by
      have hnd := hl₁ ▸ N.route_vertices_nodup hb hb₁ h₁
      rw [show p₁ ++ x₁ :: x :: x₂ :: s₁ = (p₁ ++ [x₁]) ++ x :: x₂ :: s₁ by
        simp [List.append_assoc], List.nodup_append] at hnd
      exact fun hx ↦ hnd.2.2 x hx x List.mem_cons_self rfl
    have hx_np2 : x ∉ p₂ ++ [y₁] := by
      have hnd := hl₂ ▸ N.route_vertices_nodup hb hb₂ h₂
      rw [show p₂ ++ y₁ :: x :: y₂ :: s₂ = (p₂ ++ [y₁]) ++ x :: y₂ :: s₂ by
        simp [List.append_assoc], List.nodup_append] at hnd
      exact fun hx ↦ hnd.2.2 x hx x List.mem_cons_self rfl
    have hp1 : prefixTo (N.route hb hb₁ h₁).vertices x = (p₁ ++ [x₁]) ++ [x] := by
      rw [hl₁, show p₁ ++ x₁ :: x :: x₂ :: s₁ = (p₁ ++ [x₁]) ++ x :: x₂ :: s₁ by
        simp [List.append_assoc]]
      exact prefixTo_append_cons hx_np1
    have hp2 : prefixTo (N.route hb hb₂ h₂).vertices x = (p₂ ++ [y₁]) ++ [x] := by
      rw [hl₂, show p₂ ++ y₁ :: x :: y₂ :: s₂ = (p₂ ++ [y₁]) ++ x :: y₂ :: s₂ by
        simp [List.append_assoc]]
      exact prefixTo_append_cons hx_np2
    have hpeq : p₁ ++ [x₁] = p₂ ++ [y₁] := by
      simpa using congrArg List.dropLast (hp1.symm.trans (hpre.trans hp2))
    have hyx : y₁ = x₁ := by
      have hgl := congrArg List.getLast? hpeq
      simpa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] using hgl.symm
    have hp2_eq : p₂ = p₁ := by
      rw [hyx] at hpeq; exact (List.append_cancel_right hpeq).symm
    have hx2_ne : x₂ ≠ y₂ := by
      intro heq; apply hnA₂
      refine ⟨hb, hb₂, h₂, p₁, s₂, ?_⟩
      rw [hl₂, hyx, hp2_eq, heq]
    have hpcd := N.pcdSource_eq_prefixLen_of_diverge hb hb₁ hb₂ h₁ h₂
      (x := x) (y₁ := x₂) (y₂ := y₂) (p₁ := p₁ ++ [x₁]) (s₁ := s₁) (p₂ := p₂ ++ [y₁]) (s₂ := s₂)
      (by rw [hl₁]; simp [List.append_assoc]) (by rw [hl₂]; simp [List.append_assoc]) hx2_ne
    have hne_coe : (⟨b, hb⟩ : {z // z ∈ N.boundary}) ≠ ⟨b₁, hb₁⟩ :=
      fun h ↦ h₁ (congrArg Subtype.val h)
    have h13 : (⟨b, hb⟩ : {z // z ∈ N.boundary}) ≠ ⟨b₂, hb₂⟩ :=
      fun h ↦ h₂ (congrArg Subtype.val h)
    refine ⟨⟨b, hb⟩, ⟨b₁, hb₁⟩, hne_coe, hx₁, ?_⟩
    rw [← hpcd]
    exact alg1Run_sourceJunction_mem N symm hsym_req hzs htriples hne_coe h13
  · obtain ⟨_, _, _, p₁, s₁, hl₁⟩ := hA₁
    obtain ⟨p₂, s₂, y₁, y₂, hl₂⟩ := internal_split_neighbors hb₂ hb' h₂ hxI hx₂
    have hsuf := eq_suffix_of_same_getLast (N.route_vertices_nodup hb₁ hb' h₁)
      (N.route_vertices_nodup hb₂ hb' h₂) (N.route_vertices_getLast? hb₁ hb' h₁)
      (N.route_vertices_getLast? hb₂ hb' h₂)
      (N.receiver_tree_consistent hb' hb₁ hb₂ h₁ h₂) hx₁ hx₂
    have hx_np1 : x ∉ p₁ ++ [x₁] := by
      have hnd := hl₁ ▸ N.route_vertices_nodup hb₁ hb' h₁
      rw [show p₁ ++ x₁ :: x :: x₂ :: s₁ = (p₁ ++ [x₁]) ++ x :: x₂ :: s₁ by
        simp [List.append_assoc], List.nodup_append] at hnd
      exact fun hx ↦ hnd.2.2 x hx x List.mem_cons_self rfl
    have hx_np2 : x ∉ p₂ ++ [y₁] := by
      have hnd := hl₂ ▸ N.route_vertices_nodup hb₂ hb' h₂
      rw [show p₂ ++ y₁ :: x :: y₂ :: s₂ = (p₂ ++ [y₁]) ++ x :: y₂ :: s₂ by
        simp [List.append_assoc], List.nodup_append] at hnd
      exact fun hx ↦ hnd.2.2 x hx x List.mem_cons_self rfl
    have hs1 : suffixFrom (N.route hb₁ hb' h₁).vertices x = x :: x₂ :: s₁ := by
      rw [hl₁, show p₁ ++ x₁ :: x :: x₂ :: s₁ = (p₁ ++ [x₁]) ++ x :: x₂ :: s₁ by
        simp [List.append_assoc]]
      exact suffixFrom_append_cons hx_np1
    have hs2 : suffixFrom (N.route hb₂ hb' h₂).vertices x = x :: y₂ :: s₂ := by
      rw [hl₂, show p₂ ++ y₁ :: x :: y₂ :: s₂ = (p₂ ++ [y₁]) ++ x :: y₂ :: s₂ by
        simp [List.append_assoc]]
      exact suffixFrom_append_cons hx_np2
    have hseq : x₂ = y₂ ∧ s₁ = s₂ := by
      have he := List.cons.inj (hs1.symm.trans (hsuf.trans hs2))
      exact List.cons.inj he.2
    have hx1_ne : x₁ ≠ y₁ := by
      intro heq; apply hnA₂
      refine ⟨hb₂, hb', h₂, p₂, s₁, ?_⟩
      rw [hl₂, hseq.1, hseq.2, heq]
    have hpcd := N.pcdReceiver_eq_suffixLen_of_merge hb₁ hb₂ hb' h₁ h₂
      (x := x) (y₁ := x₁) (y₂ := y₁) (p₁ := p₁) (s₁ := x₂ :: s₁) (p₂ := p₂) (s₂ := y₂ :: s₂)
      (by rw [hl₁]) (by rw [hl₂]) hx1_ne
    have hsum := prefixLen_add_suffixLen N.weight (N.route_vertices_nodup hb₁ hb' h₁) hx₁
    rw [← N.routeLength_eq hb₁ hb' h₁, ← hpcd] at hsum
    have hpl : prefixLen N.weight (N.route hb₁ hb' h₁).vertices x =
        N.routeLength b₁ b' - N.pcdReceiver b₁ b₂ b' := by linarith
    have h13 : (⟨b', hb'⟩ : {z // z ∈ N.boundary}) ≠ ⟨b₁, hb₁⟩ :=
      fun h ↦ h₁ (congrArg Subtype.val h).symm
    have h23 : (⟨b', hb'⟩ : {z // z ∈ N.boundary}) ≠ ⟨b₂, hb₂⟩ :=
      fun h ↦ h₂ (congrArg Subtype.val h).symm
    refine ⟨⟨b₁, hb₁⟩, ⟨b', hb'⟩, h13.symm, hx₁, ?_⟩
    rw [hpl]
    exact @alg1Run_receiverJunction_mem V _ _ N symm hsym_req zs hzs triples htriples
      ⟨b', hb'⟩ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ h13 h23

/-- Completeness of `alg1Run` on compliant network graphs: every vertex on every routing path
appears at its prefix distance in the reconstructed table. -/
theorem alg1Run_complete (N : NetworkGraph V) (hc : N.IsCompliant)
    (symm : Bool) (hsym_req : symm = true → N.HasSymmetricRouting)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})}
    (htriples : ∀ t, t ∈ triples) {u v : {b // b ∈ N.boundary}} (huv : u ≠ v) {x : V}
    (hx : x ∈ (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices) :
    hasDist (alg1Run N.toPCD symm zs triples) u v
      (prefixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices x) := by
  have hS := alg1Run_sound N symm hsym_req hzs triples
  by_cases hxB : x ∈ N.boundary
  · have hnd := N.route_vertices_nodup u.2 v.2 (Subtype.coe_ne_coe.2 huv)
    have hw : ∀ e ∈ pathArcs (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices,
        0 < N.weight e.1 e.2 :=
      fun _ he ↦ N.route_arcs_weight_pos u.2 v.2 (Subtype.coe_ne_coe.2 huv) he
    rcases N.route_no_internal_boundary u.2 v.2 (Subtype.coe_ne_coe.2 huv) hx hxB with rfl | rfl
    · refine ⟨Sum.inl u, ?_⟩
      rw [(prefixLen_eq_zero_iff hnd hw hx).2 (N.route_vertices_head? _ _ _)]
      exact hS.start_mem huv
    · refine ⟨Sum.inl v, ?_⟩
      have hlen : prefixLen N.weight (N.route u.2 v.2 (Subtype.coe_ne_coe.2 huv)).vertices v.1 =
          N.routeLength u.1 v.1 := by
        rw [N.routeLength_eq u.2 v.2 (Subtype.coe_ne_coe.2 huv)]
        exact (prefixLen_eq_pathLength_iff hnd hw hx).2 (N.route_vertices_getLast? _ _ _)
      rw [hlen]; exact hS.end_mem huv
  · have hxI : x ∈ N.internalVertices := N.mem_internalVertices_iff.2 hxB
    set R := alg1Run N.toPCD symm zs triples
    by_contra hmiss
    obtain ⟨u₁, v₁, h₁, hx₁, hhas₁⟩ :=
      alg1Run_internal_exists_label N hc symm hsym_req hzs htriples hxI
    let A : V → V → Prop := fun b₁ b₂ ↦ ∃ (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
      (hne : b₁ ≠ b₂), x ∈ (N.route hb₁ hb₂ hne).vertices ∧
        hasDist R ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ (prefixLen N.weight (N.route hb₁ hb₂ hne).vertices x)
    have htrue : ∃ (b₁ b₁' : V) (hb₁ : b₁ ∈ N.boundary) (hb₁' : b₁' ∈ N.boundary) (hne₁ : b₁ ≠ b₁'),
        x ∈ (N.route hb₁ hb₁' hne₁).vertices ∧ A b₁ b₁' :=
      ⟨u₁.1, v₁.1, u₁.2, v₁.2, Subtype.coe_ne_coe.2 h₁, hx₁,
        u₁.2, v₁.2, Subtype.coe_ne_coe.2 h₁, hx₁, hhas₁⟩
    have hfalse : ∃ (b₂ b₂' : V) (hb₂ : b₂ ∈ N.boundary) (hb₂' : b₂' ∈ N.boundary)
        (hne₂ : b₂ ≠ b₂'), x ∈ (N.route hb₂ hb₂' hne₂).vertices ∧ ¬ A b₂ b₂' :=
      ⟨u.1, v.1, u.2, v.2, Subtype.coe_ne_coe.2 huv, hx,
        fun ⟨_, _, _, _, hh⟩ ↦ hmiss hh⟩
    rcases exists_shared_endpoint_opposite_of_not_isSeparable hxI (hc.2.2.2 x hxI) htrue hfalse with
      ⟨b, b₁, b₂, hb, hb₁, hb₂, hbb₁, hbb₂, hxb₁, hxb₂, hA₁, hnA₂⟩ |
      ⟨b', b₁, b₂, hb', hb₁, hb₂, hb₁', hb₂', hxb₁, hxb₂, hA₁, hnA₂⟩
    · obtain ⟨_, _, _, _, a, ha⟩ := hA₁
      have hc1 : (⟨b, hb⟩ : {z // z ∈ N.boundary}) ≠ ⟨b₁, hb₁⟩ :=
        fun h ↦ hbb₁ (congrArg Subtype.val h)
      have hc2 : (⟨b, hb⟩ : {z // z ∈ N.boundary}) ≠ ⟨b₂, hb₂⟩ :=
        fun h ↦ hbb₂ (congrArg Subtype.val h)
      exact hnA₂ ⟨hb, hb₂, hbb₂, hxb₂,
        ⟨a, hS.source_closed hc1 hc2 hxI hxb₁ hxb₂ ha⟩⟩
    · obtain ⟨_, _, _, _, a, ha⟩ := hA₁
      have hc1 : (⟨b₁, hb₁⟩ : {z // z ∈ N.boundary}) ≠ ⟨b', hb'⟩ :=
        fun h ↦ hb₁' (congrArg Subtype.val h)
      have hc2 : (⟨b₂, hb₂⟩ : {z // z ∈ N.boundary}) ≠ ⟨b', hb'⟩ :=
        fun h ↦ hb₂' (congrArg Subtype.val h)
      exact hnA₂ ⟨hb₂, hb', hb₂', hxb₂,
        ⟨a, hS.receiver_closed hc1 hc2 hxI hxb₁ hxb₂ ha⟩⟩

/-- Uniqueness of labels per internal vertex in `alg1Run` on compliant network graphs: any two
entries representing the same internal vertex carry identical labels. -/
theorem alg1Run_unique_label (N : NetworkGraph V) (hc : N.IsCompliant)
    (symm : Bool) (hsym_req : symm = true → N.HasSymmetricRouting)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})}
    {u₁ v₁ u₂ v₂ : {b // b ∈ N.boundary}}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) {x : V} {a₁ a₂ : AlgLabel {b // b ∈ N.boundary}}
    (hxI : x ∈ N.internalVertices)
    (hx₁ : x ∈ (N.route u₁.2 v₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices)
    (hx₂ : x ∈ (N.route u₂.2 v₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices)
    (hm₁ : (a₁, prefixLen N.weight (N.route u₁.2 v₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices x) ∈
      alg1Run N.toPCD symm zs triples u₁ v₁)
    (hm₂ : (a₂, prefixLen N.weight (N.route u₂.2 v₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices x) ∈
      alg1Run N.toPCD symm zs triples u₂ v₂) : a₁ = a₂ := by
  have hS := alg1Run_sound N symm hsym_req hzs triples
  set R := alg1Run N.toPCD symm zs triples
  by_contra hne_a
  let A : V → V → Prop := fun b₁ b₂ ↦ ∃ (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hne : b₁ ≠ b₂), x ∈ (N.route hb₁ hb₂ hne).vertices ∧
      (a₁, prefixLen N.weight (N.route hb₁ hb₂ hne).vertices x) ∈ R ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
  have htrue : ∃ (b₁ b₁' : V) (hb₁ : b₁ ∈ N.boundary) (hb₁' : b₁' ∈ N.boundary) (hne₁ : b₁ ≠ b₁'),
      x ∈ (N.route hb₁ hb₁' hne₁).vertices ∧ A b₁ b₁' :=
    ⟨u₁.1, v₁.1, u₁.2, v₁.2, Subtype.coe_ne_coe.2 h₁, hx₁,
      u₁.2, v₁.2, Subtype.coe_ne_coe.2 h₁, hx₁, hm₁⟩
  have hfalse : ∃ (b₂ b₂' : V) (hb₂ : b₂ ∈ N.boundary) (hb₂' : b₂' ∈ N.boundary)
      (hne₂ : b₂ ≠ b₂'), x ∈ (N.route hb₂ hb₂' hne₂).vertices ∧ ¬ A b₂ b₂' :=
    ⟨u₂.1, v₂.1, u₂.2, v₂.2, Subtype.coe_ne_coe.2 h₂, hx₂, fun h ↦ by
      rcases h with ⟨hb₂', hv₂', hne₂', _, hm⟩
      exact hne_a (hS.dist_unique hm hm₂)⟩
  rcases exists_shared_endpoint_opposite_of_not_isSeparable hxI (hc.2.2.2 x hxI) htrue hfalse with
    ⟨b, b₁, b₂, hb, hb₁, hb₂, hbb₁, hbb₂, hxb₁, hxb₂, hA₁, hnA₂⟩ |
    ⟨b', b₁, b₂, hb', hb₁, hb₂, hb₁', hb₂', hxb₁, hxb₂, hA₁, hnA₂⟩
  · obtain ⟨_, _, _, _, ha⟩ := hA₁
    have hc1 : (⟨b, hb⟩ : {z // z ∈ N.boundary}) ≠ ⟨b₁, hb₁⟩ :=
      fun h ↦ hbb₁ (congrArg Subtype.val h)
    have hc2 : (⟨b, hb⟩ : {z // z ∈ N.boundary}) ≠ ⟨b₂, hb₂⟩ :=
      fun h ↦ hbb₂ (congrArg Subtype.val h)
    exact hnA₂ ⟨hb, hb₂, hbb₂, hxb₂, hS.source_closed hc1 hc2 hxI hxb₁ hxb₂ ha⟩
  · obtain ⟨_, _, _, _, ha⟩ := hA₁
    have hc1 : (⟨b₁, hb₁⟩ : {z // z ∈ N.boundary}) ≠ ⟨b', hb'⟩ :=
      fun h ↦ hb₁' (congrArg Subtype.val h)
    have hc2 : (⟨b₂, hb₂⟩ : {z // z ∈ N.boundary}) ≠ ⟨b', hb'⟩ :=
      fun h ↦ hb₂' (congrArg Subtype.val h)
    exact hnA₂ ⟨hb₂, hb', hb₂', hxb₂, hS.receiver_closed hc1 hc2 hxI hxb₁ hxb₂ ha⟩

/-- Exactness of `alg1Run` on any compliant network graph. -/
theorem alg1Run_isExactTable (N : NetworkGraph V) (hc : N.IsCompliant)
    (symm : Bool) (hsym_req : symm = true → N.HasSymmetricRouting)
    {zs : List {b // b ∈ N.boundary}} (hzs : ∀ z, z ∈ zs)
    {triples : List ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} × {b // b ∈ N.boundary})}
    (htriples : ∀ t, t ∈ triples) :
    IsExactTable N (alg1Run N.toPCD symm zs triples) where
  sound := alg1Run_sound N symm hsym_req hzs triples
  complete := fun {_ _} huv {_} hx ↦ alg1Run_complete N hc symm hsym_req hzs htriples huv hx
  unique_label := fun {_ _ _ _} h₁ h₂ {_ _ _} hxI hx₁ hx₂ hm₁ hm₂ ↦
    alg1Run_unique_label N hc symm hsym_req hzs h₁ h₂ hxI hx₁ hx₂ hm₁ hm₂

/-- Exactness of canonical `alg1Reconstruct N.toPCD false` on any compliant network graph. -/
theorem alg1Reconstruct_isExactTable (N : NetworkGraph V) (hc : N.IsCompliant) :
    IsExactTable N (alg1Reconstruct N.toPCD false) := by
  rw [alg1Reconstruct_def]
  exact alg1Run_isExactTable N hc false (fun h ↦ by contradiction)
    (fun z ↦ Finset.mem_toList.2 (Finset.mem_univ z))
    (fun t ↦ Finset.mem_toList.2 (Finset.mem_univ t))

/-- Reading off `alg1Reconstruct N.toPCD false` reconstructs any compliant network graph `N` up to
a `NetworkIso` fixing all boundary vertices. -/
theorem alg1Reconstruct_iso (N : NetworkGraph V) (hc : N.IsCompliant) :
    ∃ (NR : NetworkGraph {a // a ∈ activeLabels (alg1Reconstruct N.toPCD false)})
      (φ : NetworkIso N NR),
      NR.graph = readOffGraph (alg1Reconstruct N.toPCD false) ∧
      NR.weight = readOffWeight (alg1Reconstruct N.toPCD false) ∧
      NR.boundary = readOffBoundary (alg1Reconstruct N.toPCD false) ∧
      (∀ b : {b // b ∈ N.boundary}, (φ.boundaryEquiv b).1.1 = Sum.inl b) := by
  obtain ⟨NR, φ, hG, hW, hB, _, hBnd⟩ := exact_readOff_iso N (alg1Reconstruct N.toPCD false)
    (alg1Reconstruct_isExactTable N hc) hc.1 hc.2.1
  exact ⟨NR, φ, hG, hW, hB, hBnd⟩

private lemma sumMap_id_injective {B₁ B₂ : Type*} (e : B₁ ≃ B₂) :
    Function.Injective (Sum.map e (id : ℕ → ℕ)) := fun x y h ↦ by
  cases x with
  | inl a => cases y with
    | inl b => exact congrArg Sum.inl (e.injective (Sum.inl.inj h))
    | inr _ => exact absurd h Sum.inl_ne_inr
  | inr a => cases y with
    | inl _ => exact absurd h Sum.inr_ne_inl
    | inr b => exact congrArg Sum.inr (Sum.inr.inj h)

private lemma insertEntry_comap {B₁ B₂ : Type*} (e : B₁ ≃ B₂) (R₁ : ReconTable B₁)
    (R₂ : ReconTable B₂)
    (hR : ∀ u v a δ, (a, δ) ∈ R₁ u v ↔ (Sum.map e id a, δ) ∈ R₂ (e u) (e v))
    (u₀ v₀ : B₁) (a₀ : AlgLabel B₁) (δ₀ : ℝ) :
    ∀ u v a δ, (a, δ) ∈ insertEntry R₁ u₀ v₀ a₀ δ₀ u v ↔
      (Sum.map e id a, δ) ∈ insertEntry R₂ (e u₀) (e v₀) (Sum.map e id a₀) δ₀ (e u) (e v) := by
  intro u v a δ
  have hinj := sumMap_id_injective e
  simp only [mem_insertEntry_iff, e.apply_eq_iff_eq, Prod.mk.injEq, hinj.eq_iff, hR u v a δ]

private lemma updatePathAux_comap {B₁ B₂ : Type*} (e : B₁ ≃ B₂) (D : PCDData B₂)
    (zs₁ : List B₁) :
    ∀ (fuel : ℕ) (R₁ : ReconTable B₁) (R₂ : ReconTable B₂),
      (∀ u v a δ, (a, δ) ∈ R₁ u v ↔ (Sum.map e id a, δ) ∈ R₂ (e u) (e v)) →
      ∀ (u₀ v₀ : B₁) (a₀ : AlgLabel B₁) (δ₀ : ℝ) (u v : B₁) (a : AlgLabel B₁) (δ : ℝ),
        (a, δ) ∈ updatePathAux (D.comap e) zs₁ fuel R₁ u₀ v₀ a₀ δ₀ u v ↔
        (Sum.map e id a, δ) ∈
          updatePathAux D (zs₁.map e) fuel R₂ (e u₀) (e v₀) (Sum.map e id a₀) δ₀ (e u) (e v) := by
  intro fuel; induction fuel with
  | zero => intro R₁ R₂ hR _ _ _ _ u v a δ; exact hR u v a δ
  | succ fuel ih =>
    intro R₁ R₂ hR u₀ v₀ a₀ δ₀ u v a δ
    classical
    have hhas : hasDist R₁ u₀ v₀ δ₀ ↔ hasDist R₂ (e u₀) (e v₀) δ₀ := by
      simp only [hasDist_iff]
      refine ⟨fun ⟨c, hc⟩ ↦ ⟨Sum.map e id c, (hR _ _ _ _).1 hc⟩, fun ⟨c', hc'⟩ ↦ ?_⟩
      rcases c' with b' | k
      · obtain ⟨b, rfl⟩ := e.surjective b'
        exact ⟨Sum.inl b, (hR _ _ _ _).2 hc'⟩
      · exact ⟨Sum.inr k, (hR _ _ _ _).2 hc'⟩
    rw [updatePathAux_succ, updatePathAux_succ]
    by_cases hst : u₀ = v₀ ∨ hasDist R₁ u₀ v₀ δ₀
    · have hst' : e u₀ = e v₀ ∨ hasDist R₂ (e u₀) (e v₀) δ₀ :=
        hst.imp (congrArg e) hhas.1
      rw [ite_eq_left hst, ite_eq_left hst']; exact hR u v a δ
    · have hst' : ¬ (e u₀ = e v₀ ∨ hasDist R₂ (e u₀) (e v₀) δ₀) := fun h ↦
        hst (h.imp (fun he ↦ e.injective he) hhas.2)
      rw [ite_eq_right hst, ite_eq_right hst']
      have hfold : ∀ (l : List B₁) (A₁ : ReconTable B₁) (A₂ : ReconTable B₂),
          (∀ p q c w, (c, w) ∈ A₁ p q ↔ (Sum.map e id c, w) ∈ A₂ (e p) (e q)) →
          ∀ p q c w,
            (c, w) ∈ (l.foldl (fun acc z ↦
              let acc₁ := if u₀ ≠ z ∧ δ₀ ≤ (D.comap e).pcdSrc u₀ v₀ z then
                updatePathAux (D.comap e) zs₁ fuel acc u₀ z a₀ δ₀ else acc
              if z ≠ v₀ ∧ (D.comap e).routeLen u₀ v₀ - δ₀ ≤ (D.comap e).pcdRcv u₀ z v₀ then
                updatePathAux (D.comap e) zs₁ fuel acc₁ z v₀ a₀
                  ((D.comap e).routeLen z v₀ - ((D.comap e).routeLen u₀ v₀ - δ₀))
              else acc₁) A₁) p q ↔
            (Sum.map e id c, w) ∈ ((l.map e).foldl (fun acc z' ↦
              let acc₁ := if e u₀ ≠ z' ∧ δ₀ ≤ D.pcdSrc (e u₀) (e v₀) z' then
                updatePathAux D (zs₁.map e) fuel acc (e u₀) z' (Sum.map e id a₀) δ₀ else acc
              if z' ≠ e v₀ ∧ D.routeLen (e u₀) (e v₀) - δ₀ ≤ D.pcdRcv (e u₀) z' (e v₀) then
                updatePathAux D (zs₁.map e) fuel acc₁ z' (e v₀) (Sum.map e id a₀)
                  (D.routeLen z' (e v₀) - (D.routeLen (e u₀) (e v₀) - δ₀))
              else acc₁) A₂) (e p) (e q) := by
        intro l; induction l with
        | nil => intro A₁ A₂ hA; exact hA
        | cons z rest ihl =>
          intro A₁ A₂ hA
          refine ihl _ _ fun p' q' c' w' ↦ ?_
          set B₁' := if u₀ ≠ z ∧ δ₀ ≤ (D.comap e).pcdSrc u₀ v₀ z then
            updatePathAux (D.comap e) zs₁ fuel A₁ u₀ z a₀ δ₀ else A₁
          set B₂' := if e u₀ ≠ e z ∧ δ₀ ≤ D.pcdSrc (e u₀) (e v₀) (e z) then
            updatePathAux D (zs₁.map e) fuel A₂ (e u₀) (e z) (Sum.map e id a₀) δ₀ else A₂
          have hB' : ∀ x₁ x₂ y wy,
              (y, wy) ∈ B₁' x₁ x₂ ↔ (Sum.map e id y, wy) ∈ B₂' (e x₁) (e x₂) := by
            intro x₁ x₂ y wy; dsimp only [B₁', B₂']
            by_cases hc₁ : u₀ ≠ z ∧ δ₀ ≤ (D.comap e).pcdSrc u₀ v₀ z
            · have hc₁' : e u₀ ≠ e z ∧ δ₀ ≤ D.pcdSrc (e u₀) (e v₀) (e z) :=
                ⟨e.injective.ne hc₁.1, hc₁.2⟩
              rw [ite_eq_left hc₁, ite_eq_left hc₁']; exact ih A₁ A₂ hA u₀ z a₀ δ₀ x₁ x₂ y wy
            · have hc₁' : ¬ (e u₀ ≠ e z ∧ δ₀ ≤ D.pcdSrc (e u₀) (e v₀) (e z)) :=
                fun ⟨h1, h2⟩ ↦ hc₁ ⟨fun h ↦ h1 (congrArg e h), h2⟩
              rw [ite_eq_right hc₁, ite_eq_right hc₁']; exact hA x₁ x₂ y wy
          change (c', w') ∈ (if z ≠ v₀ ∧ (D.comap e).routeLen u₀ v₀ - δ₀ ≤
              (D.comap e).pcdRcv u₀ z v₀ then
            updatePathAux (D.comap e) zs₁ fuel B₁' z v₀ a₀
              ((D.comap e).routeLen z v₀ - ((D.comap e).routeLen u₀ v₀ - δ₀)) else B₁') p' q' ↔
            (Sum.map e id c', w') ∈ (if e z ≠ e v₀ ∧ D.routeLen (e u₀) (e v₀) - δ₀ ≤
                D.pcdRcv (e u₀) (e z) (e v₀) then
              updatePathAux D (zs₁.map e) fuel B₂' (e z) (e v₀) (Sum.map e id a₀)
                (D.routeLen (e z) (e v₀) - (D.routeLen (e u₀) (e v₀) - δ₀))
              else B₂') (e p') (e q')
          by_cases hc₂ : z ≠ v₀ ∧ (D.comap e).routeLen u₀ v₀ - δ₀ ≤ (D.comap e).pcdRcv u₀ z v₀
          · have hc₂' : e z ≠ e v₀ ∧ D.routeLen (e u₀) (e v₀) - δ₀ ≤ D.pcdRcv (e u₀) (e z) (e v₀) :=
              ⟨e.injective.ne hc₂.1, hc₂.2⟩
            rw [ite_eq_left hc₂, ite_eq_left hc₂']
            simpa [PCDData.comap_routeLen] using ih B₁' B₂' hB' z v₀ a₀
              ((D.comap e).routeLen z v₀ - ((D.comap e).routeLen u₀ v₀ - δ₀)) p' q' c' w'
          · have hc₂' : ¬ (e z ≠ e v₀ ∧
                D.routeLen (e u₀) (e v₀) - δ₀ ≤ D.pcdRcv (e u₀) (e z) (e v₀)) :=
              fun ⟨h1, h2⟩ ↦ hc₂ ⟨fun h ↦ h1 (congrArg e h), h2⟩
            rw [ite_eq_right hc₂, ite_eq_right hc₂']; exact hB' p' q' c' w'
      exact hfold zs₁ _ _ (insertEntry_comap e R₁ R₂ hR u₀ v₀ a₀ δ₀) u v a δ

/-- Naturality of `alg1Run` with respect to boundary type bijections `e : B₁ ≃ B₂`. -/
theorem alg1Run_comap {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂] (e : B₁ ≃ B₂) (D : PCDData B₂)
    (symm : Bool) (zs₁ : List B₁) (triples₁ : List (B₁ × B₁ × B₁)) :
    ∀ (u v : B₁) (a : AlgLabel B₁) (δ : ℝ),
      (a, δ) ∈ alg1Run (D.comap e) symm zs₁ triples₁ u v ↔
      (Sum.map e id a, δ) ∈ alg1Run D symm (zs₁.map e)
        (triples₁.map fun t ↦ (e t.1, e t.2.1, e t.2.2)) (e u) (e v) := by
  have hcard : Fintype.card B₁ = Fintype.card B₂ := Fintype.card_congr e
  have hinit : ∀ u v a δ, (a, δ) ∈ initReconTable (D.comap e) u v ↔
      (Sum.map e id a, δ) ∈ initReconTable D (e u) (e v) := by
    intro u v a δ
    have hinj := sumMap_id_injective e
    simp only [mem_initReconTable_iff, ne_eq, e.apply_eq_iff_eq, Prod.mk.injEq]
    refine and_congr Iff.rfl (or_congr (and_congr ?_ Iff.rfl) (and_congr ?_ Iff.rfl))
    · change a = Sum.inl u ↔ Sum.map e id a = Sum.map e id (Sum.inl u); exact hinj.eq_iff.symm
    · change a = Sum.inl v ↔ Sum.map e id a = Sum.map e id (Sum.inl v); exact hinj.eq_iff.symm
  have hstep : ∀ (t : B₁ × B₁ × B₁) (st₁ : ReconTable B₁ × ℕ) (st₂ : ReconTable B₂ × ℕ),
      (∀ u v a δ, (a, δ) ∈ st₁.1 u v ↔ (Sum.map e id a, δ) ∈ st₂.1 (e u) (e v)) →
      st₁.2 = st₂.2 →
      (∀ u v a δ, (a, δ) ∈ (alg1Step (D.comap e) symm zs₁ st₁ t).1 u v ↔
        (Sum.map e id a, δ) ∈ (alg1Step D symm (zs₁.map e) st₂
          (e t.1, e t.2.1, e t.2.2)).1 (e u) (e v)) ∧
      (alg1Step (D.comap e) symm zs₁ st₁ t).2 =
        (alg1Step D symm (zs₁.map e) st₂ (e t.1, e t.2.1, e t.2.2)).2 := by
    intro ⟨b₁, b₂, b₃⟩ ⟨R₁, n₁⟩ ⟨R₂, n₂⟩ hR hn; dsimp only at hn; subst hn
    rw [alg1Step_def, alg1Step_def]
    by_cases hskip : b₁ = b₂ ∨ b₁ = b₃
    · have hskip' : e b₁ = e b₂ ∨ e b₁ = e b₃ := hskip.imp (congrArg e) (congrArg e)
      rw [ite_eq_left hskip, ite_eq_left hskip']; exact ⟨hR, rfl⟩
    · have hskip' : ¬ (e b₁ = e b₂ ∨ e b₁ = e b₃) :=
        fun h ↦ hskip (h.imp (fun h' ↦ e.injective h') (fun h' ↦ e.injective h'))
      rw [ite_eq_right hskip, ite_eq_right hskip']
      have hupd₁ : ∀ u v a δ,
          (a, δ) ∈ updatePath (D.comap e) zs₁ R₁ b₁ b₂ (Sum.inr n₁)
            ((D.comap e).pcdSrc b₁ b₂ b₃) u v ↔
          (Sum.map e id a, δ) ∈ updatePath D (zs₁.map e) R₂ (e b₁) (e b₂) (Sum.inr n₁)
            (D.pcdSrc (e b₁) (e b₂) (e b₃)) (e u) (e v) := by
        intro u v a δ
        simpa [updatePath_def, hcard] using updatePathAux_comap e D zs₁
          (Fintype.card B₁ * Fintype.card B₁ + 1) R₁ R₂ hR b₁ b₂ (Sum.inr n₁)
          ((D.comap e).pcdSrc b₁ b₂ b₃) u v a δ
      have hupd₂ : ∀ u v a δ,
          (a, δ) ∈ updatePath (D.comap e) zs₁
            (updatePath (D.comap e) zs₁ R₁ b₁ b₂ (Sum.inr n₁) ((D.comap e).pcdSrc b₁ b₂ b₃))
            b₂ b₁ (if symm then Sum.inr n₁ else Sum.inr (n₁ + 1))
            ((D.comap e).routeLen b₂ b₁ - (D.comap e).pcdRcv b₂ b₃ b₁) u v ↔
          (Sum.map e id a, δ) ∈ updatePath D (zs₁.map e)
            (updatePath D (zs₁.map e) R₂ (e b₁) (e b₂) (Sum.inr n₁)
              (D.pcdSrc (e b₁) (e b₂) (e b₃)))
            (e b₂) (e b₁) (if symm then Sum.inr n₁ else Sum.inr (n₁ + 1))
            (D.routeLen (e b₂) (e b₁) - D.pcdRcv (e b₂) (e b₃) (e b₁)) (e u) (e v) := by
        intro u v a δ
        have ha_eq : Sum.map e id (if symm then Sum.inr n₁ else Sum.inr (n₁ + 1)) =
            (if symm then Sum.inr n₁ else Sum.inr (n₁ + 1)) := by cases symm <;> rfl
        simpa [updatePath_def, hcard, ha_eq] using updatePathAux_comap e D zs₁
          (Fintype.card B₁ * Fintype.card B₁ + 1) _ _ hupd₁ b₂ b₁
          (if symm then Sum.inr n₁ else Sum.inr (n₁ + 1))
          ((D.comap e).routeLen b₂ b₁ - (D.comap e).pcdRcv b₂ b₃ b₁) u v a δ
      exact ⟨hupd₂, rfl⟩
  have hfold : ∀ (l : List (B₁ × B₁ × B₁)) (st₁ : ReconTable B₁ × ℕ) (st₂ : ReconTable B₂ × ℕ),
      (∀ u v a δ, (a, δ) ∈ st₁.1 u v ↔ (Sum.map e id a, δ) ∈ st₂.1 (e u) (e v)) →
      st₁.2 = st₂.2 →
      ∀ u v a δ,
        (a, δ) ∈ (l.foldl (alg1Step (D.comap e) symm zs₁) st₁).1 u v ↔
        (Sum.map e id a, δ) ∈ ((l.map fun t ↦ (e t.1, e t.2.1, e t.2.2)).foldl
          (alg1Step D symm (zs₁.map e)) st₂).1 (e u) (e v) := by
    intro l; induction l with
    | nil => intro _ _ hR _ u v a δ; exact hR u v a δ
    | cons t rest ih =>
      intro st₁ st₂ hR hn
      obtain ⟨hR', hn'⟩ := hstep t st₁ st₂ hR hn
      exact ih _ _ hR' hn'
  exact hfold triples₁ (initReconTable (D.comap e), 0) (initReconTable D, 0) hinit rfl

/-- Non-symmetric uniqueness clause of Theorem 2.1 (Main Theorem): any two compliant
network graphs with the same Path Correlation Data along `eB` are isomorphic via a `NetworkIso`
extending `eB`. -/
theorem networkIso_of_samePCD_isCompliant {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (N₁ : NetworkGraph V₁) (N₂ : NetworkGraph V₂)
    (hc₁ : N₁.IsCompliant) (hc₂ : N₂.IsCompliant)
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
  have hEx₁ := alg1Run_isExactTable N₁ hc₁ false (fun h ↦ by contradiction) hzs₁ htr₁
  have hEx₂ := alg1Run_isExactTable N₂ hc₂ false (fun h ↦ by contradiction) hzs₂ htr₂
  have hpcd : N₁.toPCD = N₂.toPCD.comap eB := (samePCD_iff_toPCD_eq_comap N₁ N₂ eB).1 hsame
  refine readOff_iso_of_table_map N₁ N₂ _ _ hEx₁ hc₁.1 hc₁.2.1 hEx₂ hc₂.1 hc₂.2.1 eB ?_
  intro u v a δ; rw [hpcd]
  exact alg1Run_comap eB N₂.toPCD false zs₁ triples₁ u v a δ

end NonSymmetricReconstruction

end Papers.arxiv_1804_04574
