module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Berkolaiko, Nick Duffield, Mahmood Ettehad, and Kyriakos Manousakis,
"Graph Reconstruction from Path Correlation Data", arXiv:1804.04574v2,
https://arxiv.org/abs/1804.04574 (DOI 10.1088/1361-6420/aae798). Original paper copyright (c) 2018
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1804_04574.SymmTrivialSuppression
public import Papers.arxiv_1804_04574.Symmetric
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

/-!
# Symmetric Cleaned Network Compliance, Main Theorem, and Degree Bounds

This module completes the symmetric graph-cleaning pipeline (`symmCleanedNetwork`), proving absence
of symmetric-trivial internal vertices (`symmCleanedNetwork_not_isSymmTrivialInternal`),
symmetric compliance (`symmCleanedNetwork_isSymmCompliant`), and Path Correlation Data preservation
(`symmCleanedNetwork_samePCD`). Combining these with `networkIso_of_samePCD_isSymmCompliant`,
`alg1Reconstruct_symm_iso`, and `alg2Reconstruct_iso`, it establishes the symmetric Main Theorem
(`exists_symmCompliant_samePCD`, `exists_unique_symmCompliant_of_isAllPairsTreeConsistent`),
algorithmic reconstruction (`alg1Reconstruct_symm_cleaned_iso`, `alg2Reconstruct_cleaned_iso`), and
the Section 5 internal degree lower bounds (`internal_three_le_totalDegree_of_isCompliant`,
`internal_three_le_outDegree_of_isSymmCompliant`).

## Main declarations

- **Symmetric compliance and PCD preservation**: `symmCleanedNetwork_not_isSymmTrivialInternal`,
  `symmCleanedNetwork_isSymmCompliant`, `symmCleanedNetwork_samePCD`.
- **Symmetric Main Theorem and algorithmic reconstruction**: `exists_symmCompliant_samePCD`,
  `exists_unique_symmCompliant_of_isAllPairsTreeConsistent`, `alg1Reconstruct_symm_cleaned_iso`,
  `alg2Reconstruct_cleaned_iso`.
- **Section 5 internal degree lower bounds**: `internal_three_le_totalDegree_of_isCompliant`,
  `internal_three_le_outDegree_of_isSymmCompliant`.

## Source correspondence

- `section4.tex` (`arXiv:1804.04574v2`, Section 4):
  - Symmetric-routing cleaning (`symmCleanedNetwork_isSymmCompliant`, `symmCleanedNetwork_samePCD`).
  - Symmetric Theorem 2.1, Algorithm 1, and Algorithm 2: `exists_symmCompliant_samePCD`,
    `exists_unique_symmCompliant_of_isAllPairsTreeConsistent`, `alg1Reconstruct_symm_cleaned_iso`,
    `alg2Reconstruct_cleaned_iso`.
- `section5.tex` (Section 5):
  - Internal degree-2 exclusion and degree lower bounds:
    `internal_three_le_totalDegree_of_isCompliant`,
    `internal_three_le_outDegree_of_isSymmCompliant`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the Section 5 link-count, all-vertex degree-2, and
average-degree minimality counterexamples (`Errata.lean`, `MinimalityErrata.lean`), and the
all-pairs tree consistency assumption on `N` when projecting suppressed segments in
`symmCleanedNetwork`.
-/

@[expose] public section

namespace Papers.arxiv_1804_04574

universe u

section SymmTrivialSuppressionProofs

variable {V : Type u} [Fintype V] [DecidableEq V]

private lemma symmSplit_arc_extract_endpoint {N : NetworkGraph V} {hsym : N.HasSymmetricRouting}
    {xz : UsedVertex N} {d₀ : {b // b ∈ N.boundary}}
    {z y₁ y₂ : SymmSplitVertex (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)}
    (hxz_nb : xz ∉ (removeUnused N).boundary)
    (hd₀S : (removeUnusedBoundaryEquiv N d₀).1 ∈ (removeUnused N).sourcesOf xz)
    (hxz_eq : symmSplitInternal ⟨xz, (removeUnused N).mem_internalVertices_iff.2 hxz_nb⟩
      (Quotient.mk (symmEndpointSetoid (removeUnused N)
        (removeUnused_hasSymmetricRouting N hsym) xz)
        ⟨(removeUnusedBoundaryEquiv N d₀).1, hd₀S⟩) = z)
    (hz_on : y₁ = z ∨ y₂ = z)
    {b₁ b₂ : V} {hb₁ : b₁ ∈ N.boundary} {hb₂ : b₂ ∈ N.boundary} {hcne : b₁ ≠ b₂}
    (harc' : (y₁, y₂) ∈ pathArcs (symmSplitRouteN N hsym hb₁ hb₂ hcne)) :
    symmEndpointRel (removeUnused N) xz (removeUnusedBoundaryEquiv N d₀).1
      (removeUnusedBoundaryEquiv N ⟨b₁, hb₁⟩).1 := by
  let N₁ := removeUnused N
  let hsym₁ := removeUnused_hasSymmetricRouting N hsym
  obtain ⟨p, s, hl⟩ := mem_pathArcs_iff_exists_append.1 harc'
  have hz_mem : z ∈ symmSplitRouteN N hsym hb₁ hb₂ hcne := by
    rcases hz_on with rfl | rfl <;> exact hl ▸ by simp
  rw [symmSplitRouteN_def, symmSplitRouteList_def, List.mem_map] at hz_mem
  obtain ⟨x', hx'_mem, hx'_eq⟩ := hz_mem
  have hx'_x : x' = xz := by
    have hp := congrArg (symmSplitProj N₁ hsym₁) hx'_eq
    rw [symmSplitProj_symmSplitLiftVertex_of_mem _ _ _ hx'_mem, ← hxz_eq] at hp; exact hp
  subst hx'_x
  rw [symmSplitLiftVertex_of_mem_route _ _ _ hx'_mem hxz_nb, ← hxz_eq] at hx'_eq
  have hq_eq := eq_of_heq (Sigma.ext_iff.1 (Sum.inr.inj hx'_eq)).2
  exact (symmEndpointSetoid_r hsym₁).1 (Quotient.exact hq_eq.symm)

private lemma symmEndpointRel_transfer_of_forall_mem {N : NetworkGraph V}
    (N₁ : NetworkGraph (UsedVertex N)) {x t d e₀ : UsedVertex N}
    (hall_mem : ∀ e e', ∀ (he : e ∈ N₁.boundary) (he' : e' ∈ N₁.boundary) (hee' : e ≠ e'),
      x ∈ (N₁.route he he' hee').vertices → symmEndpointRel N₁ x d e →
      t ∈ (N₁.route he he' hee').vertices)
    (hrel : symmEndpointRel N₁ x d e₀) : symmEndpointRel N₁ t d e₀ := by
  induction hrel with
  | refl => exact symmEndpointRel_refl N₁ t d
  | @tail a b hda hab ih =>
    obtain ⟨haB, hbB, hab', hxa⟩ := mem_routeVertices_iff.1 (symmEndpointStep_iff.1 hab)
    have hta := hall_mem a b haB hbB hab' hxa hda
    exact Relation.ReflTransGen.tail ih
      (symmEndpointStep_iff.2 (mem_routeVertices_iff.2 ⟨haB, hbB, hab', hta⟩))

private lemma symmSplitVertex_eq_of_proj_symmEndpointRel {N : NetworkGraph V}
    (N₁ : NetworkGraph (UsedVertex N)) (hsym₁ : N₁.HasSymmetricRouting)
    {b₁ b₁' b₂ b₂' : UsedVertex N} (hb₁ : b₁ ∈ N₁.boundary) (hb₁' : b₁' ∈ N₁.boundary)
    (hb₂ : b₂ ∈ N₁.boundary) (hb₂' : b₂' ∈ N₁.boundary) (hne₁ : b₁ ≠ b₁') (hne₂ : b₂ ≠ b₂')
    {y₁ y₂ : SymmSplitVertex N₁ hsym₁}
    (hy₁ : y₁ ∈ symmSplitRouteList N₁ hsym₁ hb₁ hb₁' hne₁)
    (hy₂ : y₂ ∈ symmSplitRouteList N₁ hsym₁ hb₂ hb₂' hne₂)
    (hproj : symmSplitProj N₁ hsym₁ y₁ = symmSplitProj N₁ hsym₁ y₂)
    (hrel : symmEndpointRel N₁ (symmSplitProj N₁ hsym₁ y₁) b₁ b₂) : y₁ = y₂ := by
  rw [symmSplitRouteList_def, List.mem_map] at hy₁ hy₂
  obtain ⟨v₁, hv₁, rfl⟩ := hy₁; obtain ⟨v₂, hv₂, rfl⟩ := hy₂
  have hv_eq : v₁ = v₂ :=
    (symmSplitProj_symmSplitLiftVertex_of_mem _ _ _ hv₁).symm.trans
      (hproj.trans (symmSplitProj_symmSplitLiftVertex_of_mem _ _ _ hv₂))
  subst hv_eq
  by_cases hvB : v₁ ∈ N₁.boundary
  · rw [symmSplitLiftVertex_mem_boundary hb₁ hvB, symmSplitLiftVertex_mem_boundary hb₂ hvB]
  · rw [symmSplitLiftVertex_of_mem_route hb₁ hb₁' hne₁ hv₁ hvB,
      symmSplitLiftVertex_of_mem_route hb₂ hb₂' hne₂ hv₂ hvB]
    have hrel' : symmEndpointRel N₁ v₁ b₁ b₂ := by
      rwa [symmSplitProj_symmSplitLiftVertex_of_mem hb₁ hb₁' hne₁ hv₁] at hrel
    exact congrArg (symmSplitInternal _) (Quotient.sound ((symmEndpointSetoid_r hsym₁).2 hrel'))

private lemma exists_last_keep_symmSplit (N : NetworkGraph V) (hsym : N.HasSymmetricRouting) :
    ∀ (l : List (SymmSplitVertex (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)))
      (hne : l ≠ []),
      symmCleanKeep N hsym (l.head hne) = true →
      ∃ (u' : SymmCleanVertex N hsym)
        (p' m' : List (SymmSplitVertex (removeUnused N)
          (removeUnused_hasSymmetricRouting N hsym))),
        l = p' ++ u'.1 :: m' ∧ ∀ x ∈ m', symmCleanKeep N hsym x = false := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro h _; exact (h rfl).elim
  | append_singleton xs b ih =>
    intro _ hh
    by_cases hkb : symmCleanKeep N hsym b = true
    · exact ⟨⟨b, hkb⟩, xs, [], rfl, by simp⟩
    · have hfb : symmCleanKeep N hsym b = false := by
        cases hkb' : symmCleanKeep N hsym b <;> simp_all
      have hne_xs : xs ≠ [] := by
        rintro rfl
        simp only [List.nil_append, List.head_singleton] at hh; rw [hh] at hfb; cases hfb
      have hh' : symmCleanKeep N hsym (xs.head hne_xs) = true := by
        simpa [List.head_append_of_ne_nil hne_xs] using hh
      obtain ⟨u', p', m', hxs, hm'⟩ := ih hne_xs hh'
      refine ⟨u', p', m' ++ [b], by simp [hxs, List.append_assoc], fun x hx ↦ ?_⟩
      rcases List.mem_append.1 hx with hx' | hx'
      · exact hm' x hx'
      · rw [List.mem_singleton.1 hx']; exact hfb

private lemma exists_first_keep_symmSplit (N : NetworkGraph V) (hsym : N.HasSymmetricRouting) :
    ∀ (l : List (SymmSplitVertex (removeUnused N) (removeUnused_hasSymmetricRouting N hsym)))
      (hne : l ≠ []),
      symmCleanKeep N hsym (l.getLast hne) = true →
      ∃ (w' : SymmCleanVertex N hsym)
        (m' s' : List (SymmSplitVertex (removeUnused N)
          (removeUnused_hasSymmetricRouting N hsym))),
        l = m' ++ w'.1 :: s' ∧ ∀ x ∈ m', symmCleanKeep N hsym x = false
  | [], h, _ => (h rfl).elim
  | a :: rest, _, ha => by
    by_cases hka : symmCleanKeep N hsym a = true
    · exact ⟨⟨a, hka⟩, [], rest, rfl, by simp⟩
    · have hfa : symmCleanKeep N hsym a = false := by
        cases hka' : symmCleanKeep N hsym a <;> simp_all
      have hne_r : rest ≠ [] := by
        rintro rfl; simp only [List.getLast_singleton] at ha; rw [ha] at hfa; cases hfa
      have ha' : symmCleanKeep N hsym (rest.getLast hne_r) = true := by
        simpa [List.getLast_cons hne_r] using ha
      obtain ⟨w', m', s', hrest, hm'⟩ := exists_first_keep_symmSplit N hsym rest hne_r ha'
      refine ⟨w', a :: m', s', by simp [hrest], fun x hx ↦ ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact hfa
      · exact hm' x hx'

/-- Every internal vertex of `symmCleanedNetwork N hsym hall` is not symmetric-trivial
(`outDegree ≥ 3`). -/
theorem symmCleanedNetwork_not_isSymmTrivialInternal (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) (hall : N.IsAllPairsTreeConsistent) :
    ∀ z ∈ (symmCleanedNetwork N hsym hall).internalVertices,
      ¬ (symmCleanedNetwork N hsym hall).IsSymmTrivialInternal z := by
  intro z hz htriv
  let N₁ := removeUnused N
  let hsym₁ := removeUnused_hasSymmetricRouting N hsym
  let N₂ := symmSplitNetwork N₁ hsym₁
  let hsym₂ := symmSplitNetwork_hasSymmetricRouting N₁ hsym₁
  let N₃ := symmCleanedNetwork N hsym hall
  let hsym₃ := symmCleanedNetwork_hasSymmetricRouting N hsym hall
  have hz₂_int : z.1 ∈ N₂.internalVertices := by
    rw [N₂.mem_internalVertices_iff]; intro hb
    obtain ⟨b, hb_eq⟩ := (mem_symmSplitNetwork_boundary_iff N₁ hsym₁ z.1).1 hb
    obtain ⟨b₀, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective b
    exact (N₃.mem_internalVertices_iff.1 hz)
      ((mem_symmCleanedNetwork_boundary_iff N hsym hall z).2 ⟨b₀, Subtype.ext hb_eq⟩)
  have hz₂ : ¬ N₂.IsSymmTrivialInternal z.1 := by
    rcases (symmCleanKeep_eq_true_iff N hsym z.1).1 z.2 with hb | hnt
    · exact absurd hb (N₂.mem_internalVertices_iff.1 hz₂_int)
    · exact hnt
  have hdeg3 : 3 ≤ N₂.graph.outDegree z.1 := by
    have hgt : ¬ N₂.graph.outDegree z.1 ≤ 2 :=
      mt (hsym₂.isSymmTrivialInternal_iff_outDegree_le_two hz₂_int).2 hz₂
    omega
  have hdeg3_le : N₃.graph.outDegree z ≤ 2 :=
    (hsym₃.isSymmTrivialInternal_iff_outDegree_le_two hz).1 htriv
  obtain ⟨b₀, b₀', hb₀, hb₀', hne₀, hz_r₀⟩ :=
    N₂.exists_mem_route_of_internal (symmSplitNetwork_noUnusedEdges N₁ hsym₁)
      (symmSplitNetwork_hasNoIsolatedInternal N₁ hsym₁) hz₂_int
  obtain ⟨c₀, hc₀⟩ := (mem_symmSplitNetwork_boundary_iff N₁ hsym₁ b₀).1 hb₀
  obtain ⟨c₀', hc₀'⟩ := (mem_symmSplitNetwork_boundary_iff N₁ hsym₁ b₀').1 hb₀'
  obtain ⟨d₀, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective c₀
  obtain ⟨d₀', rfl⟩ := (removeUnusedBoundaryEquiv N).surjective c₀'
  have hdne₀ : d₀ ≠ d₀' := fun h ↦ hne₀
    (hc₀.trans (congrArg (symmSplitBoundary ∘ removeUnusedBoundaryEquiv N) h |>.trans hc₀'.symm))
  have hdne₀' : removeUnusedBoundaryEquiv N d₀ ≠ removeUnusedBoundaryEquiv N d₀' :=
    fun h ↦ hdne₀ ((removeUnusedBoundaryEquiv N).injective h)
  have hz_sr₀ : z.1 ∈ symmSplitRouteN N hsym d₀.2 d₀'.2 (Subtype.coe_ne_coe.2 hdne₀) := by
    have hrc : (N₂.route hb₀ hb₀' hne₀).vertices =
        (N₂.route (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N d₀)).2
          (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N d₀')).2
          (fun h ↦ hdne₀'
            ((symmSplitBoundaryEquiv N₁ hsym₁).injective (Subtype.ext h)))).vertices :=
      N₂.route_vertices_congr hc₀ hc₀' hb₀ hb₀' hne₀
        (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N d₀)).2
        (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N d₀')).2
        (fun h ↦ hdne₀' ((symmSplitBoundaryEquiv N₁ hsym₁).injective (Subtype.ext h)))
    rw [hrc, symmSplitNetwork_route_vertices N₁ hsym₁ hdne₀'] at hz_r₀
    exact hz_r₀
  obtain ⟨xz, hxz_mem, hxz_eq⟩ :=
    List.mem_map.1 (by rwa [symmSplitRouteN_def, symmSplitRouteList_def] at hz_sr₀)
  have hxz_nb : xz ∉ N₁.boundary := fun hb ↦
    (N₂.mem_internalVertices_iff.1 hz₂_int) ((mem_symmSplitNetwork_boundary_iff N₁ hsym₁ z.1).2
      ⟨⟨xz, hb⟩, hxz_eq.symm.trans
        (symmSplitLiftVertex_mem_boundary (removeUnusedBoundaryEquiv N d₀).2 hb)⟩)
  have hd₀S : (removeUnusedBoundaryEquiv N d₀).1 ∈ N₁.sourcesOf xz :=
    N₁.mem_sourcesOf_iff.2 ⟨(removeUnusedBoundaryEquiv N d₀).2,
      (removeUnusedBoundaryEquiv N d₀').1, (removeUnusedBoundaryEquiv N d₀').2,
      fun h ↦ hdne₀ ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h)), hxz_mem⟩
  rw [symmSplitLiftVertex_of_mem_route _ _ _ hxz_mem hxz_nb] at hxz_eq
  obtain ⟨w₁, hw₁⟩ := N₂.graph.outDegree_pos_iff.1 (by omega : 0 < N₂.graph.outDegree z.1)
  obtain ⟨w₂, hw₂, h12⟩ : ∃ w₂, N₂.graph.Adj z.1 w₂ ∧ w₁ ≠ w₂ := by
    by_contra! h
    have hsub : N₂.graph.outNeighborSet z.1 ⊆ {w₁} := fun w hw ↦ (h w hw).symm
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_singleton, ← Digraph.outDegree_def] at hle; omega
  obtain ⟨w₃, hw₃, h13, h23⟩ : ∃ w₃, N₂.graph.Adj z.1 w₃ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ := by
    by_contra! h
    have hsub : N₂.graph.outNeighborSet z.1 ⊆ {w₁, w₂} := fun w hw ↦ by
      by_cases h1 : w₁ = w
      · exact Or.inl h1.symm
      · exact Or.inr (h w hw h1).symm
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair h12, ← Digraph.outDegree_def] at hle; omega
  have extract_out : ∀ w, N₂.graph.Adj z.1 w →
      ∃ (c₁ c₂ : V) (hc₁ : c₁ ∈ N.boundary) (hc₂ : c₂ ∈ N.boundary) (hcne : c₁ ≠ c₂)
        (pre m suf : List (SymmSplitVertex N₁ hsym₁)) (u : SymmCleanVertex N hsym),
        symmSplitRouteN N hsym hc₁ hc₂ hcne = pre ++ z.1 :: m ++ u.1 :: suf ∧
        (∀ x ∈ m, symmCleanKeep N hsym x = false) ∧
        (m ++ [u.1]).head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = w ∧
        N₃.graph.Adj z u ∧
        symmEndpointRel N₁ xz (removeUnusedBoundaryEquiv N d₀).1
          (removeUnusedBoundaryEquiv N ⟨c₁, hc₁⟩).1 := by
    intro w hw
    obtain ⟨u₁, u₂, hu₁, hu₂, hne, harc⟩ := symmSplitNetwork_noUnusedEdges N₁ hsym₁ z.1 w hw
    obtain ⟨b₁, hb₁⟩ := (mem_symmSplitNetwork_boundary_iff N₁ hsym₁ u₁).1 hu₁
    obtain ⟨b₂, hb₂⟩ := (mem_symmSplitNetwork_boundary_iff N₁ hsym₁ u₂).1 hu₂
    obtain ⟨c₁, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective b₁
    obtain ⟨c₂, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective b₂
    have hcne : c₁ ≠ c₂ := fun h ↦ hne
      (hb₁.trans (congrArg (symmSplitBoundary ∘ removeUnusedBoundaryEquiv N) h |>.trans hb₂.symm))
    have hcne' : removeUnusedBoundaryEquiv N c₁ ≠ removeUnusedBoundaryEquiv N c₂ :=
      fun h ↦ hcne ((removeUnusedBoundaryEquiv N).injective h)
    have hrc : (N₂.route hu₁ hu₂ hne).vertices =
        (N₂.route (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N c₁)).2
          (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N c₂)).2
          (fun h ↦ hcne'
            ((symmSplitBoundaryEquiv N₁ hsym₁).injective (Subtype.ext h)))).vertices :=
      N₂.route_vertices_congr hb₁ hb₂ hu₁ hu₂ hne
        (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N c₁)).2
        (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N c₂)).2
        (fun h ↦ hcne' ((symmSplitBoundaryEquiv N₁ hsym₁).injective (Subtype.ext h)))
    rw [hrc, symmSplitNetwork_route_vertices N₁ hsym₁ hcne'] at harc
    change (z.1, w) ∈
      pathArcs (symmSplitRouteN N hsym c₁.2 c₂.2 (Subtype.coe_ne_coe.2 hcne)) at harc
    obtain ⟨p, s, hl⟩ := mem_pathArcs_iff_exists_append.1 harc
    have hs_ne : w :: s ≠ [] := List.cons_ne_nil _ _
    have hkeep_last : symmCleanKeep N hsym ((w :: s).getLast hs_ne) = true := by
      have hgl : (w :: s).getLast? = some (symmCleanBoundary N hsym c₂).1 := by
        have hg := symmSplitRouteList_getLast? N₁ hsym₁
          (removeUnusedBoundaryEquiv N ⟨c₁.1, c₁.2⟩).2
          (removeUnusedBoundaryEquiv N ⟨c₂.1, c₂.2⟩).2
          (fun h ↦ (Subtype.coe_ne_coe.2 hcne)
            (congrArg Subtype.val ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h))))
        change (symmSplitRouteN N hsym c₁.2 c₂.2 (Subtype.coe_ne_coe.2 hcne)).getLast? = _ at hg
        rw [hl, show p ++ z.1 :: w :: s = (p ++ [z.1]) ++ (w :: s) by simp [List.append_assoc],
          List.getLast?_append_of_ne_nil _ hs_ne] at hg; exact hg
      rw [List.getLast?_eq_some_getLast hs_ne, Option.some.injEq] at hgl
      exact hgl ▸ (symmCleanBoundary N hsym c₂).2
    obtain ⟨u', m', s', hws, hm'⟩ := exists_first_keep_symmSplit N hsym (w :: s) hs_ne hkeep_last
    have hl' : symmSplitRouteN N hsym c₁.2 c₂.2 (Subtype.coe_ne_coe.2 hcne) =
        p ++ z.1 :: m' ++ u'.1 :: s' := by
      rw [hl, hws]; simp [List.append_assoc]
    have hw_head : (m' ++ [u'.1]).head
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = w := by
      have hm_eq : m' ++ u'.1 :: s' = (m' ++ [u'.1]) ++ s' := by simp [List.append_assoc]
      have hw_h : (w :: s).head? = some w := rfl
      rw [hws, hm_eq, List.head?_append_of_ne_nil _
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
        List.head?_eq_some_head _, Option.some.injEq] at hw_h
      exact hw_h
    exact ⟨c₁.1, c₂.1, c₁.2, c₂.2, Subtype.coe_ne_coe.2 hcne, p, m', s', u', hl', hm',
      hw_head, symmCleanAdj_of_split_segment hl' hm',
      symmSplit_arc_extract_endpoint hxz_nb hd₀S hxz_eq (Or.inl rfl) harc⟩
  obtain ⟨a₁, a₁', ha₁, ha₁', hnea₁, p₁, m₁, s₁, u₁, hl₁, hm₁, hw₁_m, hadj₁, hrel₁⟩ :=
    extract_out w₁ hw₁
  obtain ⟨a₂, a₂', ha₂, ha₂', hnea₂, p₂, m₂, s₂, u₂, hl₂, hm₂, hw₂_m, hadj₂, hrel₂⟩ :=
    extract_out w₂ hw₂
  obtain ⟨a₃, a₃', ha₃, ha₃', hnea₃, p₃, m₃, s₃, u₃, hl₃, hm₃, hw₃_m, hadj₃, hrel₃⟩ :=
    extract_out w₃ hw₃
  have collapse : ∀ {c₁ c₂ c₁' c₂' : V} {hc₁ : c₁ ∈ N.boundary} {hc₂ : c₂ ∈ N.boundary}
      {hc₁' : c₁' ∈ N.boundary} {hc₂' : c₂' ∈ N.boundary} {hcne : c₁ ≠ c₂} {hcne' : c₁' ≠ c₂'}
      {p m s p' m' s'} {u : SymmCleanVertex N hsym}
      {y y' : SymmSplitVertex N₁ hsym₁},
      symmSplitRouteN N hsym hc₁ hc₂ hcne = p ++ z.1 :: m ++ u.1 :: s →
      symmSplitRouteN N hsym hc₁' hc₂' hcne' = p' ++ z.1 :: m' ++ u.1 :: s' →
      N₃.graph.Adj z u →
      (m ++ [u.1]).head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = y →
      (m' ++ [u.1]).head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = y' →
      symmEndpointRel N₁ xz (removeUnusedBoundaryEquiv N d₀).1
        (removeUnusedBoundaryEquiv N ⟨c₁, hc₁⟩).1 →
      symmEndpointRel N₁ xz (removeUnusedBoundaryEquiv N d₀).1
        (removeUnusedBoundaryEquiv N ⟨c₁', hc₁'⟩).1 →
      y = y' := by
    intro c₁ c₂ c₁' c₂' hc₁ hc₂ hc₁' hc₂' hcne hcne' p m s p' m' s' u y y'
      hL₁ hL₂ hadj_u hy hy' hrl₁ hrl₂
    have hm_eq := symmClean_segment_proj_unique hall hL₁ hL₂
    let f := symmSplitProj N₁ hsym₁
    have hhead : ((m ++ [u.1]).map f).head? = ((m' ++ [u.1]).map f).head? := by
      rw [List.map_append, List.map_append, show m.map f = m'.map f from hm_eq]
    have hproj_eq : f y = f y' := by
      rw [List.head?_eq_some_head (by simp), List.head?_eq_some_head (by simp),
        Option.some.injEq, List.head_map, List.head_map, hy, hy'] at hhead
      exact hhead
    have hy_mem : y ∈ symmSplitRouteN N hsym hc₁ hc₂ hcne := by
      have hm_u : y ∈ m ++ [u.1] := hy ▸ List.head_mem _
      rcases List.mem_append.1 hm_u with hmy | hmy
      · exact hL₁ ▸ by simp [hmy]
      · rw [List.mem_singleton.1 hmy]; exact hL₁ ▸ by simp
    have hy'_mem : y' ∈ symmSplitRouteN N hsym hc₁' hc₂' hcne' := by
      have hm_u : y' ∈ m' ++ [u.1] := hy' ▸ List.head_mem _
      rcases List.mem_append.1 hm_u with hmy | hmy
      · exact hL₂ ▸ by simp [hmy]
      · rw [List.mem_singleton.1 hmy]; exact hL₂ ▸ by simp
    let rc₁ := removeUnusedBoundaryEquiv N ⟨c₁, hc₁⟩
    let rc₂ := removeUnusedBoundaryEquiv N ⟨c₂, hc₂⟩
    let rc₁' := removeUnusedBoundaryEquiv N ⟨c₁', hc₁'⟩
    let rc₂' := removeUnusedBoundaryEquiv N ⟨c₂', hc₂'⟩
    have hrcne : rc₁ ≠ rc₂ := fun h ↦ hcne (congrArg Subtype.val
      ((removeUnusedBoundaryEquiv N).injective h))
    have hrcne' : rc₁' ≠ rc₂' := fun h ↦ hcne' (congrArg Subtype.val
      ((removeUnusedBoundaryEquiv N).injective h))
    have hfy_seg : f y ∈ (m ++ [u.1]).map f :=
      List.mem_map.2 ⟨y, hy ▸ List.head_mem _, rfl⟩
    have hrel_y : symmEndpointRel N₁ (f y) rc₁.1 rc₁'.1 := by
      refine symmEndpointRel_transfer_of_forall_mem N₁ (x := xz) ?_
        (symmEndpointRel_trans (symmEndpointRel_symm hsym₁ hrl₁) hrl₂)
      intro e e' he he' hee' hxe hrel_e
      obtain ⟨a, ha⟩ := (removeUnusedBoundaryEquiv N).surjective ⟨e, he⟩
      obtain ⟨a', ha'⟩ := (removeUnusedBoundaryEquiv N).surjective ⟨e', he'⟩
      have he_eq : e = (removeUnusedBoundaryEquiv N a).1 := (congrArg Subtype.val ha).symm
      have he'_eq : e' = (removeUnusedBoundaryEquiv N a').1 := (congrArg Subtype.val ha').symm
      have hane : a ≠ a' := fun h ↦ hee'
        (he_eq.trans (congrArg (Subtype.val ∘ removeUnusedBoundaryEquiv N) h |>.trans he'_eq.symm))
      have hane' : removeUnusedBoundaryEquiv N a ≠ removeUnusedBoundaryEquiv N a' :=
        fun h ↦ hane ((removeUnusedBoundaryEquiv N).injective h)
      have hxe_a : xz ∈ (N₁.route (removeUnusedBoundaryEquiv N a).2
          (removeUnusedBoundaryEquiv N a').2 (Subtype.coe_ne_coe.2 hane')).vertices :=
        N₁.route_vertices_congr he_eq he'_eq he he' hee' _ _ _ ▸ hxe
      have hz_in : z.1 ∈ symmSplitRouteN N hsym a.2 a'.2 (Subtype.coe_ne_coe.2 hane) := by
        rw [symmSplitRouteN_def, symmSplitRouteList_def, List.mem_map]
        refine ⟨xz, hxe_a, ?_⟩
        rw [symmSplitLiftVertex_of_mem_route _ _ _ hxe_a hxz_nb, ← hxz_eq]
        have hrel_ad : symmEndpointRel N₁ xz (removeUnusedBoundaryEquiv N a).1
            (removeUnusedBoundaryEquiv N d₀).1 :=
          symmEndpointRel_trans (symmEndpointRel_symm hsym₁ (he_eq ▸ hrel_e))
            (symmEndpointRel_symm hsym₁ hrl₁)
        exact congrArg (symmSplitInternal ⟨xz, N₁.mem_internalVertices_iff.2 hxz_nb⟩)
          (Quotient.sound ((symmEndpointSetoid_r hsym₁).2 hrel_ad))
      obtain ⟨p_L, s_L, hL⟩ := List.append_of_mem hz_in
      have hp_ne : p_L ≠ [] := by
        rintro rfl
        have hh := symmSplitRouteList_head? N₁ hsym₁
          (removeUnusedBoundaryEquiv N ⟨a.1, a.2⟩).2
          (removeUnusedBoundaryEquiv N ⟨a'.1, a'.2⟩).2
          (fun h ↦ (Subtype.coe_ne_coe.2 hane)
            (congrArg Subtype.val ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h))))
        change (symmSplitRouteN N hsym a.2 a'.2 (Subtype.coe_ne_coe.2 hane)).head? = _ at hh
        rw [hL] at hh; simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh
        rw [hh] at hxz_eq; cases hxz_eq
      have hs_ne : s_L ≠ [] := by
        rintro rfl
        have hgl := symmSplitRouteList_getLast? N₁ hsym₁
          (removeUnusedBoundaryEquiv N ⟨a.1, a.2⟩).2
          (removeUnusedBoundaryEquiv N ⟨a'.1, a'.2⟩).2
          (fun h ↦ (Subtype.coe_ne_coe.2 hane)
            (congrArg Subtype.val ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h))))
        change (symmSplitRouteN N hsym a.2 a'.2 (Subtype.coe_ne_coe.2 hane)).getLast? = _ at hgl
        rw [hL, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z.1 []),
          List.getLast?_singleton, Option.some.injEq] at hgl
        rw [hgl] at hxz_eq; cases hxz_eq
      have hk_head : symmCleanKeep N hsym (p_L.head hp_ne) = true := by
        have hh := symmSplitRouteList_head? N₁ hsym₁
          (removeUnusedBoundaryEquiv N ⟨a.1, a.2⟩).2
          (removeUnusedBoundaryEquiv N ⟨a'.1, a'.2⟩).2
          (fun h ↦ (Subtype.coe_ne_coe.2 hane)
            (congrArg Subtype.val ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h))))
        change (symmSplitRouteN N hsym a.2 a'.2 (Subtype.coe_ne_coe.2 hane)).head? = _ at hh
        rw [hL, List.head?_append_of_ne_nil _ hp_ne, List.head?_eq_some_head hp_ne,
          Option.some.injEq] at hh
        exact hh ▸ (symmCleanBoundary N hsym ⟨a.1, a.2⟩).2
      have hk_last : symmCleanKeep N hsym (s_L.getLast hs_ne) = true := by
        have hgl := symmSplitRouteList_getLast? N₁ hsym₁
          (removeUnusedBoundaryEquiv N ⟨a.1, a.2⟩).2
          (removeUnusedBoundaryEquiv N ⟨a'.1, a'.2⟩).2
          (fun h ↦ (Subtype.coe_ne_coe.2 hane)
            (congrArg Subtype.val ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h))))
        change (symmSplitRouteN N hsym a.2 a'.2 (Subtype.coe_ne_coe.2 hane)).getLast? = _ at hgl
        rw [hL, show p_L ++ z.1 :: s_L = (p_L ++ [z.1]) ++ s_L by simp [List.append_assoc],
          List.getLast?_append_of_ne_nil _ hs_ne, List.getLast?_eq_some_getLast hs_ne,
          Option.some.injEq] at hgl
        exact hgl ▸ (symmCleanBoundary N hsym ⟨a'.1, a'.2⟩).2
      obtain ⟨v_f, m_f, s_f, hs_eq, hm_f⟩ := exists_first_keep_symmSplit N hsym s_L hs_ne hk_last
      obtain ⟨v_b, p_b, m_b, hp_eq, hm_b⟩ := exists_last_keep_symmSplit N hsym p_L hp_ne hk_head
      have hLf : symmSplitRouteN N hsym a.2 a'.2 (Subtype.coe_ne_coe.2 hane) =
          p_L ++ z.1 :: m_f ++ v_f.1 :: s_f := by
        rw [hL, hs_eq]; simp [List.append_assoc]
      have hLb_rev : symmSplitRouteN N hsym a'.2 a.2 (Subtype.coe_ne_coe.2 hane).symm =
          s_L.reverse ++ z.1 :: m_b.reverse ++ v_b.1 :: p_b.reverse := by
        rw [symmSplitRouteN_reverse N hsym a.2 a'.2 (Subtype.coe_ne_coe.2 hane), hL, hp_eq]
        simp [List.reverse_append, List.reverse_cons, List.append_assoc]
      have hadj_f : N₃.graph.Adj z v_f := symmCleanAdj_of_split_segment hLf hm_f
      have hadj_b : N₃.graph.Adj z v_b :=
        symmCleanAdj_of_split_segment hLb_rev fun x hx ↦ hm_b x (List.mem_reverse.1 hx)
      have hvb_ne_vf : v_b ≠ v_f := by
        intro heq
        have hnd : (symmSplitRouteN N hsym a.2 a'.2 (Subtype.coe_ne_coe.2 hane)).Nodup :=
          symmSplitRouteList_nodup N₁ hsym₁ _ _ _
        have hLfull : symmSplitRouteN N hsym a.2 a'.2 (Subtype.coe_ne_coe.2 hane) =
            (p_b ++ [v_b.1]) ++ (m_b ++ z.1 :: m_f ++ v_f.1 :: s_f) := by
          rw [hL, hp_eq, hs_eq]; simp [List.append_assoc]
        rw [hLfull, List.nodup_append] at hnd
        have hv1 : v_b.1 ∈ p_b ++ [v_b.1] := by simp
        have hv2 : v_b.1 ∈ m_b ++ z.1 :: m_f ++ v_f.1 :: s_f := by
          rw [heq]; simp
        exact hnd.2.2 _ hv1 _ hv2 rfl
      have hu_mem : u = v_b ∨ u = v_f := by
        by_contra! hne_pair
        have hsub : ({v_b, v_f, u} : Set _) ⊆ N₃.graph.outNeighborSet z := by
          intro x hx
          rcases hx with rfl | rfl | rfl
          · exact hadj_b
          · exact hadj_f
          · exact hadj_u
        have hcard3 : ({v_b, v_f, u} : Set _).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [hne_pair.1.symm, hvb_ne_vf]),
            Set.ncard_pair hne_pair.2.symm]
        have hle := (hcard3 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          (Digraph.outDegree_def N₃.graph z ▸ hdeg3_le)
        omega
      have hmap_L : (symmSplitRouteN N hsym a.2 a'.2 (Subtype.coe_ne_coe.2 hane)).map f =
          (N₁.route (removeUnusedBoundaryEquiv N a).2 (removeUnusedBoundaryEquiv N a').2
            (Subtype.coe_ne_coe.2 hane')).vertices := by
        rw [symmSplitRouteN_def, symmSplitRouteList_map_proj]
      have hmem_a : f y ∈ (N₁.route (removeUnusedBoundaryEquiv N a).2
          (removeUnusedBoundaryEquiv N a').2 (Subtype.coe_ne_coe.2 hane')).vertices := by
        rw [← hmap_L]
        rcases hu_mem with huv | huv
        · have hL₁' : symmSplitRouteN N hsym hc₁ hc₂ hcne =
              p ++ z.1 :: m ++ v_b.1 :: s := by rw [← huv]; exact hL₁
          have hm_eq_rev := symmClean_segment_proj_unique hall hL₁' hLb_rev
          have hfy_rev : f y ∈ (m_b.reverse ++ [v_b.1]).map f := by
            have hfy' : f y ∈ (m ++ [v_b.1]).map f := by rw [← huv]; exact hfy_seg
            rw [List.map_append] at hfy' ⊢
            change f y ∈ m.map f ++ [f v_b.1] at hfy'
            change f y ∈ m_b.reverse.map f ++ [f v_b.1]
            rwa [← hm_eq_rev]
          obtain ⟨w, hw_mem, hw_eq⟩ := List.mem_map.1 hfy_rev
          refine List.mem_map.2 ⟨w, ?_, hw_eq⟩
          have hL_full : symmSplitRouteN N hsym a.2 a'.2 (Subtype.coe_ne_coe.2 hane) =
              p_b ++ v_b.1 :: m_b ++ z.1 :: s_L := by
            rw [hL, hp_eq]
          rw [hL_full]
          rcases List.mem_append.1 hw_mem with hmb | hvb
          · simp [List.mem_reverse.1 hmb]
          · rw [List.mem_singleton.1 hvb]; simp
        · have hL₁' : symmSplitRouteN N hsym hc₁ hc₂ hcne =
              p ++ z.1 :: m ++ v_f.1 :: s := by rw [← huv]; exact hL₁
          have hm_eq_f := symmClean_segment_proj_unique hall hL₁' hLf
          have hfy_f : f y ∈ (m_f ++ [v_f.1]).map f := by
            have hfy' : f y ∈ (m ++ [v_f.1]).map f := by rw [← huv]; exact hfy_seg
            rw [List.map_append] at hfy' ⊢
            change f y ∈ m.map f ++ [f v_f.1] at hfy'
            change f y ∈ m_f.map f ++ [f v_f.1]
            rwa [← hm_eq_f]
          obtain ⟨w, hw_mem, hw_eq⟩ := List.mem_map.1 hfy_f
          refine List.mem_map.2 ⟨w, ?_, hw_eq⟩
          rw [hLf]
          rcases List.mem_append.1 hw_mem with hmf | hvf
          · simp [hmf]
          · rw [List.mem_singleton.1 hvf]; simp
      exact N₁.route_vertices_congr he_eq.symm he'_eq.symm _ _ _ he he' hee' ▸ hmem_a
    exact symmSplitVertex_eq_of_proj_symmEndpointRel N₁ hsym₁ _ _ _ _ _ _
      hy_mem hy'_mem hproj_eq hrel_y
  have hcoincide : u₁ = u₂ ∨ u₁ = u₃ ∨ u₂ = u₃ := by
    by_contra! hne
    have hsub : ({u₁, u₂, u₃} : Set _) ⊆ N₃.graph.outNeighborSet z := by
      intro x hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({u₁, u₂, u₃} : Set _).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hne.1, hne.2.1]), Set.ncard_pair hne.2.2]
    have hle := (hcard3 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (Digraph.outDegree_def N₃.graph z ▸ hdeg3_le)
    omega
  rcases hcoincide with rfl | rfl | rfl
  · exact h12 (collapse hl₁ hl₂ hadj₁ hw₁_m hw₂_m hrel₁ hrel₂)
  · exact h13 (collapse hl₁ hl₃ hadj₁ hw₁_m hw₃_m hrel₁ hrel₃)
  · exact h23 (collapse hl₂ hl₃ hadj₂ hw₂_m hw₃_m hrel₂ hrel₃)

/-- `symmCleanedNetwork N hsym hall` is symmetric-compliant. -/
theorem symmCleanedNetwork_isSymmCompliant (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) (hall : N.IsAllPairsTreeConsistent) :
    (symmCleanedNetwork N hsym hall).IsSymmCompliant :=
  ⟨symmCleanedNetwork_hasSymmetricRouting N hsym hall,
    symmCleanedNetwork_noUnusedEdges N hsym hall,
    symmCleanedNetwork_not_isSymmTrivialInternal N hsym hall,
    symmCleanedNetwork_not_isSymmSeparable N hsym hall⟩

/-- `symmCleanedNetwork N hsym hall` has the same Path Correlation Data as `N`. -/
theorem symmCleanedNetwork_samePCD (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) (hall : N.IsAllPairsTreeConsistent) :
    N.SamePCD (symmCleanedNetwork N hsym hall) (symmCleanedBoundaryEquiv N hsym hall) := by
  let N₁ := removeUnused N
  let hsym₁ := removeUnused_hasSymmetricRouting N hsym
  let N₂ := symmSplitNetwork N₁ hsym₁
  let hsym₂ := symmSplitNetwork_hasSymmetricRouting N₁ hsym₁
  let N₃ := symmCleanedNetwork N hsym hall
  let e₂₃ : {b // b ∈ N₂.boundary} ≃ {b // b ∈ N₃.boundary} :=
    ((symmSplitBoundaryEquiv N₁ hsym₁).symm.trans (removeUnusedBoundaryEquiv N).symm).trans
      (symmCleanedBoundaryEquiv N hsym hall)
  have he₂₃_val : ∀ b : {b // b ∈ N₂.boundary}, (e₂₃ b).1.1 = b.1 := fun b ↦ by
    obtain ⟨sb, hsb⟩ := (mem_symmSplitNetwork_boundary_iff N₁ hsym₁ b.1).1 b.2
    obtain ⟨rb, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective sb
    have hb_eq : b = symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N rb) :=
      Subtype.ext hsb
    simp [e₂₃, hb_eq]; rfl
  have hseg : ∀ (b₁ b₂ : {b // b ∈ N₂.boundary}) (hne : b₁ ≠ b₂)
      (pre m suf : List (SymmSplitVertex N₁ hsym₁)) (u v : SymmCleanVertex N hsym),
      (N₂.route b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne)).vertices = pre ++ u.1 :: m ++ v.1 :: suf →
      (∀ x ∈ m, symmCleanKeep N hsym x = false) →
      N₃.weight u v = pathLength N₂.weight (u.1 :: m ++ [v.1]) := by
    intro b₁ b₂ hne pre m suf u v hr hm
    obtain ⟨sb₁, hsb₁⟩ := (mem_symmSplitNetwork_boundary_iff N₁ hsym₁ b₁.1).1 b₁.2
    obtain ⟨sb₂, hsb₂⟩ := (mem_symmSplitNetwork_boundary_iff N₁ hsym₁ b₂.1).1 b₂.2
    obtain ⟨rb₁, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective sb₁
    obtain ⟨rb₂, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective sb₂
    have hb₁ : b₁ = symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N rb₁) :=
      Subtype.ext hsb₁
    have hb₂ : b₂ = symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N rb₂) :=
      Subtype.ext hsb₂
    have hrne : rb₁ ≠ rb₂ := fun h ↦ hne (hb₁.trans
      (congrArg (symmSplitBoundaryEquiv N₁ hsym₁ ∘ removeUnusedBoundaryEquiv N) h |>.trans
        hb₂.symm))
    have hrne' : removeUnusedBoundaryEquiv N rb₁ ≠ removeUnusedBoundaryEquiv N rb₂ :=
      fun h ↦ hrne ((removeUnusedBoundaryEquiv N).injective h)
    have hr' : (N₂.route
        (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N rb₁)).2
        (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N rb₂)).2
        (fun h ↦ hrne ((removeUnusedBoundaryEquiv N).injective
          ((symmSplitBoundaryEquiv N₁ hsym₁).injective (Subtype.ext h))))).vertices =
        pre ++ u.1 :: m ++ v.1 :: suf :=
      (N₂.route_vertices_congr hsb₁ hsb₂ b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne)
        (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N rb₁)).2
        (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N rb₂)).2
        (fun h ↦ hrne ((removeUnusedBoundaryEquiv N).injective
          ((symmSplitBoundaryEquiv N₁ hsym₁).injective (Subtype.ext h))))).symm.trans hr
    rw [symmSplitNetwork_route_vertices N₁ hsym₁ hrne'] at hr'
    exact symmCleanWeight_eq_pathLength N hsym hall (hne := Subtype.coe_ne_coe.2 hrne) hr' hm
  have hroute₂₃ : ∀ (b₁ b₂ : {b // b ∈ N₂.boundary}) (hne : b₁ ≠ b₂),
      (N₃.route (e₂₃ b₁).2 (e₂₃ b₂).2
        (fun h ↦ hne (e₂₃.injective (Subtype.ext h)))).vertices =
        liftByPred (symmCleanKeep N hsym)
          (N₂.route b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne)).vertices := by
    intro b₁ b₂ hne
    obtain ⟨sb₁, hsb₁⟩ := (mem_symmSplitNetwork_boundary_iff N₁ hsym₁ b₁.1).1 b₁.2
    obtain ⟨sb₂, hsb₂⟩ := (mem_symmSplitNetwork_boundary_iff N₁ hsym₁ b₂.1).1 b₂.2
    obtain ⟨rb₁, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective sb₁
    obtain ⟨rb₂, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective sb₂
    have hb₁ : b₁ = symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N rb₁) :=
      Subtype.ext hsb₁
    have hb₂ : b₂ = symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N rb₂) :=
      Subtype.ext hsb₂
    have hrne : rb₁ ≠ rb₂ := fun h ↦ hne (hb₁.trans
      (congrArg (symmSplitBoundaryEquiv N₁ hsym₁ ∘ removeUnusedBoundaryEquiv N) h |>.trans
        hb₂.symm))
    have hrne' : removeUnusedBoundaryEquiv N rb₁ ≠ removeUnusedBoundaryEquiv N rb₂ :=
      fun h ↦ hrne ((removeUnusedBoundaryEquiv N).injective h)
    have he₁ : e₂₃ b₁ = symmCleanedBoundaryEquiv N hsym hall rb₁ := by simp [e₂₃, hb₁]
    have he₂ : e₂₃ b₂ = symmCleanedBoundaryEquiv N hsym hall rb₂ := by simp [e₂₃, hb₂]
    have hrc3 : (N₃.route (e₂₃ b₁).2 (e₂₃ b₂).2
        (fun h ↦ hne (e₂₃.injective (Subtype.ext h)))).vertices =
        (N₃.route (symmCleanedBoundaryEquiv N hsym hall rb₁).2
          (symmCleanedBoundaryEquiv N hsym hall rb₂).2
          (fun h ↦ hrne
            ((symmCleanedBoundaryEquiv N hsym hall).injective (Subtype.ext h)))).vertices :=
      N₃.route_vertices_congr (congrArg Subtype.val he₁) (congrArg Subtype.val he₂)
        (e₂₃ b₁).2 (e₂₃ b₂).2 (fun h ↦ hne (e₂₃.injective (Subtype.ext h)))
        (symmCleanedBoundaryEquiv N hsym hall rb₁).2
        (symmCleanedBoundaryEquiv N hsym hall rb₂).2
        (fun h ↦ hrne ((symmCleanedBoundaryEquiv N hsym hall).injective (Subtype.ext h)))
    have hrc2 : (N₂.route b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne)).vertices =
        (N₂.route
          (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N rb₁)).2
          (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N rb₂)).2
          (fun h ↦ hrne ((removeUnusedBoundaryEquiv N).injective
            ((symmSplitBoundaryEquiv N₁ hsym₁).injective (Subtype.ext h))))).vertices :=
      N₂.route_vertices_congr hsb₁ hsb₂ b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne)
        (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N rb₁)).2
        (symmSplitBoundaryEquiv N₁ hsym₁ (removeUnusedBoundaryEquiv N rb₂)).2
        (fun h ↦ hrne ((removeUnusedBoundaryEquiv N).injective
          ((symmSplitBoundaryEquiv N₁ hsym₁).injective (Subtype.ext h))))
    rw [hrc3, symmCleanedNetwork_route_vertices N hsym hall hrne, hrc2,
      symmSplitNetwork_route_vertices N₁ hsym₁ hrne']
    rfl
  have hsame₂₃ : N₂.SamePCD N₃ e₂₃ := by
    rw [NetworkGraph.samePCD_def]
    refine ⟨fun b₁ b₂ ↦ ?_, fun b b₁ b₂ ↦ ?_, fun b₁ b₂ b ↦ ?_⟩
    · by_cases h : b₁ = b₂
      · subst h; simp
      · have h' : (e₂₃ b₁).1 ≠ (e₂₃ b₂).1 := fun heq ↦ h (e₂₃.injective (Subtype.ext heq))
        rw [N₂.routeLength_eq b₁.2 b₂.2 (Subtype.coe_ne_coe.2 h),
          N₃.routeLength_eq (e₂₃ b₁).2 (e₂₃ b₂).2 h', hroute₂₃ b₁ b₂ h]
        have hh := N₂.route_vertices_head? b₁.2 b₂.2 (Subtype.coe_ne_coe.2 h)
        have hgl := N₂.route_vertices_getLast? b₁.2 b₂.2 (Subtype.coe_ne_coe.2 h)
        cases hr : (N₂.route b₁.2 b₂.2 (Subtype.coe_ne_coe.2 h)).vertices with
        | nil => rw [hr] at hh; simp at hh
        | cons a rest =>
          rw [hr] at hh hgl; simp only [List.head?_cons, Option.some.injEq] at hh
          have ha : symmCleanKeep N hsym a = true := hh ▸ (he₂₃_val b₁ ▸ (e₂₃ b₁).1.2)
          cases rest with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hgl
            have hbv : (⟨a, ha⟩ : SymmCleanVertex N hsym) = (e₂₃ b₂).1 :=
              Subtype.ext (hgl.trans (he₂₃_val b₂).symm)
            rw [liftByPred_cons_pos ha, liftByPred_nil]; simp [hbv, pathLength_def]
          | cons c rest' =>
            have hgl' : (c :: rest').getLast? = some (e₂₃ b₂).1.1 := by
              rw [he₂₃_val b₂]; simpa using hgl
            exact (pathLength_liftByPred_eq (symmCleanKeep N hsym) N₂.weight N₃.weight
              (N₂.route b₁.2 b₂.2 (Subtype.coe_ne_coe.2 h)).vertices
              (fun pre m suf u v hL hm ↦ hseg b₁ b₂ h pre m suf u v hL hm)
              (c :: rest') [] [] ⟨a, ha⟩ (e₂₃ b₂).1 (by simpa using hr) (by simp) hgl').symm
    · by_cases h₁ : b = b₁
      · subst h₁; simp [NetworkGraph.pcdSource_def]
      · by_cases h₂ : b = b₂
        · subst h₂; simp [NetworkGraph.pcdSource_def]
        · have h₁' : (e₂₃ b).1 ≠ (e₂₃ b₁).1 := fun heq ↦ h₁ (e₂₃.injective (Subtype.ext heq))
          have h₂' : (e₂₃ b).1 ≠ (e₂₃ b₂).1 := fun heq ↦ h₂ (e₂₃.injective (Subtype.ext heq))
          rw [N₂.pcdSource_eq b.2 b₁.2 b₂.2 (Subtype.coe_ne_coe.2 h₁) (Subtype.coe_ne_coe.2 h₂),
            N₃.pcdSource_eq (e₂₃ b).2 (e₂₃ b₁).2 (e₂₃ b₂).2 h₁' h₂',
            hroute₂₃ b b₁ h₁, hroute₂₃ b b₂ h₂]
          let j := N₂.sourceJunction b.2 b₁.2 b₂.2
            (Subtype.coe_ne_coe.2 h₁) (Subtype.coe_ne_coe.2 h₂)
          have hj_def : j = N₂.sourceJunction b.2 b₁.2 b₂.2
              (Subtype.coe_ne_coe.2 h₁) (Subtype.coe_ne_coe.2 h₂) := rfl
          obtain ⟨p, s₁, s₂, hr₁, hr₂, hcp, hdisj⟩ :=
            N₂.eq_path_sourceJunction b.2 b₁.2 b₂.2
              (Subtype.coe_ne_coe.2 h₁) (Subtype.coe_ne_coe.2 h₂)
          have hj_keep : symmCleanKeep N hsym j = true := by
            rw [symmCleanKeep_eq_true_iff]
            by_cases hjB : j ∈ N₂.boundary
            · exact Or.inl hjB
            · right; intro htriv
              have hjI : j ∈ N₂.internalVertices := N₂.mem_internalVertices_iff.2 hjB
              have hp_ne : p ≠ [] := by
                rintro rfl; have hh := N₂.route_vertices_head? b.2 b₁.2 (Subtype.coe_ne_coe.2 h₁)
                conv_lhs at hh => rw [hr₁]
                simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh
                exact hjB (by rw [hj_def, hh]; exact b.2)
              have hs₁_ne : s₁ ≠ [] := by
                rintro rfl
                have hgl := N₂.route_vertices_getLast? b.2 b₁.2 (Subtype.coe_ne_coe.2 h₁)
                conv_lhs at hgl => rw [hr₁]
                rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                  List.getLast?_singleton, Option.some.injEq] at hgl
                exact hjB (by rw [hj_def, hgl]; exact b₁.2)
              have hs₂_ne : s₂ ≠ [] := by
                rintro rfl
                have hgl := N₂.route_vertices_getLast? b.2 b₂.2 (Subtype.coe_ne_coe.2 h₂)
                conv_lhs at hgl => rw [hr₂]
                rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                  List.getLast?_singleton, Option.some.injEq] at hgl
                exact hjB (by rw [hj_def, hgl]; exact b₂.2)
              cases hs₁' : s₁ with
              | nil => exact (hs₁_ne hs₁').elim
              | cons y₁ s₁'' =>
                cases hs₂' : s₂ with
                | nil => exact (hs₂_ne hs₂').elim
                | cons y₂ s₂'' =>
                  have hy_ne : y₁ ≠ y₂ := fun heq ↦
                    hdisj (hs₁'.symm ▸ List.mem_cons_self) (heq ▸ hs₂'.symm ▸ List.mem_cons_self)
                  have hadj₀ : N₂.graph.Adj j (p.getLast hp_ne) := hsym₂.1 <|
                    N₂.route_arcs_adj b.2 b₁.2 (Subtype.coe_ne_coe.2 h₁)
                      (mem_pathArcs_iff_exists_append.2 ⟨p.dropLast, s₁, by
                        conv_lhs => rw [hr₁]
                        conv_rhs => rw [← List.singleton_append, ← List.append_assoc,
                          List.dropLast_append_getLast hp_ne]
                        rfl⟩)
                  have hadj₁ : N₂.graph.Adj j y₁ := N₂.route_arcs_adj b.2 b₁.2
                    (Subtype.coe_ne_coe.2 h₁) (mem_pathArcs_iff_exists_append.2 ⟨p, s₁'', by
                      change (N₂.route _ _ _).vertices = p ++ j :: y₁ :: s₁''
                      rw [hr₁, hs₁', ← hj_def]⟩)
                  have hadj₂ : N₂.graph.Adj j y₂ := N₂.route_arcs_adj b.2 b₂.2
                    (Subtype.coe_ne_coe.2 h₂) (mem_pathArcs_iff_exists_append.2 ⟨p, s₂'', by
                      change (N₂.route _ _ _).vertices = p ++ j :: y₂ :: s₂''
                      rw [hr₂, hs₂', ← hj_def]⟩)
                  have hnd₁ := N₂.route_vertices_nodup b.2 b₁.2 (Subtype.coe_ne_coe.2 h₁)
                  have hnd₂ := N₂.route_vertices_nodup b.2 b₂.2 (Subtype.coe_ne_coe.2 h₂)
                  have hx₀₁ : p.getLast hp_ne ≠ y₁ := fun heq ↦ by
                    have hm : p.getLast hp_ne ∈ p := List.getLast_mem hp_ne
                    rw [hr₁, hs₁', List.nodup_append] at hnd₁
                    exact hnd₁.2.2 _ hm _ (heq ▸ List.mem_cons_of_mem _ List.mem_cons_self) rfl
                  have hx₀₂ : p.getLast hp_ne ≠ y₂ := fun heq ↦ by
                    have hm : p.getLast hp_ne ∈ p := List.getLast_mem hp_ne
                    rw [hr₂, hs₂', List.nodup_append] at hnd₂
                    exact hnd₂.2.2 _ hm _ (heq ▸ List.mem_cons_of_mem _ List.mem_cons_self) rfl
                  have h3 := Set.ncard_le_ncard (s := {p.getLast hp_ne, y₁, y₂})
                    (t := N₂.graph.outNeighborSet j)
                    (fun w hw ↦ by rcases hw with rfl | rfl | rfl <;> assumption)
                    (Set.toFinite _)
                  rw [Set.ncard_insert_of_notMem (by simp [hx₀₁, hx₀₂]),
                    Set.ncard_pair hy_ne, ← Digraph.outDegree_def] at h3
                  have hle2 := (hsym₂.isSymmTrivialInternal_iff_outDegree_le_two hjI).1 htriv
                  change _ at h3; dsimp only [N₂] at h3 hle2; omega
          have hlift₁ : liftByPred (symmCleanKeep N hsym)
              (N₂.route b.2 b₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices =
              liftByPred (symmCleanKeep N hsym) p ++
                ⟨j, hj_keep⟩ :: liftByPred (symmCleanKeep N hsym) s₁ := by
            conv_lhs => rw [hr₁]; rw [liftByPred_append, liftByPred_cons_pos hj_keep]
          have hlift₂ : liftByPred (symmCleanKeep N hsym)
              (N₂.route b.2 b₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices =
              liftByPred (symmCleanKeep N hsym) p ++
                ⟨j, hj_keep⟩ :: liftByPred (symmCleanKeep N hsym) s₂ := by
            conv_lhs => rw [hr₂]; rw [liftByPred_append, liftByPred_cons_pos hj_keep]
          have hdisj' : List.Disjoint (liftByPred (symmCleanKeep N hsym) s₁)
              (liftByPred (symmCleanKeep N hsym) s₂) := by
            intro x hx₁ hx₂
            exact hdisj (List.mem_filter.1 (liftByPred_map_val (symmCleanKeep N hsym) s₁ ▸
              List.mem_map.2 ⟨x, hx₁, rfl⟩)).1
              (List.mem_filter.1 (liftByPred_map_val (symmCleanKeep N hsym) s₂ ▸
              List.mem_map.2 ⟨x, hx₂, rfl⟩)).1
          have hcp' : commonPrefix
              (liftByPred (symmCleanKeep N hsym)
                (N₂.route b.2 b₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices)
              (liftByPred (symmCleanKeep N hsym)
                (N₂.route b.2 b₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices) =
              liftByPred (symmCleanKeep N hsym) (p ++ [j]) := by
            have hnil : liftByPred (symmCleanKeep N hsym) [] = [] := rfl
            rw [hlift₁, hlift₂, commonPrefix_append_self, commonPrefix_cons_cons,
              liftByPred_append, liftByPred_cons_pos hj_keep, hnil]
            simp only [↓reduceIte]; congr 1; congr 1
            generalize liftByPred (symmCleanKeep N hsym) s₁ = l₁ at hdisj' ⊢
            generalize liftByPred (symmCleanKeep N hsym) s₂ = l₂ at hdisj' ⊢
            cases l₁ with
            | nil => simp
            | cons a₁ t₁ =>
              cases l₂ with
              | nil => simp
              | cons a₂ t₂ =>
                have hne : a₁ ≠ a₂ := fun heq ↦
                  hdisj' List.mem_cons_self (heq ▸ List.mem_cons_self)
                simp [hne]
          rw [hcp', ← hcp]
          have hpj_def : p ++ [N₂.sourceJunction b.2 b₁.2 b₂.2 (Subtype.coe_ne_coe.2 h₁)
              (Subtype.coe_ne_coe.2 h₂)] = p ++ [j] := rfl
          have hhead : (p ++ [j]).head? = some b.1 := by
            have hh := N₂.route_vertices_head? b.2 b₁.2 (Subtype.coe_ne_coe.2 h₁)
            conv_lhs at hh => rw [hr₁]
            rw [show p ++ j :: s₁ = (p ++ [j]) ++ s₁ by simp [List.append_assoc],
              List.head?_append_of_ne_nil _
                (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))] at hh
            exact hh
          rw [hpj_def]
          cases hpj : p ++ [j] with
          | nil => rw [hpj] at hhead; simp at hhead
          | cons a rest =>
            rw [hpj] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead
            have ha : symmCleanKeep N hsym a = true := hhead ▸ (he₂₃_val b ▸ (e₂₃ b).1.2)
            have hgl : (a :: rest).getLast? = some j := by rw [← hpj, List.getLast?_concat]
            cases rest with
            | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at hgl
              have haj : (⟨a, ha⟩ : SymmCleanVertex N hsym) = ⟨j, hj_keep⟩ := Subtype.ext hgl
              rw [liftByPred_cons_pos ha, liftByPred_nil]; simp [haj, pathLength_def]
            | cons c rest' =>
              have hgl' : (c :: rest').getLast? = some j := by simpa using hgl
              exact (pathLength_liftByPred_eq (symmCleanKeep N hsym) N₂.weight N₃.weight
                (p ++ [j])
                (fun pre m suf u v hL hm ↦ hseg b b₁ h₁ pre m (suf ++ s₁) u v
                  (by
                    conv_lhs => rw [hr₁]
                    rw [show p ++ N₂.sourceJunction b.2 b₁.2 b₂.2 (Subtype.coe_ne_coe.2 h₁)
                      (Subtype.coe_ne_coe.2 h₂) :: s₁ = (p ++ [j]) ++ s₁ by
                        dsimp only [j]; simp [List.append_assoc], hL]
                    simp only [List.append_assoc, List.cons_append]) hm)
                (c :: rest') [] [] ⟨a, ha⟩ ⟨j, hj_keep⟩ (by simpa using hpj) (by simp) hgl').symm
    · by_cases h₁ : b₁ = b
      · subst h₁; simp [NetworkGraph.pcdReceiver_def]
      · by_cases h₂ : b₂ = b
        · subst h₂; simp [NetworkGraph.pcdReceiver_def]
        · have h₁' : (e₂₃ b₁).1 ≠ (e₂₃ b).1 := fun heq ↦ h₁ (e₂₃.injective (Subtype.ext heq))
          have h₂' : (e₂₃ b₂).1 ≠ (e₂₃ b).1 := fun heq ↦ h₂ (e₂₃.injective (Subtype.ext heq))
          rw [N₂.pcdReceiver_eq b₁.2 b₂.2 b.2 (Subtype.coe_ne_coe.2 h₁) (Subtype.coe_ne_coe.2 h₂),
            N₃.pcdReceiver_eq (e₂₃ b₁).2 (e₂₃ b₂).2 (e₂₃ b).2 h₁' h₂',
            hroute₂₃ b₁ b h₁, hroute₂₃ b₂ b h₂]
          let j := N₂.receiverJunction b₁.2 b₂.2 b.2
            (Subtype.coe_ne_coe.2 h₁) (Subtype.coe_ne_coe.2 h₂)
          have hj_def : j = N₂.receiverJunction b₁.2 b₂.2 b.2
              (Subtype.coe_ne_coe.2 h₁) (Subtype.coe_ne_coe.2 h₂) := rfl
          obtain ⟨i₁, i₂, s, hr₁, hr₂, hcs, hdisj⟩ :=
            N₂.eq_path_receiverJunction b₁.2 b₂.2 b.2
              (Subtype.coe_ne_coe.2 h₁) (Subtype.coe_ne_coe.2 h₂)
          have hj_keep : symmCleanKeep N hsym j = true := by
            rw [symmCleanKeep_eq_true_iff]
            by_cases hjB : j ∈ N₂.boundary
            · exact Or.inl hjB
            · right; intro htriv
              have hjI : j ∈ N₂.internalVertices := N₂.mem_internalVertices_iff.2 hjB
              have hi₁_ne : i₁ ≠ [] := by
                rintro rfl; have hh := N₂.route_vertices_head? b₁.2 b.2 (Subtype.coe_ne_coe.2 h₁)
                conv_lhs at hh => rw [hr₁]
                simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh
                exact hjB (by rw [hj_def, hh]; exact b₁.2)
              have hi₂_ne : i₂ ≠ [] := by
                rintro rfl; have hh := N₂.route_vertices_head? b₂.2 b.2 (Subtype.coe_ne_coe.2 h₂)
                conv_lhs at hh => rw [hr₂]
                simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh
                exact hjB (by rw [hj_def, hh]; exact b₂.2)
              have hs_ne : s ≠ [] := by
                rintro rfl
                have hgl := N₂.route_vertices_getLast? b₁.2 b.2 (Subtype.coe_ne_coe.2 h₁)
                conv_lhs at hgl => rw [hr₁]
                rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                  List.getLast?_singleton, Option.some.injEq] at hgl
                exact hjB (by rw [hj_def, hgl]; exact b.2)
              cases hs' : s with
              | nil => exact (hs_ne hs').elim
              | cons c s' =>
                have hx_ne : i₁.getLast hi₁_ne ≠ i₂.getLast hi₂_ne := fun heq ↦
                  hdisj (List.getLast_mem hi₁_ne) (heq ▸ List.getLast_mem hi₂_ne)
                have hadj₁ : N₂.graph.Adj j (i₁.getLast hi₁_ne) := hsym₂.1 <|
                  N₂.route_arcs_adj b₁.2 b.2 (Subtype.coe_ne_coe.2 h₁)
                    (mem_pathArcs_iff_exists_append.2 ⟨i₁.dropLast, s, by
                      conv_lhs => rw [hr₁]
                      conv_rhs => rw [← List.singleton_append, ← List.append_assoc,
                        List.dropLast_append_getLast hi₁_ne]
                      rfl⟩)
                have hadj₂ : N₂.graph.Adj j (i₂.getLast hi₂_ne) := hsym₂.1 <|
                  N₂.route_arcs_adj b₂.2 b.2 (Subtype.coe_ne_coe.2 h₂)
                    (mem_pathArcs_iff_exists_append.2 ⟨i₂.dropLast, s, by
                      conv_lhs => rw [hr₂]
                      conv_rhs => rw [← List.singleton_append, ← List.append_assoc,
                        List.dropLast_append_getLast hi₂_ne]
                      rfl⟩)
                have hadj₃ : N₂.graph.Adj j c := N₂.route_arcs_adj b₁.2 b.2
                  (Subtype.coe_ne_coe.2 h₁) (mem_pathArcs_iff_exists_append.2 ⟨i₁, s', by
                    change (N₂.route _ _ _).vertices = i₁ ++ j :: c :: s'
                    rw [hr₁, hs', ← hj_def]⟩)
                have hnd₁ := N₂.route_vertices_nodup b₁.2 b.2 (Subtype.coe_ne_coe.2 h₁)
                have hnd₂ := N₂.route_vertices_nodup b₂.2 b.2 (Subtype.coe_ne_coe.2 h₂)
                have hc₁ : c ≠ i₁.getLast hi₁_ne := fun heq ↦ by
                  have hm : i₁.getLast hi₁_ne ∈ i₁ := List.getLast_mem hi₁_ne
                  rw [hr₁, hs'] at hnd₁
                  have hnd₁' := (List.nodup_append.1 hnd₁).2.2
                  exact hnd₁' _ hm _ (heq ▸ List.mem_cons_of_mem _ List.mem_cons_self) rfl
                have hc₂ : c ≠ i₂.getLast hi₂_ne := fun heq ↦ by
                  have hm : i₂.getLast hi₂_ne ∈ i₂ := List.getLast_mem hi₂_ne
                  rw [hr₂, hs'] at hnd₂
                  have hnd₂' := (List.nodup_append.1 hnd₂).2.2
                  exact hnd₂' _ hm _ (heq ▸ List.mem_cons_of_mem _ List.mem_cons_self) rfl
                have h3 := Set.ncard_le_ncard
                  (s := {c, i₁.getLast hi₁_ne, i₂.getLast hi₂_ne})
                  (t := N₂.graph.outNeighborSet j)
                  (fun w hw ↦ by rcases hw with rfl | rfl | rfl <;> assumption) (Set.toFinite _)
                rw [Set.ncard_insert_of_notMem (by simp [hc₁, hc₂]),
                  Set.ncard_pair hx_ne, ← Digraph.outDegree_def] at h3
                have hle2 : N₂.graph.outDegree j ≤ 2 :=
                  (hsym₂.isSymmTrivialInternal_iff_outDegree_le_two hjI).1 htriv
                change _ at h3; dsimp only [N₂] at h3 hle2; omega
          have hlift₁ : liftByPred (symmCleanKeep N hsym)
              (N₂.route b₁.2 b.2 (Subtype.coe_ne_coe.2 h₁)).vertices =
              liftByPred (symmCleanKeep N hsym) i₁ ++
                ⟨j, hj_keep⟩ :: liftByPred (symmCleanKeep N hsym) s := by
            conv_lhs => rw [hr₁]; rw [liftByPred_append, liftByPred_cons_pos hj_keep]
          have hlift₂ : liftByPred (symmCleanKeep N hsym)
              (N₂.route b₂.2 b.2 (Subtype.coe_ne_coe.2 h₂)).vertices =
              liftByPred (symmCleanKeep N hsym) i₂ ++
                ⟨j, hj_keep⟩ :: liftByPred (symmCleanKeep N hsym) s := by
            conv_lhs => rw [hr₂]; rw [liftByPred_append, liftByPred_cons_pos hj_keep]
          have hdisj' : List.Disjoint (liftByPred (symmCleanKeep N hsym) i₁)
              (liftByPred (symmCleanKeep N hsym) i₂) := by
            intro x hx₁ hx₂
            exact hdisj (List.mem_filter.1 (liftByPred_map_val (symmCleanKeep N hsym) i₁ ▸
              List.mem_map.2 ⟨x, hx₁, rfl⟩)).1
              (List.mem_filter.1 (liftByPred_map_val (symmCleanKeep N hsym) i₂ ▸
              List.mem_map.2 ⟨x, hx₂, rfl⟩)).1
          have hcs' : commonSuffix
              (liftByPred (symmCleanKeep N hsym)
                (N₂.route b₁.2 b.2 (Subtype.coe_ne_coe.2 h₁)).vertices)
              (liftByPred (symmCleanKeep N hsym)
                (N₂.route b₂.2 b.2 (Subtype.coe_ne_coe.2 h₂)).vertices) =
              liftByPred (symmCleanKeep N hsym) (j :: s) := by
            rw [hlift₁, hlift₂, commonSuffix_append_of_disjoint_inits hdisj',
              liftByPred_cons_pos hj_keep]
          rw [hcs', ← hcs]
          have hjs_def : N₂.receiverJunction b₁.2 b₂.2 b.2 (Subtype.coe_ne_coe.2 h₁)
              (Subtype.coe_ne_coe.2 h₂) :: s = j :: s := rfl
          rw [hjs_def]
          have hgl : (j :: s).getLast? = some b.1 := by
            have hg := N₂.route_vertices_getLast? b₁.2 b.2 (Subtype.coe_ne_coe.2 h₁)
            conv_lhs at hg => rw [hr₁]
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hg; exact hg
          cases s with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hgl
            have hjb : (⟨j, hj_keep⟩ : SymmCleanVertex N hsym) = (e₂₃ b).1 :=
              Subtype.ext (hgl.trans (he₂₃_val b).symm)
            rw [liftByPred_cons_pos hj_keep, liftByPred_nil]; simp [hjb, pathLength_def]
          | cons c s' =>
            have hgl' : (c :: s').getLast? = some (e₂₃ b).1.1 := by
              rw [he₂₃_val b]; simpa using hgl
            exact (pathLength_liftByPred_eq (symmCleanKeep N hsym) N₂.weight N₃.weight
              (j :: c :: s')
              (fun pre m suf u v hL hm ↦ hseg b₁ b h₁ (i₁ ++ pre) m suf u v
                (by
                  conv_lhs => rw [hr₁]
                  change i₁ ++ (j :: c :: s') = _
                  rw [hL]; simp only [List.append_assoc, List.cons_append]) hm)
              (c :: s') [] [] ⟨j, hj_keep⟩ (e₂₃ b).1 rfl (by simp) hgl').symm
  have hcomp := ((removeUnused_samePCD N).trans (symmSplitNetwork_samePCD N₁ hsym₁)).trans hsame₂₃
  have heq_b : ((removeUnusedBoundaryEquiv N).trans (symmSplitBoundaryEquiv N₁ hsym₁)).trans
      e₂₃ = symmCleanedBoundaryEquiv N hsym hall := by ext b; rfl
  rwa [heq_b] at hcomp

end SymmTrivialSuppressionProofs

/-! ### Symmetric Main Theorem, Algorithmic Reconstruction, and Internal Degree Bounds -/

section SymmMainTheoremCleaning

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Existence clause of symmetric Theorem 2.1 (Main Theorem): every symmetric-routing
all-pairs tree-consistent network graph has a symmetric-compliant representative
`symmCleanedNetwork N hsym hall` in the same universe with the same Path Correlation Data. -/
theorem exists_symmCompliant_samePCD (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    (hall : N.IsAllPairsTreeConsistent) :
    (symmCleanedNetwork N hsym hall).IsSymmCompliant ∧
      N.SamePCD (symmCleanedNetwork N hsym hall) (symmCleanedBoundaryEquiv N hsym hall) :=
  ⟨symmCleanedNetwork_isSymmCompliant N hsym hall, symmCleanedNetwork_samePCD N hsym hall⟩

/-- Full symmetric Theorem 2.1 (Main Theorem, symmetric routing): every symmetric-routing
all-pairs tree-consistent network graph `N` admits a symmetric-compliant network graph `N'` with
the same Path Correlation Data, and `N'` is unique up to a canonical `NetworkIso` respecting the
boundary bijection. -/
theorem exists_unique_symmCompliant_of_isAllPairsTreeConsistent
    (N : NetworkGraph V) (hsym : N.HasSymmetricRouting) (hall : N.IsAllPairsTreeConsistent) :
    ∃ (V' : Type u) (_ : Fintype V') (_ : DecidableEq V')
      (N' : NetworkGraph V') (eB : {b // b ∈ N.boundary} ≃ {b // b ∈ N'.boundary}),
      N'.IsSymmCompliant ∧ N.SamePCD N' eB ∧
      ∀ {V'' : Type u} [Fintype V''] [DecidableEq V'']
        (N'' : NetworkGraph V'') {eB'' : {b // b ∈ N.boundary} ≃ {b // b ∈ N''.boundary}},
        N''.IsSymmCompliant → N.SamePCD N'' eB'' →
        ∃ φ : NetworkIso N' N'', eB.trans φ.boundaryEquiv = eB'' := by
  refine ⟨SymmCleanVertex N hsym, inferInstance, inferInstance,
    symmCleanedNetwork N hsym hall, symmCleanedBoundaryEquiv N hsym hall,
    symmCleanedNetwork_isSymmCompliant N hsym hall,
    symmCleanedNetwork_samePCD N hsym hall, fun {V''} _ _ N'' {eB''} hc'' hsame'' ↦ ?_⟩
  have hsame' : (symmCleanedNetwork N hsym hall).SamePCD N''
      ((symmCleanedBoundaryEquiv N hsym hall).symm.trans eB'') :=
    (symmCleanedNetwork_samePCD N hsym hall).symm.trans hsame''
  obtain ⟨φ, hφ⟩ := networkIso_of_samePCD_isSymmCompliant (symmCleanedNetwork N hsym hall) N''
    (symmCleanedNetwork_isSymmCompliant N hsym hall) hc'' hsame'
  refine ⟨φ, ?_⟩
  rw [hφ, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]

private theorem readOff_iso_of_table_comap {V₁ V₃ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₃] [DecidableEq V₃] (N₁ : NetworkGraph V₁) (N₃ : NetworkGraph V₃)
    (eB : {b // b ∈ N₁.boundary} ≃ {b // b ∈ N₃.boundary})
    (R₁ : ReconTable {b // b ∈ N₁.boundary}) (R₃ : ReconTable {b // b ∈ N₃.boundary})
    (hEx₃ : IsExactTable N₃ R₃) (hno₃ : N₃.NoUnusedEdges) (hiso₃ : N₃.HasNoIsolatedInternal)
    (hcomap : ∀ u v a δ, (a, δ) ∈ R₁ u v ↔ (Sum.map eB id a, δ) ∈ R₃ (eB u) (eB v)) :
    ∃ (NR : NetworkGraph {a // a ∈ activeLabels R₁}) (φ : NetworkIso N₃ NR),
      NR.graph = readOffGraph R₁ ∧ NR.weight = readOffWeight R₁ ∧
      NR.boundary = readOffBoundary R₁ ∧
      (∀ b : {b // b ∈ N₁.boundary}, (φ.boundaryEquiv (eB b)).1.1 = Sum.inl b) := by
  obtain ⟨NR₃, φ₃, hG₃, hW₃, hB₃, _, hBnd₃⟩ := exact_readOff_iso N₃ R₃ hEx₃ hno₃ hiso₃
  let mapLbl : AlgLabel {b // b ∈ N₁.boundary} → AlgLabel {b // b ∈ N₃.boundary} := Sum.map eB id
  let invLbl : AlgLabel {b // b ∈ N₃.boundary} → AlgLabel {b // b ∈ N₁.boundary} :=
    Sum.map eB.symm id
  have hmap_inv : ∀ a, invLbl (mapLbl a) = a := fun a ↦ by cases a <;> simp [mapLbl, invLbl]
  have hinv_map : ∀ a', mapLbl (invLbl a') = a' := fun a' ↦ by cases a' <;> simp [mapLbl, invLbl]
  have hmap_inj : Function.Injective mapLbl :=
    fun a₁ a₂ h ↦ by simpa [hmap_inv] using congrArg invLbl h
  have hact_iff : ∀ a, a ∈ activeLabels R₁ ↔ mapLbl a ∈ activeLabels R₃ := fun a ↦ by
    simp only [mem_activeLabels_iff]; constructor
    · rintro (⟨b, rfl⟩ | ⟨u, v, δ, hm⟩)
      · exact Or.inl ⟨eB b, rfl⟩
      · exact Or.inr ⟨eB u, eB v, δ, (hcomap u v a δ).1 hm⟩
    · rintro (⟨b', hb'⟩ | ⟨u', v', δ, hm'⟩)
      · obtain ⟨b, rfl⟩ := eB.surjective b'; exact Or.inl ⟨b, hmap_inj hb'⟩
      · obtain ⟨u, rfl⟩ := eB.surjective u'; obtain ⟨v, rfl⟩ := eB.surjective v'
        exact Or.inr ⟨u, v, δ, (hcomap u v a δ).2 hm'⟩
  let eA : {a // a ∈ activeLabels R₁} ≃ {a // a ∈ activeLabels R₃} :=
    { toFun := fun a ↦ ⟨mapLbl a.1, (hact_iff a.1).1 a.2⟩
      invFun := fun a' ↦ ⟨invLbl a'.1, (hact_iff (invLbl a'.1)).2 (by rw [hinv_map]; exact a'.2)⟩
      left_inv := fun a ↦ Subtype.ext (hmap_inv a.1)
      right_inv := fun a' ↦ Subtype.ext (hinv_map a'.1) }
  have hsorted : ∀ u v : {b // b ∈ N₁.boundary},
      sortedEntries R₃ (eB u) (eB v) = (sortedEntries R₁ u v).map (fun e ↦ (mapLbl e.1, e.2)) := by
    intro u v
    have himg : (R₃ (eB u) (eB v)).image Prod.snd = (R₁ u v).image Prod.snd := by
      ext δ; simp only [Finset.mem_image, Prod.exists]; constructor
      · rintro ⟨a', w, hm', rfl⟩
        have hm'' : (mapLbl (invLbl a'), w) ∈ R₃ (eB u) (eB v) := by rw [hinv_map]; exact hm'
        exact ⟨invLbl a', w, (hcomap u v _ _).2 hm'', rfl⟩
      · rintro ⟨a, w, hm, rfl⟩; exact ⟨mapLbl a, w, (hcomap u v a _).1 hm, rfl⟩
    rw [sortedEntries_def, sortedEntries_def, himg, List.map_filterMap]
    congr 1; funext δ; split_ifs with h₁ h₂ h₂
    · simp only [Option.map_some, Option.some.injEq]
      exact Prod.ext (hEx₃.sound.dist_unique h₁.choose_spec ((hcomap u v _ _).1 h₂.choose_spec)) rfl
    · exact (h₂ ⟨invLbl h₁.choose, (hcomap u v _ _).2 (by
        change (mapLbl (invLbl h₁.choose), δ) ∈ _; rw [hinv_map]; exact h₁.choose_spec)⟩).elim
    · exact (h₁ ⟨mapLbl h₂.choose, (hcomap u v _ _).1 h₂.choose_spec⟩).elim
    · rfl
  have hrecon : ∀ u v : {b // b ∈ N₁.boundary},
      reconstructedPath R₃ (eB u) (eB v) = (reconstructedPath R₁ u v).map mapLbl := fun u v ↦ by
    simp only [reconstructedPath_def, hsorted u v, List.map_map]; rfl
  have hW_eq : ∀ a₁ a₂ : {a // a ∈ activeLabels R₁},
      readOffWeight R₁ a₁ a₂ = readOffWeight R₃ (eA a₁) (eA a₂) := by
    intro a₁ a₂; simp only [readOffWeight_def]
    split_ifs with h₁ h₃ h₃
    · let hs₁ := h₁.choose_spec.choose_spec.choose_spec.choose_spec
      let hs₃ := h₃.choose_spec.choose_spec.choose_spec.choose_spec
      have hs₁' : ((mapLbl a₁.1, h₁.choose_spec.choose_spec.choose),
          (mapLbl a₂.1, h₁.choose_spec.choose_spec.choose_spec.choose)) ∈
          pathArcs (sortedEntries R₃ (eB h₁.choose) (eB h₁.choose_spec.choose)) := by
        rw [hsorted h₁.choose h₁.choose_spec.choose, pathArcs_map]
        exact List.mem_map.2 ⟨_, hs₁, rfl⟩
      exact (exact_readOff_weight_eq_diff N₃ R₃ hEx₃ hs₁').symm.trans
        (exact_readOff_weight_eq_diff N₃ R₃ hEx₃ hs₃)
    · let hs₁ := h₁.choose_spec.choose_spec.choose_spec.choose_spec
      refine (h₃ ⟨eB h₁.choose, eB h₁.choose_spec.choose,
        h₁.choose_spec.choose_spec.choose, h₁.choose_spec.choose_spec.choose_spec.choose, ?_⟩).elim
      rw [hsorted h₁.choose h₁.choose_spec.choose, pathArcs_map]; exact List.mem_map.2 ⟨_, hs₁, rfl⟩
    · obtain ⟨u', v', δ₁, δ₂, hs₃'⟩ := h₃
      obtain ⟨u₁, rfl⟩ := eB.surjective u'; obtain ⟨v₁, rfl⟩ := eB.surjective v'
      rw [hsorted u₁ v₁, pathArcs_map, List.mem_map] at hs₃'
      obtain ⟨⟨p, q⟩, hpq, hpair⟩ := hs₃'
      have hp_eq : p = (a₁.1, δ₁) := Prod.ext
        (hmap_inj (Prod.mk.inj (Prod.mk.inj hpair).1).1) (Prod.mk.inj (Prod.mk.inj hpair).1).2
      have hq_eq : q = (a₂.1, δ₂) := Prod.ext
        (hmap_inj (Prod.mk.inj (Prod.mk.inj hpair).2).1) (Prod.mk.inj (Prod.mk.inj hpair).2).2
      rw [hp_eq, hq_eq] at hpq
      exact (h₁ ⟨u₁, v₁, δ₁, δ₂, hpq⟩).elim
    · rfl
  have hadj_iff : ∀ a₁ a₂ : {a // a ∈ activeLabels R₁},
      (readOffGraph R₁).Adj a₁ a₂ ↔ NR₃.graph.Adj (eA a₁) (eA a₂) := fun a₁ a₂ ↦ by
    rw [hG₃, readOffGraph_adj, readOffGraph_adj]; constructor
    · rintro ⟨u, v, he⟩; refine ⟨eB u, eB v, ?_⟩
      rw [hrecon u v, pathArcs_map]; exact List.mem_map.2 ⟨(a₁.1, a₂.1), he, rfl⟩
    · rintro ⟨u', v', he⟩
      obtain ⟨u, rfl⟩ := eB.surjective u'; obtain ⟨v, rfl⟩ := eB.surjective v'
      rw [hrecon u v, pathArcs_map, List.mem_map] at he
      obtain ⟨⟨x, y⟩, hxy, hpair⟩ := he
      refine ⟨u, v, ?_⟩
      rwa [← hmap_inj (Prod.mk.inj hpair).1, ← hmap_inj (Prod.mk.inj hpair).2]
  have hbnd_map : ∀ c : {a // a ∈ activeLabels R₁},
      c ∈ readOffBoundary R₁ → eA c ∈ NR₃.boundary := by
    intro c hc; obtain ⟨b, hb⟩ := (mem_readOffBoundary_iff R₁ c).1 hc
    rw [hB₃, mem_readOffBoundary_iff]
    exact ⟨eB b, by change mapLbl c.1 = Sum.inl (eB b); rw [hb]; rfl⟩
  let NR : NetworkGraph {a // a ∈ activeLabels R₁} :=
    { graph := readOffGraph R₁
      loopless := fun a h ↦ NR₃.loopless (eA a) ((hadj_iff a a).1 h)
      weight := readOffWeight R₁
      weight_pos := fun {_ _} h ↦ by
        rw [hW_eq, ← hW₃]; exact NR₃.weight_pos ((hadj_iff _ _).1 h)
      boundary := readOffBoundary R₁
      route := fun {c₁ c₂} hc₁ hc₂ hne ↦
        let w₃ := NR₃.route (hbnd_map c₁ hc₁) (hbnd_map c₂ hc₂) (fun h ↦ hne (eA.injective h))
        have hch : (w₃.vertices.map eA.symm).IsChain (readOffGraph R₁).Adj := by
          rw [isChain_iff_forall_mem_pathArcs]
          intro e he; rw [pathArcs_map, List.mem_map] at he
          obtain ⟨⟨x, y⟩, hxy, rfl⟩ := he
          exact (hadj_iff _ _).2 (by simpa [eA.apply_symm_apply] using NR₃.route_arcs_adj _ _ _ hxy)
        have hh : (w₃.vertices.map eA.symm).head? = some c₁ := by
          rw [List.head?_map, NR₃.route_vertices_head?, Option.map_some, eA.symm_apply_apply]
        have hgl : (w₃.vertices.map eA.symm).getLast? = some c₂ := by
          rw [List.getLast?_map, NR₃.route_vertices_getLast?, Option.map_some, eA.symm_apply_apply]
        (mkWalkOfList (readOffGraph R₁) (w₃.vertices.map eA.symm) hch hh hgl).1
      route_isPath := fun {c₁ c₂} hc₁ hc₂ hne ↦ by
        rw [TauCeti.ArrowWalk.isPath_def, (mkWalkOfList _ _ _ _ _).2]
        have hnd₃ : (NR₃.route (hbnd_map c₁ hc₁) (hbnd_map c₂ hc₂)
            (fun h ↦ hne (eA.injective h))).vertices.Nodup := by
          rw [← TauCeti.ArrowWalk.isPath_def]; exact NR₃.route_isPath _ _ _
        exact hnd₃.map eA.symm.injective
      route_no_internal_boundary := fun {c₁ c₂} hc₁ hc₂ hne x hx hxB ↦ by
        rw [(mkWalkOfList _ _ _ _ _).2, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨b, hb⟩ := (mem_readOffBoundary_iff R₁ (eA.symm y)).1 hxB
        have hyB : y ∈ NR₃.boundary := by
          rw [hB₃, mem_readOffBoundary_iff]
          have hml := congrArg mapLbl hb
          change mapLbl (invLbl y.1) = mapLbl (Sum.inl b) at hml
          rw [hinv_map] at hml; exact ⟨eB b, hml⟩
        rcases NR₃.route_no_internal_boundary _ _ _ hy hyB with rfl | rfl
        · exact Or.inl (eA.symm_apply_apply c₁)
        · exact Or.inr (eA.symm_apply_apply c₂)
      source_tree_consistent := fun {_ _ _} _ _ _ _ _ ↦ by
        rw [(mkWalkOfList _ _ _ _ _).2, (mkWalkOfList _ _ _ _ _).2]
        exact (NR₃.source_tree_consistent _ _ _ _ _).map eA.symm.injective
      receiver_tree_consistent := fun {_ _ _} _ _ _ _ _ ↦ by
        rw [(mkWalkOfList _ _ _ _ _).2, (mkWalkOfList _ _ _ _ _).2]
        exact (NR₃.receiver_tree_consistent _ _ _ _ _).map eA.symm.injective }
  let ψ : NetworkIso NR NR₃ :=
    { toEquiv := eA
      map_adj_iff := fun {_ _} ↦ (hadj_iff _ _).symm
      map_weight_eq := fun {_ _} _ ↦ by dsimp only [NR]; rw [hW₃]; exact (hW_eq _ _).symm
      mem_boundary_iff := fun a ↦ by
        rw [hB₃, mem_readOffBoundary_iff, mem_readOffBoundary_iff]; constructor
        · rintro ⟨b', hb'⟩; obtain ⟨b, rfl⟩ := eB.surjective b'
          exact ⟨b, hmap_inj hb'⟩
        · rintro ⟨b, hb⟩; exact ⟨eB b, by change mapLbl a.1 = Sum.inl (eB b); rw [hb]; rfl⟩
      map_route_vertices := fun {_ _} _ _ _ ↦ by
        dsimp only [NR]
        rw [(mkWalkOfList _ _ _ _ _).2, List.map_map]
        exact ((List.map_congr_left fun x _ ↦ eA.apply_symm_apply x).trans (List.map_id _)).symm }
  refine ⟨NR, φ₃.trans ψ.symm, rfl, rfl, rfl, fun b ↦ ?_⟩
  have h3 : (φ₃.toEquiv (eB b).1).1 = Sum.inl (eB b) := hBnd₃ (eB b)
  change invLbl (φ₃.toEquiv (eB b).1).1 = Sum.inl b
  rw [h3]; simp [invLbl]

/-- Algorithm 1 (`alg1Reconstruct N.toPCD true`) reconstructs a network graph isomorphic to the
symmetric cleaned compliant representative `symmCleanedNetwork N hsym hall`. -/
theorem alg1Reconstruct_symm_cleaned_iso (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) (hall : N.IsAllPairsTreeConsistent) :
    ∃ (NR : NetworkGraph {a // a ∈ activeLabels (alg1Reconstruct N.toPCD true)})
      (φ : NetworkIso (symmCleanedNetwork N hsym hall) NR),
      NR.graph = readOffGraph (alg1Reconstruct N.toPCD true) ∧
      NR.weight = readOffWeight (alg1Reconstruct N.toPCD true) ∧
      NR.boundary = readOffBoundary (alg1Reconstruct N.toPCD true) ∧
      (∀ b : {b // b ∈ N.boundary},
        (φ.boundaryEquiv (symmCleanedBoundaryEquiv N hsym hall b)).1.1 = Sum.inl b) := by
  let N₃ := symmCleanedNetwork N hsym hall
  let eB := symmCleanedBoundaryEquiv N hsym hall
  have hc₃ := symmCleanedNetwork_isSymmCompliant N hsym hall
  have hpcd : N.toPCD = N₃.toPCD.comap eB :=
    (samePCD_iff_toPCD_eq_comap N N₃ eB).1 (symmCleanedNetwork_samePCD N hsym hall)
  let zs₁ := (Finset.univ : Finset {b // b ∈ N.boundary}).toList
  let triples₁ := (Finset.univ : Finset ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} ×
    {b // b ∈ N.boundary})).toList
  have hzs₃ : ∀ z, z ∈ zs₁.map eB := fun z ↦
    List.mem_map.2 ⟨eB.symm z, Finset.mem_toList.2 (Finset.mem_univ _), eB.apply_symm_apply z⟩
  have htr₃ : ∀ t, t ∈ triples₁.map fun t ↦ (eB t.1, eB t.2.1, eB t.2.2) := fun ⟨a, b, c⟩ ↦
    List.mem_map.2 ⟨(eB.symm a, eB.symm b, eB.symm c),
      Finset.mem_toList.2 (Finset.mem_univ _), by simp⟩
  exact readOff_iso_of_table_comap N N₃ eB _ _ (alg1Run_symm_isExactTable N₃ hc₃ hzs₃ htr₃) hc₃.2.1
    (hc₃.1.hasNoIsolatedInternal_of_not_isSymmTrivialInternal hc₃.2.2.1)
    fun u v a δ ↦ by
      rw [alg1Reconstruct_def, hpcd]
      exact alg1Run_comap eB N₃.toPCD true zs₁ triples₁ u v a δ

/-- Algorithm 2 (`alg2Reconstruct N.toPCD`) reconstructs a network graph isomorphic to the symmetric
cleaned compliant representative `symmCleanedNetwork N hsym hall`. -/
theorem alg2Reconstruct_cleaned_iso (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) (hall : N.IsAllPairsTreeConsistent) :
    ∃ (NR : NetworkGraph {a // a ∈ activeLabels (alg2Reconstruct N.toPCD)})
      (φ : NetworkIso (symmCleanedNetwork N hsym hall) NR),
      NR.graph = readOffGraph (alg2Reconstruct N.toPCD) ∧
      NR.weight = readOffWeight (alg2Reconstruct N.toPCD) ∧
      NR.boundary = readOffBoundary (alg2Reconstruct N.toPCD) ∧
      (∀ b : {b // b ∈ N.boundary},
        (φ.boundaryEquiv (symmCleanedBoundaryEquiv N hsym hall b)).1.1 = Sum.inl b) := by
  let N₃ := symmCleanedNetwork N hsym hall
  let eB := symmCleanedBoundaryEquiv N hsym hall
  have hc₃ := symmCleanedNetwork_isSymmCompliant N hsym hall
  have hpcd : N.toPCD = N₃.toPCD.comap eB :=
    (samePCD_iff_toPCD_eq_comap N N₃ eB).1 (symmCleanedNetwork_samePCD N hsym hall)
  let zs₁ := (Finset.univ : Finset {b // b ∈ N.boundary}).toList
  let triples₁ := (Finset.univ : Finset ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} ×
    {b // b ∈ N.boundary})).toList
  have hzs₃ : ∀ z, z ∈ zs₁.map eB := fun z ↦
    List.mem_map.2 ⟨eB.symm z, Finset.mem_toList.2 (Finset.mem_univ _), eB.apply_symm_apply z⟩
  have htr₃ : ∀ t, t ∈ triples₁.map fun t ↦ (eB t.1, eB t.2.1, eB t.2.2) := fun ⟨a, b, c⟩ ↦
    List.mem_map.2 ⟨(eB.symm a, eB.symm b, eB.symm c),
      Finset.mem_toList.2 (Finset.mem_univ _), by simp⟩
  exact readOff_iso_of_table_comap N N₃ eB _ _ (alg2Run_isExactTable N₃ hc₃ hzs₃ htr₃) hc₃.2.1
    (hc₃.1.hasNoIsolatedInternal_of_not_isSymmTrivialInternal hc₃.2.2.1)
    fun u v a δ ↦ by
      rw [alg2Reconstruct_def, hpcd]
      exact alg2Run_comap eB N₃.toPCD zs₁ triples₁ u v a δ

end SymmMainTheoremCleaning

section InternalDegreeBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every internal vertex of a compliant network graph has total directed degree at least `3`
(so no internal vertex has total directed degree `2`). -/
theorem internal_three_le_totalDegree_of_isCompliant {N : NetworkGraph V} (hc : N.IsCompliant)
    {x : V} (hx : x ∈ N.internalVertices) : 3 ≤ N.graph.inDegree x + N.graph.outDegree x := by
  have hin : 1 ≤ N.graph.inDegree x := hc.1.one_le_inDegree_of_internal hc.2.1 hx
  have hout : 1 ≤ N.graph.outDegree x := hc.1.one_le_outDegree_of_internal hc.2.1 hx
  by_contra! hlt
  have h1 : N.graph.inDegree x = 1 := by omega
  have h2 : N.graph.outDegree x = 1 := by omega
  exact hc.2.2.1 x hx ⟨hx, h1, h2⟩

/-- Every internal vertex of a symmetric-compliant network graph has out-degree (and in-degree) at
least `3` (so no internal vertex has undirected degree `2`). -/
theorem internal_three_le_outDegree_of_isSymmCompliant {N : NetworkGraph V}
    (hc : N.IsSymmCompliant) {x : V} (hx : x ∈ N.internalVertices) : 3 ≤ N.graph.outDegree x := by
  have hgt : ¬ N.graph.outDegree x ≤ 2 :=
    mt (hc.1.isSymmTrivialInternal_iff_outDegree_le_two hx).2 (hc.2.2.1 x hx)
  omega

end InternalDegreeBounds

end Papers.arxiv_1804_04574
