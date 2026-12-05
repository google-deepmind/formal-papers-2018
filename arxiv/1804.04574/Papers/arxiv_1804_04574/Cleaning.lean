module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Berkolaiko, Nick Duffield, Mahmood Ettehad, and Kyriakos Manousakis,
"Graph Reconstruction from Path Correlation Data", arXiv:1804.04574v2,
https://arxiv.org/abs/1804.04574 (DOI 10.1088/1361-6420/aae798). Original paper copyright (c) 2018
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1804_04574.TrivialSuppression
public import Papers.arxiv_1804_04574.Reconstruction
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

/-!
# Cleaned Network Compliance and Full Non-Symmetric Main Theorem

This module proves that `cleanedNetwork N hall` has no trivial internal vertices, is compliant,
and preserves the Path Correlation Data of `N`, and combines these with
`networkIso_of_samePCD_isCompliant` to obtain the full Main Theorem (existence and uniqueness of
a compliant representative) and exact reconstruction via `alg1Reconstruct N.toPCD false`.

## Main declarations

- **Cleaned network non-triviality, compliance, and PCD preservation**:
  `cleanedNetwork_not_isTrivialInternal`, `cleanedNetwork_isCompliant`, `cleanedNetwork_samePCD`.
- **Main Theorem (existence, uniqueness, and algorithmic reconstruction)**:
  `exists_compliant_samePCD`, `exists_unique_compliant_of_isAllPairsTreeConsistent`,
  `alg1Reconstruct_cleaned_iso`.

## Source correspondence

- `section2.tex` (`arXiv:1804.04574v2`):
  - Theorem 2.1 (general existence and uniqueness statement):
    `exists_compliant_samePCD`, `exists_unique_compliant_of_isAllPairsTreeConsistent`.
- `section3.tex`:
  - Proof of Theorem 2.1: reconstruction of a non-compliant graph (`cleanedNetwork_samePCD`,
    `cleanedNetwork_isCompliant`, `alg1Reconstruct_cleaned_iso`).

## Formalization notes

In `section2.tex` (Section 2.1, Definition 1 & Theorem 2.1), the cleaning existence proof uses
all-pairs tree consistency (`NetworkGraph.IsAllPairsTreeConsistent`) when projecting paths from the
split network back to the unsplit graph during trivial-vertex suppression; hence the existence
theorem assumes `N.IsAllPairsTreeConsistent`, whereas uniqueness applies to any compliant
`NetworkGraph` under shared-endpoint tree consistency. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1804_04574

universe u

section TrivialSuppressionProofs

variable {V : Type u} [Fintype V] [DecidableEq V]

private lemma exists_first_keep_split (N : NetworkGraph V) :
    ∀ (l : List (SplitVertex (removeUnused N))) (hne : l ≠ []),
      cleanKeep N (l.getLast hne) = true →
      ∃ (w' : CleanVertex N) (m' s' : List (SplitVertex (removeUnused N))),
        l = m' ++ w'.1 :: s' ∧ ∀ x ∈ m', cleanKeep N x = false
  | [], h, _ => (h rfl).elim
  | a :: rest, _, ha => by
    by_cases hka : cleanKeep N a = true
    · exact ⟨⟨a, hka⟩, [], rest, rfl, by simp⟩
    · have hfa : cleanKeep N a = false := by cases hka' : cleanKeep N a <;> simp_all
      have hne_r : rest ≠ [] := by
        rintro rfl; simp only [List.getLast_singleton] at ha; rw [ha] at hfa; cases hfa
      have ha' : cleanKeep N (rest.getLast hne_r) = true := by
        simpa [List.getLast_cons hne_r] using ha
      obtain ⟨w', m', s', hrest, hm'⟩ := exists_first_keep_split N rest hne_r ha'
      refine ⟨w', a :: m', s', by simp [hrest], fun x hx ↦ ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact hfa
      · exact hm' x hx'

private lemma exists_last_keep_split (N : NetworkGraph V) :
    ∀ (l : List (SplitVertex (removeUnused N))) (hne : l ≠ []),
      cleanKeep N (l.head hne) = true →
      ∃ (u' : CleanVertex N) (p' m' : List (SplitVertex (removeUnused N))),
        l = p' ++ u'.1 :: m' ∧ ∀ x ∈ m', cleanKeep N x = false := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro h _; exact (h rfl).elim
  | append_singleton xs b ih =>
    intro _ hh
    by_cases hkb : cleanKeep N b = true
    · exact ⟨⟨b, hkb⟩, xs, [], rfl, by simp⟩
    · have hfb : cleanKeep N b = false := by cases hkb' : cleanKeep N b <;> simp_all
      have hne_xs : xs ≠ [] := by
        rintro rfl
        simp only [List.nil_append, List.head_singleton] at hh; rw [hh] at hfb; cases hfb
      have hh' : cleanKeep N (xs.head hne_xs) = true := by
        simpa [List.head_append_of_ne_nil hne_xs] using hh
      obtain ⟨u', p', m', hxs, hm'⟩ := ih hne_xs hh'
      refine ⟨u', p', m' ++ [b], by simp [hxs, List.append_assoc], fun x hx ↦ ?_⟩
      rcases List.mem_append.1 hx with hx' | hx'
      · exact hm' x hx'
      · rw [List.mem_singleton.1 hx']; exact hfb

private lemma split_arc_extract_source {N : NetworkGraph V} {xz : UsedVertex N}
    {d₀ : {b // b ∈ N.boundary}} {z y₁ y₂ : SplitVertex (removeUnused N)}
    (hxz_nb : xz ∉ (removeUnused N).boundary)
    (hd₀S : (removeUnusedBoundaryEquiv N d₀).1 ∈ (removeUnused N).sourcesOf xz)
    (hxz_eq : splitInternal ⟨xz, (removeUnused N).mem_internalVertices_iff.2 hxz_nb⟩
      (Quotient.mk (sourceSetoid (removeUnused N) xz)
        ⟨(removeUnusedBoundaryEquiv N d₀).1, hd₀S⟩) = z)
    (hz_on : y₁ = z ∨ y₂ = z)
    {b₁ b₂ : V} {hb₁ : b₁ ∈ N.boundary} {hb₂ : b₂ ∈ N.boundary} {hcne : b₁ ≠ b₂}
    (harc' : (y₁, y₂) ∈ pathArcs (splitRouteN N hb₁ hb₂ hcne)) :
    sourceRel (removeUnused N) xz (removeUnusedBoundaryEquiv N d₀).1
      (removeUnusedBoundaryEquiv N ⟨b₁, hb₁⟩).1 := by
  let N₁ := removeUnused N
  obtain ⟨p, s, hl⟩ := mem_pathArcs_iff_exists_append.1 harc'
  have hz_mem : z ∈ splitRouteN N hb₁ hb₂ hcne := by
    rcases hz_on with rfl | rfl <;> exact hl ▸ by simp
  rw [splitRouteN_def, splitRouteList_def, List.mem_map] at hz_mem
  obtain ⟨x', hx'_mem, hx'_eq⟩ := hz_mem
  have hx'_x : x' = xz := by
    have hp := congrArg (splitProj N₁) hx'_eq
    rw [splitProj_splitLiftVertex_of_mem _ _ _ hx'_mem, ← hxz_eq] at hp; exact hp
  subst hx'_x
  rw [splitLiftVertex_of_mem_route _ _ _ hx'_mem hxz_nb, ← hxz_eq] at hx'_eq
  have hq_eq := eq_of_heq (Sigma.ext_iff.1 (Sum.inr.inj hx'_eq)).2
  exact sourceSetoid_r.1 (Quotient.exact hq_eq.symm)

private lemma sourceRel_transfer_of_forall_mem {N : NetworkGraph V}
    (N₁ : NetworkGraph (UsedVertex N)) {x t d e₀ : UsedVertex N}
    (hall_mem : ∀ e e', ∀ (he : e ∈ N₁.boundary) (he' : e' ∈ N₁.boundary) (hee' : e ≠ e'),
      x ∈ (N₁.route he he' hee').vertices → sourceRel N₁ x d e →
      t ∈ (N₁.route he he' hee').vertices)
    (hrel : sourceRel N₁ x d e₀) : sourceRel N₁ t d e₀ := by
  induction hrel with
  | refl => exact sourceRel_refl N₁ t d
  | @tail a b hda hab ih =>
    obtain ⟨v', ha', hb'⟩ := sourceStep_iff.1 hab
    obtain ⟨haB, hv'B, hav', hxa⟩ := mem_routeVertices_iff.1 ha'
    obtain ⟨hbB, _, hbv', hxb⟩ := mem_routeVertices_iff.1 hb'
    have hta := hall_mem a v' haB hv'B hav' hxa hda
    have htb := hall_mem b v' hbB hv'B hbv' hxb (Relation.ReflTransGen.tail hda hab)
    exact Relation.ReflTransGen.tail ih (sourceStep_iff.2 ⟨v',
      mem_routeVertices_iff.2 ⟨haB, hv'B, hav', hta⟩,
      mem_routeVertices_iff.2 ⟨hbB, hv'B, hbv', htb⟩⟩)

private lemma splitVertex_eq_of_proj_sourceRel {N : NetworkGraph V}
    (N₁ : NetworkGraph (UsedVertex N))
    {b₁ b₁' b₂ b₂' : UsedVertex N} (hb₁ : b₁ ∈ N₁.boundary) (hb₁' : b₁' ∈ N₁.boundary)
    (hb₂ : b₂ ∈ N₁.boundary) (hb₂' : b₂' ∈ N₁.boundary) (hne₁ : b₁ ≠ b₁') (hne₂ : b₂ ≠ b₂')
    {y₁ y₂ : SplitVertex N₁}
    (hy₁ : y₁ ∈ splitRouteList N₁ hb₁ hb₁' hne₁)
    (hy₂ : y₂ ∈ splitRouteList N₁ hb₂ hb₂' hne₂)
    (hproj : splitProj N₁ y₁ = splitProj N₁ y₂)
    (hrel : sourceRel N₁ (splitProj N₁ y₁) b₁ b₂) : y₁ = y₂ := by
  rw [splitRouteList_def, List.mem_map] at hy₁ hy₂
  obtain ⟨v₁, hv₁, rfl⟩ := hy₁; obtain ⟨v₂, hv₂, rfl⟩ := hy₂
  have hv_eq : v₁ = v₂ :=
    (splitProj_splitLiftVertex_of_mem _ _ _ hv₁).symm.trans
      (hproj.trans (splitProj_splitLiftVertex_of_mem _ _ _ hv₂))
  subst hv_eq
  by_cases hvB : v₁ ∈ N₁.boundary
  · rw [splitLiftVertex_mem_boundary hb₁ hvB, splitLiftVertex_mem_boundary hb₂ hvB]
  · rw [splitLiftVertex_of_mem_route hb₁ hb₁' hne₁ hv₁ hvB,
      splitLiftVertex_of_mem_route hb₂ hb₂' hne₂ hv₂ hvB]
    have hrel' : sourceRel N₁ v₁ b₁ b₂ := by
      rwa [splitProj_splitLiftVertex_of_mem hb₁ hb₁' hne₁ hv₁] at hrel
    exact congrArg (splitInternal _) (Quotient.sound (sourceSetoid_r.2 hrel'))

/-- Every internal vertex of `cleanedNetwork N hall` is non-trivial (`inDegree ≥ 2` or
`outDegree ≥ 2`). -/
theorem cleanedNetwork_not_isTrivialInternal (N : NetworkGraph V)
    (hall : N.IsAllPairsTreeConsistent) :
    ∀ z ∈ (cleanedNetwork N hall).internalVertices,
      ¬ (cleanedNetwork N hall).IsTrivialInternal z := by
  intro z hz htriv
  let N₁ := removeUnused N
  let N₂ := splitNetwork N₁
  let N₃ := cleanedNetwork N hall
  have hz₂_int : z.1 ∈ N₂.internalVertices := by
    rw [N₂.mem_internalVertices_iff]; intro hb
    obtain ⟨b, hb_eq⟩ := (mem_splitNetwork_boundary_iff N₁ z.1).1 hb
    obtain ⟨b₀, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective b
    exact (N₃.mem_internalVertices_iff.1 hz)
      ((mem_cleanedNetwork_boundary_iff N hall z).2 ⟨b₀, Subtype.ext hb_eq⟩)
  have hz₂ : ¬ N₂.IsTrivialInternal z.1 := by
    rcases (cleanKeep_eq_true_iff N z.1).1 z.2 with hb | hnt
    · exact absurd hb (N₂.mem_internalVertices_iff.1 hz₂_int)
    · exact hnt
  have hdeg2 : 2 ≤ N₂.graph.inDegree z.1 ∨ 2 ≤ N₂.graph.outDegree z.1 := by
    have hin1 : 1 ≤ N₂.graph.inDegree z.1 :=
      (splitNetwork_noUnusedEdges N₁).one_le_inDegree_of_internal
        (splitNetwork_hasNoIsolatedInternal N₁) hz₂_int
    have hout1 : 1 ≤ N₂.graph.outDegree z.1 :=
      (splitNetwork_noUnusedEdges N₁).one_le_outDegree_of_internal
        (splitNetwork_hasNoIsolatedInternal N₁) hz₂_int
    by_cases hin : N₂.graph.inDegree z.1 = 1
    · have hout : N₂.graph.outDegree z.1 ≠ 1 := fun ho ↦
        hz₂ ((N₂.isTrivialInternal_def z.1).mpr ⟨hz₂_int, hin, ho⟩)
      right; omega
    · left; omega
  obtain ⟨b₀, b₀', hb₀, hb₀', hne₀, hz_r₀⟩ :=
    N₂.exists_mem_route_of_internal (splitNetwork_noUnusedEdges N₁)
      (splitNetwork_hasNoIsolatedInternal N₁) hz₂_int
  obtain ⟨c₀, hc₀⟩ := (mem_splitNetwork_boundary_iff N₁ b₀).1 hb₀
  obtain ⟨c₀', hc₀'⟩ := (mem_splitNetwork_boundary_iff N₁ b₀').1 hb₀'
  obtain ⟨d₀, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective c₀
  obtain ⟨d₀', rfl⟩ := (removeUnusedBoundaryEquiv N).surjective c₀'
  have hdne₀ : d₀ ≠ d₀' := fun h ↦ hne₀
    (hc₀.trans (congrArg (splitBoundary ∘ removeUnusedBoundaryEquiv N) h |>.trans hc₀'.symm))
  have hdne₀' : removeUnusedBoundaryEquiv N d₀ ≠ removeUnusedBoundaryEquiv N d₀' :=
    fun h ↦ hdne₀ ((removeUnusedBoundaryEquiv N).injective h)
  have hz_sr₀ : z.1 ∈ splitRouteN N d₀.2 d₀'.2 (Subtype.coe_ne_coe.2 hdne₀) := by
    have hrc : (N₂.route hb₀ hb₀' hne₀).vertices =
        ((splitNetwork N₁).route
          (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N d₀)).2
          (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N d₀')).2
          (fun h ↦ hdne₀' ((splitBoundaryEquiv N₁).injective (Subtype.ext h)))).vertices :=
      N₂.route_vertices_congr hc₀ hc₀' hb₀ hb₀' hne₀
        (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N d₀)).2
        (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N d₀')).2
        (fun h ↦ hdne₀' ((splitBoundaryEquiv N₁).injective (Subtype.ext h)))
    rw [hrc, splitNetwork_route_vertices N₁ hdne₀'] at hz_r₀
    exact hz_r₀
  obtain ⟨xz, hxz_mem, hxz_eq⟩ :=
    List.mem_map.1 (by rwa [splitRouteN_def, splitRouteList_def] at hz_sr₀)
  have hxz_nb : xz ∉ N₁.boundary := fun hb ↦
    (N₂.mem_internalVertices_iff.1 hz₂_int) ((mem_splitNetwork_boundary_iff N₁ z.1).2
      ⟨⟨xz, hb⟩, hxz_eq.symm.trans
        (splitLiftVertex_mem_boundary (removeUnusedBoundaryEquiv N d₀).2 hb)⟩)
  have hd₀S : (removeUnusedBoundaryEquiv N d₀).1 ∈ N₁.sourcesOf xz :=
    N₁.mem_sourcesOf_iff.2 ⟨(removeUnusedBoundaryEquiv N d₀).2,
      (removeUnusedBoundaryEquiv N d₀').1, (removeUnusedBoundaryEquiv N d₀').2,
      fun h ↦ hdne₀ ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h)), hxz_mem⟩
  rw [splitLiftVertex_of_mem_route _ _ _ hxz_mem hxz_nb] at hxz_eq
  rcases hdeg2 with hin2 | hout2
  · have hin3_le : N₃.graph.inDegree z ≤ 1 :=
      Nat.le_of_eq (by rw [N₃.isTrivialInternal_def] at htriv; exact htriv.2.1)
    have hin3_ge : 1 ≤ N₃.graph.inDegree z :=
      (cleanedNetwork_noUnusedEdges N hall).one_le_inDegree_of_internal
        (cleanedNetwork_hasNoIsolatedInternal N hall) hz
    obtain ⟨u₀, hu₀⟩ := N₃.graph.inDegree_pos_iff.1 (by omega : 0 < N₃.graph.inDegree z)
    have hu₀_uniq : ∀ u, N₃.graph.Adj u z → u = u₀ := fun u hu ↦ by
      by_contra hne_u
      have h2 := Set.ncard_le_ncard (s := {u, u₀}) (t := N₃.graph.inNeighborSet z)
        (fun w hw ↦ by rcases hw with rfl | rfl <;> assumption) (Set.toFinite _)
      rw [Set.ncard_pair hne_u, ← Digraph.inDegree_def] at h2; omega
    obtain ⟨bu₀, bu₀', hbu₀, hbu₀', hneu₀, pre₀, m₀, suf₀, hl₀, _⟩ := cleanAdj_exists_segment hu₀
    let t := splitProj N₁ ((u₀.1 :: m₀).getLast (List.cons_ne_nil _ _))
    have hall_pred : ∀ (c₁ c₂ : V) (hc₁ : c₁ ∈ N.boundary) (hc₂ : c₂ ∈ N.boundary)
        (hcne : c₁ ≠ c₂) (p s : List (SplitVertex N₁)) (y : SplitVertex N₁),
        splitRouteN N hc₁ hc₂ hcne = p ++ y :: z.1 :: s → splitProj N₁ y = t := by
      intro c₁ c₂ hc₁ hc₂ hcne p s y hl_y
      have hp_ne : p ++ [y] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hkeep_head : cleanKeep N ((p ++ [y]).head hp_ne) = true := by
        have hh : (p ++ [y]).head? = some (cleanBoundary N ⟨c₁, hc₁⟩).1 := by
          have hg := splitRouteList_head? N₁ (removeUnusedBoundaryEquiv N ⟨c₁, hc₁⟩).2
            (removeUnusedBoundaryEquiv N ⟨c₂, hc₂⟩).2
            (fun h ↦ hcne (congrArg Subtype.val
              ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h))))
          change (splitRouteN N hc₁ hc₂ hcne).head? = _ at hg
          rw [hl_y, show p ++ y :: z.1 :: s = (p ++ [y]) ++ z.1 :: s by simp [List.append_assoc],
            List.head?_append_of_ne_nil _ hp_ne] at hg; exact hg
        rw [List.head?_eq_some_head hp_ne, Option.some.injEq] at hh
        exact hh ▸ (cleanBoundary N ⟨c₁, hc₁⟩).2
      obtain ⟨u', p', m', hpy, hm'⟩ := exists_last_keep_split N (p ++ [y]) hp_ne hkeep_head
      have hl_y' : splitRouteN N hc₁ hc₂ hcne = p' ++ u'.1 :: m' ++ z.1 :: s := by
        rw [hl_y, show p ++ y :: z.1 :: s = (p ++ [y]) ++ z.1 :: s by simp [List.append_assoc], hpy]
      have hu'_eq : u' = u₀ := hu₀_uniq u' (cleanAdj_of_split_segment hl_y' hm')
      rw [hu'_eq] at hl_y' hpy
      have hm_eq := clean_segment_proj_unique hall hl₀ hl_y'
      have hlast_y : (u₀.1 :: m').getLast (List.cons_ne_nil _ _) = y := by
        have h1 : (p' ++ u₀.1 :: m').getLast? = some y := by rw [← hpy, List.getLast?_concat]
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at h1
        exact h1
      have hmap_last : ((u₀.1 :: m₀).map (splitProj N₁)).getLast? =
          ((u₀.1 :: m').map (splitProj N₁)).getLast? := by
        simp only [List.map_cons]; exact congrArg (fun l ↦ (splitProj N₁ u₀.1 :: l).getLast?) hm_eq
      rw [List.getLast?_eq_some_getLast (by simp), List.getLast?_eq_some_getLast (by simp),
        Option.some.injEq, List.getLast_map, List.getLast_map, hlast_y] at hmap_last
      exact hmap_last.symm
    obtain ⟨y₁, hy₁_adj, y₂, hy₂_adj, hy_ne⟩ :
        ∃ y₁, N₂.graph.Adj y₁ z.1 ∧ ∃ y₂, N₂.graph.Adj y₂ z.1 ∧ y₁ ≠ y₂ := by
      by_contra! h
      rcases N₂.graph.inDegree_pos_iff.1 (by omega : 0 < N₂.graph.inDegree z.1) with ⟨y₁, hy₁⟩
      have hle := Set.ncard_le_ncard (s := N₂.graph.inNeighborSet z.1) (t := {y₁})
        (fun y hy ↦ h y hy y₁ hy₁) (Set.toFinite _)
      rw [Set.ncard_singleton, ← Digraph.inDegree_def] at hle; omega
    have extract_in : ∀ y, N₂.graph.Adj y z.1 →
        ∃ (c₁ c₂ : V) (hc₁ : c₁ ∈ N.boundary) (hc₂ : c₂ ∈ N.boundary) (hcne : c₁ ≠ c₂),
          y ∈ splitRouteN N hc₁ hc₂ hcne ∧ splitProj N₁ y = t ∧
          sourceRel N₁ xz (removeUnusedBoundaryEquiv N d₀).1
            (removeUnusedBoundaryEquiv N ⟨c₁, hc₁⟩).1 := by
      intro y hy
      obtain ⟨u₁, u₂, hu₁, hu₂, hne, harc⟩ := splitNetwork_noUnusedEdges N₁ y z.1 hy
      obtain ⟨b₁, hb₁⟩ := (mem_splitNetwork_boundary_iff N₁ u₁).1 hu₁
      obtain ⟨b₂, hb₂⟩ := (mem_splitNetwork_boundary_iff N₁ u₂).1 hu₂
      obtain ⟨c₁, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective b₁
      obtain ⟨c₂, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective b₂
      have hcne : c₁ ≠ c₂ := fun h ↦ hne
        (hb₁.trans (congrArg (splitBoundary ∘ removeUnusedBoundaryEquiv N) h |>.trans hb₂.symm))
      have hcne' : removeUnusedBoundaryEquiv N c₁ ≠ removeUnusedBoundaryEquiv N c₂ :=
        fun h ↦ hcne ((removeUnusedBoundaryEquiv N).injective h)
      have hrc : (N₂.route hu₁ hu₂ hne).vertices =
          ((splitNetwork N₁).route
            (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N c₁)).2
            (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N c₂)).2
            (fun h ↦ hcne' ((splitBoundaryEquiv N₁).injective (Subtype.ext h)))).vertices :=
        N₂.route_vertices_congr hb₁ hb₂ hu₁ hu₂ hne
          (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N c₁)).2
          (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N c₂)).2
          (fun h ↦ hcne' ((splitBoundaryEquiv N₁).injective (Subtype.ext h)))
      rw [hrc, splitNetwork_route_vertices N₁ hcne'] at harc
      change (y, z.1) ∈ pathArcs (splitRouteN N c₁.2 c₂.2 (Subtype.coe_ne_coe.2 hcne)) at harc
      obtain ⟨p, s, hl⟩ := mem_pathArcs_iff_exists_append.1 harc
      exact ⟨c₁.1, c₂.1, c₁.2, c₂.2, Subtype.coe_ne_coe.2 hcne, hl ▸ by simp,
        hall_pred c₁.1 c₂.1 c₁.2 c₂.2 (Subtype.coe_ne_coe.2 hcne) p s y hl,
        split_arc_extract_source hxz_nb hd₀S hxz_eq (Or.inr rfl) harc⟩
    obtain ⟨c₁, c₁', hc₁, hc₁', hcne₁, hy₁_mem, hproj₁, hrel₁⟩ := extract_in y₁ hy₁_adj
    obtain ⟨c₂, c₂', hc₂, hc₂', hcne₂, hy₂_mem, hproj₂, hrel₂⟩ := extract_in y₂ hy₂_adj
    have hrel_t : sourceRel N₁ t (removeUnusedBoundaryEquiv N ⟨c₁, hc₁⟩).1
        (removeUnusedBoundaryEquiv N ⟨c₂, hc₂⟩).1 := by
      refine sourceRel_transfer_of_forall_mem N₁ (x := xz) ?_
        (sourceRel_trans (sourceRel_symm hrel₁) hrel₂)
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
      have hz_in : z.1 ∈ splitRouteN N a.2 a'.2 (Subtype.coe_ne_coe.2 hane) := by
        rw [splitRouteN_def, splitRouteList_def, List.mem_map]
        refine ⟨xz, hxe_a, ?_⟩
        rw [splitLiftVertex_of_mem_route _ _ _ hxe_a hxz_nb, ← hxz_eq]
        exact congrArg (splitInternal ⟨xz, N₁.mem_internalVertices_iff.2 hxz_nb⟩)
          (Quotient.sound (sourceSetoid_r.2
            (sourceRel_trans (sourceRel_symm (by rw [← he_eq]; exact hrel_e))
              (sourceRel_symm hrel₁))))
      obtain ⟨p, s, hl⟩ := List.append_of_mem hz_in
      have hp_ne : p ≠ [] := by
        rintro rfl; have hh := splitRouteList_head? N₁
          (removeUnusedBoundaryEquiv N ⟨a.1, a.2⟩).2
          (removeUnusedBoundaryEquiv N ⟨a'.1, a'.2⟩).2
          (fun h ↦ (Subtype.coe_ne_coe.2 hane)
            (congrArg Subtype.val ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h))))
        change (splitRouteN N a.2 a'.2 (Subtype.coe_ne_coe.2 hane)).head? = _ at hh
        rw [hl] at hh; simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh
        rw [hh] at hxz_eq; cases hxz_eq
      have hl' : splitRouteN N a.2 a'.2 (Subtype.coe_ne_coe.2 hane) =
          p.dropLast ++ p.getLast hp_ne :: z.1 :: s := by
        rw [hl]; conv_lhs => rw [(List.dropLast_append_getLast hp_ne).symm,
          List.append_assoc, List.singleton_append]
      have hpt := hall_pred a.1 a'.1 a.2 a'.2 (Subtype.coe_ne_coe.2 hane) p.dropLast s _ hl'
      have hmem_a : t ∈ (N₁.route (removeUnusedBoundaryEquiv N a).2
          (removeUnusedBoundaryEquiv N a').2 (Subtype.coe_ne_coe.2 hane')).vertices := by
        rw [← hpt, ← splitRouteList_map_proj N₁ _ _ (Subtype.coe_ne_coe.2 hane')]
        exact List.mem_map.2 ⟨p.getLast hp_ne, by
          have hl'' : splitRouteList N₁ (removeUnusedBoundaryEquiv N ⟨a.1, a.2⟩).2
              (removeUnusedBoundaryEquiv N ⟨a'.1, a'.2⟩).2 _ =
              p.dropLast ++ p.getLast hp_ne :: z.1 :: s :=
            (splitRouteN_def N a.2 a'.2 _).symm.trans hl'
          rw [hl'']; simp, rfl⟩
      exact N₁.route_vertices_congr he_eq.symm he'_eq.symm _ _ _ he he' hee' ▸ hmem_a
    exact hy_ne (splitVertex_eq_of_proj_sourceRel N₁ _ _ _ _ _ _ hy₁_mem hy₂_mem
      (hproj₁.trans hproj₂.symm) (hproj₁ ▸ hrel_t))
  · have hout3_le : N₃.graph.outDegree z ≤ 1 :=
      Nat.le_of_eq (by rw [N₃.isTrivialInternal_def] at htriv; exact htriv.2.2)
    have hout3_ge : 1 ≤ N₃.graph.outDegree z :=
      (cleanedNetwork_noUnusedEdges N hall).one_le_outDegree_of_internal
        (cleanedNetwork_hasNoIsolatedInternal N hall) hz
    obtain ⟨w₀, hw₀⟩ := N₃.graph.outDegree_pos_iff.1 (by omega : 0 < N₃.graph.outDegree z)
    have hw₀_uniq : ∀ w, N₃.graph.Adj z w → w = w₀ := fun w hw ↦ by
      by_contra hne_w
      have h2 := Set.ncard_le_ncard (s := {w, w₀}) (t := N₃.graph.outNeighborSet z)
        (fun u hu ↦ by rcases hu with rfl | rfl <;> assumption) (Set.toFinite _)
      rw [Set.ncard_pair hne_w, ← Digraph.outDegree_def] at h2; omega
    obtain ⟨bw₀, bw₀', hbw₀, hbw₀', hnew₀, pre₀, m₀, suf₀, hl₀, _⟩ := cleanAdj_exists_segment hw₀
    let t := splitProj N₁
      ((m₀ ++ [w₀.1]).head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)))
    have hall_succ : ∀ (c₁ c₂ : V) (hc₁ : c₁ ∈ N.boundary) (hc₂ : c₂ ∈ N.boundary)
        (hcne : c₁ ≠ c₂) (p s : List (SplitVertex N₁)) (w : SplitVertex N₁),
        splitRouteN N hc₁ hc₂ hcne = p ++ z.1 :: w :: s → splitProj N₁ w = t := by
      intro c₁ c₂ hc₁ hc₂ hcne p s w hl_w
      have hs_ne : w :: s ≠ [] := List.cons_ne_nil _ _
      have hkeep_last : cleanKeep N ((w :: s).getLast hs_ne) = true := by
        have hgl : (w :: s).getLast? = some (cleanBoundary N ⟨c₂, hc₂⟩).1 := by
          have hg := splitRouteList_getLast? N₁ (removeUnusedBoundaryEquiv N ⟨c₁, hc₁⟩).2
            (removeUnusedBoundaryEquiv N ⟨c₂, hc₂⟩).2
            (fun h ↦ hcne (congrArg Subtype.val
              ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h))))
          change (splitRouteN N hc₁ hc₂ hcne).getLast? = _ at hg
          rw [hl_w, show p ++ z.1 :: w :: s = (p ++ [z.1]) ++ (w :: s) by simp [List.append_assoc],
            List.getLast?_append_of_ne_nil _ hs_ne] at hg; exact hg
        rw [List.getLast?_eq_some_getLast hs_ne, Option.some.injEq] at hgl
        exact hgl ▸ (cleanBoundary N ⟨c₂, hc₂⟩).2
      obtain ⟨w', m', s', hws, hm'⟩ := exists_first_keep_split N (w :: s) hs_ne hkeep_last
      have hl_w' : splitRouteN N hc₁ hc₂ hcne = p ++ z.1 :: m' ++ w'.1 :: s' := by
        rw [hl_w, hws]; simp [List.append_assoc]
      have hw'_eq : w' = w₀ := hw₀_uniq w' (cleanAdj_of_split_segment hl_w' hm')
      rw [hw'_eq] at hl_w' hws
      have hm_eq := clean_segment_proj_unique hall hl₀ hl_w'
      have hhead_w : (m' ++ [w₀.1]).head
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = w := by
        have h1 : (m' ++ w₀.1 :: s').head? = some w := by rw [← hws]; rfl
        rw [show m' ++ w₀.1 :: s' = (m' ++ [w₀.1]) ++ s' by simp [List.append_assoc],
          List.head?_append_of_ne_nil _
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
          List.head?_eq_some_head _, Option.some.injEq] at h1
        exact h1
      have hmap_head : ((m₀ ++ [w₀.1]).map (splitProj N₁)).head? =
          ((m' ++ [w₀.1]).map (splitProj N₁)).head? := by
        simp only [List.map_append]; exact congrArg (fun l ↦ (l ++ [splitProj N₁ w₀.1]).head?) hm_eq
      rw [List.head?_eq_some_head (by simp), List.head?_eq_some_head (by simp),
        Option.some.injEq, List.head_map, List.head_map, hhead_w] at hmap_head
      exact hmap_head.symm
    obtain ⟨w₁, hw₁_adj, w₂, hw₂_adj, hw_ne⟩ :
        ∃ w₁, N₂.graph.Adj z.1 w₁ ∧ ∃ w₂, N₂.graph.Adj z.1 w₂ ∧ w₁ ≠ w₂ := by
      by_contra! h
      rcases N₂.graph.outDegree_pos_iff.1 (by omega : 0 < N₂.graph.outDegree z.1) with ⟨w₁, hw₁⟩
      have hle := Set.ncard_le_ncard (s := N₂.graph.outNeighborSet z.1) (t := {w₁})
        (fun w hw ↦ h w hw w₁ hw₁) (Set.toFinite _)
      rw [Set.ncard_singleton, ← Digraph.outDegree_def] at hle; omega
    have extract_out : ∀ w, N₂.graph.Adj z.1 w →
        ∃ (c₁ c₂ : V) (hc₁ : c₁ ∈ N.boundary) (hc₂ : c₂ ∈ N.boundary) (hcne : c₁ ≠ c₂),
          w ∈ splitRouteN N hc₁ hc₂ hcne ∧ splitProj N₁ w = t ∧
          sourceRel N₁ xz (removeUnusedBoundaryEquiv N d₀).1
            (removeUnusedBoundaryEquiv N ⟨c₁, hc₁⟩).1 := by
      intro w hw
      obtain ⟨u₁, u₂, hu₁, hu₂, hne, harc⟩ := splitNetwork_noUnusedEdges N₁ z.1 w hw
      obtain ⟨b₁, hb₁⟩ := (mem_splitNetwork_boundary_iff N₁ u₁).1 hu₁
      obtain ⟨b₂, hb₂⟩ := (mem_splitNetwork_boundary_iff N₁ u₂).1 hu₂
      obtain ⟨c₁, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective b₁
      obtain ⟨c₂, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective b₂
      have hcne : c₁ ≠ c₂ := fun h ↦ hne
        (hb₁.trans (congrArg (splitBoundary ∘ removeUnusedBoundaryEquiv N) h |>.trans hb₂.symm))
      have hcne' : removeUnusedBoundaryEquiv N c₁ ≠ removeUnusedBoundaryEquiv N c₂ :=
        fun h ↦ hcne ((removeUnusedBoundaryEquiv N).injective h)
      have hrc : (N₂.route hu₁ hu₂ hne).vertices =
          ((splitNetwork N₁).route
            (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N c₁)).2
            (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N c₂)).2
            (fun h ↦ hcne' ((splitBoundaryEquiv N₁).injective (Subtype.ext h)))).vertices :=
        N₂.route_vertices_congr hb₁ hb₂ hu₁ hu₂ hne
          (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N c₁)).2
          (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N c₂)).2
          (fun h ↦ hcne' ((splitBoundaryEquiv N₁).injective (Subtype.ext h)))
      rw [hrc, splitNetwork_route_vertices N₁ hcne'] at harc
      change (z.1, w) ∈ pathArcs (splitRouteN N c₁.2 c₂.2 (Subtype.coe_ne_coe.2 hcne)) at harc
      obtain ⟨p, s, hl⟩ := mem_pathArcs_iff_exists_append.1 harc
      exact ⟨c₁.1, c₂.1, c₁.2, c₂.2, Subtype.coe_ne_coe.2 hcne, hl ▸ by simp,
        hall_succ c₁.1 c₂.1 c₁.2 c₂.2 (Subtype.coe_ne_coe.2 hcne) p s w hl,
        split_arc_extract_source hxz_nb hd₀S hxz_eq (Or.inl rfl) harc⟩
    obtain ⟨c₁, c₁', hc₁, hc₁', hcne₁, hw₁_mem, hproj₁, hrel₁⟩ := extract_out w₁ hw₁_adj
    obtain ⟨c₂, c₂', hc₂, hc₂', hcne₂, hw₂_mem, hproj₂, hrel₂⟩ := extract_out w₂ hw₂_adj
    have hrel_t : sourceRel N₁ t (removeUnusedBoundaryEquiv N ⟨c₁, hc₁⟩).1
        (removeUnusedBoundaryEquiv N ⟨c₂, hc₂⟩).1 := by
      refine sourceRel_transfer_of_forall_mem N₁ (x := xz) ?_
        (sourceRel_trans (sourceRel_symm hrel₁) hrel₂)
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
      have hz_in : z.1 ∈ splitRouteN N a.2 a'.2 (Subtype.coe_ne_coe.2 hane) := by
        rw [splitRouteN_def, splitRouteList_def, List.mem_map]
        refine ⟨xz, hxe_a, ?_⟩
        rw [splitLiftVertex_of_mem_route _ _ _ hxe_a hxz_nb, ← hxz_eq]
        exact congrArg (splitInternal ⟨xz, N₁.mem_internalVertices_iff.2 hxz_nb⟩)
          (Quotient.sound (sourceSetoid_r.2
            (sourceRel_trans (sourceRel_symm (by rw [← he_eq]; exact hrel_e))
              (sourceRel_symm hrel₁))))
      obtain ⟨p, s, hl⟩ := List.append_of_mem hz_in
      cases hs : s with
      | nil =>
        have hgl := splitRouteList_getLast? N₁
          (removeUnusedBoundaryEquiv N ⟨a.1, a.2⟩).2
          (removeUnusedBoundaryEquiv N ⟨a'.1, a'.2⟩).2
          (fun h ↦ (Subtype.coe_ne_coe.2 hane)
            (congrArg Subtype.val ((removeUnusedBoundaryEquiv N).injective (Subtype.ext h))))
        change (splitRouteN N a.2 a'.2 (Subtype.coe_ne_coe.2 hane)).getLast? = _ at hgl
        rw [hl, hs, List.getLast?_concat, Option.some.injEq] at hgl
        rw [hgl] at hxz_eq; cases hxz_eq
      | cons w s' =>
        have hl' : splitRouteN N a.2 a'.2 (Subtype.coe_ne_coe.2 hane) = p ++ z.1 :: w :: s' := by
          rw [hl, hs]
        have hpt := hall_succ a.1 a'.1 a.2 a'.2 (Subtype.coe_ne_coe.2 hane) p s' w hl'
        have hmem_a : t ∈ (N₁.route (removeUnusedBoundaryEquiv N a).2
            (removeUnusedBoundaryEquiv N a').2 (Subtype.coe_ne_coe.2 hane')).vertices := by
          rw [← hpt, ← splitRouteList_map_proj N₁ _ _ (Subtype.coe_ne_coe.2 hane')]
          exact List.mem_map.2 ⟨w, by
            have hl'' : splitRouteList N₁ (removeUnusedBoundaryEquiv N ⟨a.1, a.2⟩).2
                (removeUnusedBoundaryEquiv N ⟨a'.1, a'.2⟩).2 _ =
                p ++ z.1 :: w :: s' := (splitRouteN_def N a.2 a'.2 _).symm.trans hl'
            rw [hl'']; simp, rfl⟩
        exact N₁.route_vertices_congr he_eq.symm he'_eq.symm _ _ _ he he' hee' ▸ hmem_a
    exact hw_ne (splitVertex_eq_of_proj_sourceRel N₁ _ _ _ _ _ _ hw₁_mem hw₂_mem
      (hproj₁.trans hproj₂.symm) (hproj₁ ▸ hrel_t))

/-- `cleanedNetwork N hall` is compliant (no unused edges, no isolated internal vertices,
no trivial internal vertices, and no separable internal vertices). -/
theorem cleanedNetwork_isCompliant (N : NetworkGraph V) (hall : N.IsAllPairsTreeConsistent) :
    (cleanedNetwork N hall).IsCompliant :=
  ⟨cleanedNetwork_noUnusedEdges N hall, cleanedNetwork_hasNoIsolatedInternal N hall,
    cleanedNetwork_not_isTrivialInternal N hall, cleanedNetwork_not_isSeparable N hall⟩

/-- `cleanedNetwork N hall` has the same Path Correlation Data as `N`. -/
theorem cleanedNetwork_samePCD (N : NetworkGraph V) (hall : N.IsAllPairsTreeConsistent) :
    N.SamePCD (cleanedNetwork N hall) (cleanedBoundaryEquiv N hall) := by
  let N₁ := removeUnused N
  let N₂ := splitNetwork N₁
  let N₃ := cleanedNetwork N hall
  let e₂₃ : {b // b ∈ N₂.boundary} ≃ {b // b ∈ N₃.boundary} :=
    ((splitBoundaryEquiv N₁).symm.trans (removeUnusedBoundaryEquiv N).symm).trans
      (cleanedBoundaryEquiv N hall)
  have he₂₃_val : ∀ b : {b // b ∈ N₂.boundary}, (e₂₃ b).1.1 = b.1 := fun b ↦ by
    obtain ⟨sb, hsb⟩ := (mem_splitNetwork_boundary_iff N₁ b.1).1 b.2
    obtain ⟨rb, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective sb
    have hb_eq : b = splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N rb) := Subtype.ext hsb
    simp [e₂₃, hb_eq]; rfl
  have hseg : ∀ (b₁ b₂ : {b // b ∈ N₂.boundary}) (hne : b₁ ≠ b₂)
      (pre m suf : List (SplitVertex N₁)) (u v : CleanVertex N),
      (N₂.route b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne)).vertices = pre ++ u.1 :: m ++ v.1 :: suf →
      (∀ x ∈ m, cleanKeep N x = false) →
      N₃.weight u v = pathLength N₂.weight (u.1 :: m ++ [v.1]) := by
    intro b₁ b₂ hne pre m suf u v hr hm
    obtain ⟨sb₁, hsb₁⟩ := (mem_splitNetwork_boundary_iff N₁ b₁.1).1 b₁.2
    obtain ⟨sb₂, hsb₂⟩ := (mem_splitNetwork_boundary_iff N₁ b₂.1).1 b₂.2
    obtain ⟨rb₁, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective sb₁
    obtain ⟨rb₂, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective sb₂
    have hb₁ : b₁ = splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N rb₁) := Subtype.ext hsb₁
    have hb₂ : b₂ = splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N rb₂) := Subtype.ext hsb₂
    have hrne : rb₁ ≠ rb₂ := fun h ↦ hne (hb₁.trans (congrArg (splitBoundaryEquiv N₁ ∘
      removeUnusedBoundaryEquiv N) h |>.trans hb₂.symm))
    have hrne' : removeUnusedBoundaryEquiv N rb₁ ≠ removeUnusedBoundaryEquiv N rb₂ :=
      fun h ↦ hrne ((removeUnusedBoundaryEquiv N).injective h)
    have hr' : ((splitNetwork N₁).route
        (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N rb₁)).2
        (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N rb₂)).2
        (fun h ↦ hrne ((removeUnusedBoundaryEquiv N).injective
          ((splitBoundaryEquiv N₁).injective (Subtype.ext h))))).vertices =
        pre ++ u.1 :: m ++ v.1 :: suf :=
      (N₂.route_vertices_congr hsb₁ hsb₂ b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne)
        (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N rb₁)).2
        (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N rb₂)).2
        (fun h ↦ hrne ((removeUnusedBoundaryEquiv N).injective
          ((splitBoundaryEquiv N₁).injective (Subtype.ext h))))).symm.trans hr
    rw [splitNetwork_route_vertices N₁ hrne'] at hr'
    exact cleanWeight_eq_pathLength N hall (hne := Subtype.coe_ne_coe.2 hrne) hr' hm
  have hroute₂₃ : ∀ (b₁ b₂ : {b // b ∈ N₂.boundary}) (hne : b₁ ≠ b₂),
      (N₃.route (e₂₃ b₁).2 (e₂₃ b₂).2
        (fun h ↦ hne (e₂₃.injective (Subtype.ext h)))).vertices =
        liftByPred (cleanKeep N) (N₂.route b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne)).vertices := by
    intro b₁ b₂ hne
    obtain ⟨sb₁, hsb₁⟩ := (mem_splitNetwork_boundary_iff N₁ b₁.1).1 b₁.2
    obtain ⟨sb₂, hsb₂⟩ := (mem_splitNetwork_boundary_iff N₁ b₂.1).1 b₂.2
    obtain ⟨rb₁, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective sb₁
    obtain ⟨rb₂, rfl⟩ := (removeUnusedBoundaryEquiv N).surjective sb₂
    have hb₁ : b₁ = splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N rb₁) := Subtype.ext hsb₁
    have hb₂ : b₂ = splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N rb₂) := Subtype.ext hsb₂
    have hrne : rb₁ ≠ rb₂ := fun h ↦ hne (hb₁.trans (congrArg (splitBoundaryEquiv N₁ ∘
      removeUnusedBoundaryEquiv N) h |>.trans hb₂.symm))
    have hrne' : removeUnusedBoundaryEquiv N rb₁ ≠ removeUnusedBoundaryEquiv N rb₂ :=
      fun h ↦ hrne ((removeUnusedBoundaryEquiv N).injective h)
    have he₁ : e₂₃ b₁ = cleanedBoundaryEquiv N hall rb₁ := by simp [e₂₃, hb₁]
    have he₂ : e₂₃ b₂ = cleanedBoundaryEquiv N hall rb₂ := by simp [e₂₃, hb₂]
    have hrc3 : (N₃.route (e₂₃ b₁).2 (e₂₃ b₂).2
        (fun h ↦ hne (e₂₃.injective (Subtype.ext h)))).vertices =
        ((cleanedNetwork N hall).route
          (cleanedBoundaryEquiv N hall rb₁).2 (cleanedBoundaryEquiv N hall rb₂).2
          (fun h ↦ hrne ((cleanedBoundaryEquiv N hall).injective (Subtype.ext h)))).vertices :=
      N₃.route_vertices_congr (congrArg Subtype.val he₁) (congrArg Subtype.val he₂)
        (e₂₃ b₁).2 (e₂₃ b₂).2 (fun h ↦ hne (e₂₃.injective (Subtype.ext h)))
        (cleanedBoundaryEquiv N hall rb₁).2 (cleanedBoundaryEquiv N hall rb₂).2
        (fun h ↦ hrne ((cleanedBoundaryEquiv N hall).injective (Subtype.ext h)))
    have hrc2 : (N₂.route b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne)).vertices =
        ((splitNetwork N₁).route
          (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N rb₁)).2
          (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N rb₂)).2
          (fun h ↦ hrne ((removeUnusedBoundaryEquiv N).injective
            ((splitBoundaryEquiv N₁).injective (Subtype.ext h))))).vertices :=
      N₂.route_vertices_congr hsb₁ hsb₂ b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne)
        (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N rb₁)).2
        (splitBoundaryEquiv N₁ (removeUnusedBoundaryEquiv N rb₂)).2
        (fun h ↦ hrne ((removeUnusedBoundaryEquiv N).injective
          ((splitBoundaryEquiv N₁).injective (Subtype.ext h))))
    rw [hrc3, cleanedNetwork_route_vertices N hall hrne, hrc2, splitNetwork_route_vertices N₁ hrne']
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
          have ha : cleanKeep N a = true := hh ▸ (he₂₃_val b₁ ▸ (e₂₃ b₁).1.2)
          cases rest with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hgl
            have hbv : (⟨a, ha⟩ : CleanVertex N) = (e₂₃ b₂).1 :=
              Subtype.ext (hgl.trans (he₂₃_val b₂).symm)
            rw [liftByPred_cons_pos ha, liftByPred_nil]; simp [hbv, pathLength_def]
          | cons c rest' =>
            have hgl' : (c :: rest').getLast? = some (e₂₃ b₂).1.1 := by
              rw [he₂₃_val b₂]; simpa using hgl
            exact (pathLength_liftByPred_eq (cleanKeep N) N₂.weight N₃.weight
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
          have hj_keep : cleanKeep N j = true := by
            rw [cleanKeep_eq_true_iff]
            by_cases hjB : j ∈ N₂.boundary
            · exact Or.inl hjB
            · right; intro htriv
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
                  have hadj₁ : N₂.graph.Adj j y₁ := N₂.route_arcs_adj b.2 b₁.2
                    (Subtype.coe_ne_coe.2 h₁) (mem_pathArcs_iff_exists_append.2 ⟨p, s₁'', by
                      conv_lhs => rw [hr₁, hs₁']
                      rfl⟩)
                  have hadj₂ : N₂.graph.Adj j y₂ := N₂.route_arcs_adj b.2 b₂.2
                    (Subtype.coe_ne_coe.2 h₂) (mem_pathArcs_iff_exists_append.2 ⟨p, s₂'', by
                      conv_lhs => rw [hr₂, hs₂']
                      rfl⟩)
                  have h2 := Set.ncard_le_ncard (s := {y₁, y₂}) (t := N₂.graph.outNeighborSet j)
                    (fun w hw ↦ by rcases hw with rfl | rfl <;> assumption) (Set.toFinite _)
                  have htriv' : j ∈ N₂.internalVertices ∧ N₂.graph.inDegree j = 1 ∧
                      N₂.graph.outDegree j = 1 := by
                    rw [← NetworkGraph.isTrivialInternal_def]; exact htriv
                  rw [Set.ncard_pair hy_ne, ← Digraph.outDegree_def] at h2; omega
          have hlift₁ : liftByPred (cleanKeep N)
              (N₂.route b.2 b₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices =
              liftByPred (cleanKeep N) p ++ ⟨j, hj_keep⟩ :: liftByPred (cleanKeep N) s₁ := by
            conv_lhs => rw [hr₁]; rw [liftByPred_append, liftByPred_cons_pos hj_keep]
          have hlift₂ : liftByPred (cleanKeep N)
              (N₂.route b.2 b₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices =
              liftByPred (cleanKeep N) p ++ ⟨j, hj_keep⟩ :: liftByPred (cleanKeep N) s₂ := by
            conv_lhs => rw [hr₂]; rw [liftByPred_append, liftByPred_cons_pos hj_keep]
          have hdisj' :
              List.Disjoint (liftByPred (cleanKeep N) s₁) (liftByPred (cleanKeep N) s₂) := by
            intro x hx₁ hx₂
            exact hdisj (List.mem_filter.1 (liftByPred_map_val (cleanKeep N) s₁ ▸
              List.mem_map.2 ⟨x, hx₁, rfl⟩)).1
              (List.mem_filter.1 (liftByPred_map_val (cleanKeep N) s₂ ▸
              List.mem_map.2 ⟨x, hx₂, rfl⟩)).1
          have hcp' : commonPrefix
              (liftByPred (cleanKeep N) (N₂.route b.2 b₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices)
              (liftByPred (cleanKeep N) (N₂.route b.2 b₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices) =
              liftByPred (cleanKeep N) (p ++ [j]) := by
            have hnil : liftByPred (cleanKeep N) [] = [] := rfl
            rw [hlift₁, hlift₂, commonPrefix_append_self, commonPrefix_cons_cons,
              liftByPred_append, liftByPred_cons_pos hj_keep, hnil]
            simp only [↓reduceIte]
            congr 1; congr 1
            generalize liftByPred (cleanKeep N) s₁ = l₁ at hdisj' ⊢
            generalize liftByPred (cleanKeep N) s₂ = l₂ at hdisj' ⊢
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
            have ha : cleanKeep N a = true := hhead ▸ (he₂₃_val b ▸ (e₂₃ b).1.2)
            have hgl : (a :: rest).getLast? = some j := by rw [← hpj, List.getLast?_concat]
            cases rest with
            | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at hgl
              have haj : (⟨a, ha⟩ : CleanVertex N) = ⟨j, hj_keep⟩ := Subtype.ext hgl
              rw [liftByPred_cons_pos ha, liftByPred_nil]; simp [haj, pathLength_def]
            | cons c rest' =>
              have hgl' : (c :: rest').getLast? = some j := by simpa using hgl
              exact (pathLength_liftByPred_eq (cleanKeep N) N₂.weight N₃.weight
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
          have hj_keep : cleanKeep N j = true := by
            rw [cleanKeep_eq_true_iff]
            by_cases hjB : j ∈ N₂.boundary
            · exact Or.inl hjB
            · right; intro htriv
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
              have hx_ne : i₁.getLast hi₁_ne ≠ i₂.getLast hi₂_ne := fun heq ↦
                hdisj (List.getLast_mem hi₁_ne) (heq ▸ List.getLast_mem hi₂_ne)
              have hadj₁ : N₂.graph.Adj (i₁.getLast hi₁_ne) j := N₂.route_arcs_adj b₁.2 b.2
                (Subtype.coe_ne_coe.2 h₁) (mem_pathArcs_iff_exists_append.2
                  ⟨i₁.dropLast, s, by
                    conv_lhs => rw [hr₁]
                    conv_rhs => rw [← List.singleton_append, ← List.append_assoc,
                      List.dropLast_append_getLast hi₁_ne]
                    rfl⟩)
              have hadj₂ : N₂.graph.Adj (i₂.getLast hi₂_ne) j := N₂.route_arcs_adj b₂.2 b.2
                (Subtype.coe_ne_coe.2 h₂) (mem_pathArcs_iff_exists_append.2
                  ⟨i₂.dropLast, s, by
                    conv_lhs => rw [hr₂]
                    conv_rhs => rw [← List.singleton_append, ← List.append_assoc,
                      List.dropLast_append_getLast hi₂_ne]
                    rfl⟩)
              have h2 := Set.ncard_le_ncard (s := {i₁.getLast hi₁_ne, i₂.getLast hi₂_ne})
                (t := N₂.graph.inNeighborSet j)
                (fun w hw ↦ by rcases hw with rfl | rfl <;> assumption) (Set.toFinite _)
              have htriv' : j ∈ N₂.internalVertices ∧ N₂.graph.inDegree j = 1 ∧
                  N₂.graph.outDegree j = 1 := by
                rw [← NetworkGraph.isTrivialInternal_def]; exact htriv
              rw [Set.ncard_pair hx_ne, ← Digraph.inDegree_def] at h2; omega
          have hlift₁ : liftByPred (cleanKeep N)
              (N₂.route b₁.2 b.2 (Subtype.coe_ne_coe.2 h₁)).vertices =
              liftByPred (cleanKeep N) i₁ ++ ⟨j, hj_keep⟩ :: liftByPred (cleanKeep N) s := by
            conv_lhs => rw [hr₁]; rw [liftByPred_append, liftByPred_cons_pos hj_keep]
          have hlift₂ : liftByPred (cleanKeep N)
              (N₂.route b₂.2 b.2 (Subtype.coe_ne_coe.2 h₂)).vertices =
              liftByPred (cleanKeep N) i₂ ++ ⟨j, hj_keep⟩ :: liftByPred (cleanKeep N) s := by
            conv_lhs => rw [hr₂]; rw [liftByPred_append, liftByPred_cons_pos hj_keep]
          have hdisj' :
              List.Disjoint (liftByPred (cleanKeep N) i₁) (liftByPred (cleanKeep N) i₂) := by
            intro x hx₁ hx₂
            exact hdisj (List.mem_filter.1 (liftByPred_map_val (cleanKeep N) i₁ ▸
              List.mem_map.2 ⟨x, hx₁, rfl⟩)).1
              (List.mem_filter.1 (liftByPred_map_val (cleanKeep N) i₂ ▸
              List.mem_map.2 ⟨x, hx₂, rfl⟩)).1
          have hcs' : commonSuffix
              (liftByPred (cleanKeep N) (N₂.route b₁.2 b.2 (Subtype.coe_ne_coe.2 h₁)).vertices)
              (liftByPred (cleanKeep N) (N₂.route b₂.2 b.2 (Subtype.coe_ne_coe.2 h₂)).vertices) =
              liftByPred (cleanKeep N) (j :: s) := by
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
            have hjb : (⟨j, hj_keep⟩ : CleanVertex N) = (e₂₃ b).1 :=
              Subtype.ext (hgl.trans (he₂₃_val b).symm)
            rw [liftByPred_cons_pos hj_keep, liftByPred_nil]; simp [hjb, pathLength_def]
          | cons c s' =>
            have hgl' : (c :: s').getLast? = some (e₂₃ b).1.1 := by
              rw [he₂₃_val b]; simpa using hgl
            exact (pathLength_liftByPred_eq (cleanKeep N) N₂.weight N₃.weight
              (j :: c :: s')
              (fun pre m suf u v hL hm ↦ hseg b₁ b h₁ (i₁ ++ pre) m suf u v
                (by
                  conv_lhs => rw [hr₁]
                  change i₁ ++ (j :: c :: s') = _
                  rw [hL]; simp only [List.append_assoc, List.cons_append]) hm)
              (c :: s') [] [] ⟨j, hj_keep⟩ (e₂₃ b).1 rfl (by simp) hgl').symm
  have hcomp := ((removeUnused_samePCD N).trans (splitNetwork_samePCD N₁)).trans hsame₂₃
  have heq_b : ((removeUnusedBoundaryEquiv N).trans (splitBoundaryEquiv N₁)).trans e₂₃ =
      cleanedBoundaryEquiv N hall := by ext b; rfl
  rwa [heq_b] at hcomp

end TrivialSuppressionProofs

/-! ### Main Theorem: Existence, Uniqueness, and Algorithmic Reconstruction -/

section MainTheoremCleaning

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Existence clause of Theorem 2.1 (Main Theorem): every all-pairs tree-consistent
network graph has a compliant representative `cleanedNetwork N hall` in the same universe with the
same Path Correlation Data. -/
theorem exists_compliant_samePCD (N : NetworkGraph V) (hall : N.IsAllPairsTreeConsistent) :
    (cleanedNetwork N hall).IsCompliant ∧
      N.SamePCD (cleanedNetwork N hall) (cleanedBoundaryEquiv N hall) :=
  ⟨cleanedNetwork_isCompliant N hall, cleanedNetwork_samePCD N hall⟩

/-- Full Theorem 2.1 (Main Theorem, general non-symmetric routing): every all-pairs
tree-consistent network graph `N` admits a compliant network graph `N'` with the same Path
Correlation Data, and `N'` is unique up to a canonical `NetworkIso` respecting the boundary
bijection. -/
theorem exists_unique_compliant_of_isAllPairsTreeConsistent
    (N : NetworkGraph V) (hall : N.IsAllPairsTreeConsistent) :
    ∃ (V' : Type u) (_ : Fintype V') (_ : DecidableEq V')
      (N' : NetworkGraph V') (eB : {b // b ∈ N.boundary} ≃ {b // b ∈ N'.boundary}),
      N'.IsCompliant ∧ N.SamePCD N' eB ∧
      ∀ {V'' : Type u} [Fintype V''] [DecidableEq V'']
        (N'' : NetworkGraph V'') {eB'' : {b // b ∈ N.boundary} ≃ {b // b ∈ N''.boundary}},
        N''.IsCompliant → N.SamePCD N'' eB'' →
        ∃ φ : NetworkIso N' N'', eB.trans φ.boundaryEquiv = eB'' := by
  refine ⟨CleanVertex N, inferInstance, inferInstance, cleanedNetwork N hall,
    cleanedBoundaryEquiv N hall, cleanedNetwork_isCompliant N hall,
    cleanedNetwork_samePCD N hall, fun {V''} _ _ N'' {eB''} hc'' hsame'' ↦ ?_⟩
  have hsame' : (cleanedNetwork N hall).SamePCD N''
      ((cleanedBoundaryEquiv N hall).symm.trans eB'') :=
    (cleanedNetwork_samePCD N hall).symm.trans hsame''
  obtain ⟨φ, hφ⟩ := networkIso_of_samePCD_isCompliant (cleanedNetwork N hall) N''
    (cleanedNetwork_isCompliant N hall) hc'' hsame'
  refine ⟨φ, ?_⟩
  rw [hφ, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]

/-- Algorithm 1 (`alg1Reconstruct N.toPCD false`) reconstructs a network graph isomorphic to the
cleaned compliant representative `cleanedNetwork N hall` of any all-pairs tree-consistent network
graph `N` (proof of Theorem 2.1, reconstruction of a non-compliant graph). -/
theorem alg1Reconstruct_cleaned_iso (N : NetworkGraph V) (hall : N.IsAllPairsTreeConsistent) :
    ∃ (NR : NetworkGraph {a // a ∈ activeLabels (alg1Reconstruct N.toPCD false)})
      (φ : NetworkIso (cleanedNetwork N hall) NR),
      NR.graph = readOffGraph (alg1Reconstruct N.toPCD false) ∧
      NR.weight = readOffWeight (alg1Reconstruct N.toPCD false) ∧
      NR.boundary = readOffBoundary (alg1Reconstruct N.toPCD false) ∧
      (∀ b : {b // b ∈ N.boundary},
        (φ.boundaryEquiv (cleanedBoundaryEquiv N hall b)).1.1 = Sum.inl b) := by
  let N₃ := cleanedNetwork N hall
  let eB := cleanedBoundaryEquiv N hall
  have hc₃ := cleanedNetwork_isCompliant N hall
  have hpcd : N.toPCD = N₃.toPCD.comap eB :=
    (samePCD_iff_toPCD_eq_comap N N₃ eB).1 (cleanedNetwork_samePCD N hall)
  let zs₁ := (Finset.univ : Finset {b // b ∈ N.boundary}).toList
  let triples₁ := (Finset.univ : Finset ({b // b ∈ N.boundary} × {b // b ∈ N.boundary} ×
    {b // b ∈ N.boundary})).toList
  have hzs₁ : ∀ z, z ∈ zs₁ := fun z ↦ Finset.mem_toList.2 (Finset.mem_univ z)
  have htr₁ : ∀ t, t ∈ triples₁ := fun t ↦ Finset.mem_toList.2 (Finset.mem_univ t)
  have hzs₃ : ∀ z, z ∈ zs₁.map eB := fun z ↦
    List.mem_map.2 ⟨eB.symm z, hzs₁ _, eB.apply_symm_apply z⟩
  have htr₃ : ∀ t, t ∈ triples₁.map fun t ↦ (eB t.1, eB t.2.1, eB t.2.2) := fun ⟨a, b, c⟩ ↦
    List.mem_map.2 ⟨(eB.symm a, eB.symm b, eB.symm c), htr₁ _, by simp⟩
  have hEx₃ := alg1Run_isExactTable N₃ hc₃ false (fun h ↦ by contradiction) hzs₃ htr₃
  obtain ⟨NR₃, φ₃, hG₃, hW₃, hB₃, _, hBnd₃⟩ := exact_readOff_iso N₃ _ hEx₃ hc₃.1 hc₃.2.1
  have hcomap : ∀ u v a δ,
      (a, δ) ∈ alg1Reconstruct N.toPCD false u v ↔
      (Sum.map eB id a, δ) ∈ alg1Run N₃.toPCD false (zs₁.map eB)
        (triples₁.map fun t ↦ (eB t.1, eB t.2.1, eB t.2.2)) (eB u) (eB v) := fun u v a δ ↦ by
    rw [alg1Reconstruct_def, hpcd]; exact alg1Run_comap eB N₃.toPCD false zs₁ triples₁ u v a δ
  let mapLbl : AlgLabel {b // b ∈ N.boundary} → AlgLabel {b // b ∈ N₃.boundary} := Sum.map eB id
  let invLbl : AlgLabel {b // b ∈ N₃.boundary} → AlgLabel {b // b ∈ N.boundary} :=
    Sum.map eB.symm id
  have hmap_inv : ∀ a, invLbl (mapLbl a) = a := fun a ↦ by cases a <;> simp [mapLbl, invLbl]
  have hinv_map : ∀ a', mapLbl (invLbl a') = a' := fun a' ↦ by cases a' <;> simp [mapLbl, invLbl]
  have hmap_inj : Function.Injective mapLbl :=
    fun a₁ a₂ h ↦ by simpa [hmap_inv] using congrArg invLbl h
  let R₁ := alg1Reconstruct N.toPCD false
  let R₃ := alg1Run N₃.toPCD false (zs₁.map eB)
    (triples₁.map fun t ↦ (eB t.1, eB t.2.1, eB t.2.2))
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
  have hsorted : ∀ u v : {b // b ∈ N.boundary},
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
  have hrecon : ∀ u v : {b // b ∈ N.boundary},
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
      obtain ⟨u₁, rfl⟩ := eB.surjective u'
      obtain ⟨v₁, rfl⟩ := eB.surjective v'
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
  rw [h3]; rfl

end MainTheoremCleaning

end Papers.arxiv_1804_04574
