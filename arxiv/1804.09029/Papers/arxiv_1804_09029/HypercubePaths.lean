module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Robert Johnson, Trevor Pinto, "The
   $Q_2$-Free Process in the Hypercube", arXiv:1804.09029v2, https://arxiv.org/abs/1804.09029,
   DOI: https://doi.org/10.37236/8864. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_09029.HypercubeSquares

/-!
# Open-Pair 3-Path Invariants and Square-Free 2-Colouring in the Hypercube

This module formalizes the $3$-edge square-completion path invariants (`O`, `W`, `X`, `Y`), the
one-step open-edge removal identity, the incident-pair edge count `2 * d - 1`, and the explicit
$Q_2$-free $2$-colouring of $E(Q_d)$ from Sections 3–4 of J. Robert Johnson and Trevor Pinto,
*The $Q_2$-free process in the hypercube* (`arXiv:1804.09029v2`).

## Main declarations

* `Papers.arxiv_1804_09029.mem_openEdgeSet_hypercubeGraph_two_incidentEdge_iff`,
  `Papers.arxiv_1804_09029.hypercubeThreePaths`,
  `Papers.arxiv_1804_09029.hypercubePathCount`,
  `Papers.arxiv_1804_09029.hypercubePathW`,
  `Papers.arxiv_1804_09029.hypercubePathX`,
  `Papers.arxiv_1804_09029.hypercubePathY`,
  `Papers.arxiv_1804_09029.ncard_openEdgeSet_hypercubeGraph_two_bot`,
  `Papers.arxiv_1804_09029.ncard_openEdgeSet_sup_fromEdgeSet_add_hypercubePathY`,
  `Papers.arxiv_1804_09029.hypercubePathY_eq_zero_of_degree_eq_zero`,
  `Papers.arxiv_1804_09029.ncard_edgeSet_hypercubeGraph_incident_pair`,
  `Papers.arxiv_1804_09029.hypercubeSquareFreeEdgeColoring`,
  `Papers.arxiv_1804_09029.exists_true_and_exists_false_hypercubeSquareFreeEdgeColoring`,
  `Papers.arxiv_1804_09029.free_hypercubeGraph_two_fromEdgeSet_hypercubeSquareFreeEdgeColoring`.

## Source correspondence

* `main.tex`:
  * Section 3 (lines 165–176, 204–206): `mem_openEdgeSet_hypercubeGraph_two_incidentEdge_iff`,
    `hypercubePathW`, `hypercubePathX`, `hypercubePathY`,
    `ncard_openEdgeSet_hypercubeGraph_two_bot`, `hypercubePathW_bot_of_mem_edgeSet`,
    `hypercubePathX_bot`, `hypercubePathY_bot`,
    `ncard_openEdgeSet_sup_fromEdgeSet_add_hypercubePathY`,
    `hypercubePathY_eq_zero_of_degree_eq_zero`, `ncard_edgeSet_hypercubeGraph_incident_pair`.
  * Section 4 (line 226): `hypercubeSquareFreeEdgeColoring`,
    `exists_true_and_exists_false_hypercubeSquareFreeEdgeColoring`,
    `free_hypercubeGraph_two_fromEdgeSet_hypercubeSquareFreeEdgeColoring`.
-/

@[expose] public section

open Finset Function MeasureTheory
open scoped Sym2

namespace Papers.arxiv_1804_09029

open SimpleGraph

/-! ### Open-pair $3$-path invariants (`O`, `W`, `X`, `Y`) and $Q_2$-free $2$-colouring -/

section OpenPathsAndColoring
private lemma sup_fromEdgeSet_singleton_le_hypercubeGraph {d : ℕ} {G : SimpleGraph (Fin d → Bool)}
    {e : Sym2 (Fin d → Bool)} (hGH : G ≤ hypercubeGraph d) (he : e ∈ (hypercubeGraph d).edgeSet) :
    G ⊔ fromEdgeSet {e} ≤ hypercubeGraph d := by
  refine sup_le hGH fun a b hab ↦ ?_
  rw [fromEdgeSet_adj, Set.mem_singleton_iff] at hab; rwa [← mem_edgeSet, hab.1]

/-- **$3$-edge path characterization of `openEdgeSet`**: for any subgraph `G ≤ hypercubeGraph d`
with `(hypercubeGraph 2).Free G`, an edge `e = hypercubeIncidentEdge u i` is open in `G` iff `e` is
not in `G.edgeSet` and none of its $d - 1$ completing $3$-edge paths
`hypercubeSquareOtherEdges u i k` (`k ≠ i`) is contained in `G.edgeSet`. -/
theorem mem_openEdgeSet_hypercubeGraph_two_incidentEdge_iff {d : ℕ}
    {G : SimpleGraph (Fin d → Bool)} (hGH : G ≤ hypercubeGraph d)
    (hFree : (hypercubeGraph 2).Free G) (u : Fin d → Bool) (i : Fin d) :
    hypercubeIncidentEdge u i ∈ (hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G ↔
      hypercubeIncidentEdge u i ∉ G.edgeSet ∧ ∀ k : Fin d, k ≠ i →
        ¬ ((hypercubeSquareOtherEdges u i k : Set (Sym2 (Fin d → Bool))) ⊆ G.edgeSet) := by
  let e := hypercubeIncidentEdge u i
  have heH : e ∈ (hypercubeGraph d).edgeSet := hypercubeIncidentEdge_mem_edgeSet u i
  have hG'H := sup_fromEdgeSet_singleton_le_hypercubeGraph hGH heH
  rw [mem_openEdgeSet]; constructor
  · rintro ⟨-, heG, hFree'⟩; refine ⟨heG, fun k hki hsub ↦ ?_⟩
    have hedges := edgeSet_sup_fromEdgeSet_of_mem_diff ⟨heH, heG⟩
    refine (free_hypercubeGraph_two_iff hG'H).mp hFree' u i k hki.symm fun f hf ↦ ?_
    rw [hedges]; rcases mem_hypercubeSquareEdges.mp (Finset.mem_coe.mp hf) with rfl | hother
    exacts [Set.mem_insert e G.edgeSet, Set.mem_insert_of_mem e (hsub hother)]
  · rintro ⟨heG, hno⟩; refine ⟨heH, heG, ?_⟩
    have hedges := edgeSet_sup_fromEdgeSet_of_mem_diff ⟨heH, heG⟩
    rw [free_hypercubeGraph_two_iff hG'H]; intro x a b hab hsub; rw [hedges] at hsub
    by_cases he_sq : e ∈ hypercubeSquareEdges x a b
    · obtain ⟨k, hki, hEq⟩ := (hypercubeIncidentEdge_mem_hypercubeSquareEdges_iff hab).mp he_sq
      refine hno k hki fun f hf ↦ ?_
      have hf_sq : f ∈ (hypercubeSquareEdges x a b : Set (Sym2 (Fin d → Bool))) := by
        rw [hEq]; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hf)
      have hfe : f ≠ hypercubeIncidentEdge u i :=
        fun h ↦ notMem_hypercubeSquareOtherEdges_incidentEdge u hki.symm (h ▸ hf)
      exact (Set.mem_insert_iff.mp (hsub hf_sq)).resolve_left hfe
    · refine (free_hypercubeGraph_two_iff hGH).mp hFree x a b hab fun f hf ↦ ?_
      exact (Set.mem_insert_iff.mp (hsub hf)).resolve_left fun h ↦
        he_sq (h ▸ Finset.mem_coe.mp hf)

/-- The family of $3$-edge square-completion paths associated with `e : Sym2 (Fin d → Bool)` in
`hypercubeGraph d` (`∅` when `e ∉ (hypercubeGraph d).edgeSet`, and the $d - 1$ sets
`hypercubeSquareOtherEdges u i k` for `k ≠ i` when `e = hypercubeIncidentEdge u i`). -/
def hypercubeThreePaths {d : ℕ} (e : Sym2 (Fin d → Bool)) :
    Finset (Finset (Sym2 (Fin d → Bool))) :=
  (Finset.univ ×ˢ Finset.univ).biUnion fun p : (Fin d → Bool) × Fin d ↦
    if e = hypercubeIncidentEdge p.1 p.2 then
      (Finset.univ.erase p.2).image (hypercubeSquareOtherEdges p.1 p.2)
    else ∅
theorem hypercubeThreePaths_def {d : ℕ} (e : Sym2 (Fin d → Bool)) :
    hypercubeThreePaths e = (Finset.univ ×ˢ Finset.univ).biUnion fun p : (Fin d → Bool) × Fin d ↦
      if e = hypercubeIncidentEdge p.1 p.2 then
        (Finset.univ.erase p.2).image (hypercubeSquareOtherEdges p.1 p.2)
      else ∅ := rfl
@[simp] theorem hypercubeThreePaths_incidentEdge {d : ℕ} (u : Fin d → Bool) (i : Fin d) :
    hypercubeThreePaths (hypercubeIncidentEdge u i) =
      (Finset.univ.erase i).image (hypercubeSquareOtherEdges u i) := by
  ext P; simp only [hypercubeThreePaths_def, Finset.mem_biUnion, Finset.mem_product,
    Finset.mem_univ, and_self, true_and]
  refine ⟨fun ⟨⟨v, j⟩, hP⟩ ↦ ?_, fun hP ↦ ⟨(u, i), by simp [hP]⟩⟩
  split_ifs at hP with hEq
  · obtain ⟨rfl, rfl | rfl⟩ := hypercubeIncidentEdge_eq_iff.mp hEq
    · exact hP
    · simpa using hP
  · exact (Finset.notMem_empty P hP).elim
theorem hypercubeThreePaths_of_notMem_edgeSet {d : ℕ} {e : Sym2 (Fin d → Bool)}
    (he : e ∉ (hypercubeGraph d).edgeSet) : hypercubeThreePaths e = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro P hP
  rw [hypercubeThreePaths_def, Finset.mem_biUnion] at hP
  obtain ⟨⟨u, i⟩, -, hP'⟩ := hP; split_ifs at hP' with hEq
  exacts [he (hEq ▸ hypercubeIncidentEdge_mem_edgeSet u i), Finset.notMem_empty P hP']
private lemma injOn_hypercubeSquareOtherEdges {d : ℕ} (u : Fin d → Bool) (i : Fin d) :
    Set.InjOn (hypercubeSquareOtherEdges u i) (Finset.univ.erase i : Set (Fin d)) := by
  intro k₁ hk₁ k₂ hk₂ hEq; by_contra hne
  have hdisj : Disjoint (hypercubeSquareOtherEdges u i k₁) (hypercubeSquareOtherEdges u i k₂) :=
    pairwiseDisjoint_hypercubeSquareOtherEdges u i hk₁ hk₂ hne
  rw [hEq, Finset.disjoint_self_iff_empty] at hdisj
  have hcard := card_hypercubeSquareOtherEdges u (Finset.mem_erase.mp hk₂).1.symm
  rw [hdisj, Finset.card_empty] at hcard; omega

/-- Number of $3$-edge square completions of `e` in `hypercubeGraph d` having `a` open edges in
`(hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G` and `b` edges in `G.edgeSet`. -/
noncomputable def hypercubePathCount {d : ℕ} (G : SimpleGraph (Fin d → Bool)) (a b : ℕ)
    (e : Sym2 (Fin d → Bool)) : ℕ :=
  {P ∈ (hypercubeThreePaths e : Set (Finset (Sym2 (Fin d → Bool)))) |
    ((P : Set (Sym2 (Fin d → Bool))) ∩
        (hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G).ncard = a ∧
      ((P : Set (Sym2 (Fin d → Bool))) ∩ G.edgeSet).ncard = b}.ncard
theorem hypercubePathCount_def {d : ℕ} (G : SimpleGraph (Fin d → Bool)) (a b : ℕ)
    (e : Sym2 (Fin d → Bool)) : hypercubePathCount G a b e =
      {P ∈ (hypercubeThreePaths e : Set (Finset (Sym2 (Fin d → Bool)))) |
        ((P : Set (Sym2 (Fin d → Bool))) ∩
            (hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G).ncard = a ∧
          ((P : Set (Sym2 (Fin d → Bool))) ∩ G.edgeSet).ncard = b}.ncard := rfl
theorem hypercubePathCount_incidentEdge {d : ℕ} (G : SimpleGraph (Fin d → Bool)) (a b : ℕ)
    (u : Fin d → Bool) (i : Fin d) :
    hypercubePathCount G a b (hypercubeIncidentEdge u i) =
      {k ∈ (Finset.univ.erase i : Set (Fin d)) |
        ((hypercubeSquareOtherEdges u i k : Set (Sym2 (Fin d → Bool))) ∩
            (hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G).ncard = a ∧
          ((hypercubeSquareOtherEdges u i k : Set (Sym2 (Fin d → Bool))) ∩
            G.edgeSet).ncard = b}.ncard := by
  let S : Set (Fin d) := {k ∈ (Finset.univ.erase i : Set (Fin d)) |
    ((hypercubeSquareOtherEdges u i k : Set (Sym2 (Fin d → Bool))) ∩
        (hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G).ncard = a ∧
      ((hypercubeSquareOtherEdges u i k : Set (Sym2 (Fin d → Bool))) ∩ G.edgeSet).ncard = b}
  have himg : {P ∈ (hypercubeThreePaths (hypercubeIncidentEdge u i) :
        Set (Finset (Sym2 (Fin d → Bool)))) |
      ((P : Set (Sym2 (Fin d → Bool))) ∩
          (hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G).ncard = a ∧
        ((P : Set (Sym2 (Fin d → Bool))) ∩ G.edgeSet).ncard = b} =
      hypercubeSquareOtherEdges u i '' S := by
    ext P; simp only [hypercubeThreePaths_incidentEdge, Finset.coe_image, Set.mem_ofPred_eq,
      Set.mem_image, S]
    exact ⟨fun ⟨⟨k, hk, hEq⟩, hab⟩ ↦ by subst hEq; exact ⟨k, ⟨hk, hab⟩, rfl⟩,
      fun ⟨k, ⟨hk, hab⟩, hEq⟩ ↦ by subst hEq; exact ⟨⟨k, hk, rfl⟩, hab⟩⟩
  have hinj : Set.InjOn (hypercubeSquareOtherEdges u i) S :=
    (injOn_hypercubeSquareOtherEdges u i).mono fun _ hk ↦ hk.1
  rw [hypercubePathCount_def, himg, hinj.ncard_image]
theorem hypercubePathCount_of_notMem_edgeSet {d : ℕ} (G : SimpleGraph (Fin d → Bool)) (a b : ℕ)
    {e : Sym2 (Fin d → Bool)} (he : e ∉ (hypercubeGraph d).edgeSet) :
    hypercubePathCount G a b e = 0 := by
  rw [hypercubePathCount_def, hypercubeThreePaths_of_notMem_edgeSet he]; simp

/-- Count $W_G(e)$ of $3$-edge square completions of `e` with `3` open edges and `0` `G`-edges. -/
noncomputable def hypercubePathW {d : ℕ} (G : SimpleGraph (Fin d → Bool))
    (e : Sym2 (Fin d → Bool)) : ℕ := hypercubePathCount G 3 0 e
theorem hypercubePathW_def {d : ℕ} (G : SimpleGraph (Fin d → Bool)) (e : Sym2 (Fin d → Bool)) :
    hypercubePathW G e = hypercubePathCount G 3 0 e := rfl
/-- Count $X_G(e)$ of $3$-edge square completions of `e` with `2` open edges and `1` `G`-edge. -/
noncomputable def hypercubePathX {d : ℕ} (G : SimpleGraph (Fin d → Bool))
    (e : Sym2 (Fin d → Bool)) : ℕ := hypercubePathCount G 2 1 e
theorem hypercubePathX_def {d : ℕ} (G : SimpleGraph (Fin d → Bool)) (e : Sym2 (Fin d → Bool)) :
    hypercubePathX G e = hypercubePathCount G 2 1 e := rfl
/-- Count $Y_G(e)$ of $3$-edge square completions of `e` with `1` open edge and `2` `G`-edges. -/
noncomputable def hypercubePathY {d : ℕ} (G : SimpleGraph (Fin d → Bool))
    (e : Sym2 (Fin d → Bool)) : ℕ := hypercubePathCount G 1 2 e
theorem hypercubePathY_def {d : ℕ} (G : SimpleGraph (Fin d → Bool)) (e : Sym2 (Fin d → Bool)) :
    hypercubePathY G e = hypercubePathCount G 1 2 e := rfl
theorem hypercubePathW_incidentEdge {d : ℕ} (G : SimpleGraph (Fin d → Bool)) (u : Fin d → Bool)
    (i : Fin d) : hypercubePathW G (hypercubeIncidentEdge u i) =
      {k ∈ (Finset.univ.erase i : Set (Fin d)) |
        ((hypercubeSquareOtherEdges u i k : Set (Sym2 (Fin d → Bool))) ∩
            (hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G).ncard = 3 ∧
          ((hypercubeSquareOtherEdges u i k : Set (Sym2 (Fin d → Bool))) ∩
            G.edgeSet).ncard = 0}.ncard := hypercubePathCount_incidentEdge G 3 0 u i
theorem hypercubePathX_incidentEdge {d : ℕ} (G : SimpleGraph (Fin d → Bool)) (u : Fin d → Bool)
    (i : Fin d) : hypercubePathX G (hypercubeIncidentEdge u i) =
      {k ∈ (Finset.univ.erase i : Set (Fin d)) |
        ((hypercubeSquareOtherEdges u i k : Set (Sym2 (Fin d → Bool))) ∩
            (hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G).ncard = 2 ∧
          ((hypercubeSquareOtherEdges u i k : Set (Sym2 (Fin d → Bool))) ∩
            G.edgeSet).ncard = 1}.ncard := hypercubePathCount_incidentEdge G 2 1 u i
theorem hypercubePathY_incidentEdge {d : ℕ} (G : SimpleGraph (Fin d → Bool)) (u : Fin d → Bool)
    (i : Fin d) : hypercubePathY G (hypercubeIncidentEdge u i) =
      {k ∈ (Finset.univ.erase i : Set (Fin d)) |
        ((hypercubeSquareOtherEdges u i k : Set (Sym2 (Fin d → Bool))) ∩
            (hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G).ncard = 1 ∧
          ((hypercubeSquareOtherEdges u i k : Set (Sym2 (Fin d → Bool))) ∩
            G.edgeSet).ncard = 2}.ncard := hypercubePathCount_incidentEdge G 1 2 u i
theorem hypercubePathW_of_notMem_edgeSet {d : ℕ} (G : SimpleGraph (Fin d → Bool))
    {e : Sym2 (Fin d → Bool)} (he : e ∉ (hypercubeGraph d).edgeSet) : hypercubePathW G e = 0 :=
  hypercubePathCount_of_notMem_edgeSet G 3 0 he
theorem hypercubePathX_of_notMem_edgeSet {d : ℕ} (G : SimpleGraph (Fin d → Bool))
    {e : Sym2 (Fin d → Bool)} (he : e ∉ (hypercubeGraph d).edgeSet) : hypercubePathX G e = 0 :=
  hypercubePathCount_of_notMem_edgeSet G 2 1 he
theorem hypercubePathY_of_notMem_edgeSet {d : ℕ} (G : SimpleGraph (Fin d → Bool))
    {e : Sym2 (Fin d → Bool)} (he : e ∉ (hypercubeGraph d).edgeSet) : hypercubePathY G e = 0 :=
  hypercubePathCount_of_notMem_edgeSet G 1 2 he

@[simp] theorem openEdgeSet_hypercubeGraph_two_bot (d : ℕ) :
    (hypercubeGraph d).openEdgeSet (hypercubeGraph 2) ⊥ = (hypercubeGraph d).edgeSet := by
  refine Set.Subset.antisymm (openEdgeSet_subset_edgeSet _ _ _) fun e he ↦ ?_
  obtain ⟨u, i, rfl⟩ := mem_edgeSet_hypercubeGraph_iff_exists_hypercubeIncidentEdge.mp he
  rw [mem_openEdgeSet_hypercubeGraph_two_incidentEdge_iff bot_le (free_hypercubeGraph_two_bot d)]
  refine ⟨by simp, fun k hki hsub ↦ ?_⟩
  rw [edgeSet_bot, Set.subset_empty_iff, Finset.coe_eq_empty] at hsub
  have hcard := card_hypercubeSquareOtherEdges u hki.symm
  rw [hsub, Finset.card_empty] at hcard; omega
/-- Initial open-pair count $O_0 = d 2^{d - 1}$ at `G = ⊥`. -/
theorem ncard_openEdgeSet_hypercubeGraph_two_bot (d : ℕ) :
    ((hypercubeGraph d).openEdgeSet (hypercubeGraph 2) ⊥).ncard = d * 2 ^ (d - 1) := by
  rw [openEdgeSet_hypercubeGraph_two_bot, ncard_edgeSet_hypercubeGraph]
/-- At `G = ⊥`, every edge `e ∈ (hypercubeGraph d).edgeSet` has `hypercubePathW ⊥ e = d - 1`. -/
theorem hypercubePathW_bot_of_mem_edgeSet {d : ℕ} {e : Sym2 (Fin d → Bool)}
    (he : e ∈ (hypercubeGraph d).edgeSet) : hypercubePathW ⊥ e = d - 1 := by
  obtain ⟨u, i, rfl⟩ := mem_edgeSet_hypercubeGraph_iff_exists_hypercubeIncidentEdge.mp he
  rw [hypercubePathW_incidentEdge]
  have hEq : {k ∈ (Finset.univ.erase i : Set (Fin d)) |
      ((hypercubeSquareOtherEdges u i k : Set (Sym2 (Fin d → Bool))) ∩
          (hypercubeGraph d).openEdgeSet (hypercubeGraph 2) ⊥).ncard = 3 ∧
        ((hypercubeSquareOtherEdges u i k : Set (Sym2 (Fin d → Bool))) ∩
          (⊥ : SimpleGraph (Fin d → Bool)).edgeSet).ncard = 0} =
      (Finset.univ.erase i : Set (Fin d)) := by
    ext k; simp only [Set.mem_ofPred_eq, openEdgeSet_hypercubeGraph_two_bot, edgeSet_bot,
      Set.inter_empty, Set.ncard_empty, and_true, and_iff_left_iff_imp]; intro hk
    rw [Set.inter_eq_left.mpr (hypercubeSquareOtherEdges_subset_edgeSet u i k),
      Set.ncard_coe_finset]
    exact card_hypercubeSquareOtherEdges u (Finset.mem_erase.mp hk).1.symm
  rw [hEq, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]
/-- At `G = ⊥`, `hypercubePathX ⊥ e = 0` for every `e`. -/
@[simp] theorem hypercubePathX_bot (d : ℕ) (e : Sym2 (Fin d → Bool)) :
    hypercubePathX (⊥ : SimpleGraph (Fin d → Bool)) e = 0 := by
  rw [hypercubePathX_def, hypercubePathCount_def]; simp
/-- At `G = ⊥`, `hypercubePathY ⊥ e = 0` for every `e`. -/
@[simp] theorem hypercubePathY_bot (d : ℕ) (e : Sym2 (Fin d → Bool)) :
    hypercubePathY (⊥ : SimpleGraph (Fin d → Bool)) e = 0 := by
  rw [hypercubePathY_def, hypercubePathCount_def]; simp

private lemma mem_closed_openEdgeSet_sup_fromEdgeSet_iff {d : ℕ} {G : SimpleGraph (Fin d → Bool)}
    {u : Fin d → Bool} {i : Fin d} (hGH : G ≤ hypercubeGraph d)
    (he : hypercubeIncidentEdge u i ∈ (hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G)
    (f : Sym2 (Fin d → Bool)) :
    f ∈ ((hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G \ {hypercubeIncidentEdge u i}) \
        (hypercubeGraph d).openEdgeSet (hypercubeGraph 2)
          (G ⊔ fromEdgeSet {hypercubeIncidentEdge u i}) ↔
      ∃ k ∈ Finset.univ.erase i, f ∈ hypercubeSquareOtherEdges u i k ∧
        f ∈ (hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G ∧
        ∀ g ∈ hypercubeSquareOtherEdges u i k, g ≠ f → g ∈ G.edgeSet := by
  let e := hypercubeIncidentEdge u i; let G' := G ⊔ fromEdgeSet {e}
  obtain ⟨heH, heG, hFree'⟩ := mem_openEdgeSet.mp he
  have hG'H := sup_fromEdgeSet_singleton_le_hypercubeGraph hGH heH
  have hG'_edges := edgeSet_sup_fromEdgeSet_of_mem_diff ⟨heH, heG⟩
  constructor
  · rintro ⟨⟨hfO, hfe⟩, hfO'⟩; rw [Set.mem_singleton_iff] at hfe
    obtain ⟨hfH, hfG, hFree_f⟩ := mem_openEdgeSet.mp hfO
    have hfG' : f ∉ G'.edgeSet := by
      rw [hG'_edges, Set.mem_insert_iff]; push Not; exact ⟨hfe, hfG⟩
    have hnFree : ¬ (hypercubeGraph 2).Free (G' ⊔ fromEdgeSet {f}) :=
      fun hF ↦ hfO' (mem_openEdgeSet.mpr ⟨hfH, hfG', hF⟩)
    have hG''H := sup_fromEdgeSet_singleton_le_hypercubeGraph hG'H hfH
    have hG''_edges : (G' ⊔ fromEdgeSet {f}).edgeSet = insert f (insert e G.edgeSet) := by
      rw [edgeSet_sup_fromEdgeSet_of_mem_diff ⟨hfH, hfG'⟩, hG'_edges]
    have hG_f_H := sup_fromEdgeSet_singleton_le_hypercubeGraph hGH hfH
    have hG_f_edges := edgeSet_sup_fromEdgeSet_of_mem_diff ⟨hfH, hfG⟩
    rw [free_hypercubeGraph_two_iff hG''H] at hnFree; push Not at hnFree
    obtain ⟨x, a, b, hab, hsub⟩ := hnFree; rw [hG''_edges] at hsub
    have he_mem_sq : e ∈ hypercubeSquareEdges x a b := by
      by_contra hne_sq
      refine (free_hypercubeGraph_two_iff hG_f_H).mp hFree_f x a b hab fun g hg ↦ ?_
      rw [hG_f_edges]; rcases Set.mem_insert_iff.mp (hsub hg) with hgf | hg'
      · exact hgf ▸ Set.mem_insert f G.edgeSet
      · exact Set.mem_insert_of_mem f ((Set.mem_insert_iff.mp hg').resolve_left fun hge ↦
          hne_sq (hge ▸ Finset.mem_coe.mp hg))
    have hf_mem_sq : f ∈ hypercubeSquareEdges x a b := by
      by_contra hnf_sq
      refine (free_hypercubeGraph_two_iff hG'H).mp hFree' x a b hab fun g hg ↦ ?_
      rw [hG'_edges]
      exact (Set.mem_insert_iff.mp (hsub hg)).resolve_left fun hgf ↦
        hnf_sq (hgf ▸ Finset.mem_coe.mp hg)
    obtain ⟨k, hki, hsq_eq⟩ :=
      (hypercubeIncidentEdge_mem_hypercubeSquareEdges_iff hab).mp he_mem_sq
    rw [hsq_eq] at hf_mem_sq
    have hf_other := (mem_hypercubeSquareEdges.mp hf_mem_sq).resolve_left hfe
    refine ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩, hf_other, hfO, fun g hg hgf ↦ ?_⟩
    have hg_sq : g ∈ (hypercubeSquareEdges x a b : Set (Sym2 (Fin d → Bool))) :=
      hsq_eq ▸ Finset.mem_coe.mpr (Finset.mem_insert_of_mem hg)
    have hge : g ≠ hypercubeIncidentEdge u i :=
      fun h ↦ notMem_hypercubeSquareOtherEdges_incidentEdge u hki.symm (h ▸ hg)
    exact (Set.mem_insert_iff.mp ((Set.mem_insert_iff.mp (hsub hg_sq)).resolve_left hgf)
      ).resolve_left hge
  · rintro ⟨k, hk, hf_other, hfO, hrest⟩
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hfe : f ≠ hypercubeIncidentEdge u i :=
      fun h ↦ notMem_hypercubeSquareOtherEdges_incidentEdge u hki.symm (h ▸ hf_other)
    refine ⟨⟨hfO, fun h ↦ hfe (Set.mem_singleton_iff.mp h)⟩, fun hfO' ↦ ?_⟩
    obtain ⟨hfH, hfG', hFree''⟩ := mem_openEdgeSet.mp hfO'
    have hG''H := sup_fromEdgeSet_singleton_le_hypercubeGraph hG'H hfH
    have hG''_edges : (G' ⊔ fromEdgeSet {f}).edgeSet = insert f (insert e G.edgeSet) := by
      rw [edgeSet_sup_fromEdgeSet_of_mem_diff ⟨hfH, hfG'⟩, hG'_edges]
    refine (free_hypercubeGraph_two_iff hG''H).mp hFree'' u i k hki.symm fun g hg ↦ ?_
    rw [hG''_edges]
    rcases mem_hypercubeSquareEdges.mp (Finset.mem_coe.mp hg) with hge | hg_other
    · exact hge ▸ Set.mem_insert_of_mem f (Set.mem_insert e G.edgeSet)
    · by_cases hgf : g = f
      · exact hgf ▸ Set.mem_insert f (insert e G.edgeSet)
      · exact Set.mem_insert_of_mem f (Set.mem_insert_of_mem e (hrest g hg_other hgf))

/-- **Exact one-step open-edge removal identity**: for any subgraph `G ≤ hypercubeGraph d` and any
open edge `e ∈ (hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G`, adjoining `e` to `G` removes
`hypercubePathY G e + 1` open edges (`e` itself together with `hypercubePathY G e` newly closed
open edges). -/
theorem ncard_openEdgeSet_sup_fromEdgeSet_add_hypercubePathY {d : ℕ}
    {G : SimpleGraph (Fin d → Bool)} {e : Sym2 (Fin d → Bool)}
    (hGH : G ≤ hypercubeGraph d)
    (he : e ∈ (hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G) :
    ((hypercubeGraph d).openEdgeSet (hypercubeGraph 2) (G ⊔ fromEdgeSet {e})).ncard +
      hypercubePathY G e + 1 =
    ((hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G).ncard := by
  classical
  obtain ⟨heH, heG, -⟩ := mem_openEdgeSet.mp he
  obtain ⟨u, i, rfl⟩ := mem_edgeSet_hypercubeGraph_iff_exists_hypercubeIncidentEdge.mp heH
  let O := (hypercubeGraph d).openEdgeSet (hypercubeGraph 2) G
  let O' := (hypercubeGraph d).openEdgeSet (hypercubeGraph 2)
    (G ⊔ fromEdgeSet {hypercubeIncidentEdge u i})
  have hG'_edges := edgeSet_sup_fromEdgeSet_of_mem_diff ⟨heH, heG⟩
  have hO'_sub : O' ⊆ O \ {hypercubeIncidentEdge u i} := fun f hf ↦ by
    have hf_anti := openEdgeSet_anti_of_le
      (le_sup_left : G ≤ G ⊔ fromEdgeSet {hypercubeIncidentEdge u i}) hf
    exact ⟨hf_anti.1, fun hfe ↦ hf_anti.2
      (hG'_edges ▸ Set.mem_singleton_iff.mp hfe ▸ Set.mem_insert _ _)⟩
  have hdisj_OG : Disjoint O G.edgeSet := disjoint_openEdgeSet_edgeSet _ _ _
  let Yfin : Finset (Fin d) := (Finset.univ.erase i).filter fun k ↦
    ((hypercubeSquareOtherEdges u i k : Set (Sym2 (Fin d → Bool))) ∩ O).ncard = 1 ∧
      ((hypercubeSquareOtherEdges u i k : Set (Sym2 (Fin d → Bool))) ∩ G.edgeSet).ncard = 2
  have hYfin_card : #Yfin = hypercubePathY G (hypercubeIncidentEdge u i) := by
    rw [hypercubePathY_incidentEdge, ← Set.ncard_coe_finset]
    congr 1; ext k; simp only [Yfin, O, Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq]
  let closedFin : Finset (Sym2 (Fin d → Bool)) := Yfin.biUnion fun k ↦
    (hypercubeSquareOtherEdges u i k).filter (· ∈ O)
  have hclosed_eq : (closedFin : Set (Sym2 (Fin d → Bool))) =
      (O \ {hypercubeIncidentEdge u i}) \ O' := by
    ext f
    rw [mem_closed_openEdgeSet_sup_fromEdgeSet_iff hGH he, Finset.mem_coe, Finset.mem_biUnion]
    constructor
    · rintro ⟨k, hkY, hf_filt⟩
      obtain ⟨hk_er, -, h2⟩ := Finset.mem_filter.mp hkY
      obtain ⟨hf_other, hfO⟩ := Finset.mem_filter.mp hf_filt
      have hki : i ≠ k := (Finset.mem_erase.mp hk_er).1.symm
      let Er : Finset (Sym2 (Fin d → Bool)) := (hypercubeSquareOtherEdges u i k).erase f
      have hsub_er : (hypercubeSquareOtherEdges u i k : Set _) ∩ G.edgeSet ⊆ (Er : Set _) :=
        fun g ⟨hgP, hgG⟩ ↦ Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun hgf ↦ Set.disjoint_left.mp hdisj_OG hfO (hgf ▸ hgG), hgP⟩)
      have her_ncard : (Er : Set (Sym2 (Fin d → Bool))).ncard = 2 := by
        rw [Set.ncard_coe_finset, Finset.card_erase_of_mem hf_other,
          card_hypercubeSquareOtherEdges u hki]
      have hEq_G := Set.eq_of_subset_of_ncard_le hsub_er (by rw [h2, her_ncard]) (Set.toFinite _)
      refine ⟨k, hk_er, hf_other, hfO, fun g hgP hgf ↦ ?_⟩
      have hg_er : g ∈ (Er : Set (Sym2 (Fin d → Bool))) :=
        Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hgf, hgP⟩)
      rw [← hEq_G] at hg_er; exact hg_er.2
    · rintro ⟨k, hk_er, hf_other, hfO, hrest⟩
      have hki : i ≠ k := (Finset.mem_erase.mp hk_er).1.symm
      let Er : Finset (Sym2 (Fin d → Bool)) := (hypercubeSquareOtherEdges u i k).erase f
      have hinter_O : (hypercubeSquareOtherEdges u i k : Set _) ∩ O = {f} := by
        ext g; exact ⟨fun ⟨hgP, hgO⟩ ↦ by_contra fun hgf ↦
          Set.disjoint_left.mp hdisj_OG hgO (hrest g hgP hgf),
          fun hgf ↦ hgf ▸ ⟨hf_other, hfO⟩⟩
      have hinter_G : (hypercubeSquareOtherEdges u i k : Set _) ∩ G.edgeSet = (Er : Set _) := by
        ext g; simp only [Set.mem_inter_iff, Finset.mem_coe, Er, Finset.mem_erase]
        exact ⟨fun ⟨hgP, hgG⟩ ↦
            ⟨fun hgf ↦ Set.disjoint_left.mp hdisj_OG hfO (hgf ▸ hgG), hgP⟩,
          fun ⟨hgf, hgP⟩ ↦ ⟨hgP, hrest g hgP hgf⟩⟩
      have hkY : k ∈ Yfin := Finset.mem_filter.mpr ⟨hk_er,
        by rw [hinter_O, Set.ncard_singleton],
        by rw [hinter_G, Set.ncard_coe_finset, Finset.card_erase_of_mem hf_other,
            card_hypercubeSquareOtherEdges u hki]⟩
      exact ⟨k, hkY, Finset.mem_filter.mpr ⟨hf_other, hfO⟩⟩
  have hclosed_card : #closedFin = #Yfin := by
    have hdisj_Y : (Yfin : Set (Fin d)).PairwiseDisjoint
        (fun k ↦ (hypercubeSquareOtherEdges u i k).filter (· ∈ O)) :=
      fun k₁ hk₁ k₂ hk₂ hk ↦ (pairwiseDisjoint_hypercubeSquareOtherEdges u i
        (Finset.mem_filter.mp hk₁).1 (Finset.mem_filter.mp hk₂).1 hk).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [Finset.card_biUnion hdisj_Y]
    have hsum : ∀ k ∈ Yfin, #((hypercubeSquareOtherEdges u i k).filter (· ∈ O)) = 1 :=
      fun k hk ↦ by
        rw [← Set.ncard_coe_finset]
        have hcoe : (((hypercubeSquareOtherEdges u i k).filter (· ∈ O) : Finset _) : Set _) =
            (hypercubeSquareOtherEdges u i k : Set _) ∩ O := by
          ext g; simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff]
        rw [hcoe]; exact (Finset.mem_filter.mp hk).2.1
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul, mul_one]
  have hclosed_ncard : ((O \ {hypercubeIncidentEdge u i}) \ O').ncard =
      hypercubePathY G (hypercubeIncidentEdge u i) := by
    rw [← hclosed_eq, Set.ncard_coe_finset, hclosed_card, hYfin_card]
  have hsplit := Set.ncard_sdiff_add_ncard_of_subset hO'_sub (Set.toFinite _)
  have herase := Set.ncard_sdiff_singleton_add_one (s := O) he (Set.toFinite _)
  change O'.ncard + hypercubePathY G (hypercubeIncidentEdge u i) + 1 = O.ncard; omega
/-- **Isolation vanishing of `hypercubePathY`**: if `G ≤ H'` and both `u` and `v` have degree `0`
in `H'`, then `hypercubePathY G s(u, v) = 0`. -/
theorem hypercubePathY_eq_zero_of_degree_eq_zero {d : ℕ}
    {G H' : SimpleGraph (Fin d → Bool)} {u v : Fin d → Bool}
    [Fintype (H'.neighborSet u)] [Fintype (H'.neighborSet v)]
    (hGH' : G ≤ H') (hu : H'.degree u = 0) (hv : H'.degree v = 0) :
    hypercubePathY G s(u, v) = 0 := by
  by_cases he : s(u, v) ∈ (hypercubeGraph d).edgeSet
  · rw [mem_edgeSet] at he; obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_hypercubeFlip.mp he
    change hypercubePathY G (hypercubeIncidentEdge u i) = 0
    rw [hypercubePathY_incidentEdge, Set.ncard_eq_zero (hs := Set.toFinite _),
      Set.eq_empty_iff_forall_notMem]; rintro k ⟨-, -, h2⟩
    have hu_no : ∀ w, ¬ G.Adj u w := fun w hGw ↦ by
      have hmem : w ∈ H'.neighborFinset u := by rw [mem_neighborFinset]; exact hGH' hGw
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero] at hu
      exact Finset.notMem_empty w (hu ▸ hmem)
    have hv_no : ∀ w, ¬ G.Adj (hypercubeFlip u i) w := fun w hGw ↦ by
      have hmem : w ∈ H'.neighborFinset (hypercubeFlip u i) := by
        rw [mem_neighborFinset]; exact hGH' hGw
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero] at hv
      exact Finset.notMem_empty w (hv ▸ hmem)
    have hsub : (hypercubeSquareOtherEdges u i k : Set (Sym2 (Fin d → Bool))) ∩ G.edgeSet ⊆
        {hypercubeIncidentEdge (hypercubeFlip u k) i} := fun f ⟨hf_mem, hfG⟩ ↦ by
      rcases mem_hypercubeSquareOtherEdges.mp (Finset.mem_coe.mp hf_mem) with rfl | rfl | rfl
      · rw [hypercubeIncidentEdge_def, mem_edgeSet] at hfG; exact (hu_no _ hfG).elim
      · rw [hypercubeIncidentEdge_def, mem_edgeSet] at hfG; exact (hv_no _ hfG).elim
      · exact Set.mem_singleton _
    have hle := (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)
    omega
  · exact hypercubePathY_of_notMem_edgeSet G he
/-- For any edge `s(u, v) ∈ (hypercubeGraph d).edgeSet`, exactly `2 * d - 1` edges of
`hypercubeGraph d` are incident to `u` or `v`. -/
theorem ncard_edgeSet_hypercubeGraph_incident_pair {d : ℕ} {u v : Fin d → Bool}
    (he : s(u, v) ∈ (hypercubeGraph d).edgeSet) :
    {f ∈ (hypercubeGraph d).edgeSet | u ∈ f ∨ v ∈ f}.ncard = 2 * d - 1 := by
  have hadj : (hypercubeGraph d).Adj u v := by rwa [← mem_edgeSet]
  have huv : u ≠ v := hadj.ne
  let Eu : Finset (Sym2 (Fin d → Bool)) := Finset.univ.image (hypercubeIncidentEdge u)
  let Ev : Finset (Sym2 (Fin d → Bool)) := Finset.univ.image (hypercubeIncidentEdge v)
  have hset : {f ∈ (hypercubeGraph d).edgeSet | u ∈ f ∨ v ∈ f} =
      ((Eu ∪ Ev : Finset (Sym2 (Fin d → Bool))) : Set (Sym2 (Fin d → Bool))) := by
    ext f; simp only [Set.mem_ofPred_eq, Finset.coe_union, Set.mem_union, Finset.mem_coe, Eu, Ev,
      Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨hfH, huf | hvf⟩
      · obtain ⟨i, rfl, -⟩ := mem_edgeSet_hypercubeGraph_and_mem_iff_existsUnique.mp ⟨hfH, huf⟩
        exact Or.inl ⟨i, rfl⟩
      · obtain ⟨i, rfl, -⟩ := mem_edgeSet_hypercubeGraph_and_mem_iff_existsUnique.mp ⟨hfH, hvf⟩
        exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [⟨hypercubeIncidentEdge_mem_edgeSet u i,
          Or.inl (mem_hypercubeIncidentEdge.mpr (Or.inl rfl))⟩,
        ⟨hypercubeIncidentEdge_mem_edgeSet v i,
          Or.inr (mem_hypercubeIncidentEdge.mpr (Or.inl rfl))⟩]
  have hEu_card : #Eu = d := by
    rw [Finset.card_image_of_injective _ (hypercubeIncidentEdge_injective u), Finset.card_univ,
      Fintype.card_fin]
  have hEv_card : #Ev = d := by
    rw [Finset.card_image_of_injective _ (hypercubeIncidentEdge_injective v), Finset.card_univ,
      Fintype.card_fin]
  have hinter : Eu ∩ Ev = {s(u, v)} := by
    ext f; simp only [Finset.mem_inter, Finset.mem_singleton, Eu, Ev, Finset.mem_image,
      Finset.mem_univ, true_and]; constructor
    · rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
      have hv_in : v ∈ hypercubeIncidentEdge u i :=
        hj ▸ mem_hypercubeIncidentEdge.mpr (Or.inl rfl)
      rcases mem_hypercubeIncidentEdge.mp hv_in with rfl | rfl; exacts [(huv rfl).elim, rfl]
    · rintro rfl
      obtain ⟨i, hi, -⟩ :=
        mem_edgeSet_hypercubeGraph_and_mem_iff_existsUnique.mp ⟨he, Sym2.mem_mk_left u v⟩
      obtain ⟨j, hj, -⟩ :=
        mem_edgeSet_hypercubeGraph_and_mem_iff_existsUnique.mp ⟨he, Sym2.mem_mk_right u v⟩
      exact ⟨⟨i, hi.symm⟩, ⟨j, hj.symm⟩⟩
  have hsum := Finset.card_union_add_card_inter Eu Ev; rw [hset, Set.ncard_coe_finset]
  rw [hinter, Finset.card_singleton, hEu_card, hEv_card] at hsum; omega
/-- Symmetric two-vertex parity kernel underlying
`Papers.arxiv_1804_09029.hypercubeSquareFreeEdgeColoring`. -/
def hypercubeEdgeParity {d : ℕ} (u v : Fin d → Bool) : Bool :=
  #(Finset.univ.filter fun j : Fin d ↦
      (∃ r : Fin d, j < r ∧ u r ≠ v r) ∧ u j = true ∧ v j = true) % 2 == 1
theorem hypercubeEdgeParity_comm {d : ℕ} (u v : Fin d → Bool) :
    hypercubeEdgeParity u v = hypercubeEdgeParity v u := by
  simp only [hypercubeEdgeParity]; congr 3
  exact Finset.filter_congr fun j _ ↦
    ⟨fun ⟨⟨r, hjr, hne⟩, hu, hv⟩ ↦ ⟨⟨r, hjr, hne.symm⟩, hv, hu⟩,
     fun ⟨⟨r, hjr, hne⟩, hv, hu⟩ ↦ ⟨⟨r, hjr, hne.symm⟩, hu, hv⟩⟩
/-- Explicit $2$-colouring of `(hypercubeGraph d).edgeSet` with no monochromatic copy of
`hypercubeGraph 2`: an edge in direction `i` with shared prefix bits `x j` (`j < i`) receives the
parity of `#{j : Fin d | j < i ∧ x j = true}`. -/
def hypercubeSquareFreeEdgeColoring (d : ℕ) (e : (hypercubeGraph d).edgeSet) : Bool :=
  Sym2.lift ⟨hypercubeEdgeParity, hypercubeEdgeParity_comm⟩ (e : Sym2 (Fin d → Bool))
theorem hypercubeSquareFreeEdgeColoring_def (d : ℕ) (e : (hypercubeGraph d).edgeSet) :
    hypercubeSquareFreeEdgeColoring d e =
      Sym2.lift ⟨hypercubeEdgeParity, hypercubeEdgeParity_comm⟩ (e : Sym2 (Fin d → Bool)) := rfl
@[simp] theorem hypercubeSquareFreeEdgeColoring_incidentEdge {d : ℕ} (x : Fin d → Bool)
    (i : Fin d) : hypercubeSquareFreeEdgeColoring d
      ⟨hypercubeIncidentEdge x i, hypercubeIncidentEdge_mem_edgeSet x i⟩ =
      (#(Finset.univ.filter fun j : Fin d ↦ j < i ∧ x j = true) % 2 == 1) := by
  change hypercubeEdgeParity x (hypercubeFlip x i) = _; simp only [hypercubeEdgeParity]; congr 3
  refine Finset.filter_congr fun j _ ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨r, hjr, hxr⟩, hxj, -⟩
    exact ⟨(by_contra fun hne : r ≠ i ↦ hxr (hypercubeFlip_apply_of_ne x hne).symm) ▸ hjr, hxj⟩
  · rintro ⟨hji, hxj⟩
    exact ⟨⟨i, hji, by simp⟩, hxj, by rw [hypercubeFlip_apply_of_ne x hji.ne, hxj]⟩
theorem hypercubeSquareFreeEdgeColoring_flip_lt {d : ℕ} (x : Fin d → Bool) {i k : Fin d}
    (hik : i < k) : hypercubeSquareFreeEdgeColoring d
      ⟨hypercubeIncidentEdge (hypercubeFlip x i) k,
        hypercubeIncidentEdge_mem_edgeSet (hypercubeFlip x i) k⟩ =
      !hypercubeSquareFreeEdgeColoring d
        ⟨hypercubeIncidentEdge x k, hypercubeIncidentEdge_mem_edgeSet x k⟩ := by
  rw [hypercubeSquareFreeEdgeColoring_incidentEdge, hypercubeSquareFreeEdgeColoring_incidentEdge]
  let S := Finset.univ.filter fun j : Fin d ↦ j < k ∧ x j = true
  let S' := Finset.univ.filter fun j : Fin d ↦ j < k ∧ hypercubeFlip x i j = true
  change (#S' % 2 == 1) = !(#S % 2 == 1); cases hxi : x i
  · have hS' : S' = insert i S := by
      ext j; by_cases hji : j = i
      · subst hji; simp [S, S', hik, hxi]
      · simp [S, S', hji]
    rw [hS', Finset.card_insert_of_notMem (by simp [S, hxi])]
    have hmod : (#S + 1) % 2 ≠ #S % 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one #S with h0 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (#S + 1) with h0' | h1' <;> simp_all
  · have hS' : S' = S.erase i := by
      ext j; by_cases hji : j = i
      · subst hji; simp [S, S', hxi]
      · simp [S, S', hji]
    have hcard := Finset.card_erase_add_one (by simp [S, hik, hxi] : i ∈ S)
    rw [hS']; have hmod : #(S.erase i) % 2 ≠ #S % 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one #S with h0 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one #(S.erase i) with h0' | h1' <;> simp_all
/-- **Every copy of $Q_2$ in $Q_d$ is bi-coloured under `hypercubeSquareFreeEdgeColoring`**: for
every `d : ℕ` and every copy `c : (hypercubeGraph 2).Copy (hypercubeGraph d)`, both `true` and
`false` appear among the colours of the four edges of `c`. -/
theorem exists_true_and_exists_false_hypercubeSquareFreeEdgeColoring (d : ℕ)
    (c : (hypercubeGraph 2).Copy (hypercubeGraph d)) :
    (∃ e : (hypercubeGraph d).edgeSet,
      (e : Sym2 (Fin d → Bool)) ∈ Sym2.map c '' (hypercubeGraph 2).edgeSet ∧
      hypercubeSquareFreeEdgeColoring d e = true) ∧
    (∃ e : (hypercubeGraph d).edgeSet,
      (e : Sym2 (Fin d → Bool)) ∈ Sym2.map c '' (hypercubeGraph 2).edgeSet ∧
      hypercubeSquareFreeEdgeColoring d e = false) := by
  obtain ⟨x, i, k, hik, hEq⟩ := exists_hypercubeSquareEdges_of_copy c
  have hpair : ∀ (a b : Fin d), a < b →
      (∃ e : (hypercubeGraph d).edgeSet,
        (e : Sym2 (Fin d → Bool)) ∈ (hypercubeSquareEdges x a b : Set (Sym2 (Fin d → Bool))) ∧
        hypercubeSquareFreeEdgeColoring d e = true) ∧
      (∃ e : (hypercubeGraph d).edgeSet,
        (e : Sym2 (Fin d → Bool)) ∈ (hypercubeSquareEdges x a b : Set (Sym2 (Fin d → Bool))) ∧
        hypercubeSquareFreeEdgeColoring d e = false) := by
    intro a b hab
    let e₁ : (hypercubeGraph d).edgeSet :=
      ⟨hypercubeIncidentEdge x b, hypercubeIncidentEdge_mem_edgeSet x b⟩
    let e₂ : (hypercubeGraph d).edgeSet :=
      ⟨hypercubeIncidentEdge (hypercubeFlip x a) b,
        hypercubeIncidentEdge_mem_edgeSet (hypercubeFlip x a) b⟩
    have he₁ : (e₁ : Sym2 (Fin d → Bool)) ∈ (hypercubeSquareEdges x a b : Set _) :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (mem_hypercubeSquareOtherEdges.mpr (Or.inl rfl)))
    have he₂ : (e₂ : Sym2 (Fin d → Bool)) ∈ (hypercubeSquareEdges x a b : Set _) :=
      Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (mem_hypercubeSquareOtherEdges.mpr (Or.inr (Or.inl rfl))))
    have hopp := hypercubeSquareFreeEdgeColoring_flip_lt x hab
    cases hc₁ : hypercubeSquareFreeEdgeColoring d e₁
    · exact ⟨⟨e₂, he₂, by simp [e₁, e₂, hopp, hc₁]⟩, ⟨e₁, he₁, hc₁⟩⟩
    · exact ⟨⟨e₁, he₁, hc₁⟩, ⟨e₂, he₂, by simp [e₁, e₂, hopp, hc₁]⟩⟩
  rw [hEq]; rcases lt_or_gt_of_ne hik with hlt | hgt
  · exact hpair i k hlt
  · exact hypercubeSquareEdges_comm x i k ▸ hpair k i hgt
/-- Both colour-class subgraphs of `hypercubeSquareFreeEdgeColoring d` are
`(hypercubeGraph 2)`-free for every dimension `d : ℕ`. -/
theorem free_hypercubeGraph_two_fromEdgeSet_hypercubeSquareFreeEdgeColoring (d : ℕ) (b : Bool) :
    (hypercubeGraph 2).Free (fromEdgeSet
      ((Subtype.val : (hypercubeGraph d).edgeSet → Sym2 (Fin d → Bool)) ''
        {e | hypercubeSquareFreeEdgeColoring d e = b})) := by
  let S : Set (Sym2 (Fin d → Bool)) :=
    (Subtype.val : (hypercubeGraph d).edgeSet → Sym2 (Fin d → Bool)) ''
      {e | hypercubeSquareFreeEdgeColoring d e = b}
  have hSH : fromEdgeSet S ≤ hypercubeGraph d := by
    intro u v huv; rw [fromEdgeSet_adj] at huv
    obtain ⟨e, -, he⟩ := huv.1; rw [← mem_edgeSet, ← he]; exact e.2
  rintro ⟨c⟩
  let c' : (hypercubeGraph 2).Copy (hypercubeGraph d) :=
    SimpleGraph.Copy.mk { toFun := c, map_rel' := fun h ↦ hSH (c.toHom.map_adj h) } c.injective
  obtain ⟨h_true, h_false⟩ := exists_true_and_exists_false_hypercubeSquareFreeEdgeColoring d c'
  have hmono : ∀ e : (hypercubeGraph d).edgeSet,
      (e : Sym2 (Fin d → Bool)) ∈ Sym2.map c' '' (hypercubeGraph 2).edgeSet →
      hypercubeSquareFreeEdgeColoring d e = b := by
    rintro e ⟨f, hf, hfe⟩; induction f using Sym2.ind with | _ u v =>
    rw [mem_edgeSet] at hf
    have hadj : (fromEdgeSet S).Adj (c u) (c v) := c.toHom.map_adj hf
    rw [fromEdgeSet_adj] at hadj; obtain ⟨e', he'_col, he'_val⟩ := hadj.1
    exact Subtype.ext (he'_val.trans hfe) ▸ he'_col
  cases b
  · obtain ⟨e, he_mem, he_col⟩ := h_true
    exact Bool.false_ne_true ((hmono e he_mem).symm.trans he_col)
  · obtain ⟨e, he_mem, he_col⟩ := h_false
    exact Bool.false_ne_true (he_col.symm.trans (hmono e he_mem))
end OpenPathsAndColoring

end Papers.arxiv_1804_09029
