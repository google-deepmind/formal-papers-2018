module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Estrada-Moreno, "On the
   $k$-partition dimension of graphs", arXiv:1805.04966, https://arxiv.org/abs/1805.04966.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1805_04966.PathPartitions

/-!
# The Figure 2 Tree (`fig2Tree`) and Caption Discrepancy

This module formalizes the 10-vertex non-path tree `fig2Tree` from Section 4.1 (Figure 2,
`main.tex:405-437`) of `arXiv:1805.04966v2`, computes its exterior major vertices, terminal
degrees, minimum terminal distances, $\varsigma(T) = 2$, and $\dim_2(T) = 4$, proves that the
caption's 5-part partition `fig2CaptionPartition` is a $2$-partition generator, and constructs the
4-part $2$-partition generator `fig2WitnessPartition` showing
$\mathrm{pd}_2(T) = 4 < 5 = \dim_2(T) + 1$.

## Main declarations

* `Papers.arxiv_1805_04966.fig2AdjList`, `Papers.arxiv_1805_04966.fig2Tree`,
  `Papers.arxiv_1805_04966.fig2Tree_isTree`,
  `Papers.arxiv_1805_04966.not_iso_pathGraph_fig2Tree`
* `Papers.arxiv_1805_04966.exteriorMajorSet_fig2Tree`,
  `Papers.arxiv_1805_04966.terminalDegree_fig2Tree_two`,
  `Papers.arxiv_1805_04966.terminalDegree_fig2Tree_seven`,
  `Papers.arxiv_1805_04966.minTerminalDist_fig2Tree_two`,
  `Papers.arxiv_1805_04966.minTerminalDist_fig2Tree_seven`,
  `Papers.arxiv_1805_04966.globalVarsigma_fig2Tree`
* `Papers.arxiv_1805_04966.kMetricDim_fig2Tree_two`
* `Papers.arxiv_1805_04966.fig2CaptionPartition`,
  `Papers.arxiv_1805_04966.fig2WitnessPartition`,
  `Papers.arxiv_1805_04966.four_le_kPartitionDim_fig2Tree_two`,
  `Papers.arxiv_1805_04966.kPartitionDim_fig2Tree_two`,
  `Papers.arxiv_1805_04966.not_isKPartitionBasis_fig2CaptionPartition`,
  `Papers.arxiv_1805_04966.kPartitionDim_fig2Tree_two_lt`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.04966v2`), Section 4.1:
* Figure 2 (`main.tex:405-437, 633`): `fig2Tree` and its invariants.

## Formalization notes

* In `main.tex:405, 435` (Figure 2), the prose and caption state that
  `{{1}, {2}, {3, 4, 5, 6, 7, 8}, {9}, {10}}` (`fig2CaptionPartition`) is a $2$-partition basis
  of `fig2Tree` attaining the upper bound $\mathrm{pd}_2(T) = 5 = \dim_2(T) + 1$ (while
  `main.tex:633` accurately notes that the two upper bounds themselves coincide at
  $\dim_2(T) + 1 = 5$). In fact, `fig2WitnessPartition` (`{{0}, {1}, {6, 8}, {2, 3, 4, 5, 7, 9}}`)
  is a $4$-part $2$-partition generator and no $3$-part $2$-partition generator exists, so
  `kPartitionDim fig2Tree 2 = 4 < 5`.
-/

@[expose] public section

namespace Papers.arxiv_1805_04966

open SimpleGraph

section Fig2Tree

/-- Computable adjacency-list representation of the 10-vertex non-path tree `fig2Tree`
(vertices `1..10` indexed as `0..9 : Fin 10`). -/
def fig2AdjList : AdjListGraph 10 where
  adj i := match i.val with
    | 0 => [2] | 1 => [2] | 2 => [0, 1, 3] | 3 => [2, 4] | 4 => [3, 5]
    | 5 => [4, 6, 7] | 6 => [5] | 7 => [5, 8, 9] | 8 => [7] | _ => [7]

/-- Definitional expansion of `fig2AdjList`. -/
theorem fig2AdjList_def (i : Fin 10) :
    fig2AdjList.adj i = match i.val with
      | 0 => [2] | 1 => [2] | 2 => [0, 1, 3] | 3 => [2, 4] | 4 => [3, 5]
      | 5 => [4, 6, 7] | 6 => [5] | 7 => [5, 8, 9] | 8 => [7] | _ => [7] := rfl

/-- The 10-vertex non-path tree `fig2Tree` on `Fin 10`. -/
def fig2Tree : SimpleGraph (Fin 10) where
  Adj u v := v ∈ fig2AdjList.adj u
  symm := ⟨(by decide : ∀ u v : Fin 10, v ∈ fig2AdjList.adj u → u ∈ fig2AdjList.adj v)⟩
  loopless := ⟨(by decide : ∀ u : Fin 10, u ∉ fig2AdjList.adj u)⟩

/-- Definitional expansion of `fig2Tree` adjacency. -/
theorem fig2Tree_adj_iff (u v : Fin 10) : fig2Tree.Adj u v ↔ v ∈ fig2AdjList.adj u := Iff.rfl

/-- Decidable adjacency instance for `fig2Tree`. -/
instance instDecidableRelFig2TreeAdj : DecidableRel fig2Tree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v ∈ fig2AdjList.adj u))

/-- `fig2AdjList` is a valid adjacency-list representation of `fig2Tree`. -/
theorem fig2AdjList_represents : fig2AdjList.Represents fig2Tree := by
  rw [AdjListGraph.represents_iff]
  have hnd : ∀ u : Fin 10, (fig2AdjList.adj u).Nodup := by decide
  exact fun u ↦ ⟨hnd u, fun _ ↦ Iff.rfl⟩

private lemma fig2Tree_connected : fig2Tree.Connected := by
  rw [connected_iff_exists_forall_reachable]; refine ⟨0, fun v ↦ ?_⟩
  have step : ∀ a b : Fin 10, fig2Tree.Adj a b → fig2Tree.Reachable 0 a →
      fig2Tree.Reachable 0 b := fun _ _ h r ↦ r.trans h.reachable
  have r0 : fig2Tree.Reachable 0 0 := Reachable.refl 0
  have r2 := step 0 2 (by decide) r0
  have r1 := step 2 1 (by decide) r2; have r3 := step 2 3 (by decide) r2
  have r4 := step 3 4 (by decide) r3; have r5 := step 4 5 (by decide) r4
  have r6 := step 5 6 (by decide) r5; have r7 := step 5 7 (by decide) r5
  have r8 := step 7 8 (by decide) r7; have r9 := step 7 9 (by decide) r7
  fin_cases v <;> assumption

private lemma fig2Tree_degree_eq (v : Fin 10) : fig2Tree.degree v = (fig2AdjList.adj v).length :=
  (fig2AdjList_represents.length_adj_eq_degree v).symm

/-- `fig2Tree` is a tree. -/
theorem fig2Tree_isTree : fig2Tree.IsTree := by
  rw [isTree_iff_connected_and_card]; refine ⟨fig2Tree_connected, ?_⟩
  have hhand := fig2Tree.sum_degrees_eq_twice_card_edges
  have hsum : ∑ u : Fin 10, fig2Tree.degree u = 18 := by
    rw [Finset.sum_congr rfl fun u _ ↦ fig2Tree_degree_eq u]; decide
  rw [hsum] at hhand
  have hcard : fig2Tree.edgeFinset.card = 9 := by omega
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hcard,
    Fintype.card_fin]

/-- `fig2Tree` is not isomorphic to `pathGraph 10`. -/
theorem not_iso_pathGraph_fig2Tree : ¬ Nonempty (fig2Tree ≃g pathGraph 10) := by
  have hmaj : ∃ v : Fin 10, IsMajorVertex fig2Tree v := by
    refine ⟨2, ?_⟩
    rw [isMajorVertex_def, fig2Tree_degree_eq]
    decide
  have h := not_iso_pathGraph_of_exists_majorVertex hmaj
  rwa [Fintype.card_fin] at h

private def fig2BfsDist (w u : Fin 10) : ℕ := ((adjListBfs fig2AdjList w).1 u).getD 0

private lemma fig2BfsDist_eq_dist (w u : Fin 10) : fig2BfsDist w u = fig2Tree.dist w u := by
  rw [fig2BfsDist, adjListBfs_dist_eq fig2AdjList_represents fig2Tree_connected w u,
    Option.getD_some]

private def fig2IsMajorBool (w : Fin 10) : Bool := decide (3 ≤ (fig2AdjList.adj w).length)

private def fig2IsTerminalBool (u w : Fin 10) : Bool :=
  decide ((fig2AdjList.adj u).length = 1) && fig2IsMajorBool w &&
    ((List.finRange 10).filter (fun w' ↦ fig2IsMajorBool w' && decide (w' ≠ w))).all
      fun w' ↦ decide (fig2BfsDist w u < fig2BfsDist w' u)

private lemma fig2IsTerminalBool_eq_true_iff (u w : Fin 10) :
    fig2IsTerminalBool u w = true ↔ IsTerminalOf fig2Tree u w := by
  rw [isTerminalOf_iff_dist_of_connected fig2Tree_connected]
  simp only [fig2IsTerminalBool, fig2IsMajorBool, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_filter, List.mem_finRange, true_and, and_imp,
    fig2BfsDist_eq_dist, SimpleGraph.dist_comm, fig2Tree_degree_eq, isMajorVertex_def]
  tauto

private def fig2TerminalList (w : Fin 10) : List (Fin 10) :=
  (List.finRange 10).filter fun u ↦ fig2IsTerminalBool u w

private lemma fig2TerminalList_nodup (w : Fin 10) : (fig2TerminalList w).Nodup :=
  (List.nodup_finRange 10).filter _

private lemma mem_fig2TerminalList_iff (u w : Fin 10) :
    u ∈ fig2TerminalList w ↔ u ∈ terminalVertices fig2Tree w := by
  simp [fig2TerminalList, fig2IsTerminalBool_eq_true_iff]

private lemma terminalDegree_fig2Tree_eq (w : Fin 10) :
    terminalDegree fig2Tree w = (fig2TerminalList w).length := by
  have hcoe : ((fig2TerminalList w).toFinset : Set (Fin 10)) = terminalVertices fig2Tree w := by
    ext u; simp [mem_fig2TerminalList_iff]
  rw [terminalDegree_def, ← hcoe, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (fig2TerminalList_nodup w)]

private lemma mem_exteriorMajorSet_fig2Tree_iff (w : Fin 10) :
    w ∈ exteriorMajorSet fig2Tree ↔
      fig2IsMajorBool w = true ∧ 2 ≤ (fig2TerminalList w).length := by
  rw [mem_exteriorMajorSet_iff, isMajorVertex_def, fig2Tree_degree_eq, terminalDegree_fig2Tree_eq]
  simp [fig2IsMajorBool]

/-- The exterior major vertex set of `fig2Tree` is `{2, 7}`. -/
theorem exteriorMajorSet_fig2Tree : exteriorMajorSet fig2Tree = ({2, 7} : Set (Fin 10)) := by
  ext w; rw [mem_exteriorMajorSet_fig2Tree_iff]; fin_cases w <;> decide

/-- The terminal degree of vertex `2` in `fig2Tree` is `2`. -/
theorem terminalDegree_fig2Tree_two : terminalDegree fig2Tree 2 = 2 := by
  rw [terminalDegree_fig2Tree_eq]; decide

/-- The terminal degree of vertex `7` in `fig2Tree` is `2`. -/
theorem terminalDegree_fig2Tree_seven : terminalDegree fig2Tree 7 = 2 := by
  rw [terminalDegree_fig2Tree_eq]; decide

private lemma minTerminalDist_fig2Tree_eq {w u₀ : Fin 10} (hw : 1 ≤ terminalDegree fig2Tree w)
    (hu₀ : u₀ ∈ fig2TerminalList w) (hd : fig2BfsDist w u₀ = 1)
    (hle : ∀ u ∈ fig2TerminalList w, 1 ≤ fig2BfsDist w u) : minTerminalDist fig2Tree w = 1 := by
  have hup : minTerminalDist fig2Tree w ≤ 1 := by
    have h := minTerminalDist_le_dist ((mem_fig2TerminalList_iff u₀ w).mp hu₀)
    rwa [SimpleGraph.dist_comm (G := fig2Tree) (u := u₀) (v := w), ← fig2BfsDist_eq_dist, hd] at h
  have hlo : 1 ≤ minTerminalDist fig2Tree w := by
    obtain ⟨u, hu, heq⟩ := exists_mem_terminalVertices_dist_eq_minTerminalDist hw
    rw [← heq, SimpleGraph.dist_comm (G := fig2Tree) (u := u) (v := w), ← fig2BfsDist_eq_dist]
    exact hle u ((mem_fig2TerminalList_iff u w).mpr hu)
  exact le_antisymm hup hlo

/-- The minimum terminal distance `l(2)` in `fig2Tree` is `1`. -/
theorem minTerminalDist_fig2Tree_two : minTerminalDist fig2Tree 2 = 1 :=
  minTerminalDist_fig2Tree_eq (u₀ := 0) (by rw [terminalDegree_fig2Tree_two]; decide)
    (by decide) (by decide) (by decide)

/-- The minimum terminal distance `l(7)` in `fig2Tree` is `1`. -/
theorem minTerminalDist_fig2Tree_seven : minTerminalDist fig2Tree 7 = 1 :=
  minTerminalDist_fig2Tree_eq (u₀ := 8) (by rw [terminalDegree_fig2Tree_seven]; decide)
    (by decide) (by decide) (by decide)

private lemma localVarsigma_fig2Tree_eq {w u₁ u₂ : Fin 10}
    (hw : w ∈ exteriorMajorSet fig2Tree) (hu₁ : u₁ ∈ fig2TerminalList w)
    (hu₂ : u₂ ∈ fig2TerminalList w) (hne : u₁ ≠ u₂) (hsum : fig2BfsDist w u₁ + fig2BfsDist w u₂ = 2)
    (hd : ∀ a ∈ fig2TerminalList w, ∀ b ∈ fig2TerminalList w, a ≠ b →
      2 ≤ fig2BfsDist w a + fig2BfsDist w b) : localVarsigma fig2Tree w = 2 := by
  have hle : localVarsigma fig2Tree w ≤ 2 := by
    have h := localVarsigma_le_add_dist ((mem_fig2TerminalList_iff u₁ w).mp hu₁)
      ((mem_fig2TerminalList_iff u₂ w).mp hu₂) hne
    rwa [SimpleGraph.dist_comm (G := fig2Tree) (u := u₁) (v := w), ← fig2BfsDist_eq_dist,
      ← fig2BfsDist_eq_dist, hsum] at h
  have hge : 2 ≤ localVarsigma fig2Tree w := by
    obtain ⟨u, hu, v, hv, huv, heq⟩ := exists_mem_terminalVertices_localVarsigma hw; rw [← heq]
    have h := hd u ((mem_fig2TerminalList_iff u w).mpr hu)
      v ((mem_fig2TerminalList_iff v w).mpr hv) huv
    rwa [fig2BfsDist_eq_dist, fig2BfsDist_eq_dist,
      SimpleGraph.dist_comm (G := fig2Tree) (u := w) (v := u)] at h
  exact le_antisymm hle hge

/-- The global $\varsigma$-parameter of `fig2Tree` equals `2`. -/
theorem globalVarsigma_fig2Tree : globalVarsigma fig2Tree = 2 := by
  have hM : (exteriorMajorSet fig2Tree).Nonempty := by
    rw [exteriorMajorSet_fig2Tree]; exact ⟨2, by simp⟩
  obtain ⟨w, hw, hw_eq⟩ := exists_mem_exteriorMajorSet_globalVarsigma hM
  rw [← hw_eq]; rw [exteriorMajorSet_fig2Tree] at hw
  rcases hw with rfl | rfl
  · exact localVarsigma_fig2Tree_eq (u₁ := 0) (u₂ := 1) (by rw [exteriorMajorSet_fig2Tree]; simp)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact localVarsigma_fig2Tree_eq (u₁ := 8) (u₂ := 9) (by rw [exteriorMajorSet_fig2Tree]; simp)
      (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma fig2_leaves_basis_isKMetricGenerator :
    IsKMetricGenerator fig2Tree 2 (({0, 1, 8, 9} : Finset (Fin 10)) : Set (Fin 10)) := by
  rw [isKMetricGenerator_two_iff,
    fig2Tree_connected.isFaultTolerantMetricGenerator_iff_exists_two_dist]
  have hchk : ∀ x y : Fin 10, x ≠ y →
      1 < (({0, 1, 8, 9} : Finset (Fin 10)).filter fun v ↦
        decide (fig2BfsDist v x ≠ fig2BfsDist v y)).card := by decide
  intro x y hxy; obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (hchk x y hxy)
  rw [Finset.mem_filter, decide_eq_true_eq, fig2BfsDist_eq_dist, fig2BfsDist_eq_dist] at hu hv
  exact ⟨u, Finset.mem_coe.mpr hu.1, v, Finset.mem_coe.mpr hv.1, huv, hu.2, hv.2⟩

private lemma fig2_twins01 : fig2Tree.IsTwin 0 1 := by
  rw [isTwin_iff_forall_adj_of_ne]; refine ⟨by decide, fun w hw0 hw1 ↦ ?_⟩
  fin_cases w <;> simp_all [fig2Tree_adj_iff, fig2AdjList]

private lemma fig2_twins89 : fig2Tree.IsTwin 8 9 := by
  rw [isTwin_iff_forall_adj_of_ne]; refine ⟨by decide, fun w hw8 hw9 ↦ ?_⟩
  fin_cases w <;> simp_all [fig2Tree_adj_iff, fig2AdjList]

/-- The $2$-metric dimension of `fig2Tree` equals `4`. -/
theorem kMetricDim_fig2Tree_two : kMetricDim fig2Tree 2 = 4 := by
  have hupper : kMetricDim fig2Tree 2 ≤ 4 :=
    (kMetricDim_le_of_isKMetricGenerator fig2_leaves_basis_isKMetricGenerator).trans_eq (by decide)
  refine le_antisymm hupper ?_
  obtain ⟨S, hScard, hS⟩ := exists_finset_card_eq_kMetricDim (two_le_minDistinguishingCard fig2Tree)
  rw [isKMetricGenerator_two_iff] at hS
  have hsub : ({0, 1, 8, 9} : Finset (Fin 10)) ⊆ S := fun v hv ↦ by
    apply hS.twinVertices_subset
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨1, fig2_twins01⟩
    · exact ⟨0, fig2_twins01.symm⟩
    · exact ⟨9, fig2_twins89⟩
    · exact ⟨8, fig2_twins89.symm⟩
  exact hScard ▸ le_trans (by decide : 4 ≤ ({0, 1, 8, 9} : Finset (Fin 10)).card)
    (Finset.card_le_card hsub)

private lemma isPartition_of_tag {m : ℕ} (part : Fin m → Set (Fin 10)) (tag : Fin 10 → Fin m)
    (hmem : ∀ x j, x ∈ part j ↔ tag x = j) (hsurj : ∀ j, ∃ x, tag x = j) :
    Setoid.IsPartition ((Finset.univ.image part : Finset (Set (Fin 10))) : Set (Set (Fin 10))) ∧
      (Finset.univ.image part).card = m := by
  classical
  have hinj : Function.Injective part := fun i j heq ↦ by
    obtain ⟨x, hx⟩ := hsurj i; exact hx.symm.trans ((hmem x j).mp (heq ▸ (hmem x i).mpr hx))
  refine ⟨⟨?_, fun a ↦ ?_⟩, ?_⟩
  · intro h0; simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at h0
    obtain ⟨j, hj⟩ := h0; obtain ⟨x, hx⟩ := hsurj j
    have : x ∈ (∅ : Set (Fin 10)) := hj ▸ (hmem x j).mpr hx; exact this
  · refine ⟨part (tag a), ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        (hmem a (tag a)).mpr rfl⟩, fun S ⟨hSP, haS⟩ ↦ ?_⟩
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hSP
    obtain ⟨j, rfl⟩ := hSP; rw [(hmem a j).mp haS]
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private def fig2CapPart : Fin 5 → Set (Fin 10)
  | 0 => {0} | 1 => {1} | 2 => {2, 3, 4, 5, 6, 7} | 3 => {8} | 4 => {9}

private def fig2CapTag : Fin 10 → Fin 5
  | 0 => 0 | 1 => 1 | 8 => 3 | 9 => 4 | _ => 2

/-- The $5$-part partition `{{0}, {1}, {2, 3, 4, 5, 6, 7}, {8}, {9}}` of `fig2Tree`. -/
noncomputable def fig2CaptionPartition : Finset (Set (Fin 10)) :=
  {{0}, {1}, {2, 3, 4, 5, 6, 7}, {8}, {9}}

/-- Definitional expansion of `fig2CaptionPartition`. -/
theorem fig2CaptionPartition_def :
    fig2CaptionPartition = ({{0}, {1}, {2, 3, 4, 5, 6, 7}, {8}, {9}} : Finset (Set (Fin 10))) :=
  rfl

private lemma fig2CaptionPartition_eq_image :
    fig2CaptionPartition = Finset.univ.image fig2CapPart := by
  classical
  ext S
  simp only [fig2CaptionPartition, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, fun ⟨j, hj⟩ ↦ by subst hj; fin_cases j <;> simp [fig2CapPart]⟩
  rintro (rfl | rfl | rfl | rfl | rfl) <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩

/-- `fig2CaptionPartition` has cardinality `5`. -/
theorem fig2CaptionPartition_card : fig2CaptionPartition.card = 5 := by
  rw [fig2CaptionPartition_eq_image]
  exact (isPartition_of_tag fig2CapPart fig2CapTag
    (fun x j ↦ by fin_cases j <;> fin_cases x <;> simp [fig2CapPart, fig2CapTag]) (by decide)).2

/-- `fig2CaptionPartition` is a $2$-partition generator of `fig2Tree`. -/
theorem fig2CaptionPartition_isKPartitionGenerator :
    IsKPartitionGenerator fig2Tree 2 (fig2CaptionPartition : Set (Set (Fin 10))) := by
  rw [isKPartitionGenerator_iff_same_part_of_le_two _ le_rfl]
  have hpart := fig2CaptionPartition_eq_image ▸ (isPartition_of_tag fig2CapPart fig2CapTag
    (fun x j ↦ by fin_cases j <;> fin_cases x <;> simp [fig2CapPart, fig2CapTag]) (by decide)).1
  refine ⟨hpart, fun S _ x y _ _ hxy ↦ ?_⟩
  have hgen := (isKMetricGenerator_two_iff _ _).mp fig2_leaves_basis_isKMetricGenerator
  rw [isFaultTolerantMetricGenerator_iff_exists_two] at hgen
  obtain ⟨u, hu, v, hv, huv, hdu, hdv⟩ := hgen hxy
  have huv_set : ({u} : Set (Fin 10)) ≠ {v} := fun h ↦ huv (Set.singleton_eq_singleton_iff.mp h)
  have hmem : ∀ w ∈ ({0, 1, 8, 9} : Finset (Fin 10)),
      ({w} : Set (Fin 10)) ∈ (fig2CaptionPartition : Set (Set (Fin 10))) := fun w hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp [fig2CaptionPartition]
  refine ⟨{{u}, {v}}, ?_, Finset.card_pair huv_set, fun T hT ↦ ?_⟩
  · intro T hT; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl <;> exact hmem _ (by assumption)
  · rcases Finset.mem_insert.mp hT with rfl | hT'
    · simpa [setEDist_singleton, SimpleGraph.edist_comm] using hdu
    · rw [Finset.mem_singleton.mp hT']; simpa [setEDist_singleton, SimpleGraph.edist_comm] using hdv

private def fig2WitPart : Fin 4 → Set (Fin 10)
  | 0 => {0} | 1 => {1} | 2 => {6, 8} | 3 => {2, 3, 4, 5, 7, 9}

private def fig2WitTag : Fin 10 → Fin 4
  | 0 => 0 | 1 => 1 | 6 => 2 | 8 => 2 | _ => 3

/-- The $4$-part $2$-partition generator `{{0}, {1}, {6, 8}, {2, 3, 4, 5, 7, 9}}` of `fig2Tree`.
-/
noncomputable def fig2WitnessPartition : Finset (Set (Fin 10)) :=
  {{0}, {1}, {6, 8}, {2, 3, 4, 5, 7, 9}}

/-- Definitional expansion of `fig2WitnessPartition`. -/
theorem fig2WitnessPartition_def :
    fig2WitnessPartition = ({{0}, {1}, {6, 8}, {2, 3, 4, 5, 7, 9}} : Finset (Set (Fin 10))) := rfl

private lemma fig2WitnessPartition_eq_image :
    fig2WitnessPartition = Finset.univ.image fig2WitPart := by
  classical
  ext S
  simp only [fig2WitnessPartition, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, fun ⟨j, hj⟩ ↦ by subst hj; fin_cases j <;> simp [fig2WitPart]⟩
  rintro (rfl | rfl | rfl | rfl) <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

/-- `fig2WitnessPartition` has cardinality `4`. -/
theorem fig2WitnessPartition_card : fig2WitnessPartition.card = 4 := by
  rw [fig2WitnessPartition_eq_image]
  exact (isPartition_of_tag fig2WitPart fig2WitTag
    (fun x j ↦ by fin_cases j <;> fin_cases x <;> simp [fig2WitPart, fig2WitTag]) (by decide)).2

/-- `fig2WitnessPartition` is a $2$-partition generator of `fig2Tree`. -/
theorem fig2WitnessPartition_isKPartitionGenerator :
    IsKPartitionGenerator fig2Tree 2 (fig2WitnessPartition : Set (Set (Fin 10))) := by
  rw [isKPartitionGenerator_iff_same_part_of_le_two _ le_rfl]
  have hpart := fig2WitnessPartition_eq_image ▸ (isPartition_of_tag fig2WitPart fig2WitTag
    (fun x j ↦ by fin_cases j <;> fin_cases x <;> simp [fig2WitPart, fig2WitTag]) (by decide)).1
  have h01_sep : ∀ x y : Fin 10, x ≠ y →
      ((x ∈ ([6, 8] : List (Fin 10)) ∧ y ∈ ([6, 8] : List (Fin 10))) ∨
       (x ∈ ([2, 3, 4, 5, 7, 9] : List (Fin 10)) ∧ y ∈ ([2, 3, 4, 5, 7, 9] : List (Fin 10)))) →
      fig2BfsDist 0 x ≠ fig2BfsDist 0 y ∧ fig2BfsDist 1 x ≠ fig2BfsDist 1 y := by decide
  have h01_ne : ({(0 : Fin 10)} : Set (Fin 10)) ≠ {1} := fun h ↦ by
    have h0 : (0 : Fin 10) ∈ ({(1 : Fin 10)} : Set (Fin 10)) := h ▸ Set.mem_singleton 0; simp at h0
  refine ⟨hpart, fun S hSP x y hx hy hxy ↦ ?_⟩
  have hdist : fig2BfsDist 0 x ≠ fig2BfsDist 0 y ∧ fig2BfsDist 1 x ≠ fig2BfsDist 1 y := by
    simp only [fig2WitnessPartition, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hSP
    rcases hSP with rfl | rfl | rfl | rfl
    · exact absurd ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm) hxy
    · exact absurd ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm) hxy
    · exact h01_sep x y hxy (Or.inl ⟨by simpa using hx, by simpa using hy⟩)
    · exact h01_sep x y hxy (Or.inr ⟨by simpa using hx, by simpa using hy⟩)
  refine ⟨{{0}, {1}}, ?_, Finset.card_pair h01_ne, fun T hT ↦ ?_⟩
  · intro T hT; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl <;> simp [fig2WitnessPartition]
  · rw [fig2BfsDist_eq_dist, fig2BfsDist_eq_dist, fig2BfsDist_eq_dist, fig2BfsDist_eq_dist] at hdist
    have hd : ∀ v : Fin 10, fig2Tree.dist v x ≠ fig2Tree.dist v y →
        setEDist fig2Tree x {v} ≠ setEDist fig2Tree y {v} := fun v hv ↦ by
      rw [setEDist_singleton, setEDist_singleton,
        ← (fig2Tree_connected _ _).coe_dist_eq_edist,
        ← (fig2Tree_connected _ _).coe_dist_eq_edist, Nat.cast_injective.ne_iff,
        SimpleGraph.dist_comm (G := fig2Tree) (u := x) (v := v),
        SimpleGraph.dist_comm (G := fig2Tree) (u := y) (v := v)]
      exact hv
    rcases Finset.mem_insert.mp hT with rfl | hT'
    · exact hd 0 hdist.1
    · rw [Finset.mem_singleton.mp hT']; exact hd 1 hdist.2

private lemma setEDist_eq_one_of_mem_adj {V : Type*} {G : SimpleGraph V}
    {P : Set (Set V)} (hP : Setoid.IsPartition P) {A B : Set V} (hA : A ∈ P) (hB : B ∈ P)
    (hAB : A ≠ B) {u v : V} (hu : u ∈ A) (hv : v ∈ B) (huv : G.Adj u v) :
    setEDist G u B = 1 := by
  have hle := (setEDist_le_edist hv).trans_eq (edist_eq_one_iff_adj.mpr huv)
  have huB : u ∉ B := Set.disjoint_left.mp (hP.pairwiseDisjoint hA hB hAB) hu
  have hne0 : setEDist G u B ≠ 0 := mt setEDist_eq_zero_iff.mp huB
  cases hx : setEDist G u B using ENat.recTopCoe with
  | top => rw [hx] at hle; exact absurd hle (by decide)
  | coe m =>
    rw [hx] at hle hne0
    have hm0 : m ≠ 0 := fun h ↦ hne0 (by simp [h])
    have hm1 : m ≤ 1 := by exact_mod_cast hle
    have hm_eq : m = 1 := by omega
    subst hm_eq; rfl

private lemma unique_cross_edge_of_three_parts {V : Type*} {G : SimpleGraph V}
    {P : Finset (Set V)} (hP : IsKPartitionGenerator G 2 (P : Set (Set V)))
    (hcard : P.card = 3) {A B : Set V} (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) :
    ∀ ⦃u₁ u₂ v₁ v₂ : V⦄, u₁ ∈ A → u₂ ∈ A → v₁ ∈ B → v₂ ∈ B →
      G.Adj u₁ v₁ → G.Adj u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
  have hpart_dist : ∀ {X Y : Set V}, X ∈ P → Y ∈ P → X ≠ Y →
      ∀ ⦃x₁ x₂ : V⦄, x₁ ∈ X → x₂ ∈ X → x₁ ≠ x₂ → setEDist G x₁ Y ≠ setEDist G x₂ Y := by
    intro X Y hX hY hXY x₁ x₂ hx₁ hx₂ hne
    obtain ⟨F, hFP, hFcard, hFdist⟩ := hP.2 hne
    have hX_not : X ∉ F := fun hXF ↦ hFdist X hXF
      ((setEDist_eq_zero_of_mem hx₁).trans (setEDist_eq_zero_of_mem hx₂).symm)
    have hF_eq : F = P.erase X := Finset.eq_of_subset_of_card_le
      (fun T hT ↦ Finset.mem_erase.mpr ⟨fun hTX ↦ hX_not (hTX ▸ hT), Finset.mem_coe.mp (hFP hT)⟩)
      (by rw [Finset.card_erase_of_mem hX, hcard, hFcard])
    exact hFdist Y (hF_eq ▸ Finset.mem_erase.mpr ⟨hXY.symm, hY⟩)
  intro u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hadj₁ hadj₂; constructor
  · by_contra hu_ne
    exact hpart_dist hA hB hAB hu₁ hu₂ hu_ne
      ((setEDist_eq_one_of_mem_adj hP.1 hA hB hAB hu₁ hv₁ hadj₁).trans
        (setEDist_eq_one_of_mem_adj hP.1 hA hB hAB hu₂ hv₂ hadj₂).symm)
  · by_contra hv_ne
    exact hpart_dist hB hA hAB.symm hv₁ hv₂ hv_ne
      ((setEDist_eq_one_of_mem_adj hP.1 hB hA hAB.symm hv₁ hu₁ hadj₁.symm).trans
        (setEDist_eq_one_of_mem_adj hP.1 hB hA hAB.symm hv₂ hu₂ hadj₂.symm).symm)

private lemma fig2Tree_adj_zero_or_one {a w : Fin 10} (ha : a = 0 ∨ a = 1)
    (hadj : fig2Tree.Adj a w) : w = 2 := by
  rcases ha with rfl | rfl <;> fin_cases w <;> revert hadj <;> decide

private lemma fig2Tree_adj_three {w : Fin 10} (hadj : fig2Tree.Adj 3 w) : w = 2 ∨ w = 4 := by
  fin_cases w <;> revert hadj <;> decide

private lemma fig2_three_parts_contradiction
    {P : Finset (Set (Fin 10))} (hP : IsKPartitionGenerator fig2Tree 2 (P : Set (Set (Fin 10))))
    (hcard : P.card = 3) {S_a S_b C : Set (Fin 10)}
    (hSa : S_a ∈ P) (hSb : S_b ∈ P) (hC : C ∈ P)
    (hSab : S_a ≠ S_b) (hSaC : S_a ≠ C) (hSbC : S_b ≠ C)
    (hcov : ∀ v : Fin 10, v ∈ S_a ∨ v ∈ S_b ∨ v ∈ C)
    {a b : Fin 10} (ha01 : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
    (ha : a ∈ S_a) (hb : b ∈ S_b) (h2 : 2 ∈ S_a) : False := by
  have hcross_ab := unique_cross_edge_of_three_parts hP hcard hSa hSb hSab
  have hcross_ac := unique_cross_edge_of_three_parts hP hcard hSa hC hSaC
  have hcross_cb := unique_cross_edge_of_three_parts hP hcard hC hSb hSbC.symm
  have hb_ge3 : ∀ x : Fin 10, 3 ≤ x.val → x ≠ b := fun x hx h ↦ by
    rcases ha01 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> subst h <;> simp at hx
  have h2b : fig2Tree.Adj 2 b := by rcases ha01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h3_not_Sb : 3 ∉ S_b := fun h3b ↦
    hb_ge3 3 (by decide) (hcross_ab h2 h2 hb h3b h2b (by decide)).2.symm
  have h3_not_Sa : 3 ∉ S_a := by
    intro h3a
    have ha3 : a ≠ 3 := by rcases ha01 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    obtain ⟨F, hFP, hFcard, hFdist⟩ := hP.2 ha3
    have hSa_not : S_a ∉ F := fun hF ↦ hFdist S_a hF
      ((setEDist_eq_zero_of_mem ha).trans (setEDist_eq_zero_of_mem h3a).symm)
    have hFeq : F = P.erase S_a := Finset.eq_of_subset_of_card_le
      (fun T hT ↦ Finset.mem_erase.mpr ⟨fun hT' ↦ hSa_not (hT' ▸ hT), Finset.mem_coe.mp (hFP hT)⟩)
      (by rw [Finset.card_erase_of_mem hSa, hcard, hFcard])
    have hSbF : S_b ∈ F := hFeq ▸ Finset.mem_erase.mpr ⟨hSab.symm, hSb⟩
    have hSb_ne : S_b.Nonempty := ⟨b, hb⟩
    have hdisj_ab : Disjoint S_a S_b := hP.1.pairwiseDisjoint hSa hSb hSab
    have hset_eq2 : ∀ u ∈ S_a, fig2Tree.dist u b = 2 →
        (∀ w ∈ S_b, fig2Tree.dist u w ≠ 1) → setDist fig2Tree u S_b = 2 := by
      intro u hu hdub hne1
      have hle : setDist fig2Tree u S_b ≤ 2 := by
        have := setDist_le_dist_of_connected fig2Tree_connected hb (a := u); omega
      refine le_antisymm hle
        ((le_setDist_iff_of_connected fig2Tree_connected hSb_ne).mpr fun w hw ↦ ?_)
      have hwu : w ≠ u := fun h ↦ (Set.disjoint_left.mp hdisj_ab) hu (h ▸ hw)
      have hpos := fig2Tree_connected.pos_dist_of_ne hwu.symm; have := hne1 w hw; omega
    have hd_a := hset_eq2 a ha
      (by rw [← fig2BfsDist_eq_dist]; rcases ha01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      fun w hw hd1 ↦ (Set.disjoint_left.mp hdisj_ab) h2 ((fig2Tree_adj_zero_or_one
        (by rcases ha01 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl])
        (dist_eq_one_iff_adj.mp hd1)) ▸ hw)
    have hd_3 := hset_eq2 3 h3a
      (by rw [← fig2BfsDist_eq_dist]; rcases ha01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      fun w hw hd1 ↦ by
        have hadj := dist_eq_one_iff_adj.mp hd1
        rcases fig2Tree_adj_three hadj with rfl | rfl
        · exact (Set.disjoint_left.mp hdisj_ab) h2 hw
        · exact absurd ((hcross_ab h2 h3a hb hw h2b hadj).1) (by decide)
    apply hFdist S_b hSbF
    rw [← coe_setDist_eq_setEDist_of_connected fig2Tree_connected a hSb_ne,
      ← coe_setDist_eq_setEDist_of_connected fig2Tree_connected 3 hSb_ne, hd_a, hd_3]
  have h3C : 3 ∈ C := (hcov 3).resolve_left h3_not_Sa |>.resolve_left h3_not_Sb
  have hSb_step : ∀ {x y : Fin 10}, x ∈ C → y ∈ S_b → fig2Tree.Adj x y →
      ∀ (u v : Fin 10), u ∈ S_b → u ≠ b → v ≠ x → fig2Tree.Adj u v → v ∈ S_b := by
    intro x y hxC hySb hxy u v huSb hub hvx huv
    rcases hcov v with hvSa | hvSb | hvC
    · exact absurd ((hcross_ab hvSa h2 huSb hb huv.symm h2b).2) hub
    · exact hvSb
    · exact absurd ((hcross_cb hxC hvC hySb huSb hxy huv.symm).1) hvx.symm
  have not_Sa : ∀ {x y : Fin 10}, x ∈ C → y ≠ 2 → fig2Tree.Adj x y → y ∉ S_a :=
    fun hxC hy2 hxy hySa ↦ hy2 ((hcross_ac h2 hySa h3C hxC (by decide) hxy.symm).1).symm
  have kill7 : ∀ {x y : Fin 10}, x ∈ C → y ∈ S_b → fig2Tree.Adj x y →
      7 ∈ S_b → (8 : Fin 10) ≠ x → (9 : Fin 10) ≠ x → False := fun hxC hySb hxy h7b h8 h9 ↦
    not_mem_same_part_of_isTwin (by decide) hP (Finset.mem_coe.mpr hSb)
      (hSb_step hxC hySb hxy 7 8 h7b (hb_ge3 7 (by decide)) h8 (by decide))
      (hSb_step hxC hySb hxy 7 9 h7b (hb_ge3 7 (by decide)) h9 (by decide)) fig2_twins89
  have h4C : 4 ∈ C := by
    rcases hcov 4 with h4Sa | h4Sb | h4C
    · exact absurd h4Sa (not_Sa h3C (by decide) (by decide))
    · have h5b := hSb_step h3C h4Sb (by decide) 4 5 h4Sb (hb_ge3 4 (by decide)) (by decide)
        (by decide)
      exact (kill7 h3C h4Sb (by decide) (hSb_step h3C h4Sb (by decide) 5 7 h5b
        (hb_ge3 5 (by decide)) (by decide) (by decide)) (by decide) (by decide)).elim
    · exact h4C
  have h5C : 5 ∈ C := by
    rcases hcov 5 with h5Sa | h5Sb | h5C
    · exact absurd h5Sa (not_Sa h4C (by decide) (by decide))
    · exact (kill7 h4C h5Sb (by decide) (hSb_step h4C h5Sb (by decide) 5 7 h5Sb
        (hb_ge3 5 (by decide)) (by decide) (by decide)) (by decide) (by decide)).elim
    · exact h5C
  have h6C : 6 ∈ C := by
    rcases hcov 6 with h6Sa | h6Sb | h6C
    · exact absurd h6Sa (not_Sa h5C (by decide) (by decide))
    · have h7C : 7 ∈ C := (hcov 7).resolve_left (not_Sa h5C (by decide) (by decide))
        |>.resolve_left fun h7Sb ↦
          absurd ((hcross_cb h5C h5C h6Sb h7Sb (by decide) (by decide)).2) (by decide)
      have h8C : 8 ∈ C := (hcov 8).resolve_left (not_Sa h7C (by decide) (by decide))
        |>.resolve_left fun h8Sb ↦
          absurd ((hcross_cb h5C h7C h6Sb h8Sb (by decide) (by decide)).1) (by decide)
      have h9C : 9 ∈ C := (hcov 9).resolve_left (not_Sa h7C (by decide) (by decide))
        |>.resolve_left fun h9Sb ↦
          absurd ((hcross_cb h5C h7C h6Sb h9Sb (by decide) (by decide)).1) (by decide)
      exact (not_mem_same_part_of_isTwin (by decide) hP (Finset.mem_coe.mpr hC) h8C h9C
        fig2_twins89).elim
    · exact h6C
  have h7C : 7 ∈ C := by
    rcases hcov 7 with h7Sa | h7Sb | h7C
    · exact absurd h7Sa (not_Sa h5C (by decide) (by decide))
    · exact (kill7 h5C h7Sb (by decide) h7Sb (by decide) (by decide)).elim
    · exact h7C
  have hSb_sub : ∀ {z : Fin 10}, z = 8 ∨ z = 9 → z ∈ S_b →
      (z = 8 ∧ 9 ∈ C) ∨ (z = 9 ∧ 8 ∈ C) → S_b = {b, z} := fun {z} _ hzSb hother ↦ by
    ext w; refine ⟨fun hwSb ↦ ?_, by rintro (rfl | rfl) <;> [exact hb; exact hzSb]⟩
    have hnotSa : w ∉ S_a := fun h ↦ (Set.disjoint_left.mp (hP.1.pairwiseDisjoint hSa hSb hSab))
      h hwSb
    have hnotC : w ∉ C := fun h ↦ (Set.disjoint_left.mp (hP.1.pairwiseDisjoint hC hSb hSbC.symm))
      h hwSb
    by_cases hwb : w = b
    · simp [hwb]
    · right
      by_cases hw8 : w = 8
      · subst hw8; rcases hother with ⟨rfl, _⟩ | ⟨rfl, h8C⟩
        · exact Set.mem_singleton _
        · exact absurd h8C hnotC
      · by_cases hw9 : w = 9
        · subst hw9; rcases hother with ⟨rfl, h9C⟩ | ⟨rfl, _⟩
          · exact absurd h9C hnotC
          · exact Set.mem_singleton _
        · exfalso
          have hw0 : w ≠ 0 := fun h ↦ by
            rcases ha01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnotSa (h ▸ ha)
            · exact hwb h
          have hw1 : w ≠ 1 := fun h ↦ by
            rcases ha01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hwb h
            · exact hnotSa (h ▸ ha)
          have hmid : ∀ x : Fin 10, x ≠ 0 → x ≠ 1 → x ≠ 8 → x ≠ 9 →
              x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
          rcases hmid w hw0 hw1 hw8 hw9 with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact hnotSa h2 | exact hnotC h3C | exact hnotC h4C |
              exact hnotC h5C | exact hnotC h6C | exact hnotC h7C
  have h89 : ∃ z : Fin 10, (z = 8 ∨ z = 9) ∧ S_b = {b, z} := by
    rcases hcov 8 with h8Sa | h8Sb | h8C
    · exact absurd h8Sa (not_Sa h7C (by decide) (by decide))
    · refine ⟨8, Or.inl rfl, hSb_sub (Or.inl rfl) h8Sb (Or.inl ⟨rfl, ?_⟩)⟩
      exact (hcov 9).resolve_left (not_Sa h7C (by decide) (by decide)) |>.resolve_left fun h9Sb ↦
        not_mem_same_part_of_isTwin (by decide) hP (Finset.mem_coe.mpr hSb) h8Sb h9Sb fig2_twins89
    · have h9Sb : 9 ∈ S_b := (hcov 9).resolve_left (not_Sa h7C (by decide) (by decide))
        |>.resolve_right fun h9C ↦
          not_mem_same_part_of_isTwin (by decide) hP (Finset.mem_coe.mpr hC) h8C h9C fig2_twins89
      exact ⟨9, Or.inr rfl, hSb_sub (Or.inr rfl) h9Sb (Or.inr ⟨rfl, h8C⟩)⟩
  obtain ⟨z, hz89, hSb_eq⟩ := h89
  obtain ⟨F, hFP, hFcard, hFdist⟩ := hP.2 (by decide : (3 : Fin 10) ≠ 5)
  have hC_not : C ∉ F := fun hF ↦ hFdist C hF
    ((setEDist_eq_zero_of_mem h3C).trans (setEDist_eq_zero_of_mem h5C).symm)
  have hFeq : F = P.erase C := Finset.eq_of_subset_of_card_le
    (fun T hT ↦ Finset.mem_erase.mpr ⟨fun hT' ↦ hC_not (hT' ▸ hT), Finset.mem_coe.mp (hFP hT)⟩)
    (by rw [Finset.card_erase_of_mem hC, hcard, hFcard])
  have hSbF : S_b ∈ F := hFeq ▸ Finset.mem_erase.mpr ⟨hSbC, hSb⟩
  have hmin_eq : ∀ x : Fin 10, setDist fig2Tree x ({b, z} : Set (Fin 10)) =
      min (fig2BfsDist x b) (fig2BfsDist x z) := fun x ↦ by
    refine le_antisymm (le_min ?_ ?_) ((le_setDist_iff_of_connected fig2Tree_connected
      ⟨b, by simp⟩).mpr ?_)
    · rw [fig2BfsDist_eq_dist]; exact setDist_le_dist_of_connected fig2Tree_connected (by simp)
    · rw [fig2BfsDist_eq_dist]; exact setDist_le_dist_of_connected fig2Tree_connected (by simp)
    · rintro w (rfl | rfl) <;> rw [← fig2BfsDist_eq_dist] <;>
        [exact min_le_left _ _; exact min_le_right _ _]
  have h35_min : min (fig2BfsDist 3 b) (fig2BfsDist 3 z) =
      min (fig2BfsDist 5 b) (fig2BfsDist 5 z) := by
    have hchk : ∀ b' z' : Fin 10, (b' = 0 ∨ b' = 1) → (z' = 8 ∨ z' = 9) →
        min (fig2BfsDist 3 b') (fig2BfsDist 3 z') =
          min (fig2BfsDist 5 b') (fig2BfsDist 5 z') := by decide
    have hb01 : b = 0 ∨ b = 1 := by
      rcases ha01 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact Or.inr rfl; exact Or.inl rfl]
    exact hchk b z hb01 hz89
  apply hFdist S_b hSbF
  rw [← coe_setDist_eq_setEDist_of_connected fig2Tree_connected 3 ⟨b, hb⟩,
    ← coe_setDist_eq_setEDist_of_connected fig2Tree_connected 5 ⟨b, hb⟩, hSb_eq,
    hmin_eq 3, hmin_eq 5, h35_min]

/-- Every $2$-partition generator of `fig2Tree` requires at least `4` parts. -/
theorem four_le_kPartitionDim_fig2Tree_two : 4 ≤ kPartitionDim fig2Tree 2 := by
  classical
  have h2 := two_le_minDistinguishingCard fig2Tree
  obtain ⟨P, hP, hcard⟩ := exists_finset_card_eq_kPartitionDim h2; rw [← hcard]; by_contra! hlt
  have h2le : 2 ≤ P.card := hcard ▸ le_kPartitionDim_of_le le_rfl h2
  have hne2 : P.card ≠ 2 := fun h2eq ↦ by
    obtain ⟨-, ⟨f⟩⟩ := (kPartitionDim_eq_self_iff fig2Tree_connected).mp (hcard.symm.trans h2eq)
    have hc := (Fintype.card_congr f.toEquiv).symm.trans (Fintype.card_fin 10)
    rw [Fintype.card_fin] at hc; omega
  have h3 : P.card = 3 := by omega
  obtain ⟨S₀, ⟨hS₀P, h0S₀⟩, -⟩ := hP.1.2 (0 : Fin 10)
  obtain ⟨S₁, ⟨hS₁P, h1S₁⟩, -⟩ := hP.1.2 (1 : Fin 10)
  have hS₀P' : S₀ ∈ P := Finset.mem_coe.mp hS₀P; have hS₁P' : S₁ ∈ P := Finset.mem_coe.mp hS₁P
  have h01 : S₀ ≠ S₁ := fun h ↦
    not_mem_same_part_of_isTwin (by decide) hP hS₀P h0S₀ (h ▸ h1S₁) fig2_twins01
  have hC_card : ((P.erase S₀).erase S₁).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, hS₁P'⟩),
      Finset.card_erase_of_mem hS₀P', h3]
  obtain ⟨C, hCP_eq⟩ := Finset.card_eq_one.mp hC_card
  have hCP : C ∈ (P.erase S₀).erase S₁ := hCP_eq ▸ Finset.mem_singleton_self C
  have hS₁C : S₁ ≠ C := (Finset.mem_erase.mp hCP).1.symm
  have hS₀C : S₀ ≠ C := (Finset.mem_erase.mp (Finset.mem_erase.mp hCP).2).1.symm
  have hCP' : C ∈ P := Finset.erase_subset _ _ (Finset.erase_subset _ _ hCP)
  have hcov : ∀ v : Fin 10, v ∈ S₀ ∨ v ∈ S₁ ∨ v ∈ C := fun v ↦ by
    obtain ⟨S, ⟨hSP, hvS⟩, -⟩ := hP.1.2 v
    by_cases hS0 : S = S₀
    · exact Or.inl (hS0 ▸ hvS)
    · by_cases hS1 : S = S₁
      · exact Or.inr (Or.inl (hS1 ▸ hvS))
      · have : S ∈ (P.erase S₀).erase S₁ :=
          Finset.mem_erase.mpr ⟨hS1, Finset.mem_erase.mpr ⟨hS0, Finset.mem_coe.mp hSP⟩⟩
        rw [hCP_eq, Finset.mem_singleton] at this; exact Or.inr (Or.inr (this ▸ hvS))
  rcases hcov 2 with h2S₀ | h2S₁ | h2C
  · exact fig2_three_parts_contradiction hP h3 hS₀P' hS₁P' hCP' h01 hS₀C hS₁C
      hcov (Or.inl ⟨rfl, rfl⟩) h0S₀ h1S₁ h2S₀
  · exact fig2_three_parts_contradiction hP h3 hS₁P' hS₀P' hCP' h01.symm hS₁C hS₀C
      (fun v ↦ by rcases hcov v with h | h | h <;> tauto) (Or.inr ⟨rfl, rfl⟩) h1S₁ h0S₀ h2S₁
  · have hcross_c0 := unique_cross_edge_of_three_parts hP h3 hCP' hS₀P' hS₀C.symm
    have hcross_c1 := unique_cross_edge_of_three_parts hP h3 hCP' hS₁P' hS₁C.symm
    have hmemC : ∀ {x y : Fin 10}, x ∈ C → x ≠ 2 → fig2Tree.Adj x y → y ∈ C := by
      intro x y hxC hx2 hxy; rcases hcov y with hy0 | hy1 | hyC
      · exact absurd ((hcross_c0 h2C hxC h0S₀ hy0 (by decide) hxy).1) hx2.symm
      · exact absurd ((hcross_c1 h2C hxC h1S₁ hy1 (by decide) hxy).1) hx2.symm
      · exact hyC
    have h3C : 3 ∈ C := (hcov 3).resolve_left (fun h30 ↦ absurd
      ((hcross_c0 h2C h2C h0S₀ h30 (by decide) (by decide)).2) (by decide))
      |>.resolve_left fun h31 ↦ absurd
        ((hcross_c1 h2C h2C h1S₁ h31 (by decide) (by decide)).2) (by decide)
    have h4C : 4 ∈ C := hmemC h3C (by decide) (by decide)
    have h5C : 5 ∈ C := hmemC h4C (by decide) (by decide)
    have h7C : 7 ∈ C := hmemC h5C (by decide) (by decide)
    exact not_mem_same_part_of_isTwin (by decide) hP (Finset.mem_coe.mpr hCP')
      (hmemC h7C (by decide) (by decide)) (hmemC h7C (by decide) (by decide)) fig2_twins89

/-- The exact $2$-partition dimension of `fig2Tree` equals `4`. -/
theorem kPartitionDim_fig2Tree_two : kPartitionDim fig2Tree 2 = 4 :=
  le_antisymm
    ((kPartitionDim_le_of_isKPartitionGenerator fig2WitnessPartition_isKPartitionGenerator).trans_eq
      fig2WitnessPartition_card)
    four_le_kPartitionDim_fig2Tree_two

/-- `fig2CaptionPartition` is not a $2$-partition basis of `fig2Tree`. -/
theorem not_isKPartitionBasis_fig2CaptionPartition :
    ¬ IsKPartitionBasis fig2Tree 2 (fig2CaptionPartition : Set (Set (Fin 10))) := by
  intro h; have hcard := h.2.2
  rw [Set.ncard_coe_finset, fig2CaptionPartition_card, kPartitionDim_fig2Tree_two] at hcard; omega

/-- Strict inequality on `fig2Tree`: `kPartitionDim fig2Tree 2 < kMetricDim fig2Tree 2 + 1`. -/
theorem kPartitionDim_fig2Tree_two_lt : kPartitionDim fig2Tree 2 < kMetricDim fig2Tree 2 + 1 := by
  rw [kPartitionDim_fig2Tree_two, kMetricDim_fig2Tree_two]; decide

end Fig2Tree

end Papers.arxiv_1805_04966
