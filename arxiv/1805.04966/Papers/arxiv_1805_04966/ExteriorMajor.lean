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

public import Papers.arxiv_1805_04966.DimensionalityBasic
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Exterior Major Vertices, Tree Dimensionality, and Linear-Time $\varsigma(T)$

This module formalizes the exterior-major-vertex upper bound for connected graphs, the exact
$k$-dimensionality characterization for non-path trees, the $O(n)$ linear-time algorithm computing
$\varsigma(T)$ on finite trees, and the concrete 19-vertex benchmark graph from Section 3 of
`arXiv:1805.04966v1`.

## Main declarations

* `Papers.arxiv_1805_04966.fig1AdjList`, `fig1Graph`, `fig1AdjList_represents`,
  `fig1Graph_connected`, `exteriorMajorSet_fig1Graph`, `globalVarsigma_fig1Graph`
* `Papers.arxiv_1805_04966.minDistinguishingCard_le_globalVarsigma`
* `Papers.arxiv_1805_04966.isTerminalOf_iff_no_internal_major_of_isTree`,
  `nonempty_exteriorMajorSet_of_isTree`, `two_le_globalVarsigma_of_isTree`,
  `minDistinguishingCard_eq_globalVarsigma_of_isTree`
* `Papers.arxiv_1805_04966.computableTreeVarsigma`, `computableTreeVarsigmaSteps`,
  `computableTreeVarsigma_eq`, `computableTreeVarsigmaSteps_le`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.04966v1`, Section 3):
* Figure 1 (`main.tex:203-265`): `fig1AdjList`, `fig1Graph`, `exteriorMajorSet_fig1Graph`,
  `globalVarsigma_fig1Graph`.
* Theorem 12 (`main.tex:270-272`): `minDistinguishingCard_le_globalVarsigma`.
* Theorem 13 (`main.tex:276-278`) and tree terminal characterizations:
  `isTerminalOf_iff_no_internal_major_of_isTree`, `nonempty_exteriorMajorSet_of_isTree`,
  `two_le_globalVarsigma_of_isTree`, `minDistinguishingCard_eq_globalVarsigma_of_isTree`.
* Linear-time $O(n)$ computation of $\varsigma(T)$ on finite trees:
  `computableTreeVarsigma`, `computableTreeVarsigmaSteps`, `computableTreeVarsigma_eq`,
  `computableTreeVarsigmaSteps_le`.
-/

@[expose] public section

namespace Papers.arxiv_1805_04966

open SimpleGraph

/-! ### 1. Benchmark Graph of Section 3 -/

section Fig1Graph

/-- Computable adjacency-list representation of the 19-vertex graph from Section 3 (vertices
`v₁..v₁₉` indexed as `0..18 : Fin 19`). -/
def fig1AdjList : AdjListGraph 19 where
  adj i := match i.val with
    | 0 => [1] | 1 => [0, 2] | 2 => [1, 3, 8, 11, 12] | 3 => [2, 4, 13] | 4 => [3, 5, 9, 14]
    | 5 => [4, 6] | 6 => [5] | 7 => [8] | 8 => [7, 2] | 9 => [4] | 10 => [14, 17] | 11 => [2]
    | 12 => [2, 13, 18] | 13 => [12, 14, 3] | 14 => [13, 15, 10, 4] | 15 => [14, 16] | 16 => [15]
    | 17 => [10] | _ => [12]

/-- Definitional expansion of `fig1AdjList`. -/
theorem fig1AdjList_def (i : Fin 19) :
    fig1AdjList.adj i = match i.val with
      | 0 => [1] | 1 => [0, 2] | 2 => [1, 3, 8, 11, 12] | 3 => [2, 4, 13] | 4 => [3, 5, 9, 14]
      | 5 => [4, 6] | 6 => [5] | 7 => [8] | 8 => [7, 2] | 9 => [4] | 10 => [14, 17] | 11 => [2]
      | 12 => [2, 13, 18] | 13 => [12, 14, 3] | 14 => [13, 15, 10, 4] | 15 => [14, 16]
      | 16 => [15] | 17 => [10] | _ => [12] := rfl

/-- The 19-vertex simple graph from Section 3 (`v₁..v₁₉` indexed as `0..18 : Fin 19`). -/
def fig1Graph : SimpleGraph (Fin 19) where
  Adj u v := v ∈ fig1AdjList.adj u
  symm := ⟨(by decide : ∀ u v : Fin 19, v ∈ fig1AdjList.adj u → u ∈ fig1AdjList.adj v)⟩
  loopless := ⟨(by decide : ∀ u : Fin 19, u ∉ fig1AdjList.adj u)⟩

/-- Definitional expansion of `fig1Graph` adjacency. -/
theorem fig1Graph_adj_iff (u v : Fin 19) :
    fig1Graph.Adj u v ↔ v ∈ fig1AdjList.adj u := Iff.rfl

/-- Decidable adjacency instance for `fig1Graph`. -/
instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v ∈ fig1AdjList.adj u))

/-- `fig1AdjList` is a valid adjacency-list representation of `fig1Graph`. -/
theorem fig1AdjList_represents : fig1AdjList.Represents fig1Graph := by
  rw [AdjListGraph.represents_iff]
  have hnd : ∀ u : Fin 19, (fig1AdjList.adj u).Nodup := by decide
  exact fun u ↦ ⟨hnd u, fun _ ↦ Iff.rfl⟩

/-- `fig1Graph` is connected. -/
theorem fig1Graph_connected : fig1Graph.Connected := by
  rw [connected_iff_exists_forall_reachable]; refine ⟨0, fun v ↦ ?_⟩
  have step : ∀ a b : Fin 19, fig1Graph.Adj a b → fig1Graph.Reachable 0 a →
      fig1Graph.Reachable 0 b := fun _ _ h r ↦ r.trans h.reachable
  have r0 : fig1Graph.Reachable 0 0 := Reachable.refl 0
  have r1 := step 0 1 (by decide) r0; have r2 := step 1 2 (by decide) r1
  have r3 := step 2 3 (by decide) r2; have r4 := step 3 4 (by decide) r3
  have r5 := step 4 5 (by decide) r4; have r6 := step 5 6 (by decide) r5
  have r8 := step 2 8 (by decide) r2; have r7 := step 8 7 (by decide) r8
  have r9 := step 4 9 (by decide) r4; have r11 := step 2 11 (by decide) r2
  have r12 := step 2 12 (by decide) r2; have r13 := step 12 13 (by decide) r12
  have r14 := step 13 14 (by decide) r13; have r10 := step 14 10 (by decide) r14
  have r15 := step 14 15 (by decide) r14; have r16 := step 15 16 (by decide) r15
  have r17 := step 10 17 (by decide) r10; have r18 := step 12 18 (by decide) r12
  fin_cases v <;> assumption

private def fig1BfsDist (w u : Fin 19) : ℕ :=
  ((adjListBfs fig1AdjList w).1 u).getD 0

private lemma fig1BfsDist_eq_dist (w u : Fin 19) : fig1BfsDist w u = fig1Graph.dist w u := by
  rw [fig1BfsDist, adjListBfs_dist_eq fig1AdjList_represents fig1Graph_connected w u,
    Option.getD_some]

private lemma fig1Graph_degree_eq (v : Fin 19) :
    fig1Graph.degree v = (fig1AdjList.adj v).length :=
  (fig1AdjList_represents.length_adj_eq_degree v).symm

private def fig1IsMajorBool (w : Fin 19) : Bool :=
  decide (3 ≤ (fig1AdjList.adj w).length)

private def fig1IsTerminalBool (u w : Fin 19) : Bool :=
  decide ((fig1AdjList.adj u).length = 1) && fig1IsMajorBool w &&
    ((List.finRange 19).filter (fun w' ↦ fig1IsMajorBool w' && decide (w' ≠ w))).all
      fun w' ↦ decide (fig1BfsDist w u < fig1BfsDist w' u)

private lemma fig1IsTerminalBool_eq_true_iff (u w : Fin 19) :
    fig1IsTerminalBool u w = true ↔ IsTerminalOf fig1Graph u w := by
  rw [isTerminalOf_iff_dist_of_connected fig1Graph_connected]
  simp only [fig1IsTerminalBool, fig1IsMajorBool, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_filter, List.mem_finRange, true_and, and_imp,
    fig1BfsDist_eq_dist, SimpleGraph.dist_comm, fig1Graph_degree_eq, isMajorVertex_def]
  tauto

private def fig1TerminalList (w : Fin 19) : List (Fin 19) :=
  (List.finRange 19).filter fun u ↦ fig1IsTerminalBool u w

private lemma fig1TerminalList_nodup (w : Fin 19) : (fig1TerminalList w).Nodup :=
  (List.nodup_finRange 19).filter _

private lemma mem_fig1TerminalList_iff (u w : Fin 19) :
    u ∈ fig1TerminalList w ↔ u ∈ terminalVertices fig1Graph w := by
  simp [fig1TerminalList, fig1IsTerminalBool_eq_true_iff]

private lemma mem_exteriorMajorSet_fig1Graph_iff (w : Fin 19) :
    w ∈ exteriorMajorSet fig1Graph ↔
      fig1IsMajorBool w = true ∧ 2 ≤ (fig1TerminalList w).length := by
  have hcoe : ((fig1TerminalList w).toFinset : Set (Fin 19)) = terminalVertices fig1Graph w := by
    ext u; simp [mem_fig1TerminalList_iff]
  rw [mem_exteriorMajorSet_iff, isMajorVertex_def, fig1Graph_degree_eq, terminalDegree_def,
    ← hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup (fig1TerminalList_nodup w)]
  simp [fig1IsMajorBool]

/-- The exterior major vertex set of `fig1Graph` is `{2, 4, 14}` (corresponding to
`{v₃, v₅, v₁₅}`). -/
theorem exteriorMajorSet_fig1Graph :
    exteriorMajorSet fig1Graph = ({2, 4, 14} : Set (Fin 19)) := by
  ext w; rw [mem_exteriorMajorSet_fig1Graph_iff]; fin_cases w <;> decide

private lemma localVarsigma_fig1Graph_eq {w u₁ u₂ : Fin 19} {d : ℕ}
    (hw : w ∈ exteriorMajorSet fig1Graph) (hu₁ : u₁ ∈ fig1TerminalList w)
    (hu₂ : u₂ ∈ fig1TerminalList w) (hne : u₁ ≠ u₂) (hsum : fig1BfsDist w u₁ + fig1BfsDist w u₂ = d)
    (hd : ∀ a ∈ fig1TerminalList w, ∀ b ∈ fig1TerminalList w, a ≠ b →
      d ≤ fig1BfsDist w a + fig1BfsDist w b) : localVarsigma fig1Graph w = d := by
  have hle : localVarsigma fig1Graph w ≤ d := by
    have hle' := localVarsigma_le_add_dist (G := fig1Graph)
      ((mem_fig1TerminalList_iff u₁ w).mp hu₁) ((mem_fig1TerminalList_iff u₂ w).mp hu₂) hne
    rwa [SimpleGraph.dist_comm (G := fig1Graph) (u := u₁) (v := w), ← fig1BfsDist_eq_dist,
      ← fig1BfsDist_eq_dist, hsum] at hle'
  have hge : d ≤ localVarsigma fig1Graph w := by
    obtain ⟨u, hu, v, hv, huv, heq⟩ := exists_mem_terminalVertices_localVarsigma hw
    rw [← heq]
    have h := hd u ((mem_fig1TerminalList_iff u w).mpr hu)
      v ((mem_fig1TerminalList_iff v w).mpr hv) huv
    rwa [fig1BfsDist_eq_dist, fig1BfsDist_eq_dist,
      SimpleGraph.dist_comm (G := fig1Graph) (u := w) (v := u)] at h
  exact le_antisymm hle hge

private lemma localVarsigma_fig1Graph_two : localVarsigma fig1Graph 2 = 3 :=
  localVarsigma_fig1Graph_eq (w := 2) (u₁ := 11) (u₂ := 0) (d := 3)
    (by rw [exteriorMajorSet_fig1Graph]; simp) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private lemma localVarsigma_fig1Graph_four : localVarsigma fig1Graph 4 = 3 :=
  localVarsigma_fig1Graph_eq (w := 4) (u₁ := 9) (u₂ := 6) (d := 3)
    (by rw [exteriorMajorSet_fig1Graph]; simp) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private lemma localVarsigma_fig1Graph_fourteen : localVarsigma fig1Graph 14 = 4 :=
  localVarsigma_fig1Graph_eq (w := 14) (u₁ := 16) (u₂ := 17) (d := 4)
    (by rw [exteriorMajorSet_fig1Graph]; simp) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- The global $\varsigma$-parameter of `fig1Graph` equals `3`. -/
theorem globalVarsigma_fig1Graph : globalVarsigma fig1Graph = 3 := by
  have hM : (exteriorMajorSet fig1Graph).Nonempty := by
    rw [exteriorMajorSet_fig1Graph]; exact ⟨2, by simp⟩
  obtain ⟨w, hw, hw_eq⟩ := exists_mem_exteriorMajorSet_globalVarsigma hM
  rw [← hw_eq]; rw [exteriorMajorSet_fig1Graph] at hw
  rcases hw with rfl | rfl | rfl
  · exact localVarsigma_fig1Graph_two
  · exact localVarsigma_fig1Graph_four
  · have hle : globalVarsigma fig1Graph ≤ localVarsigma fig1Graph 2 :=
      globalVarsigma_le_localVarsigma (by rw [exteriorMajorSet_fig1Graph]; simp)
    rw [← hw_eq, localVarsigma_fig1Graph_two, localVarsigma_fig1Graph_fourteen] at hle; omega

end Fig1Graph

/-! ### 2. Exterior Major Upper Bound for Connected Graphs -/

section ExteriorMajorUpperBound

private lemma exists_mem_terminalVertices_localVarsigma_of_mem {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {w : V} (hw : w ∈ exteriorMajorSet G) :
    ∃ u v : V, u ∈ terminalVertices G w ∧ v ∈ terminalVertices G w ∧ u ≠ v ∧
      G.dist u w + G.dist w v = localVarsigma G w := by
  have h2 : 2 ≤ (terminalVertices G w).ncard := (mem_exteriorMajorSet_iff.mp hw).2
  have hfin : (terminalVertices G w).Finite := by
    by_contra hinf; rw [Set.Infinite.ncard hinf] at h2; omega
  obtain ⟨u₀, v₀, hu₀, hv₀, huv₀⟩ := (Set.one_lt_ncard_iff hfin).mp (by omega)
  have hne : {d : ℕ | ∃ u ∈ terminalVertices G w, ∃ v ∈ terminalVertices G w,
      u ≠ v ∧ G.dist u w + G.dist w v = d}.Nonempty :=
    ⟨G.dist u₀ w + G.dist w v₀, u₀, hu₀, v₀, hv₀, huv₀, rfl⟩
  rw [localVarsigma_def]; obtain ⟨u, hu, v, hv, huv, heq⟩ := Nat.sInf_mem hne
  exact ⟨u, v, hu, hv, huv, heq⟩

private lemma internal_path_adj_pair {V : Type*} {G : SimpleGraph V} {u w z : V}
    {p : G.Walk u w} (hp : p.IsPath) (hz : z ∈ p.support) (hzu : z ≠ u) (hzw : z ≠ w) :
    ∃ p₁ p₂ : V, p₁ ∈ p.support ∧ p₂ ∈ p.support ∧ p₁ ≠ p₂ ∧ G.Adj z p₁ ∧ G.Adj z p₂ := by
  obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hi_pos : 0 < i := Nat.pos_of_ne_zero fun h ↦ hzu (by simpa [h] using hi_eq.symm)
  have hi_lt : i < p.length := lt_of_le_of_ne hi_le fun h ↦ hzw (by simpa [h] using hi_eq.symm)
  refine ⟨p.getVert (i - 1), p.getVert (i + 1), p.getVert_mem_support _,
    p.getVert_mem_support _, fun h ↦ by
      have := hp.getVert_injOn (by omega : i - 1 ≤ p.length) (by omega : i + 1 ≤ p.length) h
      omega, ?_, ?_⟩
  · have h := (p.adj_getVert_succ (by omega : i - 1 < p.length)).symm
    have hidx : i - 1 + 1 = i := by omega
    rwa [hidx, hi_eq] at h
  · have h := p.adj_getVert_succ hi_lt; rwa [hi_eq] at h

private lemma two_le_degree_of_internal_path {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {u w z : V} {p : G.Walk u w} (hp : p.IsPath) (hz : z ∈ p.support) (hzu : z ≠ u)
    (hzw : z ≠ w) : 2 ≤ G.degree z := by
  classical
  obtain ⟨p₁, p₂, _, _, hp₁₂, hp₁, hp₂⟩ := internal_path_adj_pair hp hz hzu hzw
  have hsub : ({p₁, p₂} : Finset V) ⊆ G.neighborFinset z := fun a ha ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      [simp [mem_neighborFinset, hp₁]; simp [Finset.mem_singleton.mp ha, mem_neighborFinset, hp₂]]
  calc 2 = ({p₁, p₂} : Finset V).card := (Finset.card_pair hp₁₂).symm
    _ ≤ (G.neighborFinset z).card := Finset.card_le_card hsub
    _ = G.degree z := card_neighborFinset_eq_degree G z

private lemma adj_mem_support_of_path_deg_le_two {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {u w z a : V} {p : G.Walk u w} (hp : p.IsPath)
    (hu_deg : G.degree u = 1) (hdeg_le : ∀ x ∈ p.support, x ≠ w → G.degree x ≤ 2)
    (hz : z ∈ p.support) (hzw : z ≠ w) (hadj : G.Adj z a) : a ∈ p.support := by
  classical
  by_cases hzu : z = u
  · subst hzu
    obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hu_deg
    rw [huniq a hadj, ← huniq p.snd (p.adj_snd (Walk.not_nil_of_ne hzw))]
    exact p.getVert_mem_support 1
  · obtain ⟨p₁, p₂, hp₁_m, hp₂_m, hp₁₂, hp₁, hp₂⟩ := internal_path_adj_pair hp hz hzu hzw
    have hsub : ({p₁, p₂} : Finset V) ⊆ G.neighborFinset z := fun b hb ↦ by
      rcases Finset.mem_insert.mp hb with rfl | hb <;>
        [simp [mem_neighborFinset, hp₁]; simp [Finset.mem_singleton.mp hb, mem_neighborFinset, hp₂]]
    have hcard : (G.neighborFinset z).card ≤ ({p₁, p₂} : Finset V).card := by
      rw [Finset.card_pair hp₁₂, card_neighborFinset_eq_degree]; exact hdeg_le z hz hzw
    have ha_mem : a ∈ ({p₁, p₂} : Finset V) := by
      rw [Finset.eq_of_subset_of_card_le hsub hcard, mem_neighborFinset]; exact hadj
    rcases Finset.mem_insert.mp ha_mem with rfl | ha <;>
      [exact hp₁_m; exact Finset.mem_singleton.mp ha ▸ hp₂_m]

private lemma mem_support_ne_of_walk_not_mem {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {u w : V} {p : G.Walk u w} (hp : p.IsPath)
    (hu_deg : G.degree u = 1) (hdeg_le : ∀ x ∈ p.support, x ≠ w → G.degree x ≤ 2)
    {a b : V} (r : G.Walk a b) (ha : a ∈ p.support) (haw : a ≠ w)
    (hw : w ∉ r.support) : b ∈ p.support ∧ b ≠ w := by
  induction r with
  | nil => exact ⟨ha, haw⟩
  | @cons x y z hxy r' ih =>
    have hxw : x ≠ w := fun h ↦ hw (h ▸ Walk.start_mem_support _)
    have hyw : y ≠ w := fun h ↦ hw (by subst h; simp)
    exact ih (adj_mem_support_of_path_deg_le_two hp hu_deg hdeg_le ha hxw hxy) hyw
      fun h ↦ hw (by simp [h])

private lemma degree_le_two_of_mem_shortest_terminalPath {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) {u w z : V} (huw : u ∈ terminalVertices G w)
    {p : G.Walk u w} (hp_len : p.length = G.dist u w) (hz : z ∈ p.support) (hzw : z ≠ w) :
    G.degree z ≤ 2 := by
  classical
  by_contra! hmaj
  have hdist_lt : G.dist u z < G.dist u w :=
    (dist_le (p.takeUntil z hz)).trans_lt (hp_len ▸ p.length_takeUntil_lt_length hz hzw)
  have hlt_edist := (mem_terminalVertices_iff.mp huw).2.2.2 z hmaj hzw
  rw [← (hG u w).coe_dist_eq_edist, ← (hG u z).coe_dist_eq_edist, Nat.cast_lt] at hlt_edist; omega

private lemma dist_eq_dist_add_one_of_not_mem_terminalPath {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) {u w x z : V} (huw : u ∈ terminalVertices G w)
    {p : G.Walk u w} (hp : p.IsPath) (hp_len : p.length = G.dist u w)
    (hx : x ∈ p.support) (hxw : x ≠ w) (hadj : G.Adj w x)
    (hz : ¬ (z ∈ p.support ∧ z ≠ w)) : G.dist z x = G.dist z w + 1 := by
  classical
  have huw' := mem_terminalVertices_iff.mp huw
  have hdeg_le : ∀ a ∈ p.support, a ≠ w → G.degree a ≤ 2 := fun a ha haw ↦
    degree_le_two_of_mem_shortest_terminalPath hG huw hp_len ha haw
  have hle : G.dist z x ≤ G.dist z w + 1 :=
    (hadj.reachable.dist_triangle_right z).trans_eq (by rw [dist_eq_one_iff_adj.mpr hadj])
  obtain ⟨q, hq_len⟩ := hG.exists_walk_length_eq_dist z x
  have hw_q : w ∈ q.support := by
    by_contra hw_not
    exact hz (mem_support_ne_of_walk_not_mem hp huw'.1 hdeg_le q.reverse hx hxw
      (by simpa using hw_not))
  have hq₂_pos : 1 ≤ (q.dropUntil w hw_q).length := by
    cases hq : q.dropUntil w hw_q with
    | nil => exact (Walk.not_nil_of_ne hxw.symm (hq ▸ Walk.Nil.nil)).elim
    | cons _ _ => simp
  have hsum : (q.takeUntil w hw_q).length + (q.dropUntil w hw_q).length = q.length := by
    rw [← Walk.length_append, Walk.take_spec]
  have h1 := dist_le (q.takeUntil w hw_q); omega

/-- For every connected locally finite graph with at least one exterior major vertex,
$\mathfrak{d}(G) \le \varsigma(G)$. -/
theorem minDistinguishingCard_le_globalVarsigma {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) (hM : (exteriorMajorSet G).Nonempty) :
    minDistinguishingCard G ≤ globalVarsigma G := by
  classical
  obtain ⟨w, hw, hw_eq⟩ := exists_mem_exteriorMajorSet_globalVarsigma hM
  obtain ⟨u, v, hu, hv, huv, hsum_dist⟩ := exists_mem_terminalVertices_localVarsigma_of_mem hw
  have hu' := mem_terminalVertices_iff.mp hu; have hv' := mem_terminalVertices_iff.mp hv
  have huw : u ≠ w := fun h ↦ by have := hu'.1; have : 3 ≤ G.degree w := hw.1; rw [h] at *; omega
  have hvw : v ≠ w := fun h ↦ by have := hv'.1; have : 3 ≤ G.degree w := hw.1; rw [h] at *; omega
  obtain ⟨pu, hpu_path, hpu_len⟩ := hG.exists_path_of_dist u w
  obtain ⟨pv, hpv_path, hpv_len⟩ := hG.exists_path_of_dist v w
  let x : V := pu.reverse.snd; let y : V := pv.reverse.snd
  have hpu_nil : ¬pu.reverse.Nil := Walk.not_nil_of_ne huw.symm
  have hpv_nil : ¬pv.reverse.Nil := Walk.not_nil_of_ne hvw.symm
  have hwx : G.Adj w x := pu.reverse.adj_snd hpu_nil
  have hwy : G.Adj w y := pv.reverse.adj_snd hpv_nil
  have hxw : x ≠ w := hwx.ne.symm; have hyw : y ≠ w := hwy.ne.symm
  have hx_supp : x ∈ pu.support := by
    rw [← List.mem_reverse, ← Walk.support_reverse]; exact pu.reverse.getVert_mem_support 1
  have hy_supp : y ∈ pv.support := by
    rw [← List.mem_reverse, ← Walk.support_reverse]; exact pv.reverse.getVert_mem_support 1
  have hdeg_pu : ∀ a ∈ pu.support, a ≠ w → G.degree a ≤ 2 := fun a ha haw ↦
    degree_le_two_of_mem_shortest_terminalPath hG hu hpu_len ha haw
  have hdisj : ∀ z ∈ pv.support, z ≠ w → ¬ (z ∈ pu.support ∧ z ≠ w) := by
    intro z hz_pv hzw hz_pu; let q := pv.reverse.tail
    have hpv_cons : pv.reverse = Walk.cons hwy q := (pv.reverse.cons_tail_eq hpv_nil).symm
    have hw_not_q : w ∉ q.support := by
      have hnd := hpv_path.reverse.support_nodup
      rw [hpv_cons, Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
    have hz_q : z ∈ q.support := by
      have hz_rev : z ∈ pv.reverse.support := by simpa using hz_pv
      rw [hpv_cons, Walk.support_cons, List.mem_cons] at hz_rev; exact hz_rev.resolve_left hzw
    have hv_pu := mem_support_ne_of_walk_not_mem hpu_path hu'.1 hdeg_pu (q.dropUntil z hz_q)
      hz_pu.1 hz_pu.2 fun h ↦ hw_not_q (q.support_dropUntil_subset_support hz_q h)
    have := two_le_degree_of_internal_path hpu_path hv_pu.1 huv.symm hv_pu.2
    have := hv'.1; omega
  have hxy : x ≠ y := fun h ↦ hdisj x (h ▸ hy_supp) hxw ⟨hx_supp, hxw⟩
  let A : Finset V := pu.support.toFinset.erase w ∪ pv.support.toFinset.erase w
  have hsub : distinguishingSet G x y ⊆ (A : Set V) := by
    intro z hz; by_contra hzA
    simp only [A, Finset.coe_union, Finset.coe_erase, Set.mem_union, Set.mem_sdiff,
      Finset.mem_coe, List.mem_toFinset, Set.mem_singleton_iff, not_or] at hzA
    rw [mem_distinguishingSet_iff_dist hG] at hz
    exact hz ((dist_eq_dist_add_one_of_not_mem_terminalPath hG hu hpu_path hpu_len hx_supp hxw hwx
      hzA.1).trans (dist_eq_dist_add_one_of_not_mem_terminalPath hG hv hpv_path hpv_len hy_supp hyw
      hwy hzA.2).symm)
  have hcard_pu : (pu.support.toFinset.erase w).card = G.dist u w := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr pu.end_mem_support),
      List.toFinset_card_of_nodup hpu_path.support_nodup, Walk.length_support, hpu_len]; omega
  have hcard_pv : (pv.support.toFinset.erase w).card = G.dist w v := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr pv.end_mem_support),
      List.toFinset_card_of_nodup hpv_path.support_nodup, Walk.length_support, hpv_len,
      SimpleGraph.dist_comm]; omega
  have := minDistinguishingCard_le_ncard (G := G) hxy
  have : (distinguishingSet G x y).ncard ≤ A.card := by
    simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub A.finite_toSet
  have hA_le : A.card ≤ G.dist u w + G.dist w v :=
    (Finset.card_union_le _ _).trans_eq (by rw [hcard_pu, hcard_pv])
  omega

end ExteriorMajorUpperBound

/-! ### 3. Tree Exterior Major Structure and Equality Theorem -/

section TreeExteriorMajor

private lemma exists_next_on_uniquePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u w z : V} (hz : z ∈ (hT.uniquePath u w).support) (hzw : z ≠ w) :
    ∃ a ∈ (hT.uniquePath u w).support, T.Adj z a ∧ T.dist u a = T.dist u z + 1 := by
  let q := hT.uniquePath z w; let a := q.snd
  have hadj : T.Adj z a := q.adj_snd (Walk.not_nil_of_ne hzw)
  have ha_q : a ∈ q.support := q.getVert_mem_support 1
  have ha_p : a ∈ (hT.uniquePath u w).support := by
    rw [← hT.uniquePath_append_of_mem_support hz]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inr ha_q)
  have := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
  have := hT.dist_add_dist_eq_of_mem_uniquePath_support ha_p
  have := hT.dist_add_dist_eq_of_mem_uniquePath_support ha_q
  have := dist_eq_one_iff_adj.mpr hadj; exact ⟨a, ha_p, hadj, by omega⟩

private lemma exists_prev_on_uniquePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u z : V} (hzu : z ≠ u) :
    ∃ b : V, T.Adj z b ∧ T.dist u b + 1 = T.dist u z := by
  let q := hT.uniquePath z u; let b := q.snd
  have hadj : T.Adj z b := q.adj_snd (Walk.not_nil_of_ne hzu)
  have hb_q : b ∈ q.support := q.getVert_mem_support 1
  have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hb_q
  have hzb := dist_eq_one_iff_adj.mpr hadj
  rw [SimpleGraph.dist_comm (G := T) (u := z) (v := u),
    SimpleGraph.dist_comm (G := T) (u := b) (v := u)] at h1
  exact ⟨b, hadj, by omega⟩

/-- In a locally finite tree `T`, a vertex `u` is a terminal vertex of `w` if and only if
`T.degree u = 1`, `w` is a major vertex, and no vertex on the unique `u`--`w` path other than `w`
is a major vertex. -/
theorem isTerminalOf_iff_no_internal_major_of_isTree {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {u w : V} :
    IsTerminalOf T u w ↔
      T.degree u = 1 ∧ IsMajorVertex T w ∧
        ∀ z ∈ (hT.uniquePath u w).support, z ≠ w → ¬ IsMajorVertex T z := by
  classical
  rw [isTerminalOf_iff_dist_of_connected hT.connected]
  constructor
  · rintro ⟨hdeg, hmaj, hmin⟩
    refine ⟨hdeg, hmaj, fun z hz_supp hzw hzmaj ↦ ?_⟩
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hz_supp
    have hpos := hT.connected.pos_dist_of_ne hzw
    have hlt := hmin z hzmaj hzw; omega
  · rintro ⟨hdeg, hmaj, hnoint⟩
    refine ⟨hdeg, hmaj, fun w' hw' hne ↦ ?_⟩
    by_cases hw_mem : w ∈ (hT.uniquePath u w').support
    · have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_mem
      have hpos := hT.connected.pos_dist_of_ne hne.symm; omega
    · exfalso
      let p := hT.uniquePath u w; let q := hT.uniquePath u w'
      let S : Finset V := p.support.toFinset.filter (· ∈ q.support)
      obtain ⟨z, hzS, hz_max⟩ := Finset.exists_max_image S (T.dist u)
        ⟨u, by simp [S, p.start_mem_support, q.start_mem_support]⟩
      have hz_p := List.mem_toFinset.mp (Finset.mem_filter.mp hzS).1
      have hz_q := (Finset.mem_filter.mp hzS).2
      have hzw : z ≠ w := fun h ↦ hw_mem (h ▸ hz_q)
      have hzw' : z ≠ w' := fun h ↦ hnoint z hz_p hzw (h ▸ hw')
      obtain ⟨a, ha_p, hza, hda⟩ := exists_next_on_uniquePath hT hz_p hzw
      obtain ⟨b, hb_q, hzb, hdb⟩ := exists_next_on_uniquePath hT hz_q hzw'
      have hab : a ≠ b := fun heq ↦ by
        have := hz_max a (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha_p, heq ▸ hb_q⟩); omega
      have hzu : z ≠ u := by
        rintro rfl
        obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
        exact hab ((huniq a hza).trans (huniq b hzb).symm)
      obtain ⟨c, hzc, hdc⟩ := exists_prev_on_uniquePath hT hzu
      have hca : c ≠ a := fun h ↦ by rw [h] at hdc; omega
      have hcb : c ≠ b := fun h ↦ by rw [h] at hdc; omega
      have hsub : ({c, a, b} : Finset V) ⊆ T.neighborFinset z := fun v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [mem_neighborFinset, hzc, hza, hzb]
      have hcard : ({c, a, b} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hca, hcb]), Finset.card_pair hab]
      exact hnoint z hz_p hzw (by
        rw [isMajorVertex_def, ← card_neighborFinset_eq_degree, ← hcard]
        exact Finset.card_le_card hsub)

private lemma mem_sector_of_mem_uniquePath_child {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {o w c u z : V} (hc : hT.IsChild o w c) (hu : u ∈ hT.sector o c)
    (hz : z ∈ (hT.uniquePath w u).support) (hzw : z ≠ w) : z ∈ hT.sector o c := by
  have hwu_anc := hT.isAncestor_trans hc.isAncestor hu
  have hc_wu : c ∈ (hT.uniquePath w u).support := by
    have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hwu_anc
    have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hu
    have h3 := (hT.isChild_iff_adj_and_dist_eq.mp hc).2
    have hwc := dist_eq_one_iff_adj.mpr hc.adj
    exact (hT.isAncestor_iff_dist_add_dist_eq (o := w) (u := c) (v := u)).mpr (by omega)
  have hsplit := hT.uniquePath_append_of_mem_support hc_wu
  have hwc_walk : hT.uniquePath w c = Walk.cons hc.adj Walk.nil :=
    (hT.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hc.adj)).symm
  rw [← hsplit, hwc_walk, Walk.mem_support_append_iff] at hz
  rcases hz with hz1 | hz2
  · have hzc : z = c := by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz1
      exact hz1.resolve_left hzw
    exact hzc ▸ hT.self_mem_sector o c
  · have hzu := hT.dist_add_dist_eq_of_mem_uniquePath_support hz2
    have hzw_u := hT.dist_add_dist_eq_of_mem_uniquePath_support
      (by rw [← hsplit]; exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hz2))
    have ho_w_u := hT.isAncestor_iff_dist_add_dist_eq.mp hwu_anc
    have ho_c_u := hT.isAncestor_iff_dist_add_dist_eq.mp hu
    have ho_z_u := hT.dist_add_dist_eq_of_mem_uniquePath_support (by
      rw [← hT.uniquePath_append_of_mem_support hwu_anc]
      exact (Walk.mem_support_append_iff _ _).mpr (Or.inr (by
        rw [← hsplit]; exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hz2))))
    exact (hT.isAncestor_iff_dist_add_dist_eq (o := o) (u := c) (v := z)).mpr (by omega)

private lemma two_le_card_childrenFinset_of_isMajorVertex {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (o w : V) (hw : IsMajorVertex T w) :
    2 ≤ (hT.childrenFinset o w).card := by
  classical
  by_cases hwo : w = o
  · subst hwo
    have hsub : T.neighborFinset w ⊆ hT.childrenFinset w w := fun x hx ↦ by
      rw [hT.mem_childrenFinset_iff]
      rcases hT.adj_iff_isChild_or_isChild.mp ((T.mem_neighborFinset w x).mp hx) with h | h
      · exact h
      · exact False.elim (h.ne_root rfl)
    have h3 : 3 ≤ T.degree w := hw
    rw [← card_neighborFinset_eq_degree] at h3
    exact (by omega : 2 ≤ (T.neighborFinset w).card).trans (Finset.card_le_card hsub)
  · let p := hT.treeParent o w
    have hsub : (T.neighborFinset w).erase p ⊆ hT.childrenFinset o w := fun x hx ↦ by
      rw [Finset.mem_erase, mem_neighborFinset] at hx
      rw [hT.mem_childrenFinset_iff]
      rcases hT.adj_iff_isChild_or_isChild.mp hx.2 with h | h
      · exact h
      · exact False.elim (hx.1 ((hT.treeParent_eq_iff hwo).mpr h).symm)
    have hcard : 2 ≤ ((T.neighborFinset w).erase p).card := by
      rw [Finset.card_erase_of_mem ((T.mem_neighborFinset w p).mpr (hT.adj_treeParent hwo).symm),
        card_neighborFinset_eq_degree]
      have : 3 ≤ T.degree w := hw; omega
    exact hcard.trans (Finset.card_le_card hsub)

private lemma exteriorMajor_of_two_terminals {V : Type*} [Finite V] {T : SimpleGraph V}
    [T.LocallyFinite] {w u₁ u₂ : V} (hw : IsMajorVertex T w) (hu₁ : u₁ ∈ terminalVertices T w)
    (hu₂ : u₂ ∈ terminalVertices T w) (huv : u₁ ≠ u₂) : w ∈ exteriorMajorSet T := by
  rw [mem_exteriorMajorSet_iff]; refine ⟨hw, ?_⟩
  rw [terminalDegree_def, ← Set.ncard_pair huv]
  exact Set.ncard_le_ncard (Set.insert_subset hu₁ (Set.singleton_subset_iff.mpr hu₂))
    (Set.toFinite _)

private lemma exists_terminal_in_child_sector {V : Type*} [Finite V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {o w c : V} (hw : IsMajorVertex T w)
    (hc : hT.IsChild o w c) (hnomaj : ∀ z ∈ hT.sector o c, ¬ IsMajorVertex T z) :
    ∃ u ∈ terminalVertices T w, u ∈ hT.sector o c ∧
      (∀ z ∈ (hT.uniquePath w u).support, z ≠ w → z ∈ hT.sector o c) ∧
      T.dist w u ≤ (hT.sector o c).ncard := by
  classical
  have := Fintype.ofFinite V
  let Sc : Finset V := Finset.univ.filter (· ∈ hT.sector o c)
  obtain ⟨u, huSc, hu_max⟩ := Finset.exists_max_image Sc (T.dist o)
    ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hT.self_mem_sector o c⟩⟩
  have hu_sec : u ∈ hT.sector o c := (Finset.mem_filter.mp huSc).2
  have hu_ne_o : u ≠ o := fun huo ↦ by
    have := (hT.isChild_iff_adj_and_dist_eq.mp hc).2
    have hanc := hT.isAncestor_iff_dist_add_dist_eq.mp hu_sec
    rw [huo, SimpleGraph.dist_self] at hanc; omega
  have hu_deg : T.degree u = 1 := by
    rw [degree_eq_one_iff_existsUnique_adj]
    refine ⟨hT.treeParent o u, (hT.adj_treeParent hu_ne_o).symm, fun x hux ↦ ?_⟩
    rcases hT.adj_iff_isChild_or_isChild.mp hux with hx | hx
    · have hle := hu_max x (Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        hT.isAncestor_trans hu_sec hx.isAncestor⟩)
      have := (hT.isChild_iff_adj_and_dist_eq.mp hx).2; omega
    · exact ((hT.treeParent_eq_iff hu_ne_o).mpr hx).symm
  have hsub_sec : ∀ z ∈ (hT.uniquePath w u).support, z ≠ w → z ∈ hT.sector o c :=
    fun z hz hzw ↦ mem_sector_of_mem_uniquePath_child hT hc hu_sec hz hzw
  have hu_term : u ∈ terminalVertices T w := by
    rw [mem_terminalVertices_iff, isTerminalOf_iff_no_internal_major_of_isTree hT]
    refine ⟨hu_deg, hw, fun z hz_supp hzw ↦ hnomaj z (hsub_sec z (by
      rwa [← hT.uniquePath_reverse u w, Walk.support_reverse, List.mem_reverse]) hzw)⟩
  have hsub_fin : (hT.uniquePath w u).support.toFinset.erase w ⊆ Sc := fun z hz ↦ by
    rw [Finset.mem_erase, List.mem_toFinset] at hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hsub_sec z hz.2 hz.1⟩
  have hcard_wu : ((hT.uniquePath w u).support.toFinset.erase w).card = T.dist w u := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr (hT.uniquePath w u).start_mem_support),
      List.toFinset_card_of_nodup (hT.uniquePath_isPath w u).support_nodup,
      Walk.length_support, hT.uniquePath_length_eq_dist]; omega
  have hSc_ncard : Sc.card = (hT.sector o c).ncard := by
    have hcoe : (Sc : Set V) = hT.sector o c := by ext x; simp [Sc]
    rw [← hcoe, Set.ncard_coe_finset]
  exact ⟨u, hu_term, hu_sec, hsub_sec,
    hcard_wu.symm.trans_le ((Finset.card_le_card hsub_fin).trans_eq hSc_ncard)⟩

private lemma exists_terminal_of_deepest_major_in_sector {V : Type*} [Finite V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) {o s : V}
    (hmaj_s : ∃ m ∈ hT.sector o s, IsMajorVertex T m) :
    ∃ w ∈ exteriorMajorSet T, w ∈ hT.sector o s ∧
      localVarsigma T w ≤ (hT.sector o s).ncard := by
  classical
  have := Fintype.ofFinite V
  let M : Finset V := Finset.univ.filter fun m ↦ m ∈ hT.sector o s ∧ IsMajorVertex T m
  have hM_ne : M.Nonempty :=
    let ⟨m, hm1, hm2⟩ := hmaj_s; ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm1, hm2⟩⟩
  obtain ⟨w, hwM, hw_max⟩ := Finset.exists_max_image M (T.dist o) hM_ne
  have hw_sec := (Finset.mem_filter.mp hwM).2.1; have hw_maj := (Finset.mem_filter.mp hwM).2.2
  have hcc := two_le_card_childrenFinset_of_isMajorVertex hT o w hw_maj
  obtain ⟨c₁, hc₁, c₂, hc₂, hc₁₂⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (hT.childrenFinset o w).card)
  have hc₁' := hT.mem_childrenFinset_iff.mp hc₁; have hc₂' := hT.mem_childrenFinset_iff.mp hc₂
  have hno_maj : ∀ c, hT.IsChild o w c → ∀ z ∈ hT.sector o c, ¬ IsMajorVertex T z :=
    fun c hc z hz hzm ↦ by
      have hle := hw_max z (Finset.mem_filter.mpr ⟨Finset.mem_univ z,
        hT.isAncestor_trans hw_sec (hT.isAncestor_trans hc.isAncestor hz), hzm⟩)
      have := (hT.isChild_iff_adj_and_dist_eq.mp hc).2
      have := hT.isAncestor_iff_dist_add_dist_eq.mp hz; omega
  obtain ⟨u₁, hu₁_term, hu₁_sec, hu₁_sub, _⟩ :=
    exists_terminal_in_child_sector hT hw_maj hc₁' (hno_maj c₁ hc₁')
  obtain ⟨u₂, hu₂_term, hu₂_sec, hu₂_sub, _⟩ :=
    exists_terminal_in_child_sector hT hw_maj hc₂' (hno_maj c₂ hc₂')
  have hdisj := hT.disjoint_sector_of_isChild_ne hc₁' hc₂' hc₁₂
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦ Set.disjoint_left.mp hdisj hu₁_sec (h ▸ hu₂_sec)
  let A₁ := (hT.uniquePath w u₁).support.toFinset.erase w
  let A₂ := (hT.uniquePath w u₂).support.toFinset.erase w
  let Ss := Finset.univ.filter (· ∈ hT.sector o s)
  have hA₁_sub : ∀ z ∈ A₁, z ∈ hT.sector o c₁ := fun z hz ↦ by
    rw [Finset.mem_erase, List.mem_toFinset] at hz; exact hu₁_sub z hz.2 hz.1
  have hA₂_sub : ∀ z ∈ A₂, z ∈ hT.sector o c₂ := fun z hz ↦ by
    rw [Finset.mem_erase, List.mem_toFinset] at hz; exact hu₂_sub z hz.2 hz.1
  have hA_disj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
    Set.disjoint_left.mp hdisj (hA₁_sub z hz₁) (hA₂_sub z hz₂)
  have hcard₁ : A₁.card = T.dist u₁ w := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr (hT.uniquePath w u₁).start_mem_support),
      List.toFinset_card_of_nodup (hT.uniquePath_isPath w u₁).support_nodup,
      Walk.length_support, hT.uniquePath_length_eq_dist, SimpleGraph.dist_comm]; omega
  have hcard₂ : A₂.card = T.dist w u₂ := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr (hT.uniquePath w u₂).start_mem_support),
      List.toFinset_card_of_nodup (hT.uniquePath_isPath w u₂).support_nodup,
      Walk.length_support, hT.uniquePath_length_eq_dist]; omega
  have hSs_ncard : Ss.card = (hT.sector o s).ncard := by
    have hcoe : (Ss : Set V) = hT.sector o s := by ext x; simp [Ss]
    rw [← hcoe, Set.ncard_coe_finset]
  refine ⟨w, exteriorMajor_of_two_terminals hw_maj hu₁_term hu₂_term hu₁₂, hw_sec, ?_⟩
  calc localVarsigma T w ≤ T.dist u₁ w + T.dist w u₂ :=
        localVarsigma_le_add_dist hu₁_term hu₂_term hu₁₂
    _ = (A₁ ∪ A₂).card := by rw [Finset.card_union_of_disjoint hA_disj, hcard₁, hcard₂]
    _ ≤ Ss.card := Finset.card_le_card (Finset.union_subset
        (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          hT.isAncestor_trans hw_sec (hT.isAncestor_trans hc₁'.isAncestor (hA₁_sub z hz))⟩)
        (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          hT.isAncestor_trans hw_sec (hT.isAncestor_trans hc₂'.isAncestor (hA₂_sub z hz))⟩))
    _ = (hT.sector o s).ncard := hSs_ncard

private lemma exists_majorVertex_of_not_iso_pathGraph {V : Type*} [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hnp : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    ∃ m : V, IsMajorVertex T m := by
  by_contra! hno
  exact hnp (hT.nonempty_iso_pathGraph_of_degree_le_two fun x ↦ by
    have := hno x; rw [isMajorVertex_def] at this; omega)

/-- Every finite tree not isomorphic to a path graph has at least one exterior major vertex of
terminal degree at least `2`. -/
theorem nonempty_exteriorMajorSet_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hnp : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    (exteriorMajorSet T).Nonempty :=
  let ⟨m, hm⟩ := exists_majorVertex_of_not_iso_pathGraph hT hnp
  let ⟨w, hw_ext, _, _⟩ :=
    exists_terminal_of_deepest_major_in_sector hT ⟨m, hT.self_mem_sector m m, hm⟩
  ⟨w, hw_ext⟩

/-- Every finite tree not isomorphic to a path graph satisfies $2 \le \varsigma(T)$. -/
theorem two_le_globalVarsigma_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hnp : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    2 ≤ globalVarsigma T := by
  obtain ⟨w, hw, _⟩ :=
    exists_mem_exteriorMajorSet_globalVarsigma (nonempty_exteriorMajorSet_of_isTree hT hnp)
  obtain ⟨u, hu, v, hv, _, _⟩ := exists_mem_terminalVertices_localVarsigma hw
  have huw : u ≠ w := fun h ↦ by
    have := (mem_terminalVertices_iff.mp hu).1; have : 3 ≤ T.degree w := hw.1; rw [h] at *; omega
  have hvw : v ≠ w := fun h ↦ by
    have := (mem_terminalVertices_iff.mp hv).1; have : 3 ≤ T.degree w := hw.1; rw [h] at *; omega
  have := hT.connected.pos_dist_of_ne huw; have := hT.connected.pos_dist_of_ne hvw.symm; omega

private lemma add_dist_add_walk_length_mod_two_of_isTree {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (z : V) :
    ∀ {x y : V} (p : T.Walk x y), (T.dist z x + T.dist z y + p.length) % 2 = 0
  | _, _, .nil => by simp; omega
  | _, _, .cons hadj q => by
    have ih := add_dist_add_walk_length_mod_two_of_isTree hT z q
    rcases hT.dist_eq_dist_add_one_of_adj z hadj with h1 | h2 <;>
      [rw [Walk.length_cons]; rw [Walk.length_cons]] <;> omega

private lemma four_le_card_of_exists_majorVertex {V : Type*} [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] {m : V} (hm : IsMajorVertex T m) : 4 ≤ Fintype.card V := by
  classical
  have hle := Finset.card_le_card (Finset.subset_univ (insert m (T.neighborFinset m)))
  rw [Finset.card_insert_of_notMem (T.notMem_neighborFinset_self m), card_neighborFinset_eq_degree,
    Finset.card_univ] at hle
  have : 3 ≤ T.degree m := hm; omega

private lemma dist_add_dist_eq_of_disjoint_child_sectors {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c x₁ y₁ z y : V} (hx₁ : hT.IsChild c c x₁) (hy₁ : hT.IsChild c c y₁)
    (hx₁y₁ : x₁ ≠ y₁) (hz : z ∈ hT.sector c x₁) (hy : y ∈ hT.sector c y₁) :
    T.dist z y = T.dist c z + T.dist c y := by
  have hdisj := hT.disjoint_sector_of_isChild_ne hx₁ hy₁ hx₁y₁
  let p := (hT.uniquePath z c).append (hT.uniquePath c y)
  have hp : p.IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hT.uniquePath_isPath z c, (hT.uniquePath_isPath c y).tail, List.disjoint_left.mpr ?_⟩
    intro a ha_zc ha_cy_tail; have ha_cy := List.mem_of_mem_tail ha_cy_tail
    have hac : a ≠ c := by
      have hnd := (hT.uniquePath_isPath c y).support_nodup
      rw [← (hT.uniquePath c y).cons_tail_support] at hnd
      exact fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ ha_cy_tail)
    have ha_cz : a ∈ (hT.uniquePath c z).support := by
      rwa [← hT.uniquePath_reverse z c, Walk.support_reverse, List.mem_reverse]
    exact Set.disjoint_left.mp hdisj (mem_sector_of_mem_uniquePath_child hT hx₁ hz ha_cz hac)
      (mem_sector_of_mem_uniquePath_child hT hy₁ hy ha_cy hac)
  rw [← hT.uniquePath_length_eq_dist z y, ← hT.uniquePath_eq_of_isPath hp, Walk.length_append,
    hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist,
    SimpleGraph.dist_comm (G := T) (u := z) (v := c)]

private lemma sector_subset_distinguishingSet {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {c x₁ y₁ x y : V} {m : ℕ} (hm : 1 ≤ m) (hx₁ : hT.IsChild c c x₁) (hy₁ : hT.IsChild c c y₁)
    (hx₁y₁ : x₁ ≠ y₁) (hx₁x : T.dist x₁ x = m - 1) (hcy : T.dist c y = m)
    (hy : y ∈ hT.sector c y₁) : hT.sector c x₁ ⊆ distinguishingSet T x y := by
  intro z hz; rw [mem_distinguishingSet_iff_dist hT.connected]
  have hanc : T.dist c x₁ + T.dist x₁ z = T.dist c z := hT.isAncestor_iff_dist_add_dist_eq.mp hz
  have hcx₁ : T.dist c x₁ = 1 := dist_eq_one_iff_adj.mpr hx₁.adj
  have hzx_le : T.dist z x ≤ T.dist z x₁ + T.dist x₁ x := hT.connected.dist_triangle
  have hzy_eq : T.dist z y = T.dist c z + T.dist c y :=
    dist_add_dist_eq_of_disjoint_child_sectors hT hx₁ hy₁ hx₁y₁ hz hy
  rw [SimpleGraph.dist_comm (G := T) (u := z) (v := x₁)] at hzx_le; omega

/-- For every finite tree `T` not isomorphic to a path graph,
$\mathfrak{d}(T) = \varsigma(T)$. -/
theorem minDistinguishingCard_eq_globalVarsigma_of_isTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    (hnp : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    minDistinguishingCard T = globalVarsigma T := by
  classical
  have hM := nonempty_exteriorMajorSet_of_isTree hT hnp
  refine le_antisymm (minDistinguishingCard_le_globalVarsigma hT.connected hM) ?_
  obtain ⟨m₀, hm₀⟩ := exists_majorVertex_of_not_iso_pathGraph hT hnp
  have hcard4 : 4 ≤ Fintype.card V := four_le_card_of_exists_majorVertex hm₀
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, y, hxy, hmin_xy⟩ := exists_ne_ncard_distinguishingSet_eq_min T
  have heven_d : T.dist x y % 2 = 0 := by
    by_contra hodd
    have huniv : distinguishingSet T x y = Set.univ := by
      ext z; simp only [Set.mem_univ, iff_true, mem_distinguishingSet_iff_dist hT.connected]
      have hpar := add_dist_add_walk_length_mod_two_of_isTree hT z (hT.uniquePath x y)
      rw [hT.uniquePath_length_eq_dist] at hpar; omega
    have hcard_eq : minDistinguishingCard T = Fintype.card V := by
      rw [← hmin_xy, huniv, Set.ncard_univ, Nat.card_eq_fintype_card]
    have := (minDistinguishingCard_bounds hT.connected (by omega : 3 ≤ Fintype.card V)).2; omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, T.dist x y = 2 * m := ⟨T.dist x y / 2, by omega⟩
  have hm_pos : 1 ≤ m := by have := hT.connected.pos_dist_of_ne hxy; omega
  let p := hT.uniquePath x y
  have hp_len : p.length = 2 * m := (hT.uniquePath_length_eq_dist x y).trans hm
  let c := p.getVert m; let x₁ := p.getVert (m - 1); let y₁ := p.getVert (m + 1)
  have hcx₁_adj : T.Adj c x₁ := by
    have h := (p.adj_getVert_succ (by omega : m - 1 < p.length)).symm
    have hidx : m - 1 + 1 = m := by omega
    rwa [hidx] at h
  have hcy₁_adj : T.Adj c y₁ := p.adj_getVert_succ (by omega : m < p.length)
  have hx₁y₁ : x₁ ≠ y₁ := fun h ↦ by
    have := (hT.uniquePath_isPath x y).getVert_injOn (by omega : m - 1 ≤ p.length)
      (by omega : m + 1 ≤ p.length) h; omega
  have hdist_take : ∀ k ≤ p.length, T.dist x (p.getVert k) = k := fun k hk ↦ by
    have hpk := hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath x y).take k)
    rw [← hT.uniquePath_length_eq_dist, ← hpk, Walk.take_length, min_eq_left hk]
  have hdist_xc : T.dist x c = m := hdist_take m (by omega)
  have hdist_xx₁ : T.dist x x₁ = m - 1 := hdist_take (m - 1) (by omega)
  have hdist_xy₁ : T.dist x y₁ = m + 1 := hdist_take (m + 1) (by omega)
  have hdist_cy : T.dist c y = m := by
    have h := hT.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support m)
    change T.dist x c + T.dist c y = T.dist x y at h; omega
  have hdist_y₁y : T.dist y₁ y = m - 1 := by
    have h := hT.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support (m + 1))
    change T.dist x y₁ + T.dist y₁ y = T.dist x y at h; omega
  have hdist_cx : T.dist c x = m :=
    (SimpleGraph.dist_comm (G := T) (u := c) (v := x)).trans hdist_xc
  have hdist_x₁x : T.dist x₁ x = m - 1 :=
    (SimpleGraph.dist_comm (G := T) (u := x₁) (v := x)).trans hdist_xx₁
  have hchild_x₁ : hT.IsChild c c x₁ :=
    hT.isChild_iff_adj_and_dist_eq.mpr ⟨hcx₁_adj, by simp [dist_eq_one_iff_adj.mpr hcx₁_adj]⟩
  have hchild_y₁ : hT.IsChild c c y₁ :=
    hT.isChild_iff_adj_and_dist_eq.mpr ⟨hcy₁_adj, by simp [dist_eq_one_iff_adj.mpr hcy₁_adj]⟩
  have hx_sec : x ∈ hT.sector c x₁ := by
    rw [hT.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq, dist_eq_one_iff_adj.mpr hcx₁_adj,
      hdist_x₁x, hdist_cx]; omega
  have hy_sec : y ∈ hT.sector c y₁ := by
    rw [hT.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq, dist_eq_one_iff_adj.mpr hcy₁_adj,
      hdist_y₁y, hdist_cy]; omega
  have hsub_x := sector_subset_distinguishingSet hT hm_pos hchild_x₁ hchild_y₁ hx₁y₁ hdist_x₁x
    hdist_cy hy_sec
  have hsub_y : hT.sector c y₁ ⊆ distinguishingSet T y x := sector_subset_distinguishingSet hT
    hm_pos hchild_y₁ hchild_x₁ hx₁y₁.symm hdist_y₁y hdist_cx hx_sec
  rw [distinguishingSet_comm] at hsub_y
  have hsec_disj := hT.disjoint_sector_of_isChild_ne hchild_x₁ hchild_y₁ hx₁y₁
  have hsum_le_min : (hT.sector c x₁).ncard + (hT.sector c y₁).ncard ≤ minDistinguishingCard T := by
    rw [← Set.ncard_union_eq hsec_disj (Set.toFinite _) (Set.toFinite _), ← hmin_xy]
    exact Set.ncard_le_ncard (Set.union_subset hsub_x hsub_y) (Set.toFinite _)
  by_cases hmx : ∃ w ∈ hT.sector c x₁, IsMajorVertex T w
  · obtain ⟨w, hw_ext, _, hvar_le⟩ := exists_terminal_of_deepest_major_in_sector hT hmx
    exact (globalVarsigma_le_localVarsigma hw_ext).trans (hvar_le.trans (by omega))
  by_cases hmy : ∃ w ∈ hT.sector c y₁, IsMajorVertex T w
  · obtain ⟨w, hw_ext, _, hvar_le⟩ := exists_terminal_of_deepest_major_in_sector hT hmy
    exact (globalVarsigma_le_localVarsigma hw_ext).trans (hvar_le.trans (by omega))
  have hc_maj : IsMajorVertex T c := by
    by_contra hc_not
    have hc_le : T.degree c ≤ 2 := by rw [isMajorVertex_def] at hc_not; omega
    have hsub_nb : ({x₁, y₁} : Finset V) ⊆ T.neighborFinset c := fun v hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact (T.mem_neighborFinset c x₁).mpr hcx₁_adj
      · exact (T.mem_neighborFinset c _).mpr (Finset.mem_singleton.mp hv ▸ hcy₁_adj)
    have heq_nb := Finset.eq_of_subset_of_card_le hsub_nb
      (by rw [Finset.card_pair hx₁y₁, card_neighborFinset_eq_degree]; exact hc_le)
    refine hnp (hT.nonempty_iso_pathGraph_of_degree_le_two fun v ↦ ?_)
    by_cases hvc : v = c
    · exact hvc ▸ hc_le
    · let q := hT.uniquePath c v
      have hs_nb : q.snd ∈ ({x₁, y₁} : Finset V) := by
        rw [heq_nb, mem_neighborFinset]; exact q.adj_snd (Walk.not_nil_of_ne (Ne.symm hvc))
      rcases Finset.mem_insert.mp hs_nb with hsx | hsy
      · by_contra! hvmaj; exact hmx ⟨v, hsx ▸ q.getVert_mem_support 1, hvmaj⟩
      · by_contra! hvmaj
        exact hmy ⟨v, Finset.mem_singleton.mp hsy ▸ q.getVert_mem_support 1, hvmaj⟩
  obtain ⟨u_x, hux_term, hux_sec, _, hux_le⟩ :=
    exists_terminal_in_child_sector hT hc_maj hchild_x₁ (fun w hw hwm ↦ hmx ⟨w, hw, hwm⟩)
  obtain ⟨u_y, huy_term, huy_sec, _, huy_le⟩ :=
    exists_terminal_in_child_sector hT hc_maj hchild_y₁ (fun w hw hwm ↦ hmy ⟨w, hw, hwm⟩)
  have hux_uy : u_x ≠ u_y := fun h ↦ Set.disjoint_left.mp hsec_disj hux_sec (h ▸ huy_sec)
  calc globalVarsigma T ≤ localVarsigma T c := globalVarsigma_le_localVarsigma
        (exteriorMajor_of_two_terminals hc_maj hux_term huy_term hux_uy)
    _ ≤ T.dist u_x c + T.dist c u_y := localVarsigma_le_add_dist hux_term huy_term hux_uy
    _ = T.dist c u_x + T.dist c u_y := by
          rw [SimpleGraph.dist_comm (G := T) (u := u_x) (v := c)]
    _ ≤ (hT.sector c x₁).ncard + (hT.sector c y₁).ncard := Nat.add_le_add hux_le huy_le
    _ ≤ minDistinguishingCard T := hsum_le_min

end TreeExteriorMajor

/-! ### 4. Linear-Time Computation of $\varsigma(T)$ on Finite Trees -/

section ComputableTreeVarsigma

/-- Inner loop walking away from `prev` starting at `cur` along degree-`2` vertices until
hitting a major vertex (`3 ≤ (A.adj cur).length`), returning `(some (cur, len), steps)`, or a
non-degree-`2` dead end, returning `(none, steps)`. -/
def walkToMajorLoop {n : ℕ} (A : AdjListGraph n) :
    ℕ → Fin n → Fin n → ℕ → ℕ → Option (Fin n × ℕ) × ℕ
  | 0, _, _, _, steps => (none, steps)
  | fuel + 1, prev, cur, len, steps =>
    match A.adj cur with
    | [a, b] =>
      let next := if a = prev then b else a
      walkToMajorLoop A fuel cur next (len + 1) (steps + 1)
    | _ :: _ :: _ :: _ => (some (cur, len), steps + 1)
    | _ => (none, steps + 1)

/-- Starting from `u`, if `u` is a leaf (`A.adj u = [cur]`), walks along degree-`2` vertices to
locate its nearest major vertex and distance, returning `(some (w, d), steps)` or
`(none, steps)`. -/
def walkFromLeaf {n : ℕ} (A : AdjListGraph n) (u : Fin n) : Option (Fin n × ℕ) × ℕ :=
  match A.adj u with
  | [cur] => walkToMajorLoop A n u cur 1 1
  | _ => (none, 1)

/-- Inserts a terminal distance `d` into an accumulator `(min₁, min₂)` tracking the two
smallest terminal distances at a major vertex. -/
def insertTwoMin (p : Option ℕ × Option ℕ) (d : ℕ) : Option ℕ × Option ℕ :=
  match p with
  | (none, _) => (some d, none)
  | (some a, none) => if d ≤ a then (some d, some a) else (some a, some d)
  | (some a, some b) =>
    if d ≤ a then (some d, some a)
    else if d ≤ b then (some a, some d)
    else (some a, some b)

/-- Single-pass accumulation over `us`, running `walkFromLeaf A u` and updating the per-vertex
two-smallest-distance table `acc` and step counter. -/
def accumLeafResults {n : ℕ} (A : AdjListGraph n) :
    List (Fin n) → (Fin n → Option ℕ × Option ℕ) → ℕ →
      (Fin n → Option ℕ × Option ℕ) × ℕ
  | [], acc, steps => (acc, steps)
  | u :: us, acc, steps =>
    let res := walkFromLeaf A u
    let acc' := match res.1 with
      | some (w, d) => Function.update acc w (insertTwoMin (acc w) d)
      | none => acc
    accumLeafResults A us acc' (steps + res.2 + 1)

/-- Sums two `Option ℕ` values when both are present. -/
def pairSum : Option ℕ × Option ℕ → Option ℕ
  | (some a, some b) => some (a + b)
  | _ => none

/-- Minimum of two optional naturals, treating `none` as `+∞`. -/
def optMin : Option ℕ → Option ℕ → Option ℕ
  | none, c => c
  | some m, none => some m
  | some m, some c => some (min m c)

/-- Single-pass minimum over `ws` of `a + b` where `acc w = (some a, some b)`. -/
def minVarsigmaLoop {n : ℕ} (acc : Fin n → Option ℕ × Option ℕ) :
    List (Fin n) → Option ℕ → ℕ → Option ℕ × ℕ
  | [], best, steps => (best, steps)
  | w :: ws, best, steps => minVarsigmaLoop acc ws (optMin best (pairSum (acc w))) (steps + 1)

/-- Linear-time computation returning `(varsigma, steps)` for an adjacency-list tree `A`. -/
def computableTreeVarsigmaWithSteps {n : ℕ} (A : AdjListGraph n) : ℕ × ℕ :=
  let (acc, s1) := accumLeafResults A (List.finRange n) (fun _ ↦ (none, none)) 0
  let (best, s2) := minVarsigmaLoop acc (List.finRange n) none 0
  (best.getD 0, s1 + s2)

/-- Linear-time computable $\varsigma$-parameter on an adjacency-list tree `A`. -/
def computableTreeVarsigma {n : ℕ} (A : AdjListGraph n) : ℕ :=
  (computableTreeVarsigmaWithSteps A).1

/-- Definitional expansion of `computableTreeVarsigma`. -/
theorem computableTreeVarsigma_def {n : ℕ} (A : AdjListGraph n) :
    computableTreeVarsigma A = (computableTreeVarsigmaWithSteps A).1 := rfl

/-- Total step count of `computableTreeVarsigma A`. -/
def computableTreeVarsigmaSteps {n : ℕ} (A : AdjListGraph n) : ℕ :=
  (computableTreeVarsigmaWithSteps A).2

/-- Definitional expansion of `computableTreeVarsigmaSteps`. -/
theorem computableTreeVarsigmaSteps_def {n : ℕ} (A : AdjListGraph n) :
    computableTreeVarsigmaSteps A = (computableTreeVarsigmaWithSteps A).2 := rfl

private def visitedDartsLoop {n : ℕ} (A : AdjListGraph n) :
    ℕ → Fin n → Fin n → List (Fin n × Fin n)
  | 0, _, _ => []
  | fuel + 1, prev, cur =>
    match A.adj cur with
    | [a, b] =>
      let next := if a = prev then b else a
      (prev, cur) :: visitedDartsLoop A fuel cur next
    | _ => [(prev, cur)]

private def visitedDarts {n : ℕ} (A : AdjListGraph n) (u : Fin n) : List (Fin n × Fin n) :=
  match A.adj u with
  | [cur] => visitedDartsLoop A n u cur
  | _ => []

private lemma walkToMajorLoop_steps_eq {n : ℕ} (A : AdjListGraph n) :
    ∀ (fuel : ℕ) (prev cur : Fin n) (len steps : ℕ),
      (walkToMajorLoop A fuel prev cur len steps).2 =
        steps + (visitedDartsLoop A fuel prev cur).length
  | 0, _, _, _, _ => by simp [walkToMajorLoop, visitedDartsLoop]
  | fuel + 1, prev, cur, len, steps => by
    simp only [walkToMajorLoop, visitedDartsLoop]
    rcases A.adj cur with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp
    · simp
    · rw [walkToMajorLoop_steps_eq A fuel cur (if a = prev then b else a) (len + 1) (steps + 1)]
      simp only [List.length_cons]; omega
    · simp

private lemma walkFromLeaf_steps_eq {n : ℕ} (A : AdjListGraph n) (u : Fin n) :
    (walkFromLeaf A u).2 = 1 + (visitedDarts A u).length := by
  simp only [walkFromLeaf, visitedDarts]
  rcases A.adj u with _ | ⟨a, _ | _⟩ <;> simp [walkToMajorLoop_steps_eq]

private lemma accumLeafResults_steps_eq {n : ℕ} (A : AdjListGraph n) :
    ∀ (us : List (Fin n)) (acc : Fin n → Option ℕ × Option ℕ) (steps : ℕ),
      (accumLeafResults A us acc steps).2 =
        steps + (us.map fun u ↦ (walkFromLeaf A u).2 + 1).sum
  | [], _, _ => by simp [accumLeafResults]
  | u :: us, acc, steps => by
    simp only [accumLeafResults, List.map_cons, List.sum_cons]
    rw [accumLeafResults_steps_eq A us]; omega

private lemma minVarsigmaLoop_steps_eq {n : ℕ} (acc : Fin n → Option ℕ × Option ℕ) :
    ∀ (ws : List (Fin n)) (best : Option ℕ) (steps : ℕ),
      (minVarsigmaLoop acc ws best steps).2 = steps + ws.length
  | [], _, _ => by simp [minVarsigmaLoop]
  | _ :: ws, best, steps => by
    simp only [minVarsigmaLoop, List.length_cons]; rw [minVarsigmaLoop_steps_eq acc ws]; omega

private lemma degree_eq_length_adj {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] (hA : A.Represents T) (v : Fin n) : T.degree v = (A.adj v).length := by
  classical
  convert (hA.length_adj_eq_degree v).symm

private def WalkInv {n : ℕ} {T : SimpleGraph (Fin n)} [T.LocallyFinite] (hT : T.IsTree)
    (u prev cur : Fin n) : Prop :=
  T.degree u = 1 ∧ T.Adj prev cur ∧ T.dist u prev + 1 = T.dist u cur ∧
    ∀ z ∈ (hT.uniquePath u prev).support, z ≠ u → T.degree z = 2

private lemma walkInv_init {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] (hT : T.IsTree) (hA : A.Represents T) {u cur : Fin n}
    (hadj : A.adj u = [cur]) : WalkInv hT u u cur := by
  have hdeg : T.degree u = 1 := by rw [degree_eq_length_adj hA, hadj]; rfl
  have huc : T.Adj u cur := (hA.mem_adj_iff u cur).mp (by simp [hadj])
  refine ⟨hdeg, huc, ?_, fun z hz hzu ↦ ?_⟩
  · rw [SimpleGraph.dist_self, dist_eq_one_iff_adj.mpr huc]
  · simp only [IsTree.uniquePath_self, Walk.support_nil, List.mem_singleton] at hz
    exact False.elim (hzu hz)

private lemma walkInv_step {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] {hT : T.IsTree} (hA : A.Represents T) {u prev cur a b : Fin n}
    (hinv : WalkInv hT u prev cur) (hadj_list : A.adj cur = [a, b]) :
    let next := if a = prev then b else a
    next ≠ prev ∧ T.Adj cur next ∧ WalkInv hT u cur next := by
  rcases hinv with ⟨hu_deg, hpc, hdist, hint⟩
  have hnd := hA.nodup cur; rw [hadj_list, List.nodup_cons, List.mem_singleton] at hnd
  have hab : a ≠ b := hnd.1
  have hprev_mem : prev ∈ A.adj cur := (hA.mem_adj_iff cur prev).mpr hpc.symm
  rw [hadj_list, List.mem_cons, List.mem_singleton] at hprev_mem
  let next := if a = prev then b else a
  have hnext_ne : next ≠ prev := by
    rcases hprev_mem with rfl | rfl
    · simp [next, hab.symm]
    · dsimp [next]; split_ifs with h <;> [exact absurd h hab; exact hab]
  have hcn : T.Adj cur next :=
    (hA.mem_adj_iff cur next).mp (by dsimp [next]; split_ifs <;> simp [hadj_list])
  have hchild_pc : hT.IsChild u prev cur :=
    hT.isChild_iff_adj_and_dist_eq.mpr ⟨hpc, hdist.symm⟩
  have hchild_cn : hT.IsChild u cur next := by
    rcases hT.adj_iff_isChild_or_isChild.mp hcn with h | h
    · exact h
    · exact False.elim (hnext_ne (h.unique_parent hchild_pc))
  have hdist' : T.dist u cur + 1 = T.dist u next :=
    (hT.isChild_iff_adj_and_dist_eq.mp hchild_cn).2.symm
  have hdeg_cur : T.degree cur = 2 := by rw [degree_eq_length_adj hA, hadj_list]; rfl
  have hconcat := hT.isAcyclic.path_concat (hT.uniquePath_isPath u prev)
    (hT.uniquePath_isPath u cur) hpc hchild_pc.isAncestor
  refine ⟨hnext_ne, hcn, hu_deg, hcn, hdist', fun z hz hzu ↦ ?_⟩
  rw [hconcat, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with hz1 | rfl <;> [exact hint z hz1 hzu; exact hdeg_cur]

private lemma visitedDartsLoop_spec {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] {hT : T.IsTree} (hA : A.Represents T) {u : Fin n} :
    ∀ (fuel : ℕ) (prev cur : Fin n), WalkInv hT u prev cur →
      (∀ d ∈ visitedDartsLoop A fuel prev cur,
        WalkInv hT u d.1 d.2 ∧ T.dist u cur ≤ T.dist u d.2) ∧
      (visitedDartsLoop A fuel prev cur).Nodup
  | 0, _, _, _ => ⟨fun _ h ↦ by simp [visitedDartsLoop] at h, by simp [visitedDartsLoop]⟩
  | fuel + 1, prev, cur, hinv => by
    simp only [visitedDartsLoop]
    rcases h : A.adj cur with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [hinv]
    · simp [hinv]
    · obtain ⟨_, _, hinv'⟩ := walkInv_step hA hinv h
      obtain ⟨hmem, hnd⟩ :=
        visitedDartsLoop_spec hA fuel cur (if a = prev then b else a) hinv'
      have hnot : (prev, cur) ∉ visitedDartsLoop A fuel cur (if a = prev then b else a) := by
        intro hin; have hd := (hmem (prev, cur) hin).2; dsimp only at hd
        have := hinv'.2.2.1; omega
      refine ⟨fun d hd ↦ ?_, List.nodup_cons.mpr ⟨hnot, hnd⟩⟩
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact ⟨hinv, le_rfl⟩
      · obtain ⟨hw, hle⟩ := hmem d hd'; exact ⟨hw, by have := hinv'.2.2.1; omega⟩
    · simp [hinv]

private lemma visitedDarts_spec {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] (hT : T.IsTree) (hA : A.Represents T) (u : Fin n) :
    (∀ d ∈ visitedDarts A u, WalkInv hT u d.1 d.2) ∧ (visitedDarts A u).Nodup := by
  simp only [visitedDarts]
  rcases hadj : A.adj u with _ | ⟨x, _ | _⟩
  · simp
  · have hs := visitedDartsLoop_spec hA n u x (walkInv_init hT hA hadj)
    exact ⟨fun d hd ↦ (hs.1 d hd).1, hs.2⟩
  · simp

private lemma visitedDarts_inj {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] (hT : T.IsTree) (hA : A.Represents T) {u₁ u₂ p c : Fin n}
    (h₁ : (p, c) ∈ visitedDarts A u₁) (h₂ : (p, c) ∈ visitedDarts A u₂) : u₁ = u₂ := by
  have inv₁ := (visitedDarts_spec hT hA u₁).1 (p, c) h₁
  have inv₂ := (visitedDarts_spec hT hA u₂).1 (p, c) h₂
  have hc₁ : hT.IsChild u₁ p c := hT.isChild_iff_adj_and_dist_eq.mpr ⟨inv₁.2.1, inv₁.2.2.1.symm⟩
  have hconcat₁ := hT.isAcyclic.path_concat (hT.uniquePath_isPath u₁ p)
    (hT.uniquePath_isPath u₁ c) inv₁.2.1 hc₁.isAncestor
  have hdeg_le₁ : ∀ z ∈ (hT.uniquePath u₁ c).support, z ≠ c → T.degree z ≤ 2 := fun z hz hzc ↦ by
    rw [hconcat₁, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    have hzp := hz.resolve_right hzc
    by_cases hzu : z = u₁
    · rw [hzu, inv₁.1]; omega
    · rw [inv₁.2.2.2 z hzp hzu]
  have hc₂ : hT.IsChild u₂ p c := hT.isChild_iff_adj_and_dist_eq.mpr ⟨inv₂.2.1, inv₂.2.2.1.symm⟩
  have hconcat₂ := hT.isAcyclic.path_concat (hT.uniquePath_isPath u₂ p)
    (hT.uniquePath_isPath u₂ c) inv₂.2.1 hc₂.isAncestor
  have hc_not_rev : c ∉ (hT.uniquePath u₂ p).reverse.support := by
    have hnd := (hT.uniquePath_isPath u₂ c).support_nodup
    rw [hconcat₂, Walk.support_concat, List.nodup_append] at hnd
    simpa [Walk.support_reverse] using fun h ↦ hnd.2.2 c h c (List.mem_singleton.mpr rfl) rfl
  obtain ⟨hu₂_in, hu₂_ne_c⟩ := mem_support_ne_of_walk_not_mem (hT.uniquePath_isPath u₁ c)
    inv₁.1 hdeg_le₁ (hT.uniquePath u₂ p).reverse hc₁.isAncestor inv₁.2.1.ne hc_not_rev
  rw [hconcat₁, Walk.support_concat, List.mem_append, List.mem_singleton] at hu₂_in
  have hu₂_p := hu₂_in.resolve_right hu₂_ne_c; by_contra hne; have := inv₂.1
  by_cases hu₂p : u₂ = p
  · have := inv₁.2.2.2 p (hT.uniquePath u₁ p).end_mem_support (hu₂p ▸ Ne.symm hne)
    rw [← hu₂p] at *; omega
  · have := two_le_degree_of_internal_path (hT.uniquePath_isPath u₁ p) hu₂_p (Ne.symm hne) hu₂p
    omega

private lemma sum_map_eq_sum_toFinset {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ l : List α, l.Nodup → (l.map f).sum = ∑ a ∈ l.toFinset, f a
  | [], _ => by simp
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.mpr h.1), sum_map_eq_sum_toFinset f l h.2]

/-- `computableTreeVarsigmaSteps A` executes at most `6 * n` steps on any finite tree of order
`n`. -/
theorem computableTreeVarsigmaSteps_le {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    (hA : A.Represents T) (hT : T.IsTree) : computableTreeVarsigmaSteps A ≤ 6 * n := by
  classical
  rw [computableTreeVarsigmaSteps_def, computableTreeVarsigmaWithSteps]; dsimp only
  rw [accumLeafResults_steps_eq, minVarsigmaLoop_steps_eq]
  simp only [zero_add, List.length_finRange]
  have hwalk_sum : (∑ u : Fin n, (visitedDarts A u).length) ≤ 2 * (n - 1) := by
    let mkDart (v : Fin n) : Fin n ↪ Fin n × Fin n :=
      ⟨fun w ↦ (v, w), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
    let allDarts : Finset (Fin n × Fin n) :=
      Finset.univ.biUnion fun v : Fin n ↦ (T.neighborFinset v).map (mkDart v)
    have hall_card : allDarts.card = 2 * (n - 1) := by
      rw [Finset.card_biUnion (fun v₁ _ v₂ _ hv ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        simp only [Finset.mem_map, mkDart] at h₁ h₂
        obtain ⟨_, _, rfl⟩ := h₁; obtain ⟨_, _, heq⟩ := h₂
        exact hv (Prod.ext_iff.mp heq).1.symm)]
      simp only [Finset.card_map, card_neighborFinset_eq_degree]
      rw [← hA.sum_adj_length_of_isTree hT]
      exact Finset.sum_congr rfl fun u _ ↦ (hA.length_adj_eq_degree u).symm
    have hsub : (Finset.univ.biUnion fun u : Fin n ↦ (visitedDarts A u).toFinset) ⊆ allDarts := by
      rintro ⟨p, c⟩ hd; rw [Finset.mem_biUnion] at hd; obtain ⟨u, _, hu⟩ := hd
      have hadj := ((visitedDarts_spec hT hA u).1 (p, c) (List.mem_toFinset.mp hu)).2.1
      rw [Finset.mem_biUnion]
      exact ⟨p, Finset.mem_univ p,
        Finset.mem_map.mpr ⟨c, (T.mem_neighborFinset p c).mpr hadj, rfl⟩⟩
    calc ∑ u : Fin n, (visitedDarts A u).length
        = ∑ u : Fin n, (visitedDarts A u).toFinset.card := Finset.sum_congr rfl fun u _ ↦
            (List.toFinset_card_of_nodup (visitedDarts_spec hT hA u).2).symm
      _ = (Finset.univ.biUnion fun u : Fin n ↦ (visitedDarts A u).toFinset).card :=
            (Finset.card_biUnion (fun u₁ _ u₂ _ hu ↦ Finset.disjoint_left.mpr fun d h₁ h₂ ↦
              hu (visitedDarts_inj hT hA (List.mem_toFinset.mp h₁)
                (List.mem_toFinset.mp h₂)))).symm
      _ ≤ allDarts.card := Finset.card_le_card hsub
      _ = 2 * (n - 1) := hall_card
  have hmap_sum : ((List.finRange n).map fun u ↦ (walkFromLeaf A u).2 + 1).sum =
      2 * n + ∑ u : Fin n, (visitedDarts A u).length := by
    have h1 : (fun u ↦ (walkFromLeaf A u).2 + 1) = fun u ↦ (visitedDarts A u).length + 2 := by
      ext u; rw [walkFromLeaf_steps_eq]; omega
    rw [h1, sum_map_eq_sum_toFinset _ _ (List.nodup_finRange n), List.toFinset_finRange,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  omega

private lemma walkToMajorLoop_sound {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] {hT : T.IsTree} (hA : A.Represents T) {u : Fin n} :
    ∀ (fuel : ℕ) (prev cur : Fin n) (len steps : ℕ) {w : Fin n} {d : ℕ},
      WalkInv hT u prev cur → len = T.dist u cur →
      (walkToMajorLoop A fuel prev cur len steps).1 = some (w, d) →
      u ∈ terminalVertices T w ∧ d = T.dist u w
  | 0, _, _, _, _, _, _, _, _, h => by simp [walkToMajorLoop] at h
  | fuel + 1, prev, cur, len, steps, w, d, hinv, hlen, hres => by
    simp only [walkToMajorLoop] at hres
    rcases hadj : A.adj cur with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> rw [hadj] at hres
    · simp at hres
    · simp at hres
    · obtain ⟨_, _, hinv'⟩ := walkInv_step hA hinv hadj
      exact walkToMajorLoop_sound hA fuel cur (if a = prev then b else a) (len + 1) (steps + 1)
        hinv' (by have := hinv'.2.2.1; omega) hres
    · simp only [Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨hcur, hd⟩ := hres; subst hcur hd; refine ⟨?_, hlen⟩
      rw [mem_terminalVertices_iff, isTerminalOf_iff_no_internal_major_of_isTree hT]
      have hmaj_w : IsMajorVertex T cur := by
        rw [isMajorVertex_def, degree_eq_length_adj hA, hadj]; simp
      have hchild : hT.IsChild u prev cur :=
        hT.isChild_iff_adj_and_dist_eq.mpr ⟨hinv.2.1, hinv.2.2.1.symm⟩
      have hconcat := hT.isAcyclic.path_concat (hT.uniquePath_isPath u prev)
        (hT.uniquePath_isPath u cur) hinv.2.1 hchild.isAncestor
      refine ⟨hinv.1, hmaj_w, fun z hz hzw ↦ ?_⟩
      rw [hconcat, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      have hzp := hz.resolve_right hzw; rw [isMajorVertex_def]
      by_cases hzu : z = u
      · rw [hzu, hinv.1]; omega
      · rw [hinv.2.2.2 z hzp hzu]; omega

private lemma walkToMajorLoop_some_of_not_iso {n : ℕ} {A : AdjListGraph n}
    {T : SimpleGraph (Fin n)} [T.LocallyFinite] {hT : T.IsTree} (hA : A.Represents T)
    (hnp : ¬ Nonempty (T ≃g pathGraph n)) {u : Fin n} :
    ∀ (fuel : ℕ) (prev cur : Fin n) (len steps : ℕ),
      WalkInv hT u prev cur → len = T.dist u cur → n ≤ fuel + len →
      ∃ w d, (walkToMajorLoop A fuel prev cur len steps).1 = some (w, d)
  | 0, prev, cur, len, _, _, hlen, hfuel => by
    have hlt := (hT.uniquePath_isPath u cur).length_lt
    rw [hT.uniquePath_length_eq_dist, Fintype.card_fin] at hlt; omega
  | fuel + 1, prev, cur, len, steps, hinv, hlen, hfuel => by
    simp only [walkToMajorLoop]
    rcases hadj : A.adj cur with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · exfalso; have := (hA.mem_adj_iff cur prev).mpr hinv.2.1.symm; simp [hadj] at this
    · exfalso
      have hdeg_cur : T.degree cur = 1 := by rw [degree_eq_length_adj hA, hadj]; rfl
      have hchild : hT.IsChild u prev cur :=
        hT.isChild_iff_adj_and_dist_eq.mpr ⟨hinv.2.1, hinv.2.2.1.symm⟩
      have hconcat := hT.isAcyclic.path_concat (hT.uniquePath_isPath u prev)
        (hT.uniquePath_isPath u cur) hinv.2.1 hchild.isAncestor
      have hdeg_le : ∀ z ∈ (hT.uniquePath u cur).support, T.degree z ≤ 2 := fun z hz ↦ by
        rw [hconcat, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hzp | rfl
        · by_cases hzu : z = u
          · rw [hzu, hinv.1]; omega
          · rw [hinv.2.2.2 z hzp hzu]
        · omega
      have hclosed : ∀ z ∈ (hT.uniquePath u cur).support, ∀ x,
          T.Adj z x → x ∈ (hT.uniquePath u cur).support := fun z hz x hzx ↦ by
        by_cases hzc : z = cur
        · subst hzc; obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_cur
          rw [huniq x hzx, ← huniq prev hinv.2.1.symm]; exact hchild.isAncestor
        · exact adj_mem_support_of_path_deg_le_two (hT.uniquePath_isPath u cur) hinv.1
            (fun y hy _ ↦ hdeg_le y hy) hz hzc hzx
      have hall : ∀ v : Fin n, v ∈ (hT.uniquePath u cur).support := fun v ↦ by
        by_contra hv
        obtain ⟨d, -, ha, hb⟩ := ((hT.connected u v).some).exists_boundary_dart
          {y | y ∈ (hT.uniquePath u cur).support} (hT.uniquePath u cur).start_mem_support hv
        exact hb (hclosed d.fst ha d.snd d.adj)
      have hiso := hT.nonempty_iso_pathGraph_of_degree_le_two (fun v ↦ hdeg_le v (hall v))
      rw [Fintype.card_fin] at hiso; exact hnp hiso
    · obtain ⟨_, _, hinv'⟩ := walkInv_step hA hinv hadj
      exact walkToMajorLoop_some_of_not_iso hA hnp fuel cur (if a = prev then b else a)
        (len + 1) (steps + 1) hinv' (by have := hinv'.2.2.1; omega) (by omega)
    · exact ⟨cur, len, rfl⟩

private lemma walkFromLeaf_eq_some_iff {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] (hT : T.IsTree) (hA : A.Represents T)
    (hnp : ¬ Nonempty (T ≃g pathGraph n)) (u w : Fin n) (d : ℕ) :
    (walkFromLeaf A u).1 = some (w, d) ↔ u ∈ terminalVertices T w ∧ d = T.dist u w := by
  constructor
  · intro h; simp only [walkFromLeaf] at h
    rcases hadj : A.adj u with _ | ⟨cur, _ | _⟩ <;> rw [hadj] at h
    · simp at h
    · exact walkToMajorLoop_sound hA n u cur 1 1 (walkInv_init hT hA hadj)
        (dist_eq_one_iff_adj.mpr ((hA.mem_adj_iff u cur).mp (by simp [hadj]))).symm h
    · simp at h
  · rintro ⟨hu, rfl⟩
    have hdeg1 : (A.adj u).length = 1 := by
      rw [← degree_eq_length_adj hA]; exact (mem_terminalVertices_iff.mp hu).1
    rcases hadj : A.adj u with _ | ⟨cur, _ | _⟩
    · simp [hadj] at hdeg1
    · have hinv := walkInv_init hT hA hadj
      have hdist1 : 1 = T.dist u cur := (dist_eq_one_iff_adj.mpr hinv.2.1).symm
      obtain ⟨w', d', hw'⟩ := walkToMajorLoop_some_of_not_iso hA hnp n u cur 1 1 hinv hdist1
        (by omega)
      have hres : (walkFromLeaf A u).1 = some (w', d') := by simp [walkFromLeaf, hadj, hw']
      obtain ⟨hu', rfl⟩ := walkToMajorLoop_sound hA n u cur 1 1 hinv hdist1 hw'
      rwa [← (mem_terminalVertices_iff.mp hu').unique_major (mem_terminalVertices_iff.mp hu)]
    · simp [hadj] at hdeg1

private def TwoMinInv (L : List ℕ) (p : Option ℕ × Option ℕ) : Prop :=
  (L = [] → p = (none, none)) ∧ (∀ a, L = [a] → p = (some a, none)) ∧
  (2 ≤ L.length → ∃ a b, p = (some a, some b) ∧ a ≤ b ∧
    (∃ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i ≠ j ∧ L[i] = a ∧ L[j] = b) ∧
    (∀ (i : ℕ) (hi : i < L.length), a ≤ L[i]) ∧
    (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i ≠ j → a + b ≤ L[i] + L[j]))

private lemma twoMinInv_snoc {L : List ℕ} {p : Option ℕ × Option ℕ} (d : ℕ)
    (h : TwoMinInv L p) : TwoMinInv (L ++ [d]) (insertTwoMin p d) := by
  rcases h with ⟨h0, h1, h2⟩
  rcases L with _ | ⟨x, _ | ⟨y, L'⟩⟩
  · refine ⟨fun h ↦ by simp at h, fun a ha ↦ ?_, fun hlen ↦ by simp at hlen⟩
    simp only [List.nil_append, List.singleton_inj] at ha; subst ha; simp [h0 rfl, insertTwoMin]
  · rw [h1 x rfl, insertTwoMin]
    have fin2 : ∀ {k}, k < ([x] ++ [d]).length → k = 0 ∨ k = 1 := fun {k} hk ↦ by
      simp only [List.length_append, List.length_singleton] at hk; omega
    have step2 : ∀ a b, a ≤ b → x + d = a + b → ((x = a ∧ d = b) ∨ (x = b ∧ d = a)) →
        TwoMinInv ([x] ++ [d]) (some a, some b) := by
      intro a b hab hsum' hcases
      refine ⟨fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ ↦ ⟨a, b, rfl, hab, ?_, ?_, ?_⟩⟩
      · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact ⟨0, 1, by simp, by simp, by omega, rfl, rfl⟩;
           exact ⟨1, 0, by simp, by simp, by omega, rfl, rfl⟩]
      · intro i hi
        rcases fin2 hi with rfl | rfl <;> rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | exact le_rfl | exact hab
      · intro i j hi hj hij
        rcases fin2 hi with rfl | rfl <;> rcases fin2 hj with rfl | rfl <;>
          first | exact absurd rfl hij |
            (simp only [List.cons_append, List.nil_append, List.getElem_cons_zero,
              List.getElem_cons_succ]; omega)
    split_ifs with hd
    · exact step2 d x hd (by omega) (Or.inr ⟨rfl, rfl⟩)
    · exact step2 x d (by omega) rfl (Or.inl ⟨rfl, rfl⟩)
  · set L0 := x :: y :: L'
    obtain ⟨a, b, rfl, hab, ⟨i₀, j₀, hi₀, hj₀, hij₀, hLi, hLj⟩, hmin_a, hsum_ab⟩ :=
      h2 (by simp [L0])
    have hlen : (L0 ++ [d]).length = L0.length + 1 := by simp
    have get_lt : ∀ {k} (hk : k < L0.length) (hk' : k < (L0 ++ [d]).length),
        (L0 ++ [d])[k]'hk' = L0[k]'hk := fun hk _ ↦ List.getElem_append_left hk
    have get_last : ∀ (hk : L0.length < (L0 ++ [d]).length), (L0 ++ [d])[L0.length]'hk = d :=
      fun _ ↦ by
        rw [List.getElem_append_right (le_refl _)]; simp only [Nat.sub_self, List.getElem_cons_zero]
    have mk_step : ∀ a' b', a' ≤ b' → a' + b' ≤ a + b → a' ≤ d →
        (∃ (i j : ℕ) (hi : i < (L0 ++ [d]).length) (hj : j < (L0 ++ [d]).length),
          i ≠ j ∧ (L0 ++ [d])[i]'hi = a' ∧ (L0 ++ [d])[j]'hj = b') →
        (∀ (i : ℕ) (hi : i < L0.length), a' ≤ L0[i]'hi) →
        (∀ (i : ℕ) (hi : i < L0.length), a' + b' ≤ L0[i]'hi + d) →
        TwoMinInv (L0 ++ [d]) (some a', some b') := by
      intro a' b' ha'b' hsum' ha'd hwit ha'_min ha'd_le
      refine ⟨fun h ↦ by simp [L0] at h, fun _ h ↦ by simp [L0] at h, fun _ ↦
        ⟨a', b', rfl, ha'b', hwit, fun i hi ↦ ?_, fun i j hi hj hij ↦ ?_⟩⟩
      · rcases (by omega : i < L0.length ∨ i = L0.length) with hi' | rfl
        · rw [get_lt hi' hi]; exact ha'_min i hi'
        · exact (get_last hi).symm ▸ ha'd
      · rcases (by omega : i < L0.length ∨ i = L0.length) with hi' | rfl <;>
          rcases (by omega : j < L0.length ∨ j = L0.length) with hj' | rfl
        · rw [get_lt hi' hi, get_lt hj' hj]; exact hsum'.trans (hsum_ab i j hi' hj' hij)
        · rw [get_lt hi' hi, get_last hj]; exact ha'd_le i hi'
        · rw [get_last hi, get_lt hj' hj, Nat.add_comm d]; exact ha'd_le j hj'
        · exact absurd rfl hij
    simp only [insertTwoMin]; split_ifs with hda hdb
    · exact mk_step d a hda (by omega) le_rfl
        ⟨L0.length, i₀, by omega, by omega, by omega, get_last _, (get_lt hi₀ _).trans hLi⟩
        (fun i hi ↦ hda.trans (hmin_a i hi)) (fun i hi ↦ by have := hmin_a i hi; omega)
    · exact mk_step a d (by omega) (by omega) (by omega)
        ⟨i₀, L0.length, by omega, by omega, by omega, (get_lt hi₀ _).trans hLi, get_last _⟩
        hmin_a (fun i hi ↦ by have := hmin_a i hi; omega)
    · exact mk_step a b hab le_rfl (by omega)
        ⟨i₀, j₀, by omega, by omega, hij₀, (get_lt hi₀ _).trans hLi, (get_lt hj₀ _).trans hLj⟩
        hmin_a (fun i hi ↦ by have := hmin_a i hi; omega)

private lemma twoMinInv_foldl (L : List ℕ) : TwoMinInv L (L.foldl insertTwoMin (none, none)) := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨fun _ ↦ rfl, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
  | append_singleton xs x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; exact twoMinInv_snoc x ih

private lemma accumLeafResults_fst_apply {n : ℕ} (A : AdjListGraph n) :
    ∀ (us : List (Fin n)) (acc : Fin n → Option ℕ × Option ℕ) (steps : ℕ) (w : Fin n),
      (accumLeafResults A us acc steps).1 w =
        (us.filterMap fun u ↦ match (walkFromLeaf A u).1 with
          | some (w', d) => if w' = w then some d else none
          | none => none).foldl insertTwoMin (acc w)
  | [], _, _, _ => by simp [accumLeafResults]
  | u :: us, acc, steps, w => by
    simp only [accumLeafResults, List.filterMap_cons]
    cases hw : (walkFromLeaf A u).1 with
    | none => simp [accumLeafResults_fst_apply A us]
    | some p =>
      rcases p with ⟨w', d⟩; by_cases hww : w' = w
      · subst hww; simp [accumLeafResults_fst_apply A us, Function.update_self]
      · simp [accumLeafResults_fst_apply A us, Function.update_of_ne (Ne.symm hww), hww]

private lemma minVarsigmaLoop_fst_eq {n : ℕ} (acc : Fin n → Option ℕ × Option ℕ)
    (f : Fin n → Option ℕ) (hf : ∀ w, pairSum (acc w) = f w) :
    ∀ (ws : List (Fin n)) (best : Option ℕ) (steps : ℕ),
      (minVarsigmaLoop acc ws best steps).1 = ws.foldl (fun b w ↦ optMin b (f w)) best
  | [], _, _ => rfl
  | w :: ws, best, steps => by
    simp only [minVarsigmaLoop, List.foldl_cons]; rw [hf w]
    exact minVarsigmaLoop_fst_eq acc f hf ws _ (steps + 1)

private lemma foldl_optMin_spec {α : Type*} (f : α → Option ℕ) :
    ∀ (ws : List α) (best : Option ℕ) (m : ℕ),
      best = some m ∨ (∃ w ∈ ws, ∃ v, f w = some v) →
      ∃ m', ws.foldl (fun b w ↦ optMin b (f w)) best = some m' ∧
        (∀ w ∈ ws, ∀ v, f w = some v → m' ≤ v) ∧ (∀ k, best = some k → m' ≤ k) ∧
        (best = some m' ∨ ∃ w ∈ ws, f w = some m')
  | [], best, m, hm => by
    rcases hm with rfl | ⟨_, hw, _⟩
    · exact ⟨m, rfl, fun _ h ↦ by simp at h, fun _ hk ↦ by cases hk; exact le_rfl, Or.inl rfl⟩
    · simp at hw
  | w :: ws, best, m, hm => by
    simp only [List.foldl_cons]
    rcases hfw : f w with _ | v
    · have hm' : best = some m ∨ ∃ u ∈ ws, ∃ v, f u = some v := hm.imp_right fun ⟨u, hu, v, hv⟩ ↦
        by rcases List.mem_cons.mp hu with rfl | hus <;> [simp [hfw] at hv; exact ⟨u, hus, v, hv⟩]
      obtain ⟨m', hm', hle_ws, hle_b, hsrc⟩ := foldl_optMin_spec f ws best m hm'
      have hopt : optMin best none = best := by cases best <;> rfl
      rw [hopt]
      refine ⟨m', hm', fun u hu v' hv' ↦ ?_, hle_b,
        hsrc.imp_right fun ⟨u, hu, hu_eq⟩ ↦ ⟨u, List.mem_cons_of_mem w hu, hu_eq⟩⟩
      rcases List.mem_cons.mp hu with rfl | hus <;> [simp [hfw] at hv'; exact hle_ws u hus v' hv']
    · have hcase : ∀ k0 : ℕ, (best = none → k0 = v) → (∀ k, best = some k → k0 = min k v) →
          ∃ m', ws.foldl (fun b x ↦ optMin b (f x)) (some k0) = some m' ∧
            (∀ u ∈ w :: ws, ∀ v', f u = some v' → m' ≤ v') ∧
            (∀ k, best = some k → m' ≤ k) ∧ (best = some m' ∨ ∃ u ∈ w :: ws, f u = some m') := by
        intro k0 hnone hsome
        obtain ⟨m', hm', hle_ws, hle_b, hsrc⟩ := foldl_optMin_spec f ws (some k0) k0 (Or.inl rfl)
        refine ⟨m', hm', fun u hu v' hv' ↦ ?_,
          fun k hk ↦ (hle_b _ rfl).trans ((hsome k hk) ▸ min_le_left _ _), ?_⟩
        · rcases List.mem_cons.mp hu with rfl | hus
          · rw [hfw, Option.some.injEq] at hv'; subst hv'
            rcases best with _ | k
            · rw [← hnone rfl]; exact hle_b _ rfl
            · exact (hle_b _ rfl).trans ((hsome k rfl) ▸ min_le_right _ _)
          · exact hle_ws u hus v' hv'
        · rcases hsrc with hk | ⟨u, hu, hu_eq⟩
          · cases hk; rcases best with _ | k
            · exact Or.inr ⟨w, List.mem_cons_self, (hnone rfl) ▸ hfw⟩
            · rcases min_choice k v with hmin | hmin <;> rw [hsome k rfl, hmin] <;>
                [exact Or.inl rfl; exact Or.inr ⟨w, List.mem_cons_self, hfw⟩]
          · exact Or.inr ⟨u, List.mem_cons_of_mem w hu, hu_eq⟩
      rcases best with _ | k
      · exact hcase v (fun _ ↦ rfl) (fun _ h ↦ by cases h)
      · exact hcase (min k v) (fun h ↦ by cases h) (fun _ hk ↦ by cases hk; rfl)

/-- On any finite tree `T` not isomorphic to a path graph and represented by `A`,
`computableTreeVarsigma A = globalVarsigma T`. -/
theorem computableTreeVarsigma_eq {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] (hA : A.Represents T) (hT : T.IsTree)
    (hnp : ¬ Nonempty (T ≃g pathGraph n)) : computableTreeVarsigma A = globalVarsigma T := by
  classical
  rw [computableTreeVarsigma_def, computableTreeVarsigmaWithSteps]; dsimp only
  let acc := (accumLeafResults A (List.finRange n) (fun _ ↦ (none, none)) 0).1
  let f : Fin n → Option ℕ := fun w ↦
    if w ∈ exteriorMajorSet T then some (localVarsigma T w) else none
  have hacc : ∀ w : Fin n, pairSum (acc w) = f w := by
    intro w
    let U : List (Fin n) := (List.finRange n).filter fun u ↦ decide (u ∈ terminalVertices T w)
    have hU_nd : U.Nodup := (List.nodup_finRange n).filter _
    have hU_mem : ∀ u, u ∈ U ↔ u ∈ terminalVertices T w := fun u ↦ by simp [U]
    have hU_card : U.length = (terminalVertices T w).ncard := by
      have hcoe : (U.toFinset : Set (Fin n)) = terminalVertices T w := by ext u; simp [hU_mem]
      rw [← List.toFinset_card_of_nodup hU_nd, ← Set.ncard_coe_finset, hcoe]
    have hfilt : ∀ us : List (Fin n),
        (us.filterMap fun u ↦ match (walkFromLeaf A u).1 with
          | some (w', d) => if w' = w then some d else none
          | none => none) =
        (us.filter fun u ↦ decide (u ∈ terminalVertices T w)).map (fun u ↦ T.dist u w) := by
      intro us; induction us with
      | nil => simp
      | cons u us ih =>
        simp only [List.filterMap_cons, List.filter_cons, ih]
        by_cases hu : u ∈ terminalVertices T w
        · rw [(walkFromLeaf_eq_some_iff hT hA hnp u w (T.dist u w)).mpr ⟨hu, rfl⟩]; simp [hu]
        · cases hres : (walkFromLeaf A u).1 with
          | none => simp [hu]
          | some p =>
            rcases p with ⟨w', d⟩
            have hne : w' ≠ w := fun h ↦
              hu ((walkFromLeaf_eq_some_iff hT hA hnp u w d).mp (h ▸ hres)).1
            simp [hu, hne]
    have hacc_eq : acc w = (U.map fun u ↦ T.dist u w).foldl insertTwoMin (none, none) := by
      simp only [acc, accumLeafResults_fst_apply]; rw [hfilt]
    have hinv := twoMinInv_foldl (U.map fun u ↦ T.dist u w)
    rw [← hacc_eq] at hinv; rcases hinv with ⟨h0, h1, h2⟩
    by_cases hw_ext : w ∈ exteriorMajorSet T
    · simp only [f, hw_ext, ↓reduceIte]
      have h2_len : 2 ≤ (U.map fun u ↦ T.dist u w).length := by
        rw [List.length_map, hU_card]; exact (mem_exteriorMajorSet_iff.mp hw_ext).2
      obtain ⟨a, b, heq, _, ⟨i₀, j₀, hi₀, hj₀, hij₀, hUi, hUj⟩, _, hsum_ab⟩ := h2 h2_len
      rw [heq]; dsimp only [pairSum]; congr 1
      have hi₀' : i₀ < U.length := by simpa using hi₀
      have hj₀' : j₀ < U.length := by simpa using hj₀
      have hU_ne : U[i₀] ≠ U[j₀] := fun h ↦ hij₀ ((List.Nodup.getElem_inj_iff hU_nd).mp h)
      have hle : localVarsigma T w ≤ a + b := by
        simp only [List.getElem_map] at hUi hUj; rw [← hUi, ← hUj]
        rw [SimpleGraph.dist_comm (G := T) (u := U[j₀]) (v := w)]
        exact localVarsigma_le_add_dist ((hU_mem _).mp (List.getElem_mem hi₀'))
          ((hU_mem _).mp (List.getElem_mem hj₀')) hU_ne
      have hge : a + b ≤ localVarsigma T w := by
        obtain ⟨u, hu, v, hv, huv, hsum⟩ := exists_mem_terminalVertices_localVarsigma hw_ext
        obtain ⟨iu, hiu, hUiu⟩ := List.mem_iff_getElem.mp ((hU_mem u).mpr hu)
        obtain ⟨iv, hiv, hUiv⟩ := List.mem_iff_getElem.mp ((hU_mem v).mpr hv)
        have hsum_le := hsum_ab iu iv (by simpa using hiu) (by simpa using hiv)
          fun h ↦ huv (by rw [← hUiu, ← hUiv]; simp [h])
        simp only [List.getElem_map, hUiu, hUiv] at hsum_le
        rw [SimpleGraph.dist_comm (G := T) (u := w) (v := v)] at hsum; omega
      exact le_antisymm hge hle
    · simp only [f, hw_ext, ↓reduceIte]
      have hlt2 : U.length < 2 := by
        by_contra! hle2
        obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil U (List.ne_nil_of_length_pos (by omega))
        exact hw_ext (mem_exteriorMajorSet_iff.mpr
          ⟨(mem_terminalVertices_iff.mp ((hU_mem u₀).mp hu₀)).2.1,
            by rw [terminalDegree_def, ← hU_card]; exact hle2⟩)
      rcases hlen : U with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · rw [h0 (by rw [hlen]; simp)]; rfl
      · rw [h1 (T.dist x w) (by rw [hlen]; simp)]; rfl
      · simp [hlen] at hlt2
  obtain ⟨w₀, hw₀⟩ := nonempty_exteriorMajorSet_of_isTree hT (by rwa [Fintype.card_fin])
  rw [minVarsigmaLoop_fst_eq acc f hacc]
  have hfw₀ : f w₀ = some (localVarsigma T w₀) := by dsimp only [f]; split_ifs; rfl
  obtain ⟨m, hm_eq, hm_le, _, hsrc⟩ := foldl_optMin_spec f (List.finRange n) none 0
    (Or.inr ⟨w₀, List.mem_finRange w₀, localVarsigma T w₀, hfw₀⟩)
  rw [hm_eq, Option.getD_some]
  rcases hsrc with hno | ⟨w₁, _, hw₁⟩
  · cases hno
  · have hw₁_ext : w₁ ∈ exteriorMajorSet T := by
      by_contra h; dsimp only [f] at hw₁; split_ifs at hw₁
    have hw₁_eq : localVarsigma T w₁ = m := by
      dsimp only [f] at hw₁; split_ifs at hw₁; exact Option.some.inj hw₁
    obtain ⟨w₂, hw₂, hw₂_eq⟩ := exists_mem_exteriorMajorSet_globalVarsigma ⟨w₀, hw₀⟩
    have hfw₂ : f w₂ = some (localVarsigma T w₂) := by dsimp only [f]; split_ifs; rfl
    have hle_m := hm_le w₂ (List.mem_finRange w₂) _ hfw₂
    have hge_m : globalVarsigma T ≤ m := hw₁_eq ▸ globalVarsigma_le_localVarsigma hw₁_ext
    omega

end ComputableTreeVarsigma

end Papers.arxiv_1805_04966
