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

public import Papers.arxiv_1805_04966.TreeUpperBound

/-!
# Concrete Tree Benchmarks (`fig2Tree` Excess and `fig3Tree`)

This module computes the level parameters and improved excess $\mathcal{I}_2(T) = 0$ for the
10-vertex non-path tree `fig2Tree`, formalizes the 43-vertex tree `fig3Tree` from Section 4.1
(Figure 3, `main.tex:448-550, 633`) of `arXiv:1805.04966v2` verifying all of
its invariants ($\mathcal{M}_i(T) = \{i\}$, $l_1 = 1, l_2 = 2, l_3 = 3$, $t_1 = 3, t_2 = 4,
t_3 = 5$, $\tau(T) = 5$, $\varsigma(T) = 6$, $\mathcal{I}_6(T) = 12$, $\dim_6(T) = 40$, and
$\mathrm{pd}_6(T) \le 31 < 41 = \dim_6(T) + 1$), and provides concrete counterexamples for the two
case-analysis sub-claims in the proof of Theorem 26 (`main.tex:612-613`).

## Main declarations

* `Papers.arxiv_1805_04966.levelValues_fig2Tree`, `levelPart_fig2Tree_one`,
  `maxTerminalDegree_fig2Tree`, `treeImprovedExcess_fig2Tree_two`
* `Papers.arxiv_1805_04966.fig3AdjList`, `fig3Tree`, `fig3AdjList_represents`,
  `fig3Tree_isTree`, `not_iso_pathGraph_fig3Tree`
* `Papers.arxiv_1805_04966.exteriorMajorSet_fig3Tree`,
  `terminalDegree_fig3Tree_zero`, `terminalDegree_fig3Tree_one`, `terminalDegree_fig3Tree_two`,
  `minTerminalDist_fig3Tree_zero`, `minTerminalDist_fig3Tree_one`, `minTerminalDist_fig3Tree_two`,
  `levelValues_fig3Tree`, `levelPart_fig3Tree_one`, `levelPart_fig3Tree_two`,
  `levelPart_fig3Tree_three`, `levelMaxTerminal_fig3Tree_one`, `levelMaxTerminal_fig3Tree_two`,
  `levelMaxTerminal_fig3Tree_three`, `maxTerminalDegree_fig3Tree`, `globalVarsigma_fig3Tree`,
  `treeImprovedExcess_fig3Tree_six`
* `Papers.arxiv_1805_04966.kMetricDim_fig3Tree_six`, `kPartitionDim_fig3Tree_six_le`,
  `kPartitionDim_fig3Tree_six_lt`
* `Papers.arxiv_1805_04966.fig3Tree_case2_subclaim_counterexample`,
  `Papers.arxiv_1805_04966.fig2Tree_case3_subclaim_counterexample`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.04966v2`, Section 4.1):
* `fig2Tree` excess parameters (`main.tex:446, 633`): `levelValues_fig2Tree`,
  `levelPart_fig2Tree_one`, `maxTerminalDegree_fig2Tree`, `treeImprovedExcess_fig2Tree_two`.
* Figure 3 (`main.tex:448-550, 633`): `fig3AdjList`, `fig3Tree`,
  `exteriorMajorSet_fig3Tree`, `levelValues_fig3Tree`, `levelPart_fig3Tree_one`,
  `levelPart_fig3Tree_two`, `levelPart_fig3Tree_three`, `treeImprovedExcess_fig3Tree_six`,
  `kMetricDim_fig3Tree_six`, `kPartitionDim_fig3Tree_six_le`, `kPartitionDim_fig3Tree_six_lt`.

## Formalization notes

* Counterexamples documenting the two case-analysis sub-claim refinements in the proof of
  Theorem 26 (`main.tex:612-613`; see `Papers/arxiv_1805_04966/README.md`,
  `## Formalization Notes`): `fig3Tree_case2_subclaim_counterexample` and
  `fig2Tree_case3_subclaim_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_1805_04966

open SimpleGraph

/-! ### 1. Improved Excess Parameters of `fig2Tree` -/

section Fig2Excess

/-- The realized minimum terminal distances of `fig2Tree` form the singleton `{1}`. -/
theorem levelValues_fig2Tree : levelValues fig2Tree = {1} := by
  ext l
  rw [mem_levelValues_iff, exteriorMajorSet_fig2Tree]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨w, rfl | rfl, rfl⟩
    · exact minTerminalDist_fig2Tree_two
    · exact minTerminalDist_fig2Tree_seven
  · rintro rfl
    exact ⟨2, Or.inl rfl, minTerminalDist_fig2Tree_two⟩

/-- The single level set `levelPart fig2Tree 1` ($\mathcal{M}_1(T)$) equals
`exteriorMajorSet fig2Tree` (`{2, 7}`). -/
theorem levelPart_fig2Tree_one : levelPart fig2Tree 1 = exteriorMajorSet fig2Tree := by
  ext w
  rw [mem_levelPart_iff, and_iff_left_iff_imp, exteriorMajorSet_fig2Tree]
  rintro (rfl | rfl)
  · exact minTerminalDist_fig2Tree_two
  · exact minTerminalDist_fig2Tree_seven

/-- The maximum terminal degree of `fig2Tree` is `2`. -/
theorem maxTerminalDegree_fig2Tree : maxTerminalDegree fig2Tree = 2 := by
  have hM : (exteriorMajorSet fig2Tree).Nonempty := by
    rw [exteriorMajorSet_fig2Tree]; exact ⟨2, by simp⟩
  obtain ⟨w, hw, heq⟩ := exists_mem_exteriorMajorSet_maxTerminalDegree hM
  rw [← heq]
  rw [exteriorMajorSet_fig2Tree] at hw
  rcases hw with rfl | rfl
  · exact terminalDegree_fig2Tree_two
  · exact terminalDegree_fig2Tree_seven

/-- The improved excess parameter `treeImprovedExcess fig2Tree 2` equals `0`. -/
theorem treeImprovedExcess_fig2Tree_two : treeImprovedExcess fig2Tree 2 = 0 := by
  have hM : (exteriorMajorSet fig2Tree).Nonempty := by
    rw [exteriorMajorSet_fig2Tree]; exact ⟨2, by simp⟩
  rw [treeImprovedExcess_two hM, maxTerminalDegree_fig2Tree]

end Fig2Excess

/-! ### 2. The 43-Vertex Benchmark Tree `fig3Tree` -/

section Fig3Tree

/-- Computable adjacency-list representation of the 43-vertex benchmark tree `fig3Tree`
(vertices `1..43` indexed as `0..42 : Fin 43`). -/
def fig3AdjList : AdjListGraph 43 where
  adj i := match i.val with
    | 0 => [1, 3, 4, 9]
    | 1 => [0, 2, 14, 18, 22, 26]
    | 2 => [1, 28, 31, 34, 37, 40]
    | 3 => [0]
    | 4 => [0, 5] | 5 => [4, 6] | 6 => [5, 7] | 7 => [6, 8] | 8 => [7]
    | 9 => [0, 10] | 10 => [9, 11] | 11 => [10, 12] | 12 => [11, 13] | 13 => [12]
    | 14 => [1, 15] | 15 => [14, 16] | 16 => [15, 17] | 17 => [16]
    | 18 => [1, 19] | 19 => [18, 20] | 20 => [19, 21] | 21 => [20]
    | 22 => [1, 23] | 23 => [22, 24] | 24 => [23, 25] | 25 => [24]
    | 26 => [1, 27] | 27 => [26]
    | 28 => [2, 29] | 29 => [28, 30] | 30 => [29]
    | 31 => [2, 32] | 32 => [31, 33] | 33 => [32]
    | 34 => [2, 35] | 35 => [34, 36] | 36 => [35]
    | 37 => [2, 38] | 38 => [37, 39] | 39 => [38]
    | 40 => [2, 41] | 41 => [40, 42] | _ => [41]

/-- Definitional expansion of `fig3AdjList`. -/
theorem fig3AdjList_def (i : Fin 43) :
    fig3AdjList.adj i = match i.val with
      | 0 => [1, 3, 4, 9]
      | 1 => [0, 2, 14, 18, 22, 26]
      | 2 => [1, 28, 31, 34, 37, 40]
      | 3 => [0]
      | 4 => [0, 5] | 5 => [4, 6] | 6 => [5, 7] | 7 => [6, 8] | 8 => [7]
      | 9 => [0, 10] | 10 => [9, 11] | 11 => [10, 12] | 12 => [11, 13] | 13 => [12]
      | 14 => [1, 15] | 15 => [14, 16] | 16 => [15, 17] | 17 => [16]
      | 18 => [1, 19] | 19 => [18, 20] | 20 => [19, 21] | 21 => [20]
      | 22 => [1, 23] | 23 => [22, 24] | 24 => [23, 25] | 25 => [24]
      | 26 => [1, 27] | 27 => [26]
      | 28 => [2, 29] | 29 => [28, 30] | 30 => [29]
      | 31 => [2, 32] | 32 => [31, 33] | 33 => [32]
      | 34 => [2, 35] | 35 => [34, 36] | 36 => [35]
      | 37 => [2, 38] | 38 => [37, 39] | 39 => [38]
      | 40 => [2, 41] | 41 => [40, 42] | _ => [41] := rfl

/-- The 43-vertex non-path tree `fig3Tree` on `Fin 43`. -/
def fig3Tree : SimpleGraph (Fin 43) where
  Adj u v := v ∈ fig3AdjList.adj u
  symm := ⟨(by decide : ∀ u v : Fin 43, v ∈ fig3AdjList.adj u → u ∈ fig3AdjList.adj v)⟩
  loopless := ⟨(by decide : ∀ u : Fin 43, u ∉ fig3AdjList.adj u)⟩

/-- Definitional expansion of `fig3Tree` adjacency. -/
theorem fig3Tree_adj_iff (u v : Fin 43) : fig3Tree.Adj u v ↔ v ∈ fig3AdjList.adj u := Iff.rfl

/-- Decidable adjacency instance for `fig3Tree`. -/
instance instDecidableRelFig3TreeAdj : DecidableRel fig3Tree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v ∈ fig3AdjList.adj u))

/-- `fig3AdjList` is a valid adjacency-list representation of `fig3Tree`. -/
theorem fig3AdjList_represents : fig3AdjList.Represents fig3Tree := by
  rw [AdjListGraph.represents_iff]
  have hnd : ∀ u : Fin 43, (fig3AdjList.adj u).Nodup := by decide
  exact fun u ↦ ⟨hnd u, fun _ ↦ Iff.rfl⟩

private lemma fig3Tree_connected : fig3Tree.Connected := by
  rw [connected_iff_exists_forall_reachable]; refine ⟨0, ?_⟩
  have hprev : ∀ v : Fin 43, v ≠ 0 → ∃ u : Fin 43, u < v ∧ fig3Tree.Adj u v := by decide
  have hreach : ∀ k : ℕ, ∀ v : Fin 43, v.val ≤ k → fig3Tree.Reachable 0 v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have hv0 : v = 0 := Fin.ext (Nat.eq_zero_of_le_zero hv)
      rw [hv0]
    | succ k ih =>
      intro v hv
      rcases eq_or_ne v 0 with rfl | hne
      · exact Reachable.refl 0
      · obtain ⟨u, huv, hadj⟩ := hprev v hne
        exact (ih u (Nat.le_of_lt_succ (lt_of_lt_of_le huv hv))).trans hadj.reachable
  exact fun v ↦ hreach v.val v le_rfl

private lemma fig3Tree_degree_eq (v : Fin 43) : fig3Tree.degree v = (fig3AdjList.adj v).length :=
  (fig3AdjList_represents.length_adj_eq_degree v).symm

/-- `fig3Tree` is a tree. -/
theorem fig3Tree_isTree : fig3Tree.IsTree := by
  rw [isTree_iff_connected_and_card]; refine ⟨fig3Tree_connected, ?_⟩
  have hhand := fig3Tree.sum_degrees_eq_twice_card_edges
  have hsum : ∑ u : Fin 43, fig3Tree.degree u = 84 := by
    rw [Finset.sum_congr rfl fun u _ ↦ fig3Tree_degree_eq u]; decide
  rw [hsum] at hhand
  have hcard : fig3Tree.edgeFinset.card = 42 := by omega
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hcard,
    Fintype.card_fin]

/-- `fig3Tree` is not isomorphic to `pathGraph 43`. -/
theorem not_iso_pathGraph_fig3Tree : ¬ Nonempty (fig3Tree ≃g pathGraph 43) := by
  have hmaj : ∃ v : Fin 43, IsMajorVertex fig3Tree v := by
    refine ⟨0, ?_⟩
    rw [isMajorVertex_def, fig3Tree_degree_eq]
    decide
  have h := not_iso_pathGraph_of_exists_majorVertex hmaj
  rwa [Fintype.card_fin] at h

private def fig3BfsDist (w u : Fin 43) : ℕ := ((adjListBfs fig3AdjList w).1 u).getD 0

private lemma fig3BfsDist_eq_dist (w u : Fin 43) : fig3BfsDist w u = fig3Tree.dist w u := by
  rw [fig3BfsDist, adjListBfs_dist_eq fig3AdjList_represents fig3Tree_connected w u,
    Option.getD_some]

private def fig3IsMajorBool (w : Fin 43) : Bool := decide (3 ≤ (fig3AdjList.adj w).length)

private def fig3IsTerminalBool (u w : Fin 43) : Bool :=
  decide ((fig3AdjList.adj u).length = 1) && fig3IsMajorBool w &&
    ((List.finRange 43).filter (fun w' ↦ fig3IsMajorBool w' && decide (w' ≠ w))).all
      fun w' ↦ decide (fig3BfsDist w u < fig3BfsDist w' u)

private lemma fig3IsTerminalBool_eq_true_iff (u w : Fin 43) :
    fig3IsTerminalBool u w = true ↔ IsTerminalOf fig3Tree u w := by
  rw [isTerminalOf_iff_dist_of_connected fig3Tree_connected]
  simp only [fig3IsTerminalBool, fig3IsMajorBool, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_filter, List.mem_finRange, true_and, and_imp,
    fig3BfsDist_eq_dist, SimpleGraph.dist_comm, fig3Tree_degree_eq, isMajorVertex_def]
  tauto

private def fig3TerminalList (w : Fin 43) : List (Fin 43) :=
  (List.finRange 43).filter fun u ↦ fig3IsTerminalBool u w

private lemma fig3TerminalList_nodup (w : Fin 43) : (fig3TerminalList w).Nodup :=
  (List.nodup_finRange 43).filter _

private lemma mem_fig3TerminalList_iff (u w : Fin 43) :
    u ∈ fig3TerminalList w ↔ u ∈ terminalVertices fig3Tree w := by
  simp [fig3TerminalList, fig3IsTerminalBool_eq_true_iff]

private lemma terminalDegree_fig3Tree_eq (w : Fin 43) :
    terminalDegree fig3Tree w = (fig3TerminalList w).length := by
  have hcoe : ((fig3TerminalList w).toFinset : Set (Fin 43)) = terminalVertices fig3Tree w := by
    ext u; simp [mem_fig3TerminalList_iff]
  rw [terminalDegree_def, ← hcoe, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (fig3TerminalList_nodup w)]

private lemma mem_exteriorMajorSet_fig3Tree_iff (w : Fin 43) :
    w ∈ exteriorMajorSet fig3Tree ↔
      fig3IsMajorBool w = true ∧ 2 ≤ (fig3TerminalList w).length := by
  rw [mem_exteriorMajorSet_iff, isMajorVertex_def, fig3Tree_degree_eq, terminalDegree_fig3Tree_eq]
  simp [fig3IsMajorBool]

/-- The exterior major vertex set of `fig3Tree` is `{0, 1, 2}`. -/
theorem exteriorMajorSet_fig3Tree : exteriorMajorSet fig3Tree = ({0, 1, 2} : Set (Fin 43)) := by
  have hchk : ∀ w : Fin 43,
      (fig3IsMajorBool w = true ∧ 2 ≤ (fig3TerminalList w).length) ↔
        w ∈ ([0, 1, 2] : List (Fin 43)) := by decide
  ext w
  rw [mem_exteriorMajorSet_fig3Tree_iff, hchk]
  simp

/-- The terminal degree of vertex `0` in `fig3Tree` is `3`. -/
theorem terminalDegree_fig3Tree_zero : terminalDegree fig3Tree 0 = 3 := by
  rw [terminalDegree_fig3Tree_eq]; decide

/-- The terminal degree of vertex `1` in `fig3Tree` is `4`. -/
theorem terminalDegree_fig3Tree_one : terminalDegree fig3Tree 1 = 4 := by
  rw [terminalDegree_fig3Tree_eq]; decide

/-- The terminal degree of vertex `2` in `fig3Tree` is `5`. -/
theorem terminalDegree_fig3Tree_two : terminalDegree fig3Tree 2 = 5 := by
  rw [terminalDegree_fig3Tree_eq]; decide

private lemma minTerminalDist_fig3Tree_eq {w u₀ : Fin 43} {d : ℕ}
    (hw : 1 ≤ terminalDegree fig3Tree w) (hu₀ : u₀ ∈ fig3TerminalList w)
    (hd : fig3BfsDist w u₀ = d) (hle : ∀ u ∈ fig3TerminalList w, d ≤ fig3BfsDist w u) :
    minTerminalDist fig3Tree w = d := by
  have hup : minTerminalDist fig3Tree w ≤ d := by
    have h := minTerminalDist_le_dist ((mem_fig3TerminalList_iff u₀ w).mp hu₀)
    rwa [SimpleGraph.dist_comm (G := fig3Tree) (u := u₀) (v := w), ← fig3BfsDist_eq_dist, hd] at h
  have hlo : d ≤ minTerminalDist fig3Tree w := by
    obtain ⟨u, hu, heq⟩ := exists_mem_terminalVertices_dist_eq_minTerminalDist hw
    rw [← heq, SimpleGraph.dist_comm (G := fig3Tree) (u := u) (v := w), ← fig3BfsDist_eq_dist]
    exact hle u ((mem_fig3TerminalList_iff u w).mpr hu)
  exact le_antisymm hup hlo

/-- The minimum terminal distance `l(0)` in `fig3Tree` is `1`. -/
theorem minTerminalDist_fig3Tree_zero : minTerminalDist fig3Tree 0 = 1 :=
  minTerminalDist_fig3Tree_eq (u₀ := 3) (d := 1)
    (by rw [terminalDegree_fig3Tree_zero]; decide) (by decide) (by decide) (by decide)

/-- The minimum terminal distance `l(1)` in `fig3Tree` is `2`. -/
theorem minTerminalDist_fig3Tree_one : minTerminalDist fig3Tree 1 = 2 :=
  minTerminalDist_fig3Tree_eq (u₀ := 27) (d := 2)
    (by rw [terminalDegree_fig3Tree_one]; decide) (by decide) (by decide) (by decide)

/-- The minimum terminal distance `l(2)` in `fig3Tree` is `3`. -/
theorem minTerminalDist_fig3Tree_two : minTerminalDist fig3Tree 2 = 3 :=
  minTerminalDist_fig3Tree_eq (u₀ := 30) (d := 3)
    (by rw [terminalDegree_fig3Tree_two]; decide) (by decide) (by decide) (by decide)

/-- The realized minimum terminal distances of `fig3Tree` are `{1, 2, 3}`. -/
theorem levelValues_fig3Tree : levelValues fig3Tree = {1, 2, 3} := by
  ext l
  rw [mem_levelValues_iff, exteriorMajorSet_fig3Tree]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨w, rfl | rfl | rfl, rfl⟩
    · exact Or.inl minTerminalDist_fig3Tree_zero
    · exact Or.inr (Or.inl minTerminalDist_fig3Tree_one)
    · exact Or.inr (Or.inr minTerminalDist_fig3Tree_two)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl, minTerminalDist_fig3Tree_zero⟩
    · exact ⟨1, Or.inr (Or.inl rfl), minTerminalDist_fig3Tree_one⟩
    · exact ⟨2, Or.inr (Or.inr rfl), minTerminalDist_fig3Tree_two⟩

private lemma Mfin_fig3Tree :
    (Set.toFinite (exteriorMajorSet fig3Tree)).toFinset = ({0, 1, 2} : Finset (Fin 43)) := by
  ext w
  rw [Set.Finite.mem_toFinset, exteriorMajorSet_fig3Tree]
  simp

/-- Level maximum terminal degree `t_1 = 3` at `l_1 = 1` for `fig3Tree`. -/
theorem levelMaxTerminal_fig3Tree_one : levelMaxTerminal fig3Tree 1 = 3 := by
  rw [levelMaxTerminal_def, Mfin_fig3Tree]
  have hflt : (({0, 1, 2} : Finset (Fin 43)).filter fun w ↦ minTerminalDist fig3Tree w = 1) =
      {0} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne w 0 with rfl | h0
    · simp [minTerminalDist_fig3Tree_zero]
    · simp only [h0, false_or, iff_false, not_and]
      rintro (rfl | rfl)
      · rw [minTerminalDist_fig3Tree_one]; decide
      · rw [minTerminalDist_fig3Tree_two]; decide
  rw [hflt, Finset.sup_singleton, terminalDegree_fig3Tree_zero]

/-- Level set `levelPart fig3Tree 1` ($\mathcal{M}_1(T)$) equals `{0}`. -/
theorem levelPart_fig3Tree_one : levelPart fig3Tree 1 = ({0} : Set (Fin 43)) := by
  ext w
  rw [mem_levelPart_iff, exteriorMajorSet_fig3Tree, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hl⟩
    · rfl
    · rw [minTerminalDist_fig3Tree_one] at hl; cases hl
    · rw [minTerminalDist_fig3Tree_two] at hl; cases hl
  · rintro rfl
    exact ⟨Or.inl rfl, minTerminalDist_fig3Tree_zero⟩

/-- Level set `levelPart fig3Tree 2` ($\mathcal{M}_2(T)$) equals `{1}`. -/
theorem levelPart_fig3Tree_two : levelPart fig3Tree 2 = ({1} : Set (Fin 43)) := by
  ext w
  rw [mem_levelPart_iff, exteriorMajorSet_fig3Tree, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hl⟩
    · rw [minTerminalDist_fig3Tree_zero] at hl; cases hl
    · rfl
    · rw [minTerminalDist_fig3Tree_two] at hl; cases hl
  · rintro rfl
    exact ⟨Or.inr (Or.inl rfl), minTerminalDist_fig3Tree_one⟩

/-- Level set `levelPart fig3Tree 3` ($\mathcal{M}_3(T)$) equals `{2}`. -/
theorem levelPart_fig3Tree_three : levelPart fig3Tree 3 = ({2} : Set (Fin 43)) := by
  ext w
  rw [mem_levelPart_iff, exteriorMajorSet_fig3Tree, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hl⟩
    · rw [minTerminalDist_fig3Tree_zero] at hl; cases hl
    · rw [minTerminalDist_fig3Tree_one] at hl; cases hl
    · rfl
  · rintro rfl
    exact ⟨Or.inr (Or.inr rfl), minTerminalDist_fig3Tree_two⟩

/-- Level maximum terminal degree `t_2 = 4` at `l_2 = 2` for `fig3Tree`. -/
theorem levelMaxTerminal_fig3Tree_two : levelMaxTerminal fig3Tree 2 = 4 := by
  rw [levelMaxTerminal_def, Mfin_fig3Tree]
  have hflt : (({0, 1, 2} : Finset (Fin 43)).filter fun w ↦ minTerminalDist fig3Tree w = 2) =
      {1} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hl⟩
      · rw [minTerminalDist_fig3Tree_zero] at hl; cases hl
      · rfl
      · rw [minTerminalDist_fig3Tree_two] at hl; cases hl
    · rintro rfl
      exact ⟨Or.inr (Or.inl rfl), minTerminalDist_fig3Tree_one⟩
  rw [hflt, Finset.sup_singleton, terminalDegree_fig3Tree_one]

/-- Level maximum terminal degree `t_3 = 5` at `l_3 = 3` for `fig3Tree`. -/
theorem levelMaxTerminal_fig3Tree_three : levelMaxTerminal fig3Tree 3 = 5 := by
  rw [levelMaxTerminal_def, Mfin_fig3Tree]
  have hflt : (({0, 1, 2} : Finset (Fin 43)).filter fun w ↦ minTerminalDist fig3Tree w = 3) =
      {2} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne w 2 with rfl | h2
    · simp [minTerminalDist_fig3Tree_two]
    · simp only [h2, or_false, iff_false, not_and]
      rintro (rfl | rfl)
      · rw [minTerminalDist_fig3Tree_zero]; decide
      · rw [minTerminalDist_fig3Tree_one]; decide
  rw [hflt, Finset.sup_singleton, terminalDegree_fig3Tree_two]

/-- The maximum terminal degree of `fig3Tree` is `5`. -/
theorem maxTerminalDegree_fig3Tree : maxTerminalDegree fig3Tree = 5 := by
  have hM : (exteriorMajorSet fig3Tree).Nonempty := by
    rw [exteriorMajorSet_fig3Tree]; exact ⟨0, by simp⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw, heq⟩ := exists_mem_exteriorMajorSet_maxTerminalDegree hM
    rw [← heq]
    rw [exteriorMajorSet_fig3Tree] at hw
    rcases hw with rfl | rfl | rfl
    · rw [terminalDegree_fig3Tree_zero]; decide
    · rw [terminalDegree_fig3Tree_one]; decide
    · rw [terminalDegree_fig3Tree_two]
  · have h2 : (2 : Fin 43) ∈ exteriorMajorSet fig3Tree := by
      rw [exteriorMajorSet_fig3Tree]; simp
    have hle := terminalDegree_le_maxTerminalDegree h2
    rwa [terminalDegree_fig3Tree_two] at hle

/-- The global $\varsigma$-parameter of `fig3Tree` equals `6`. -/
theorem globalVarsigma_fig3Tree : globalVarsigma fig3Tree = 6 := by
  rw [← computableTreeVarsigma_eq fig3AdjList_represents fig3Tree_isTree
    not_iso_pathGraph_fig3Tree]
  decide

/-- The improved excess parameter `treeImprovedExcess fig3Tree 6` equals `12`. -/
theorem treeImprovedExcess_fig3Tree_six : treeImprovedExcess fig3Tree 6 = 12 := by
  have hM : (exteriorMajorSet fig3Tree).Nonempty := by
    rw [exteriorMajorSet_fig3Tree]; exact ⟨0, by simp⟩
  rw [treeImprovedExcess_eq_sum_sup hM 6, maxTerminalDegree_fig3Tree, Mfin_fig3Tree]
  have hb0 : branchTailCount fig3Tree 6 0 = 5 := by
    rw [branchTailCount_def, minTerminalDist_fig3Tree_zero]; decide
  have hb1 : branchTailCount fig3Tree 6 1 = 4 := by
    rw [branchTailCount_def, minTerminalDist_fig3Tree_one]; decide
  have hb2 : branchTailCount fig3Tree 6 2 = 3 := by
    rw [branchTailCount_def, minTerminalDist_fig3Tree_two]; decide
  have hIcc : Finset.Icc 3 5 = ({3, 4, 5} : Finset ℕ) := by decide
  have hf3 : (({0, 1, 2} : Finset (Fin 43)).filter fun w ↦ 3 ≤ terminalDegree fig3Tree w) =
      {0, 1, 2} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro (rfl | rfl | rfl)
    · rw [terminalDegree_fig3Tree_zero]
    · rw [terminalDegree_fig3Tree_one]; decide
    · rw [terminalDegree_fig3Tree_two]; decide
  have hf4 : (({0, 1, 2} : Finset (Fin 43)).filter fun w ↦ 4 ≤ terminalDegree fig3Tree w) =
      {1, 2} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne w 0 with rfl | h0
    · simp [terminalDegree_fig3Tree_zero]
    · simp only [h0, false_or, and_iff_left_iff_imp]
      rintro (rfl | rfl)
      · rw [terminalDegree_fig3Tree_one]
      · rw [terminalDegree_fig3Tree_two]; decide
  have hf5 : (({0, 1, 2} : Finset (Fin 43)).filter fun w ↦ 5 ≤ terminalDegree fig3Tree w) =
      {2} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne w 2 with rfl | h2
    · simp [terminalDegree_fig3Tree_two]
    · simp only [h2, or_false, iff_false, not_and]
      rintro (rfl | rfl)
      · rw [terminalDegree_fig3Tree_zero]; decide
      · rw [terminalDegree_fig3Tree_one]; decide
  rw [hIcc]
  simp [hf3, hf4, hf5, hb0, hb1, hb2]

/-- The $6$-metric dimension of `fig3Tree` equals `40` (`11 + 14 + 15`). -/
theorem kMetricDim_fig3Tree_six : kMetricDim fig3Tree 6 = 40 := by
  rw [← computableTreeKMetricDim_eq fig3AdjList_represents fig3Tree_isTree
    not_iso_pathGraph_fig3Tree (by decide : 1 ≤ 6)
    (by rw [globalVarsigma_fig3Tree])]
  decide

/-- The improved tree upper bound yields `kPartitionDim fig3Tree 6 ≤ 31`. -/
theorem kPartitionDim_fig3Tree_six_le : kPartitionDim fig3Tree 6 ≤ 31 := by
  have hnp : ¬ Nonempty (fig3Tree ≃g pathGraph (Fintype.card (Fin 43))) := by
    rw [Fintype.card_fin]; exact not_iso_pathGraph_fig3Tree
  have hbound := kPartitionDim_tree_le_improved fig3Tree_isTree hnp (by decide : 1 ≤ 6)
    (by rw [globalVarsigma_fig3Tree])
  have hncard : (exteriorMajorSet fig3Tree).ncard = 3 := by
    rw [← Set.Finite.coe_toFinset (Set.toFinite (exteriorMajorSet fig3Tree)), Mfin_fig3Tree,
      Set.ncard_coe_finset]
    decide
  rw [hncard, treeImprovedExcess_fig3Tree_six] at hbound
  exact hbound

/-- On `fig3Tree`, the improved upper bound `31` is strictly smaller than
`kMetricDim fig3Tree 6 + 1 = 41`. -/
theorem kPartitionDim_fig3Tree_six_lt :
    kPartitionDim fig3Tree 6 < kMetricDim fig3Tree 6 + 1 := by
  have hle := kPartitionDim_fig3Tree_six_le
  rw [kMetricDim_fig3Tree_six]
  omega

/-! ### 3. Counterexamples to Case-Analysis Sub-Claims in `main.tex:612-613` -/

/-- Counterexample on `fig3Tree` (`k = 6 ≤ globalVarsigma fig3Tree`) to the Case-2 sub-claim of
`main.tex:612`: `0, 1 ∈ exteriorMajorSet fig3Tree` (`0 ≠ 1`), `7` lies on the terminal branch of `0`
to `8`, `26` lies on the terminal branch of `1` to `27`, and `0` distinguishes `7` from `26`, yet
the first singleton piece `partPiece fig3Tree_isTree 0 8 (6 - minTerminalDist fig3Tree 0) 0 = {4}`
in $A_{1,2}$ is equidistant (`setDist = 3`) from `7` and `26`. -/
theorem fig3Tree_case2_subclaim_counterexample :
    (0 : Fin 43) ∈ exteriorMajorSet fig3Tree ∧
    (1 : Fin 43) ∈ exteriorMajorSet fig3Tree ∧
    (8 : Fin 43) ∈ terminalVertices fig3Tree 0 ∧
    (27 : Fin 43) ∈ terminalVertices fig3Tree 1 ∧
    (7 : Fin 43) ∈ treeBranch fig3Tree_isTree 0 8 ∧
    (26 : Fin 43) ∈ treeBranch fig3Tree_isTree 1 27 ∧
    fig3Tree.dist 0 7 ≠ fig3Tree.dist 0 26 ∧
    setDist fig3Tree 7 (partPiece fig3Tree_isTree 0 8 (6 - minTerminalDist fig3Tree 0) 0) =
      setDist fig3Tree 26 (partPiece fig3Tree_isTree 0 8 (6 - minTerminalDist fig3Tree 0) 0) := by
  let p08 : fig3Tree.Walk 0 8 :=
    .cons (by decide : fig3Tree.Adj 0 4) (.cons (by decide : fig3Tree.Adj 4 5)
      (.cons (by decide : fig3Tree.Adj 5 6) (.cons (by decide : fig3Tree.Adj 6 7)
        (.cons (by decide : fig3Tree.Adj 7 8) .nil))))
  have hp08 : p08.IsPath := (Walk.isPath_def _).mpr (by decide)
  have hup08 : fig3Tree_isTree.uniquePath 0 8 = p08 :=
    (fig3Tree_isTree.uniquePath_eq_of_isPath hp08).symm
  let p127 : fig3Tree.Walk 1 27 :=
    .cons (by decide : fig3Tree.Adj 1 26) (.cons (by decide : fig3Tree.Adj 26 27) .nil)
  have hp127 : p127.IsPath := (Walk.isPath_def _).mpr (by decide)
  have hup127 : fig3Tree_isTree.uniquePath 1 27 = p127 :=
    (fig3Tree_isTree.uniquePath_eq_of_isPath hp127).symm
  have hpiece : partPiece fig3Tree_isTree 0 8 (6 - minTerminalDist fig3Tree 0) 0 =
      ({4} : Set (Fin 43)) := by
    rw [minTerminalDist_fig3Tree_zero, partPiece_of_lt _ _ _ (by decide : 0 + 1 < 6 - 1), hup08]
    rfl
  refine ⟨by rw [exteriorMajorSet_fig3Tree]; simp,
    by rw [exteriorMajorSet_fig3Tree]; simp,
    (mem_fig3TerminalList_iff 8 0).mp (by decide),
    (mem_fig3TerminalList_iff 27 1).mp (by decide),
    by rw [mem_treeBranch_iff, hup08]; decide,
    by rw [mem_treeBranch_iff, hup127]; decide,
    by rw [← fig3BfsDist_eq_dist, ← fig3BfsDist_eq_dist]; decide,
    ?_⟩
  rw [hpiece, setDist_singleton, setDist_singleton, ← fig3BfsDist_eq_dist, ← fig3BfsDist_eq_dist]
  decide

/-- Counterexample on `fig2Tree` (`k = 2 ≤ globalVarsigma fig2Tree`) to the Case-3 sub-claim of
`main.tex:613`: `2 ∈ exteriorMajorSet fig2Tree`, `0` lies on the terminal branch of `2` to `0`, and
the core part `C` of vertices outside all terminal branches of `exteriorMajorSet fig2Tree` has
cardinality at least `2` and contains leaf `6`, yet no `w ∈ exteriorMajorSet fig2Tree \ {2}` has `6`
on the unique `w`--`2` path in `fig2Tree`. -/
theorem fig2Tree_case3_subclaim_counterexample :
    let C : Set (Fin 10) :=
      {z : Fin 10 | ∀ w ∈ exteriorMajorSet fig2Tree, ∀ u ∈ terminalVertices fig2Tree w,
        z ∉ treeBranch fig2Tree_isTree w u}
    (2 : Fin 10) ∈ exteriorMajorSet fig2Tree ∧
    (0 : Fin 10) ∈ terminalVertices fig2Tree 2 ∧
    (0 : Fin 10) ∈ treeBranch fig2Tree_isTree 2 0 ∧
    (6 : Fin 10) ∈ C ∧
    2 ≤ C.ncard ∧
    ¬ ∃ w ∈ exteriorMajorSet fig2Tree, w ≠ 2 ∧
      (6 : Fin 10) ∈ (fig2Tree_isTree.uniquePath w 2).support := by
  intro C
  have hmaj5 : IsMajorVertex fig2Tree 5 := by
    rw [isMajorVertex_def, ← fig2AdjList_represents.length_adj_eq_degree 5]
    decide
  have hmaj2 : IsMajorVertex fig2Tree 2 := by
    rw [isMajorVertex_def, ← fig2AdjList_represents.length_adj_eq_degree 2]
    decide
  have hu0 : (0 : Fin 10) ∈ terminalVertices fig2Tree 2 := by
    rw [mem_terminalVertices_iff, isTerminalOf_iff_no_internal_major_of_isTree fig2Tree_isTree]
    have hp : (Walk.cons (by decide : fig2Tree.Adj 0 2) .nil).IsPath :=
      (Walk.isPath_def _).mpr (by decide)
    have hup : fig2Tree_isTree.uniquePath 0 2 = .cons (by decide : fig2Tree.Adj 0 2) .nil :=
      (fig2Tree_isTree.uniquePath_eq_of_isPath hp).symm
    refine ⟨by rw [← fig2AdjList_represents.length_adj_eq_degree 0]; decide, hmaj2, ?_⟩
    rw [hup]
    intro z hz hzw
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · rw [isMajorVertex_def, ← fig2AdjList_represents.length_adj_eq_degree 0]; decide
    · exact (hzw rfl).elim
  have hp20 : (Walk.cons (by decide : fig2Tree.Adj 2 0) .nil).IsPath :=
    (Walk.isPath_def _).mpr (by decide)
  have hup20 : fig2Tree_isTree.uniquePath 2 0 = .cons (by decide : fig2Tree.Adj 2 0) .nil :=
    (fig2Tree_isTree.uniquePath_eq_of_isPath hp20).symm
  have hp72 : (Walk.cons (by decide : fig2Tree.Adj 7 5)
      (.cons (by decide : fig2Tree.Adj 5 4) (.cons (by decide : fig2Tree.Adj 4 3)
        (.cons (by decide : fig2Tree.Adj 3 2) .nil)))).IsPath :=
    (Walk.isPath_def _).mpr (by decide)
  have hup72 : fig2Tree_isTree.uniquePath 7 2 =
      .cons (by decide : fig2Tree.Adj 7 5) (.cons (by decide : fig2Tree.Adj 5 4)
        (.cons (by decide : fig2Tree.Adj 4 3) (.cons (by decide : fig2Tree.Adj 3 2) .nil))) :=
    (fig2Tree_isTree.uniquePath_eq_of_isPath hp72).symm
  have h6C : (6 : Fin 10) ∈ C := by
    intro w hw u hu hmem
    have h6_ne_u : (6 : Fin 10) ≠ u := by
      rintro rfl
      rw [exteriorMajorSet_fig2Tree] at hw
      have hno := ((isTerminalOf_iff_no_internal_major_of_isTree fig2Tree_isTree).mp hu).2.2
      rcases hw with rfl | rfl
      · have hp62 : (Walk.cons (by decide : fig2Tree.Adj 6 5)
            (.cons (by decide : fig2Tree.Adj 5 4) (.cons (by decide : fig2Tree.Adj 4 3)
              (.cons (by decide : fig2Tree.Adj 3 2) .nil)))).IsPath :=
          (Walk.isPath_def _).mpr (by decide)
        have hup62 := (fig2Tree_isTree.uniquePath_eq_of_isPath hp62).symm
        exact hno 5 (by rw [hup62]; decide) (by decide) hmaj5
      · have hp67 : (Walk.cons (by decide : fig2Tree.Adj 6 5)
            (.cons (by decide : fig2Tree.Adj 5 7) .nil)).IsPath :=
          (Walk.isPath_def _).mpr (by decide)
        have hup67 := (fig2Tree_isTree.uniquePath_eq_of_isPath hp67).symm
        exact hno 5 (by rw [hup67]; decide) (by decide) hmaj5
    have hdeg6 : fig2Tree.degree 6 = 1 := by
      rw [← fig2AdjList_represents.length_adj_eq_degree 6]; decide
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hmem.1
    have hi_pos : 0 < i := Nat.pos_of_ne_zero fun h ↦ hmem.2 (by simpa [h] using hi_eq.symm)
    have hi_lt : i < (fig2Tree_isTree.uniquePath w u).length := lt_of_le_of_ne hi_le fun h ↦
      h6_ne_u (by simpa [h] using hi_eq.symm)
    let p₁ := (fig2Tree_isTree.uniquePath w u).getVert (i - 1)
    let p₂ := (fig2Tree_isTree.uniquePath w u).getVert (i + 1)
    have hp₁₂ : p₁ ≠ p₂ := fun h ↦ by
      have := (fig2Tree_isTree.uniquePath_isPath w u).getVert_injOn
        (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) h
      omega
    have hadj₁ : fig2Tree.Adj 6 p₁ := by
      have h := ((fig2Tree_isTree.uniquePath w u).adj_getVert_succ (by omega : i - 1 < _)).symm
      rwa [show i - 1 + 1 = i by omega, hi_eq] at h
    have hadj₂ : fig2Tree.Adj 6 p₂ := by
      have h := (fig2Tree_isTree.uniquePath w u).adj_getVert_succ hi_lt
      rwa [hi_eq] at h
    obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg6
    exact hp₁₂ ((huniq p₁ hadj₁).trans (huniq p₂ hadj₂).symm)
  have h2C : (2 : Fin 10) ∈ C := fun w _ u hu ↦
    notMem_treeBranch_of_isMajorVertex fig2Tree_isTree hu hmaj2
  have hsub : ({2, 6} : Set (Fin 10)) ⊆ C := by
    rintro z (rfl | rfl) <;> assumption
  refine ⟨by rw [exteriorMajorSet_fig2Tree]; simp, hu0,
    by rw [mem_treeBranch_iff, hup20]; decide, h6C,
    (by rw [Set.ncard_pair (by decide : (2 : Fin 10) ≠ 6)] :
      2 ≤ ({2, 6} : Set (Fin 10)).ncard).trans (Set.ncard_le_ncard hsub (Set.toFinite _)), ?_⟩
  rintro ⟨w, hw, hw2, hsupp⟩
  rw [exteriorMajorSet_fig2Tree] at hw
  rcases hw with rfl | rfl
  · exact hw2 rfl
  · rw [hup72] at hsupp
    revert hsupp
    decide

end Fig3Tree

end Papers.arxiv_1805_04966
