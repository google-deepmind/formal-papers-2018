module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender Baswana, Shiv Kumar Gupta, Ayush
   Tulsyan, "Fault Tolerant and Fully Dynamic DFS in Undirected Graphs: Simple Yet Efficient",
   arXiv:1810.01726, https://arxiv.org/abs/1810.01726. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_01726.DynamicDFS

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

This module constructs concrete, non-degenerate intended-domain instances verifying joint
non-vacuity of all headline definitions and theorems of `arXiv:1810.01726`:

- `witnessTree` and `witnessGraph` on `Fin 6`: a connected undirected graph with cycles, 4 back
  edges (`0-2`, `0-3`, `1-3`, `0-4`), and a branching DFS tree (`0-1-2-3`, `1-4`, `0-5`) rooted at
  `0` whose heavy-light decomposition has both solid and dashed edges.
- Concrete joint-hypothesis witnesses for **Lemma `lem:FC`** (`fractional_cascading_lemma`),
  **Lemma `lem:anc-des`** (`shallow_anc_des_lemma`), **Theorem `thm:D`** (`theorem_D`),
  **Lemma `lem:reroot`** (`lemma_reroot`), **Lemma `lem:reroot2`** (`lemma_reroot2`),
  **Theorem `thm:k-fault`** (`theorem_k_fault` on both connected and disconnected fault sets),
  **Lemma 6.1** (`lemma_overlapped_periodic_rebuilding`), and repaired **Theorem `thm:dynamic`**
  (`theorem_dynamic_dfs_overlapped`, `theorem_dynamic_dfs_unconditional`,
  `theorem_dynamic_dfs_dense`).

## Main definitions

- `Papers.arxiv_1810_01726.witnessTree`: branching 6-vertex rooted tree on `Fin 6`.
- `Papers.arxiv_1810_01726.witnessGraph`: cyclic 6-vertex graph having `witnessTree` as DFS tree.
- `Papers.arxiv_1810_01726.witnessDynGraph`: corresponding dynamic graph on `ℕ`.

## Main results

- `Papers.arxiv_1810_01726.witnessGraph_isDFSTreeAt`: `witnessGraph.IsDFSTreeAt witnessTree 0`.
- `Papers.arxiv_1810_01726.witness_fractional_cascading`: non-vacuity of `lem:FC`.
- `Papers.arxiv_1810_01726.witness_theorem_D_and_shallow`: non-vacuity of `thm:D`, `lem:anc-des`,
  `lem:reroot`, and `lem:reroot2`.
- `Papers.arxiv_1810_01726.witness_theorem_k_fault`: non-vacuity of `thm:k-fault`.
- `Papers.arxiv_1810_01726.witness_dynamic_dfs`: non-vacuity of Lemma 6.1 and `thm:dynamic`.
-/

public section

namespace Papers.arxiv_1810_01726

open SimpleGraph

/-! ### Concrete 6-Vertex Cyclic Graph with Branching DFS Tree -/

section ConcreteGraph

/-- Parent pointer for `witnessTree` on `Fin 6`: edges `0-1`, `1-2`, `2-3`, `1-4`, `0-5`. -/
@[expose] def witnessPar : Fin 6 → Fin 6
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | 5 => 0

/-- Root distance rank for `witnessTree` on `Fin 6`. -/
@[expose] def witnessDepth : Fin 6 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 2
  | 5 => 1

/-- Branching 6-vertex rooted spanning tree (`0-1-2-3`, `1-4`, `0-5`). -/
@[expose] def witnessTree : SimpleGraph (Fin 6) :=
  parentMapGraph 0 witnessPar

/-- Cyclic 6-vertex graph obtained from `witnessTree` by adding 4 ancestor-descendant back edges
`{0,2}`, `{0,3}`, `{1,3}`, `{0,4}`. -/
@[expose] def witnessGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    witnessTree.Adj u v ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0)
  symm := ⟨fun u v h ↦ by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact witnessTree.loopless.irrefl x h
    all_goals exact absurd h (by decide)⟩

private lemma witnessPar_rank : ∀ w : Fin 6, w ≠ 0 → witnessDepth (witnessPar w) < witnessDepth w :=
  by decide

theorem witnessTree_isTree : witnessTree.IsTree :=
  isTree_parentMapGraph 0 witnessPar witnessDepth witnessPar_rank

private lemma witness_isAnc_parent (v : Fin 6) (hv : v ≠ 0) :
    witnessTree_isTree.IsAncestor 0 (witnessPar v) v :=
  (parentMapGraph_isChild_parent 0 witnessPar witnessDepth witnessPar_rank hv).isAncestor

/-- `witnessTree` is a genuine DFS tree of `witnessGraph` rooted at `0`. -/
theorem witnessGraph_isDFSTreeAt : witnessGraph.IsDFSTreeAt witnessTree 0 := by
  rw [isDFSTreeAt_iff_no_cross_edges]
  refine ⟨witnessTree_isTree, fun _ _ h ↦ Or.inl h, ?_⟩
  have h01 : witnessTree_isTree.IsAncestor 0 0 1 := witness_isAnc_parent 1 (by decide)
  have h12 : witnessTree_isTree.IsAncestor 0 1 2 := witness_isAnc_parent 2 (by decide)
  have h23 : witnessTree_isTree.IsAncestor 0 2 3 := witness_isAnc_parent 3 (by decide)
  have h14 : witnessTree_isTree.IsAncestor 0 1 4 := witness_isAnc_parent 4 (by decide)
  have h05 : witnessTree_isTree.IsAncestor 0 0 5 := witness_isAnc_parent 5 (by decide)
  have h02 : witnessTree_isTree.IsAncestor 0 0 2 := witnessTree_isTree.isAncestor_trans h01 h12
  have h13 : witnessTree_isTree.IsAncestor 0 1 3 := witnessTree_isTree.isAncestor_trans h12 h23
  have h03 : witnessTree_isTree.IsAncestor 0 0 3 := witnessTree_isTree.isAncestor_trans h01 h13
  have h04 : witnessTree_isTree.IsAncestor 0 0 4 := witnessTree_isTree.isAncestor_trans h01 h14
  intro u v huv
  rcases huv with ht | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases ht.2 with ⟨hv0, rfl⟩ | ⟨hu0, rfl⟩
    · exact Or.inl (witness_isAnc_parent v hv0)
    · exact Or.inr (witness_isAnc_parent u hu0)
  · exact Or.inl h02
  · exact Or.inr h02
  · exact Or.inl h03
  · exact Or.inr h03
  · exact Or.inl h13
  · exact Or.inr h13
  · exact Or.inl h04
  · exact Or.inr h04

/-- `witnessGraph` is strictly richer than `witnessTree` (has back edges forming cycles). -/
theorem witnessGraph_ne_witnessTree : witnessGraph ≠ witnessTree := by
  intro hEq
  have hadj : witnessGraph.Adj 0 3 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  rw [hEq] at hadj
  have hnot : ¬ witnessTree.Adj 0 3 := by
    rw [witnessTree, parentMapGraph_adj_iff]
    simp [witnessPar]
  exact hnot hadj

end ConcreteGraph

/-! ### Joint-Hypothesis Witnesses for Main Theorems -/

section TheoremWitnesses

/-- Joint non-vacuity witness for **Lemma `lem:FC`** (`fractional_cascading_lemma`) on 3 strictly
sorted arrays of total size `m = 10` queried with `x = 6` across indices `[0..2]`. -/
theorem witness_fractional_cascading :
    let arrs : Fin 3 → Array ℕ := ![#[2, 7, 15], #[1, 5, 9, 14], #[3, 8, 12]]
    let fc := (buildFC arrs).1
    fc.totalEntries ≤ 20 ∧
    ∀ (j : ℕ) (hj : j ≤ 2) (hjl : j < (queryFCLower fc 6 0 2 (by omega)).1.length),
      IsLowerBound (arrs ⟨j, by omega⟩) 6 ((queryFCLower fc 6 0 2 (by omega)).1[j]'hjl) := by
  let arrs : Fin 3 → Array ℕ := ![#[2, 7, 15], #[1, 5, 9, 14], #[3, 8, 12]]
  have hsorted : ∀ t : Fin 3, IsSortedArray (arrs t) := by
    intro t i j hi hj hij
    fin_cases t
    · dsimp [arrs] at hi hj ⊢
      match i, j, hi, hj, hij with
      | 0, 0, _, _, _ | 0, 1, _, _, _ | 0, 2, _, _, _
      | 1, 1, _, _, _ | 1, 2, _, _, _ | 2, 2, _, _, _ => simp
    · dsimp [arrs] at hi hj ⊢
      match i, j, hi, hj, hij with
      | 0, 0, _, _, _ | 0, 1, _, _, _ | 0, 2, _, _, _ | 0, 3, _, _, _
      | 1, 1, _, _, _ | 1, 2, _, _, _ | 1, 3, _, _, _
      | 2, 2, _, _, _ | 2, 3, _, _, _ | 3, 3, _, _, _ => simp
    · dsimp [arrs] at hi hj ⊢
      match i, j, hi, hj, hij with
      | 0, 0, _, _, _ | 0, 1, _, _, _ | 0, 2, _, _, _
      | 1, 1, _, _, _ | 1, 2, _, _, _ | 2, 2, _, _, _ => simp
  have hlem := fractional_cascading_lemma arrs hsorted
  have hm : cumulativeSize arrs = 10 := by decide
  dsimp only [arrs] at hlem ⊢
  refine ⟨by rw [hm] at hlem; exact hlem.1, fun j hj hjl ↦ ?_⟩
  have hq := (hlem.2.2.2 6 0 2 (by omega)).2.2.2.2.1 j hj hjl
  simpa using hq

/-- Joint non-vacuity witness for **Lemma `lem:anc-des`** (`shallow_anc_des_lemma`),
**Theorem `thm:D`** (`theorem_D`), **Lemma `lem:reroot`** (`lemma_reroot`), and
**Lemma `lem:reroot2`** (`lemma_reroot2`) on `witnessGraph` / `witnessTree` rerooted at `3`. -/
theorem witness_theorem_D_and_shallow :
    ∃ (hld : HeavyLightDecomp witnessTree_isTree 0),
      let spd := ShallowPathDecomp.ofHLD witnessGraph_isDFSTreeAt hld
      (∀ (u v : Fin 6), witnessGraph.Adj u v →
        hld.shallowTree_isTree.IsAncestor hld.shallowRoot (hld.pathTop u) (hld.pathTop v) ∨
        hld.shallowTree_isTree.IsAncestor hld.shallowRoot (hld.pathTop v) (hld.pathTop u)) ∧
      (let (T₁, steps₁) := rerootFullTree witnessGraph_isDFSTreeAt hld spd false 3
       witnessGraph.IsDFSTreeAt T₁ 3 ∧ steps₁ ≤ 3 * 6 * (Nat.log 2 6 + 2) ^ 3) ∧
      (let (T₂, steps₂) := rerootFullTree witnessGraph_isDFSTreeAt hld spd true 3
       witnessGraph.IsDFSTreeAt T₂ 3 ∧
       steps₂ ≤ 10 * 6 * (Nat.log 2 6 + 1) * (Nat.log 2 6 + 2)) := by
  classical
  obtain ⟨hld, _, _, h1_all⟩ := lemma_reroot witnessGraph_isDFSTreeAt
  set spd := ShallowPathDecomp.ofHLD witnessGraph_isDFSTreeAt hld
  have hanc : ∀ (u v : Fin 6), witnessGraph.Adj u v →
      hld.shallowTree_isTree.IsAncestor hld.shallowRoot (hld.pathTop u) (hld.pathTop v) ∨
      hld.shallowTree_isTree.IsAncestor hld.shallowRoot (hld.pathTop v) (hld.pathTop u) :=
    fun _ _ hadj ↦ shallow_anc_des_lemma witnessGraph_isDFSTreeAt hld hadj
  have h1 := h1_all 3
  have h2 := (lemma_reroot2 witnessGraph_isDFSTreeAt hld spd).2.2 3
  have hcard : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
  have hht : spd.height = Nat.log 2 6 + 1 := by
    rw [ShallowPathDecomp.ofHLD_height, hcard]
  rw [hcard] at h1 h2
  rw [hht] at h2
  exact ⟨hld, hanc, h1, h2⟩

/-- Non-trivial fault set on `witnessGraph`: fails vertex `5`, solid tree edge `{1, 2}`, and back
edge `{0, 3}` (leaving a connected 5-vertex surviving graph). -/
@[expose] def witnessFaults : FaultSet (Fin 6) where
  failedVerts := {5}
  failedEdges := {s(1, 2), s(0, 3)}

/-- Joint non-vacuity witness for **Theorem `thm:k-fault`** (`theorem_k_fault`) on `witnessGraph`
and `witnessFaults` (both the connected surviving-tree branch rooted at `0` and the general
super-root DFS forest branch). -/
theorem witness_theorem_k_fault :
    ∃ (hld : HeavyLightDecomp witnessTree_isTree 0),
      let r' : {v : Fin 6 // v ∈ activeVerts witnessFaults} :=
        ⟨0, by simp [witnessFaults]⟩
      let k' := maxFaultsOnRootLeafPath witnessTree_isTree 0 witnessFaults
      k' ≤ 3 ∧
      (survivingGraph witnessGraph witnessFaults).IsDFSTreeAt
        (faultTolerantDFSTree witnessGraph_isDFSTreeAt hld witnessFaults r').1 r' ∧
      (augmentGraph (survivingGraph witnessGraph witnessFaults)).IsDFSTreeAt
        (faultTolerantDFSForest witnessGraph_isDFSTreeAt hld witnessFaults).1 none := by
  classical
  obtain ⟨hld, _, _, hall⟩ := theorem_k_fault witnessGraph_isDFSTreeAt
  obtain ⟨hk_le, hconn_branch, hforest_branch⟩ := hall witnessFaults
  have hfc : faultCount witnessFaults ≤ 3 := by
    rw [faultCount_eq_add]
    unfold witnessFaults
    dsimp only
    have h1 : ({(5 : Fin 6)} : Finset (Fin 6)).card = 1 := Finset.card_singleton 5
    have h2 : ({s((1 : Fin 6), 2), s(0, 3)} : Finset (Sym2 (Fin 6))).card ≤ 2 := by
      exact le_trans (Finset.card_insert_le _ _) (by simp)
    omega
  have hr0 : (0 : Fin 6) ∈ activeVerts witnessFaults := by simp [witnessFaults]
  have hr1 : (1 : Fin 6) ∈ activeVerts witnessFaults := by simp [witnessFaults]
  have hr2 : (2 : Fin 6) ∈ activeVerts witnessFaults := by simp [witnessFaults]
  have hr3 : (3 : Fin 6) ∈ activeVerts witnessFaults := by simp [witnessFaults]
  have hr4 : (4 : Fin 6) ∈ activeVerts witnessFaults := by simp [witnessFaults]
  have hsurv_conn : (survivingGraph witnessGraph witnessFaults).Connected := by
    have : Nonempty {v : Fin 6 // v ∈ activeVerts witnessFaults} := ⟨⟨0, hr0⟩⟩
    have h01 : (survivingGraph witnessGraph witnessFaults).Adj ⟨0, hr0⟩ ⟨1, hr1⟩ := by
      refine ⟨Or.inl ⟨by change (0 : Fin 6) ≠ 1; decide,
        Or.inl ⟨by change (1 : Fin 6) ≠ 0; decide, rfl⟩⟩, ?_⟩
      simp [witnessFaults]
    have h02 : (survivingGraph witnessGraph witnessFaults).Adj ⟨0, hr0⟩ ⟨2, hr2⟩ := by
      refine ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
      simp [witnessFaults]
    have h13 : (survivingGraph witnessGraph witnessFaults).Adj ⟨1, hr1⟩ ⟨3, hr3⟩ := by
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))), ?_⟩
      simp [witnessFaults]
    have h04 : (survivingGraph witnessGraph witnessFaults).Adj ⟨0, hr0⟩ ⟨4, hr4⟩ := by
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))), ?_⟩
      simp [witnessFaults]
    have hreach : ∀ x : {v : Fin 6 // v ∈ activeVerts witnessFaults},
        (survivingGraph witnessGraph witnessFaults).Reachable ⟨0, hr0⟩ x := by
      rintro ⟨v, hv⟩
      fin_cases v
      · exact Reachable.refl _
      · exact h01.reachable
      · exact h02.reachable
      · exact h01.reachable.trans h13.reachable
      · exact h04.reachable
      · simp [witnessFaults] at hv
    exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩
  exact ⟨hld, le_trans hk_le hfc,
    (hconn_branch hsurv_conn ⟨0, hr0⟩).1, hforest_branch.1⟩

/-- Concrete dynamic graph on `ℕ` initialized with vertices `{0, 1, 2, 3, 4, 5}` and the edges
of `witnessGraph`. -/
@[expose] def witnessDynGraph : DynGraph ℕ where
  verts := {0, 1, 2, 3, 4, 5}
  adj :=
    { Adj := fun u v ↦
        if hu : u < 6 then
          if hv : v < 6 then witnessGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ else False
        else False
      symm := ⟨fun u v h ↦ by
        split_ifs at h with hu hv
        simp only [hu, hv, ↓reduceDIte]
        exact h.symm⟩
      loopless := ⟨fun x h ↦ by
        split_ifs at h with hx
        exact witnessGraph.loopless.irrefl ⟨x, hx⟩ h⟩ }
  adj_mem_left := fun {u v} h ↦ by
    dsimp only at h
    split_ifs at h with hu hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

/-- Mixed online update sequence exercising all 4 `GraphUpdate` constructors (`deleteEdge`,
`insertEdge`, `deleteVertex`, `insertVertex`). -/
@[expose] def witnessDynOps : List (GraphUpdate ℕ) :=
  [.deleteEdge 1 2, .insertEdge 2 4, .deleteVertex 5, .insertVertex 6 {0, 3}]

/-- Joint non-vacuity witness for **Lemma 6.1** (`lemma_overlapped_periodic_rebuilding`) and
repaired **Theorem `thm:dynamic`** (`theorem_dynamic_dfs_overlapped`,
`theorem_dynamic_dfs_unconditional`, `theorem_dynamic_dfs_dense`) on `witnessDynGraph` and
`witnessDynOps` (with `N = 6`, `M = 15`, lying in the sparse connected regime
`2 ≤ 6 ∧ 5 ≤ 15 ≤ 7 * (Nat.log 2 7 + 2)`). -/
theorem witness_dynamic_dfs :
    let run := dynamicDFSRun 6 15 witnessDynGraph witnessDynOps
    run.1 ≤ 17 * 15 + 20 * 6 + 3 ∧
    run.2.length = 4 ∧
    ∀ i (hi : i < 4),
      let G_next := applyUpdates witnessDynGraph (witnessDynOps.take (i + 1))
      let (sol, steps) := run.2[i]'(by rw [dynamicDFSRun_length]; exact hi)
      (∃ hEq : sol.1 = G_next, (augmentGraph G_next.toSimpleGraph).IsDFSTreeAt (hEq ▸ sol.2) none) ∧
      steps ≤ 84 * Nat.sqrt (15 * 7 * (Nat.log 2 7 + 2)) + 74 := by
  have hInv : ∀ k ≤ witnessDynOps.length,
      let Gk := applyUpdates witnessDynGraph (witnessDynOps.take k)
      Gk.verts.card ≤ 6 ∧ Gk.edgeCount ≤ 15 := by
    intro k hk
    have hcard : (applyUpdates witnessDynGraph (witnessDynOps.take k)).verts.card ≤ 6 := by
      have hk4 : k ≤ 4 := hk
      match k, hk4 with
      | 0, _ => decide
      | 1, _ => decide
      | 2, _ => decide
      | 3, _ => decide
      | 4, _ => decide
    refine ⟨hcard, le_trans (applyUpdates witnessDynGraph (witnessDynOps.take k)).edgeCount_le ?_⟩
    have hmul : (applyUpdates witnessDynGraph (witnessDynOps.take k)).verts.card *
        ((applyUpdates witnessDynGraph (witnessDynOps.take k)).verts.card - 1) ≤ 6 * 5 :=
      Nat.mul_le_mul hcard (by omega)
    omega
  have hRegime :
      let M' := min 15 (6 * (6 - 1) / 2)
      let L := Nat.log 2 (6 + 1) + 2
      (6 + 1) * L ^ 3 ≤ M' ∨ (2 ≤ 6 ∧ 6 - 1 ≤ M' ∧ M' ≤ (6 + 1) * L) := by
    right
    have hlog : Nat.log 2 7 = 2 := by decide
    simp [hlog]
  have hdense := theorem_dynamic_dfs_dense 6 15 witnessDynGraph witnessDynOps hInv hRegime
  have hmin : min 15 (6 * (6 - 1) / 2) = 15 := by decide
  refine ⟨by simpa [hmin] using hdense.1, hdense.2.1, fun i hi ↦ ?_⟩
  simpa [hmin] using hdense.2.2 i hi

end TheoremWitnesses

end Papers.arxiv_1810_01726
