module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugene F. Dumitrescu, Allison L. Fisher,
   Timothy D. Goodrich, Travis S. Humble, Blair D. Sullivan, Andrew L. Wright, "Benchmarking
   treewidth as a practical component of tensor-network--based quantum simulation",
   arXiv:1807.04599, https://arxiv.org/abs/1807.04599, DOI:
   https://doi.org/10.1371/journal.pone.0207827. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1807_04599.MarkovShi

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import PaperLib.Combinatorics.SimpleGraph.Chordal.LineGraphTree

/-!
# Benchmark Families, Regular-Graph Bounds, Semantics Separations, and Witnesses

This module applies the elimination-ordering and Markov–Shi theorems from `Elimination.lean` and
`MarkovShi.lean` to concrete graph families and formalizes the semantics separation witnesses
documented in `Papers/arxiv_1807_04599/README.md` (`## Formalization Notes`):

1. **Trees and `r`-regular graphs (`main.tex:363, 449, 613`)**:
   - Every finite tree `T` satisfies `contractionComplexity T = T.maxDegree - 1`.
   - The line graph of an `r`-regular graph `G` is `2 * (r - 1)`-regular, giving the lower bound
     `2 * (r - 1) ≤ contractionComplexity G` whenever `1 ≤ r` and `Nonempty V`.
2. **Exact contraction complexities**: `⊥`, `K₂`, `P₃`, `K₃`, `C₄`, `K₄` (`4`), and `K₅` (`7`).
3. **Contraction-semantics separation witnesses (`main.tex:366, 374, 395-397, 462`)**:
   - Literal simple-graph vertex-neighborhood contraction (`(N(u) ∪ N(v)) \ {u, v}`, collapsing
     parallel edges) yields merged degree `1 < 2 = tw(L(K₃))` on `K₃` and `2 < 4 = tw(L(K₄))` on
     `K₄`.
   - Dropping self-loops during multigraph contraction (`cutSeqComplexity`, corresponding to the
     remark in `main.tex:462`) yields complexity `≤ 6 < 7 = tw(L(K₅))` on `K₅`.
4. **Joint non-vacuity witness**: concrete non-degenerate `3`-regular `K₄` tensor network in
   `Cslib.Circuits.Frontier.TensorNetwork` satisfying `MatchesSimpleGraph` together with an
   explicit optimal contraction sequence, elimination ordering, and tree decomposition of `L(K₄)`.

## Main results

* `Papers.arxiv_1807_04599.IsTree.contractionComplexity_eq`
* `Papers.arxiv_1807_04599.IsRegularOfDegree.lineGraph_isRegularOfDegree`,
  `Papers.arxiv_1807_04599.IsRegularOfDegree.two_mul_sub_one_le_contractionComplexity`
* `Papers.arxiv_1807_04599.contractionComplexity_completeGraph_three`,
  `Papers.arxiv_1807_04599.contractionComplexity_cycleGraph_four`,
  `Papers.arxiv_1807_04599.contractionComplexity_completeGraph_four`,
  `Papers.arxiv_1807_04599.contractionComplexity_completeGraph_five`
* `Papers.arxiv_1807_04599.simpleContractDegree_completeGraph_three_lt`,
  `Papers.arxiv_1807_04599.simpleContractDegree_completeGraph_four_lt`,
  `Papers.arxiv_1807_04599.exists_cutSeqComplexity_lt_treewidth_lineGraph_completeGraph_five`
* `Papers.arxiv_1807_04599.nonvacuity_k4_tensorNetwork`
-/

public section

namespace Papers.arxiv_1807_04599

open SimpleGraph Cslib.Circuits.Frontier

section TreesAndRegularGraphs

variable {V : Type*}

/-- For any finite tree `T`, the contraction complexity of `T` equals `T.maxDegree - 1`. -/
theorem IsTree.contractionComplexity_eq [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) : contractionComplexity T = T.maxDegree - 1 := by
  rw [contractionComplexity_eq_treewidth_lineGraph, hT.treewidth_lineGraph]

/-- The line graph of an `r`-regular finite simple graph `G` (`main.tex:363`) is
`2 * (r - 1)`-regular. -/
theorem IsRegularOfDegree.lineGraph_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) [Fintype G.edgeSet]
    [DecidableRel G.lineGraph.Adj] :
    G.lineGraph.IsRegularOfDegree (2 * (r - 1)) := by
  classical
  intro e
  rcases e with ⟨e', he'⟩
  induction e' with
  | h u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp he'
    have huv_ne : u ≠ v := huv.ne
    let A : Finset G.edgeSet :=
      ((G.neighborFinset u).erase v).attach.image fun w ↦
        ⟨s(u, w.1), G.mem_edgeSet.mpr
          ((G.mem_neighborFinset u w.1).mp (Finset.mem_of_mem_erase w.2))⟩
    let B : Finset G.edgeSet :=
      ((G.neighborFinset v).erase u).attach.image fun w ↦
        ⟨s(v, w.1), G.mem_edgeSet.mpr
          ((G.mem_neighborFinset v w.1).mp (Finset.mem_of_mem_erase w.2))⟩
    have hA_card : A.card = r - 1 := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
          G.card_neighborFinset_eq_degree, hreg u]
      · intro x y hxy
        have hsym : s(u, x.1) = s(u, y.1) := congrArg Subtype.val hxy
        rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, hxu⟩
        · exact Subtype.ext h
        · have hadj : G.Adj u x.1 :=
            (G.mem_neighborFinset u x.1).mp (Finset.mem_of_mem_erase x.2)
          rw [hxu] at hadj
          exact (G.loopless.irrefl u hadj).elim
    have hB_card : B.card = r - 1 := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm),
          G.card_neighborFinset_eq_degree, hreg v]
      · intro x y hxy
        have hsym : s(v, x.1) = s(v, y.1) := congrArg Subtype.val hxy
        rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, hxv⟩
        · exact Subtype.ext h
        · have hadj : G.Adj v x.1 :=
            (G.mem_neighborFinset v x.1).mp (Finset.mem_of_mem_erase x.2)
          rw [hxv] at hadj
          exact (G.loopless.irrefl v hadj).elim
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro f hfA hfB
      obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hfA
      obtain ⟨⟨y, hy⟩, _, hxy⟩ := Finset.mem_image.mp hfB
      have hsym : s(v, y) = s(u, x) := congrArg Subtype.val hxy
      rcases Sym2.eq_iff.mp hsym with ⟨hvu, _⟩ | ⟨_, hyu⟩
      · exact huv_ne hvu.symm
      · exact (Finset.mem_erase.mp hy).1 hyu
    have hN_eq : G.lineGraph.neighborFinset ⟨s(u, v), he'⟩ = A ∪ B := by
      ext f
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.lineGraph_adj_iff_exists, Finset.mem_union]
      constructor
      · rintro ⟨hne, z, hze, hzf⟩
        simp only [Sym2.mem_iff] at hze
        rcases f with ⟨f', hf'⟩
        induction f' with
        | h x y =>
          have hxyG : G.Adj x y := G.mem_edgeSet.mp hf'
          simp only [Sym2.mem_iff] at hzf
          rcases hze with hzu | hzv
          · left
            rw [hzu] at hzf
            rcases hzf with hux | huy
            · have hux' : x = u := hux.symm
              subst hux'
              have hy_ne : y ≠ v := fun h ↦ hne (Subtype.ext (show s(x, v) = s(x, y) by rw [h]))
              exact Finset.mem_image.mpr ⟨⟨y, Finset.mem_erase.mpr
                ⟨hy_ne, (G.mem_neighborFinset _ _).mpr hxyG⟩⟩, Finset.mem_attach _ _, rfl⟩
            · have huy' : y = u := huy.symm
              subst huy'
              have hx_ne : x ≠ v := fun h ↦
                hne (Subtype.ext (show s(y, v) = s(x, y) by rw [h, Sym2.eq_swap]))
              exact Finset.mem_image.mpr ⟨⟨x, Finset.mem_erase.mpr
                ⟨hx_ne, (G.mem_neighborFinset _ _).mpr hxyG.symm⟩⟩, Finset.mem_attach _ _,
                Subtype.ext Sym2.eq_swap⟩
          · right
            rw [hzv] at hzf
            rcases hzf with hvx | hvy
            · have hvx' : x = v := hvx.symm
              subst hvx'
              have hy_ne : y ≠ u := fun h ↦
                hne (Subtype.ext (show s(u, x) = s(x, y) by rw [h, Sym2.eq_swap]))
              exact Finset.mem_image.mpr ⟨⟨y, Finset.mem_erase.mpr
                ⟨hy_ne, (G.mem_neighborFinset _ _).mpr hxyG⟩⟩, Finset.mem_attach _ _, rfl⟩
            · have hvy' : y = v := hvy.symm
              subst hvy'
              have hx_ne : x ≠ u := fun h ↦ hne (Subtype.ext (show s(u, y) = s(x, y) by rw [h]))
              exact Finset.mem_image.mpr ⟨⟨x, Finset.mem_erase.mpr
                ⟨hx_ne, (G.mem_neighborFinset _ _).mpr hxyG.symm⟩⟩, Finset.mem_attach _ _,
                Subtype.ext Sym2.eq_swap⟩
      · rintro (hfA | hfB)
        · obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_image.mp hfA
          have hw_ne : w ≠ v := (Finset.mem_erase.mp hw).1
          refine ⟨fun h ↦ ?_, u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u w⟩
          have hsym : s(u, v) = s(u, w) := congrArg Subtype.val h
          rcases Sym2.eq_iff.mp hsym with ⟨_, hvw⟩ | ⟨huw, _⟩
          · exact hw_ne hvw.symm
          · have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_of_mem_erase hw)
            rw [← huw] at hadj
            exact G.loopless.irrefl u hadj
        · obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_image.mp hfB
          have hw_ne : w ≠ u := (Finset.mem_erase.mp hw).1
          refine ⟨fun h ↦ ?_, v, Sym2.mem_mk_right u v, Sym2.mem_mk_left v w⟩
          have hsym : s(u, v) = s(v, w) := congrArg Subtype.val h
          rcases Sym2.eq_iff.mp hsym with ⟨huv', _⟩ | ⟨huw, _⟩
          · exact huv_ne huv'
          · exact hw_ne huw.symm
    rw [← G.lineGraph.card_neighborFinset_eq_degree, hN_eq, Finset.card_union_of_disjoint hdisj,
      hA_card, hB_card]
    omega

/-- Any nonempty finite `r`-regular graph with `1 ≤ r` has contraction complexity at least
`2 * (r - 1)`. -/
theorem IsRegularOfDegree.two_mul_sub_one_le_contractionComplexity [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r) [Nonempty V] :
    2 * (r - 1) ≤ contractionComplexity G := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [contractionComplexity_eq_treewidth_lineGraph]
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hpos : 0 < (G.neighborFinset v₀).card := by
    rw [G.card_neighborFinset_eq_degree, hreg v₀]; omega
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hpos
  have he₀ : G.edgeSet := ⟨s(v₀, u₀), G.mem_edgeSet.mpr ((G.mem_neighborFinset v₀ u₀).mp hu₀)⟩
  have hne : Nonempty G.edgeSet := ⟨he₀⟩
  have hregL := IsRegularOfDegree.lineGraph_isRegularOfDegree hreg
  have hmin : 2 * (r - 1) ≤ G.lineGraph.minDegree :=
    G.lineGraph.le_minDegree_of_forall_le_degree _ fun e ↦ (hregL e).ge
  exact hmin.trans (minDegree_le_treewidth G.lineGraph)

end TreesAndRegularGraphs

section BenchmarkGraphs

variable {V : Type*}

/-- The edgeless graph `⊥` on any finite vertex type has contraction complexity `0`. -/
theorem contractionComplexity_bot [Finite V] :
    contractionComplexity (⊥ : SimpleGraph V) = 0 := by
  rw [contractionComplexity_eq_treewidth_lineGraph, SimpleGraph.lineGraph_bot,
    SimpleGraph.treewidth_bot]

/-- The single-edge graph `K₂` has contraction complexity `0`. -/
theorem contractionComplexity_completeGraph_two :
    contractionComplexity (completeGraph (Fin 2)) = 0 := by
  rw [contractionComplexity_eq_treewidth_lineGraph]
  have hcard : Nat.card (completeGraph (Fin 2)).edgeSet ≤ 1 := by
    classical
    let _ : Fintype (completeGraph (Fin 2)).edgeSet := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have hsub : (Finset.univ : Finset (completeGraph (Fin 2)).edgeSet) ⊆
        {⟨s(0, 1), by decide⟩} := by
      intro ⟨e, he⟩ _
      rw [Finset.mem_singleton]
      apply Subtype.ext
      induction e with
      | h a b =>
        have hab : a ≠ b := (completeGraph (Fin 2)).mem_edgeSet.mp he
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hab rfl).elim
    exact (Finset.card_le_card hsub).trans (by simp)
  have hle := (completeGraph (Fin 2)).lineGraph.treewidth_le_natCard_sub_one
  omega

/-- The `3`-vertex path `P₃` has contraction complexity `1`. -/
theorem contractionComplexity_pathGraph_three :
    contractionComplexity (pathGraph 3) = 1 := by
  have htree : (pathGraph 3).IsTree :=
    ⟨SimpleGraph.connected_pathGraph.mpr (by omega), SimpleGraph.isAcyclic_pathGraph 3⟩
  rw [IsTree.contractionComplexity_eq htree]
  have hmax : (pathGraph 3).maxDegree = 2 := by
    apply le_antisymm
    · exact SimpleGraph.maxDegree_le_of_forall_degree_le _ 2 fun v ↦ by fin_cases v <;> decide
    · exact (show 2 ≤ (pathGraph 3).degree 1 by decide).trans ((pathGraph 3).degree_le_maxDegree 1)
  omega

/-- The triangle `K₃` has contraction complexity `2` (equal to `tw(L(K₃)) = tw(K₃) = 2`). -/
theorem contractionComplexity_completeGraph_three :
    contractionComplexity (completeGraph (Fin 3)) = 2 := by
  have hreg : (completeGraph (Fin 3)).IsRegularOfDegree 2 := by
    intro v; fin_cases v <;> decide
  have hlo : 2 ≤ contractionComplexity (completeGraph (Fin 3)) :=
    IsRegularOfDegree.two_mul_sub_one_le_contractionComplexity hreg (by omega)
  have hhi : contractionComplexity (completeGraph (Fin 3)) ≤ 2 := by
    rw [contractionComplexity_eq_treewidth_lineGraph]
    have hcard : Nat.card (completeGraph (Fin 3)).edgeSet ≤ 3 := by
      classical
      let _ : Fintype (completeGraph (Fin 3)).edgeSet := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      have hsub : (Finset.univ : Finset (completeGraph (Fin 3)).edgeSet) ⊆
          {⟨s(0, 1), by decide⟩, ⟨s(0, 2), by decide⟩, ⟨s(1, 2), by decide⟩} := by
        intro ⟨e, he⟩ _
        simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
        induction e with
        | h a b =>
          have hab : a ≠ b := (completeGraph (Fin 3)).mem_edgeSet.mp he
          fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | simp [Sym2.eq_swap]
      exact (Finset.card_le_card hsub).trans (by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        simp)
    have hle := (completeGraph (Fin 3)).lineGraph.treewidth_le_natCard_sub_one
    omega
  omega

/-- Explicit enumeration of the `4` edges of `C₄`. -/
private def c4EdgeList : Fin 4 → (cycleGraph 4).edgeSet
  | 0 => ⟨s(0, 1), by decide⟩
  | 1 => ⟨s(1, 2), by decide⟩
  | 2 => ⟨s(2, 3), by decide⟩
  | 3 => ⟨s(3, 0), by decide⟩

private def c4EdgeInvPair (a b : Fin 4) : Fin 4 :=
  if a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 then 0
  else if a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1 then 1
  else if a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 2 then 2
  else 3

private lemma c4EdgeInvPair_symm (a b : Fin 4) : c4EdgeInvPair a b = c4EdgeInvPair b a := by
  fin_cases a <;> fin_cases b <;> decide

private def c4EdgeEquiv : Fin 4 ≃ (cycleGraph 4).edgeSet where
  toFun := c4EdgeList
  invFun e := Sym2.lift ⟨c4EdgeInvPair, c4EdgeInvPair_symm⟩ e.1
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨e, he⟩ ↦ by
    apply Subtype.ext
    induction e with
    | h a b =>
      have hab : (cycleGraph 4).Adj a b := (cycleGraph 4).mem_edgeSet.mp he
      change (c4EdgeList (c4EdgeInvPair a b) : Sym2 (Fin 4)) = s(a, b)
      revert hab
      fin_cases a <;> fin_cases b <;> decide

/-- The `4`-cycle `C₄` has contraction complexity `2` (since `L(C₄) ≃g C₄` and `tw(C₄) = 2`). -/
theorem contractionComplexity_cycleGraph_four :
    contractionComplexity (cycleGraph 4) = 2 := by
  rw [contractionComplexity_eq_treewidth_lineGraph]
  let iso : cycleGraph 4 ≃g (cycleGraph 4).lineGraph :=
    { toEquiv := c4EdgeEquiv
      map_rel_iff' := by
        intro i j
        change (cycleGraph 4).lineGraph.Adj (c4EdgeList i) (c4EdgeList j) ↔ (cycleGraph 4).Adj i j
        rw [SimpleGraph.lineGraph_adj_iff_exists]
        fin_cases i <;> fin_cases j <;> decide }
  rw [← iso.treewidth_eq]
  exact SimpleGraph.treewidth_cycleGraph_four

/-- Explicit enumeration of the `6` edges of `K₄`. -/
private def k4EdgeList : Fin 6 → (completeGraph (Fin 4)).edgeSet
  | 0 => ⟨s(0, 1), by decide⟩
  | 1 => ⟨s(0, 2), by decide⟩
  | 2 => ⟨s(0, 3), by decide⟩
  | 3 => ⟨s(1, 2), by decide⟩
  | 4 => ⟨s(1, 3), by decide⟩
  | 5 => ⟨s(2, 3), by decide⟩

private def k4EdgeInvPair (a b : Fin 4) : Fin 6 :=
  match min a.val b.val, max a.val b.val with
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 1, 2 => 3
  | 1, 3 => 4
  | _, _ => 5

private lemma k4EdgeInvPair_symm (a b : Fin 4) : k4EdgeInvPair a b = k4EdgeInvPair b a := by
  simp only [k4EdgeInvPair, min_comm, max_comm]

private def k4EdgeEquiv : Fin 6 ≃ (completeGraph (Fin 4)).edgeSet where
  toFun := k4EdgeList
  invFun e := Sym2.lift ⟨k4EdgeInvPair, k4EdgeInvPair_symm⟩ e.1
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨e, he⟩ ↦ by
    apply Subtype.ext
    induction e with
    | h a b =>
      have hab : a ≠ b := (completeGraph (Fin 4)).mem_edgeSet.mp he
      change (k4EdgeList (k4EdgeInvPair a b) : Sym2 (Fin 4)) = s(a, b)
      revert hab
      fin_cases a <;> fin_cases b <;> decide

/-- Every step `i` has `mergedDegree G σ i ≤ n - 1 - i.val` because only edges with index `> i`
remain uncontracted. -/
private lemma mergedDegree_le_remaining {G : SimpleGraph V} {n : ℕ} (σ : Fin n ≃ G.edgeSet)
    (i : Fin n) : mergedDegree G σ i ≤ n - 1 - i.val := by
  rw [mergedDegree_eq_card_higherNeighbors]
  have hsub : higherNeighbors G.lineGraph σ i ⊆ Finset.univ.filter fun j : Fin n ↦ i < j := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (mem_higherNeighbors.mp hj).1⟩
  have hcard : (Finset.univ.filter fun j : Fin n ↦ i < j).card = n - 1 - i.val := by
    have hbij : (Finset.univ.filter fun j : Fin n ↦ i < j).card =
        (Finset.Ioo i.val n).card := by
      refine Finset.card_nbij' (fun j ↦ j.val)
        (fun k ↦ if hk : k < n then ⟨k, hk⟩ else i) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
      · intro k hk
        obtain ⟨hik, hkn⟩ := Finset.mem_Ioo.mp hk
        simp only [hkn, ↓reduceDIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hik⟩
      · intro j _
        simp [j.isLt]
      · intro k hk
        simp [(Finset.mem_Ioo.mp hk).2]
    rw [hbij, Nat.card_Ioo]
    omega
  exact (Finset.card_le_card hsub).trans hcard.le

/-- The explicit contraction sequence `k4EdgeEquiv` of `K₄` has complexity at most `4`. -/
private lemma contractionSeqComplexity_k4EdgeEquiv_le :
    contractionSeqComplexity (completeGraph (Fin 4)) k4EdgeEquiv ≤ 4 := by
  rw [contractionSeqComplexity_le_iff]
  intro i
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    rw [mergedDegree_eq_ncard]
    have hsub : mergedIncidentEdges (completeGraph (Fin 4)) k4EdgeEquiv 0 ⊆
        (Finset.univ.filter fun j : Fin 6 ↦ (0 : Fin 6) < j ∧ j ≠ 5).image k4EdgeEquiv := by
      intro e he
      rw [mem_mergedIncidentEdges_iff] at he
      obtain ⟨hpos, w, hw_mv, hw_e⟩ := he
      have hne5 : k4EdgeEquiv.symm e ≠ 5 := by
        intro h5
        have he5 : e = k4EdgeEquiv 5 := by rw [← h5, Equiv.apply_symm_apply]
        obtain ⟨u, hu, huw⟩ := mem_mergedVertex_iff.mp hw_mv
        rw [Fin.val_zero, prefixGraph_zero] at huw
        have huw_eq : u = w := by simpa using huw
        subst huw_eq
        rw [he5] at hw_e
        change u ∈ s((0 : Fin 4), 1) at hu
        change u ∈ s((2 : Fin 4), 3) at hw_e
        revert hu hw_e; fin_cases u <;> decide
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨k4EdgeEquiv.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hne5⟩,
          k4EdgeEquiv.apply_symm_apply e⟩)
    calc (mergedIncidentEdges (completeGraph (Fin 4)) k4EdgeEquiv 0).ncard
        ≤ ((Finset.univ.filter fun j : Fin 6 ↦ (0 : Fin 6) < j ∧ j ≠ 5).image k4EdgeEquiv :
            Set (completeGraph (Fin 4)).edgeSet).ncard := Set.ncard_le_ncard hsub
      _ = ((Finset.univ.filter fun j : Fin 6 ↦ (0 : Fin 6) < j ∧ j ≠ 5).image k4EdgeEquiv).card :=
          Set.ncard_coe_finset _
      _ ≤ (Finset.univ.filter fun j : Fin 6 ↦ (0 : Fin 6) < j ∧ j ≠ 5).card := Finset.card_image_le
      _ = 4 := by decide
  · exact (mergedDegree_le_remaining k4EdgeEquiv i).trans (by omega)

/-- The complete graph `K₄` has contraction complexity `4` (equal to the treewidth of its
octahedral line graph `L(K₄) ≃g K₂,₂,₂`). -/
theorem contractionComplexity_completeGraph_four :
    contractionComplexity (completeGraph (Fin 4)) = 4 := by
  have hreg : (completeGraph (Fin 4)).IsRegularOfDegree 3 := by
    intro v; fin_cases v <;> decide
  have hlo : 4 ≤ contractionComplexity (completeGraph (Fin 4)) :=
    IsRegularOfDegree.two_mul_sub_one_le_contractionComplexity hreg (by omega)
  have hhi : contractionComplexity (completeGraph (Fin 4)) ≤ 4 :=
    (contractionComplexity_le_contractionSeqComplexity k4EdgeEquiv).trans
      contractionSeqComplexity_k4EdgeEquiv_le
  omega

/-- Explicit enumeration of the `10` edges of `K₅` starting with two disjoint edges
`s(0, 1)` and `s(2, 3)`. -/
private def k5EdgeList : Fin 10 → (completeGraph (Fin 5)).edgeSet
  | 0 => ⟨s(0, 1), by decide⟩
  | 1 => ⟨s(2, 3), by decide⟩
  | 2 => ⟨s(0, 2), by decide⟩
  | 3 => ⟨s(0, 3), by decide⟩
  | 4 => ⟨s(1, 2), by decide⟩
  | 5 => ⟨s(1, 3), by decide⟩
  | 6 => ⟨s(0, 4), by decide⟩
  | 7 => ⟨s(1, 4), by decide⟩
  | 8 => ⟨s(2, 4), by decide⟩
  | 9 => ⟨s(3, 4), by decide⟩

private def k5EdgeInvPair (a b : Fin 5) : Fin 10 :=
  match min a.val b.val, max a.val b.val with
  | 0, 1 => 0
  | 2, 3 => 1
  | 0, 2 => 2
  | 0, 3 => 3
  | 1, 2 => 4
  | 1, 3 => 5
  | 0, 4 => 6
  | 1, 4 => 7
  | 2, 4 => 8
  | _, _ => 9

private lemma k5EdgeInvPair_symm (a b : Fin 5) : k5EdgeInvPair a b = k5EdgeInvPair b a := by
  simp only [k5EdgeInvPair, min_comm, max_comm]

private def k5EdgeEquiv : Fin 10 ≃ (completeGraph (Fin 5)).edgeSet where
  toFun := k5EdgeList
  invFun e := Sym2.lift ⟨k5EdgeInvPair, k5EdgeInvPair_symm⟩ e.1
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨e, he⟩ ↦ by
    apply Subtype.ext
    induction e with
    | h a b =>
      have hab : a ≠ b := (completeGraph (Fin 5)).mem_edgeSet.mp he
      change (k5EdgeList (k5EdgeInvPair a b) : Sym2 (Fin 5)) = s(a, b)
      revert hab
      fin_cases a <;> fin_cases b <;> decide

/-- At step `0` of `k5EdgeEquiv` (`s(0, 1)`), only the `6` edges indexed by `{2, 3, 4, 5, 6, 7}`
meet `{0, 1}`. -/
private lemma mergedIncidentEdges_k5_step0_sub :
    mergedIncidentEdges (completeGraph (Fin 5)) k5EdgeEquiv 0 ⊆
      (({2, 3, 4, 5, 6, 7} : Finset (Fin 10)).image k5EdgeEquiv :
        Set (completeGraph (Fin 5)).edgeSet) := by
  intro e he
  rw [mem_mergedIncidentEdges_iff] at he
  obtain ⟨hpos, w, hw_mv, hw_e⟩ := he
  obtain ⟨u, hu, huw⟩ := mem_mergedVertex_iff.mp hw_mv
  rw [Fin.val_zero, prefixGraph_zero] at huw
  have huw_eq : u = w := by simpa using huw
  subst huw_eq
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k5EdgeEquiv.symm e, ?_,
    k5EdgeEquiv.apply_symm_apply e⟩)
  have hmem_j : u ∈ (k5EdgeEquiv (k5EdgeEquiv.symm e) : Sym2 (Fin 5)) := by simpa using hw_e
  change u ∈ s((0 : Fin 5), 1) at hu
  generalize k5EdgeEquiv.symm e = j at hpos hmem_j
  fin_cases j
  · exact absurd hpos (by decide)
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton]
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    | (exfalso; revert hu hmem_j; fin_cases u <;> decide)

/-- At step `1` of `k5EdgeEquiv` (`s(2, 3)`), only the `6` edges indexed by `{2, 3, 4, 5, 8, 9}`
meet `{2, 3}`. -/
private lemma mergedIncidentEdges_k5_step1_sub :
    mergedIncidentEdges (completeGraph (Fin 5)) k5EdgeEquiv 1 ⊆
      (({2, 3, 4, 5, 8, 9} : Finset (Fin 10)).image k5EdgeEquiv :
        Set (completeGraph (Fin 5)).edgeSet) := by
  intro e he
  rw [mem_mergedIncidentEdges_iff] at he
  obtain ⟨hgt, w, hw_mv, hw_e⟩ := he
  obtain ⟨u, hu, huw⟩ := mem_mergedVertex_iff.mp hw_mv
  have hu_23 : u = 2 ∨ u = 3 := by
    change u ∈ s((2 : Fin 5), 3) at hu
    simpa [Sym2.mem_iff] using hu
  have huw_eq : u = w := by
    rcases huw with ⟨p⟩
    cases p with
    | nil => rfl
    | @cons _ z _ hadj _ =>
      obtain ⟨hadjG, hlt1⟩ := prefixGraph_adj.mp hadj
      have h0 : k5EdgeEquiv.symm ⟨s(u, z), hadjG⟩ = 0 := Fin.ext (by omega)
      have heq : s(u, z) = s((0 : Fin 5), 1) :=
        congrArg Subtype.val ((Equiv.symm_apply_eq k5EdgeEquiv).mp h0)
      have hu01 : u ∈ s((0 : Fin 5), 1) := heq ▸ Sym2.mem_mk_left u z
      exfalso
      revert hu_23 hu01; fin_cases u <;> decide
  subst huw_eq
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k5EdgeEquiv.symm e, ?_,
    k5EdgeEquiv.apply_symm_apply e⟩)
  have hmem_j : u ∈ (k5EdgeEquiv (k5EdgeEquiv.symm e) : Sym2 (Fin 5)) := by simpa using hw_e
  generalize k5EdgeEquiv.symm e = j at hgt hmem_j
  fin_cases j
  · exact absurd hgt (by decide)
  · exact absurd hgt (by decide)
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton]
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    | (exfalso; revert hu_23 hmem_j; fin_cases u <;> decide)

/-- Helper bounding `ncard` by the size of an explicit `k5EdgeEquiv`-image finset. -/
private lemma ncard_le_of_subset_image_k5 {E : Set (completeGraph (Fin 5)).edgeSet}
    {S : Finset (Fin 10)} {m : ℕ} (hS : S.card ≤ m)
    (hsub : E ⊆ (S.image k5EdgeEquiv : Set (completeGraph (Fin 5)).edgeSet)) :
    E.ncard ≤ m :=
  (Set.ncard_le_ncard hsub).trans ((Set.ncard_coe_finset _).le.trans
    (Finset.card_image_le.trans hS))

/-- In `K₅`, any vertex subset `S` of size `≥ 3` meets at least `9` of the `10` edges, and any
vertex subset `S` of size `≥ 4` meets all `10` edges. -/
private lemma card_k5_edges_disjoint_from_subset {S : Finset (Fin 5)} :
    (S.card ≥ 3 → ((Finset.univ : Finset (completeGraph (Fin 5)).edgeSet).filter
      fun e : (completeGraph (Fin 5)).edgeSet ↦ ∀ w ∈ S, w ∉ (e : Sym2 (Fin 5))).card ≤ 1) ∧
    (S.card ≥ 4 → ((Finset.univ : Finset (completeGraph (Fin 5)).edgeSet).filter
      fun e : (completeGraph (Fin 5)).edgeSet ↦ ∀ w ∈ S, w ∉ (e : Sym2 (Fin 5))).card = 0) := by
  classical
  have hcomp_card : (Finset.univ \ S).card = 5 - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  constructor
  · intro h3
    have hle2 : (Finset.univ \ S).card ≤ 2 := by omega
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
    have h₁ := (Finset.mem_filter.mp he₁).2
    have h₂ := (Finset.mem_filter.mp he₂).2
    rcases e₁ with ⟨e₁', he₁'⟩; rcases e₂ with ⟨e₂', he₂'⟩
    apply Subtype.ext
    induction e₁' with
    | h a b =>
      induction e₂' with
      | h c d =>
        have hab : a ≠ b := (completeGraph (Fin 5)).mem_edgeSet.mp he₁'
        have hcd : c ≠ d := (completeGraph (Fin 5)).mem_edgeSet.mp he₂'
        have ha : a ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a,
          fun haS ↦ h₁ a haS (Sym2.mem_mk_left a b)⟩
        have hb : b ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b,
          fun hbS ↦ h₁ b hbS (Sym2.mem_mk_right a b)⟩
        have hc : c ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c,
          fun hcS ↦ h₂ c hcS (Sym2.mem_mk_left c d)⟩
        have hd : d ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ d,
          fun hdS ↦ h₂ d hdS (Sym2.mem_mk_right c d)⟩
        have hpair : ({a, b} : Finset (Fin 5)) = Finset.univ \ S := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            exact hx.elim (· ▸ ha) (· ▸ hb)
          · rw [Finset.card_pair hab]; omega
        rw [← hpair] at hc hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
        · exact (hcd rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hcd rfl).elim
  · intro h4
    have hle1 : (Finset.univ \ S).card ≤ 1 := by omega
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ⟨e, he⟩ hmem
    have hdisj := (Finset.mem_filter.mp hmem).2
    induction e with
    | h a b =>
      have hab : a ≠ b := (completeGraph (Fin 5)).mem_edgeSet.mp he
      have ha : a ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a,
        fun haS ↦ hdisj a haS (Sym2.mem_mk_left a b)⟩
      have hb : b ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b,
        fun hbS ↦ hdisj b hbS (Sym2.mem_mk_right a b)⟩
      exact hab (Finset.card_le_one.mp hle1 _ ha _ hb)

/-- Two distinct edges `s(a, b) ≠ s(c, d)` have union `{a, b, c, d}` of size at least `3`. -/
private lemma three_le_card_quad_of_ne_edges {a b c d : Fin 5} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : s(a, b) ≠ s(c, d)) : 3 ≤ ({a, b, c, d} : Finset (Fin 5)).card := by
  by_contra hlt3
  have hle2 : ({a, b, c, d} : Finset (Fin 5)).card ≤ 2 := by omega
  have hpair : ({a, b} : Finset (Fin 5)) = {a, b, c, d} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> tauto
    · rw [Finset.card_pair hab]; omega
  have hc_mem : c ∈ ({a, b} : Finset (Fin 5)) := by rw [hpair]; simp
  have hd_mem : d ∈ ({a, b} : Finset (Fin 5)) := by rw [hpair]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem hd_mem
  rcases hc_mem with rfl | rfl <;> rcases hd_mem with rfl | rfl
  · exact hcd rfl
  · exact hne rfl
  · exact hne Sym2.eq_swap
  · exact hcd rfl

/-- The complete graph `K₅` has contraction complexity `7` (strictly greater than the
`2 * (4 - 1) = 6` regular-graph degree bound). -/
theorem contractionComplexity_completeGraph_five :
    contractionComplexity (completeGraph (Fin 5)) = 7 := by
  classical
  have hcard10 : Fintype.card (completeGraph (Fin 5)).edgeSet = 10 := by
    simpa using (Fintype.card_congr k5EdgeEquiv.symm)
  apply le_antisymm
  · refine (contractionComplexity_le_contractionSeqComplexity k5EdgeEquiv).trans ?_
    rw [contractionSeqComplexity_le_iff]
    intro i
    by_cases hi : 2 ≤ i.val
    · exact (mergedDegree_le_remaining k5EdgeEquiv i).trans (by omega)
    · have hi01 : i = 0 ∨ i = 1 := by
        rcases i with ⟨v, hv⟩
        dsimp only at hi
        have hv01 : v = 0 ∨ v = 1 := by omega
        rcases hv01 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hi01 with rfl | rfl
      · rw [mergedDegree_eq_ncard]
        exact (ncard_le_of_subset_image_k5 (m := 6) (by decide)
          mergedIncidentEdges_k5_step0_sub).trans (by omega)
      · rw [mergedDegree_eq_ncard]
        exact (ncard_le_of_subset_image_k5 (m := 6) (by decide)
          mergedIncidentEdges_k5_step1_sub).trans (by omega)
  · by_contra hlt
    have hle6 : contractionComplexity (completeGraph (Fin 5)) ≤ 6 := by omega
    obtain ⟨n, σ, hσ⟩ := hasContractionComplexityLe_iff.mp (contractionComplexity_le_iff.mp hle6)
    have hn : n = 10 := by
      have := Fintype.card_congr σ
      rw [Fintype.card_fin, hcard10] at this
      exact this
    subst hn
    have hrem_ge (i : Fin 10) :
        let rem := Finset.univ.filter fun j : Fin 10 ↦ i < j
        let avoid := rem.filter fun j ↦
          ∀ w ∈ mergedVertex (completeGraph (Fin 5)) σ i, w ∉ (σ j : Sym2 (Fin 5))
        (rem.card - avoid.card) ≤ mergedDegree (completeGraph (Fin 5)) σ i := by
      intro rem avoid
      rw [mergedDegree_eq_ncard]
      have hsub : ((rem \ avoid).image σ : Set (completeGraph (Fin 5)).edgeSet) ⊆
          mergedIncidentEdges (completeGraph (Fin 5)) σ i := by
        intro e he
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
        rw [Finset.mem_sdiff] at hj
        have hij : i < j := (Finset.mem_filter.mp hj.1).2
        have hnot : ¬ ∀ w ∈ mergedVertex (completeGraph (Fin 5)) σ i, w ∉ (σ j : Sym2 (Fin 5)) :=
          fun h ↦ hj.2 (Finset.mem_filter.mpr ⟨hj.1, h⟩)
        push Not at hnot
        rw [mem_mergedIncidentEdges_iff, Equiv.symm_apply_apply]
        exact ⟨hij, hnot⟩
      have hcard_eq : ((rem \ avoid).image σ).card = rem.card - avoid.card := by
        rw [Finset.card_image_of_injective _ σ.injective,
          Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      calc rem.card - avoid.card
          = ((rem \ avoid).image σ).card := hcard_eq.symm
        _ = ((rem \ avoid).image σ : Set (completeGraph (Fin 5)).edgeSet).ncard :=
            (Set.ncard_coe_finset _).symm
        _ ≤ (mergedIncidentEdges (completeGraph (Fin 5)) σ i).ncard := Set.ncard_le_ncard hsub
    rcases h0 : σ 0 with ⟨e0, he0⟩
    induction e0 with
    | h a b =>
      have hab : a ≠ b := (completeGraph (Fin 5)).mem_edgeSet.mp he0
      rcases h1 : σ 1 with ⟨e1, he1⟩
      induction e1 with
      | h c d =>
        have hcd : c ≠ d := (completeGraph (Fin 5)).mem_edgeSet.mp he1
        have h01_ne : s(a, b) ≠ s(c, d) := fun heq ↦ by
          have : (0 : Fin 10) = 1 := σ.injective (by rw [h0, h1]; exact Subtype.ext heq)
          exact absurd this (by decide)
        by_cases hshare : c = a ∨ c = b ∨ d = a ∨ d = b
        · have hmv1_sub : ({a, b, c, d} : Finset (Fin 5)) ⊆
              (mergedVertex (completeGraph (Fin 5)) σ 1).toFinset := by
            intro x hx
            rw [Set.mem_toFinset, mem_mergedVertex_iff]
            have h0_in : (prefixGraph (completeGraph (Fin 5)) σ 1).Adj a b := by
              rw [prefixGraph_adj]
              refine ⟨hab, ?_⟩
              have hsub : (⟨s(a, b), hab⟩ : (completeGraph (Fin 5)).edgeSet) = σ 0 := h0.symm
              rw [hsub, Equiv.symm_apply_apply]; decide
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · rcases hshare with rfl | rfl | rfl | rfl
              · exact ⟨c, by rw [h1]; exact Sym2.mem_mk_left _ _, Reachable.refl _⟩
              · exact ⟨c, by rw [h1]; exact Sym2.mem_mk_left _ _, h0_in.symm.reachable⟩
              · exact ⟨d, by rw [h1]; exact Sym2.mem_mk_right _ _, Reachable.refl _⟩
              · exact ⟨d, by rw [h1]; exact Sym2.mem_mk_right _ _, h0_in.symm.reachable⟩
            · rcases hshare with rfl | rfl | rfl | rfl
              · exact ⟨c, by rw [h1]; exact Sym2.mem_mk_left _ _, h0_in.reachable⟩
              · exact ⟨c, by rw [h1]; exact Sym2.mem_mk_left _ _, Reachable.refl _⟩
              · exact ⟨d, by rw [h1]; exact Sym2.mem_mk_right _ _, h0_in.reachable⟩
              · exact ⟨d, by rw [h1]; exact Sym2.mem_mk_right _ _, Reachable.refl _⟩
            · exact ⟨x, by rw [h1]; exact Sym2.mem_mk_left _ _, Reachable.refl _⟩
            · exact ⟨x, by rw [h1]; exact Sym2.mem_mk_right _ _, Reachable.refl _⟩
          have hcard_mv : 3 ≤ (mergedVertex (completeGraph (Fin 5)) σ 1).toFinset.card :=
            (three_le_card_quad_of_ne_edges hab hcd h01_ne).trans (Finset.card_le_card hmv1_sub)
          have havoid_le : ((Finset.univ.filter fun j : Fin 10 ↦ (1 : Fin 10) < j).filter fun j ↦
              ∀ w ∈ mergedVertex (completeGraph (Fin 5)) σ 1,
                w ∉ (σ j : Sym2 (Fin 5))).card ≤ 1 := by
            have hinj_sub :
                (((Finset.univ.filter fun j : Fin 10 ↦ (1 : Fin 10) < j).filter fun j ↦
                  ∀ w ∈ mergedVertex (completeGraph (Fin 5)) σ 1,
                    w ∉ (σ j : Sym2 (Fin 5))).image σ) ⊆
                (Finset.univ.filter fun e : (completeGraph (Fin 5)).edgeSet ↦
                  ∀ w ∈ (mergedVertex (completeGraph (Fin 5)) σ 1).toFinset,
                    w ∉ (e : Sym2 (Fin 5))) := by
              intro e he
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw ↦
                (Finset.mem_filter.mp hj).2 w (Set.mem_toFinset.mp hw)⟩
            calc _ = (((Finset.univ.filter fun j : Fin 10 ↦ (1 : Fin 10) < j).filter fun j ↦
                  ∀ w ∈ mergedVertex (completeGraph (Fin 5)) σ 1,
                    w ∉ (σ j : Sym2 (Fin 5))).image σ).card :=
                  (Finset.card_image_of_injective _ σ.injective).symm
              _ ≤ ((Finset.univ.filter fun e : (completeGraph (Fin 5)).edgeSet ↦
                  ∀ w ∈ (mergedVertex (completeGraph (Fin 5)) σ 1).toFinset,
                    w ∉ (e : Sym2 (Fin 5)))).card := Finset.card_le_card hinj_sub
              _ ≤ 1 := card_k5_edges_disjoint_from_subset.1 hcard_mv
          have hrem8 : (Finset.univ.filter fun j : Fin 10 ↦ (1 : Fin 10) < j).card = 8 := by decide
          have hdeg1 := hrem_ge 1
          dsimp only at hdeg1
          rw [hrem8] at hdeg1
          have hle_step1 := (mergedDegree_le_contractionSeqComplexity _ σ 1).trans hσ
          omega
        · push Not at hshare
          obtain ⟨hca, hcb, hda, hdb⟩ := hshare
          have h0_in : (prefixGraph (completeGraph (Fin 5)) σ 2).Adj a b := by
            rw [prefixGraph_adj]
            refine ⟨hab, ?_⟩
            have hsub : (⟨s(a, b), hab⟩ : (completeGraph (Fin 5)).edgeSet) = σ 0 := h0.symm
            rw [hsub, Equiv.symm_apply_apply]; decide
          have h1_in : (prefixGraph (completeGraph (Fin 5)) σ 2).Adj c d := by
            rw [prefixGraph_adj]
            refine ⟨hcd, ?_⟩
            have hsub : (⟨s(c, d), hcd⟩ : (completeGraph (Fin 5)).edgeSet) = σ 1 := h1.symm
            rw [hsub, Equiv.symm_apply_apply]; decide
          rcases h2 : σ 2 with ⟨e2, he2⟩
          induction e2 with
          | h p q =>
            have hpq : p ≠ q := (completeGraph (Fin 5)).mem_edgeSet.mp he2
            have h20_ne : s(p, q) ≠ s(a, b) := fun heq ↦ by
              have : (2 : Fin 10) = 0 := σ.injective (by rw [h2, h0]; exact Subtype.ext heq)
              exact absurd this (by decide)
            have h21_ne : s(p, q) ≠ s(c, d) := fun heq ↦ by
              have : (2 : Fin 10) = 1 := σ.injective (by rw [h2, h1]; exact Subtype.ext heq)
              exact absurd this (by decide)
            have hrem7 : (Finset.univ.filter fun j : Fin 10 ↦ (2 : Fin 10) < j).card = 7 := by
              decide
            have havoid0 : ((Finset.univ.filter fun j : Fin 10 ↦ (2 : Fin 10) < j).filter fun j ↦
                ∀ w ∈ mergedVertex (completeGraph (Fin 5)) σ 2,
                  w ∉ (σ j : Sym2 (Fin 5))).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro j hj
              have h2j : (2 : Fin 10) < j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
              have hdisj_j := (Finset.mem_filter.mp hj).2
              have hj0 : σ j ≠ σ 0 := σ.injective.ne (by omega)
              have hj1 : σ j ≠ σ 1 := σ.injective.ne (by omega)
              have h4 : ({a, b, c, d} : Finset (Fin 5)).card = 4 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_pair hcd]
                · simp [hcb.symm, hdb.symm]
                · simp [hab, hca.symm, hda.symm]
              have hp_or_q : p ∈ ({a, b, c, d} : Finset (Fin 5)) ∨
                  q ∈ ({a, b, c, d} : Finset (Fin 5)) := by
                by_contra hneither
                push Not at hneither
                have hcompl : (Finset.univ \ ({a, b, c, d} : Finset (Fin 5))).card = 1 := by
                  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                    Fintype.card_fin, h4]
                have hp_in : p ∈ Finset.univ \ ({a, b, c, d} : Finset (Fin 5)) :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hneither.1⟩
                have hq_in : q ∈ Finset.univ \ ({a, b, c, d} : Finset (Fin 5)) :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hneither.2⟩
                exact hpq (Finset.card_le_one.mp hcompl.le _ hp_in _ hq_in)
              have hp_mv : p ∈ mergedVertex (completeGraph (Fin 5)) σ 2 :=
                mem_mergedVertex_of_mem_edge (by rw [h2]; exact Sym2.mem_mk_left p q)
              have hq_mv : q ∈ mergedVertex (completeGraph (Fin 5)) σ 2 :=
                mem_mergedVertex_of_mem_edge (by rw [h2]; exact Sym2.mem_mk_right p q)
              have hab_mv (h : p = a ∨ p = b ∨ q = a ∨ q = b) :
                  a ∈ mergedVertex (completeGraph (Fin 5)) σ 2 ∧
                  b ∈ mergedVertex (completeGraph (Fin 5)) σ 2 := by
                refine ⟨mem_mergedVertex_iff.mpr ?_, mem_mergedVertex_iff.mpr ?_⟩
                · rcases h with rfl | rfl | rfl | rfl
                  · exact ⟨p, by rw [h2]; exact Sym2.mem_mk_left _ _, Reachable.refl _⟩
                  · exact ⟨p, by rw [h2]; exact Sym2.mem_mk_left _ _, h0_in.symm.reachable⟩
                  · exact ⟨q, by rw [h2]; exact Sym2.mem_mk_right _ _, Reachable.refl _⟩
                  · exact ⟨q, by rw [h2]; exact Sym2.mem_mk_right _ _, h0_in.symm.reachable⟩
                · rcases h with rfl | rfl | rfl | rfl
                  · exact ⟨p, by rw [h2]; exact Sym2.mem_mk_left _ _, h0_in.reachable⟩
                  · exact ⟨p, by rw [h2]; exact Sym2.mem_mk_left _ _, Reachable.refl _⟩
                  · exact ⟨q, by rw [h2]; exact Sym2.mem_mk_right _ _, h0_in.reachable⟩
                  · exact ⟨q, by rw [h2]; exact Sym2.mem_mk_right _ _, Reachable.refl _⟩
              have hcd_mv (h : p = c ∨ p = d ∨ q = c ∨ q = d) :
                  c ∈ mergedVertex (completeGraph (Fin 5)) σ 2 ∧
                  d ∈ mergedVertex (completeGraph (Fin 5)) σ 2 := by
                refine ⟨mem_mergedVertex_iff.mpr ?_, mem_mergedVertex_iff.mpr ?_⟩
                · rcases h with rfl | rfl | rfl | rfl
                  · exact ⟨p, by rw [h2]; exact Sym2.mem_mk_left _ _, Reachable.refl _⟩
                  · exact ⟨p, by rw [h2]; exact Sym2.mem_mk_left _ _, h1_in.symm.reachable⟩
                  · exact ⟨q, by rw [h2]; exact Sym2.mem_mk_right _ _, Reachable.refl _⟩
                  · exact ⟨q, by rw [h2]; exact Sym2.mem_mk_right _ _, h1_in.symm.reachable⟩
                · rcases h with rfl | rfl | rfl | rfl
                  · exact ⟨p, by rw [h2]; exact Sym2.mem_mk_left _ _, h1_in.reachable⟩
                  · exact ⟨p, by rw [h2]; exact Sym2.mem_mk_left _ _, Reachable.refl _⟩
                  · exact ⟨q, by rw [h2]; exact Sym2.mem_mk_right _ _, h1_in.reachable⟩
                  · exact ⟨q, by rw [h2]; exact Sym2.mem_mk_right _ _, Reachable.refl _⟩
              by_cases hhit_ab : p = a ∨ p = b ∨ q = a ∨ q = b
              · obtain ⟨ha_mv, hb_mv⟩ := hab_mv hhit_ab
                by_cases hhit_cd : p = c ∨ p = d ∨ q = c ∨ q = d
                · obtain ⟨hc_mv, hd_mv⟩ := hcd_mv hhit_cd
                  have hsub4 : ({a, b, c, d} : Finset (Fin 5)) ⊆
                      (mergedVertex (completeGraph (Fin 5)) σ 2).toFinset := by
                    intro x hx
                    rw [Set.mem_toFinset]
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl | rfl <;> assumption
                  have hcard_mv4 : 4 ≤ (mergedVertex (completeGraph (Fin 5)) σ 2).toFinset.card :=
                    h4 ▸ Finset.card_le_card hsub4
                  have h0card := card_k5_edges_disjoint_from_subset.2 hcard_mv4
                  have hmem_filt :
                      σ j ∈ (Finset.univ.filter fun e : (completeGraph (Fin 5)).edgeSet ↦
                        ∀ w ∈ (mergedVertex (completeGraph (Fin 5)) σ 2).toFinset,
                          w ∉ (e : Sym2 (Fin 5))) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw ↦
                      hdisj_j w (Set.mem_toFinset.mp hw)⟩
                  exact Finset.notMem_empty (σ j) (Finset.card_eq_zero.mp h0card ▸ hmem_filt)
                · push Not at hhit_cd
                  have h3_ab : 3 ≤ ({a, b, p, q} : Finset (Fin 5)).card :=
                    three_le_card_quad_of_ne_edges hab hpq h20_ne.symm
                  have hsub3 : ({a, b, p, q} : Finset (Fin 5)) ⊆
                      (mergedVertex (completeGraph (Fin 5)) σ 2).toFinset := by
                    intro x hx
                    rw [Set.mem_toFinset]
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl | rfl <;> assumption
                  have h1_disj : σ 1 ∈ (Finset.univ.filter fun e : (completeGraph (Fin 5)).edgeSet ↦
                      ∀ w ∈ ({a, b, p, q} : Finset (Fin 5)), w ∉ (e : Sym2 (Fin 5))) := by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw hwe ↦ ?_⟩
                    rw [h1] at hwe
                    simp only [Sym2.mem_iff] at hwe
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                    rcases hw with rfl | rfl | rfl | rfl <;> rcases hwe with h | h
                    · exact hca h.symm
                    · exact hda h.symm
                    · exact hcb h.symm
                    · exact hdb h.symm
                    · exact hhit_cd.1 h
                    · exact hhit_cd.2.1 h
                    · exact hhit_cd.2.2.1 h
                    · exact hhit_cd.2.2.2 h
                  have hj_disj : σ j ∈ (Finset.univ.filter fun e : (completeGraph (Fin 5)).edgeSet ↦
                      ∀ w ∈ ({a, b, p, q} : Finset (Fin 5)), w ∉ (e : Sym2 (Fin 5))) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw ↦
                      hdisj_j w (Set.mem_toFinset.mp (hsub3 hw))⟩
                  exact hj1 (Finset.card_le_one.mp (card_k5_edges_disjoint_from_subset.1 h3_ab)
                    _ hj_disj _ h1_disj)
              · push Not at hhit_ab
                have hhit_cd : p = c ∨ p = d ∨ q = c ∨ q = d := by
                  rcases hp_or_q with hp4 | hq4 <;>
                    simp only [Finset.mem_insert, Finset.mem_singleton] at * <;> tauto
                obtain ⟨hc_mv, hd_mv⟩ := hcd_mv hhit_cd
                have h3_cd : 3 ≤ ({c, d, p, q} : Finset (Fin 5)).card :=
                  three_le_card_quad_of_ne_edges hcd hpq h21_ne.symm
                have hsub3 : ({c, d, p, q} : Finset (Fin 5)) ⊆
                    (mergedVertex (completeGraph (Fin 5)) σ 2).toFinset := by
                  intro x hx
                  rw [Set.mem_toFinset]
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl | rfl <;> assumption
                have h0_disj : σ 0 ∈ (Finset.univ.filter fun e : (completeGraph (Fin 5)).edgeSet ↦
                    ∀ w ∈ ({c, d, p, q} : Finset (Fin 5)), w ∉ (e : Sym2 (Fin 5))) := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw hwe ↦ ?_⟩
                  rw [h0] at hwe
                  simp only [Sym2.mem_iff] at hwe
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl | rfl <;> rcases hwe with h | h
                  · exact hca h
                  · exact hcb h
                  · exact hda h
                  · exact hdb h
                  · exact hhit_ab.1 h
                  · exact hhit_ab.2.1 h
                  · exact hhit_ab.2.2.1 h
                  · exact hhit_ab.2.2.2 h
                have hj_disj : σ j ∈ (Finset.univ.filter fun e : (completeGraph (Fin 5)).edgeSet ↦
                    ∀ w ∈ ({c, d, p, q} : Finset (Fin 5)), w ∉ (e : Sym2 (Fin 5))) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw ↦
                    hdisj_j w (Set.mem_toFinset.mp (hsub3 hw))⟩
                exact hj0 (Finset.card_le_one.mp (card_k5_edges_disjoint_from_subset.1 h3_cd)
                  _ hj_disj _ h0_disj)
            have hdeg2 := hrem_ge 2
            dsimp only at hdeg2
            rw [hrem7, havoid0] at hdeg2
            have hle_step2 := (mergedDegree_le_contractionSeqComplexity _ σ 2).trans hσ
            omega

end BenchmarkGraphs

section SemanticsSeparations

variable {V : Type*}

/-- Literal simple-graph merged-vertex degree after contracting edge `{u, v}` (`main.tex:366`),
replacing `u, v` by a single vertex with simple-graph neighborhood `(N(u) ∪ N(v)) \ {u, v}`
(collapsing parallel edges). -/
noncomputable def simpleContractDegree (G : SimpleGraph V) (u v : V) : ℕ :=
  ((G.neighborSet u ∪ G.neighborSet v) \ ({u, v} : Set V)).ncard

/-- **Formalization Note Witness 1 (`main.tex:366, 395-397`)**:
Under literal simple-graph vertex-neighborhood contraction (collapsing parallel edges), every
edge `{u, v}` of `K₃` produces a merged vertex of simple-graph degree `1`, strictly smaller than
`tw(L(K₃)) = 2`. -/
theorem simpleContractDegree_completeGraph_three_lt {u v : Fin 3}
    (hadj : (completeGraph (Fin 3)).Adj u v) :
    simpleContractDegree (completeGraph (Fin 3)) u v = 1 ∧
      simpleContractDegree (completeGraph (Fin 3)) u v <
        (completeGraph (Fin 3)).lineGraph.treewidth := by
  have htw : (completeGraph (Fin 3)).lineGraph.treewidth = 2 := by
    rw [← contractionComplexity_eq_treewidth_lineGraph, contractionComplexity_completeGraph_three]
  have hdeg : simpleContractDegree (completeGraph (Fin 3)) u v = 1 := by
    rw [simpleContractDegree]
    have hset : ((completeGraph (Fin 3)).neighborSet u ∪ (completeGraph (Fin 3)).neighborSet v) \
        ({u, v} : Set (Fin 3)) = (({u, v} : Finset (Fin 3))ᶜ : Finset (Fin 3)) := by
      ext w
      simp only [Set.mem_sdiff, Set.mem_union, SimpleGraph.mem_neighborSet,
        SimpleGraph.top_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
        Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨_, hwu, hwv⟩; exact ⟨hwu, hwv⟩
      · rintro ⟨hwu, hwv⟩; exact ⟨Or.inl (Ne.symm hwu), hwu, hwv⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_compl, Finset.card_pair hadj, Fintype.card_fin]
  exact ⟨hdeg, by omega⟩

/-- **Formalization Note Witness 2 (`main.tex:366, 395-397`)**:
Under literal simple-graph vertex-neighborhood contraction, every edge `{u, v}` of `K₄` produces
a merged vertex of simple-graph degree `2`, strictly smaller than `tw(L(K₄)) = 4`. -/
theorem simpleContractDegree_completeGraph_four_lt {u v : Fin 4}
    (hadj : (completeGraph (Fin 4)).Adj u v) :
    simpleContractDegree (completeGraph (Fin 4)) u v = 2 ∧
      simpleContractDegree (completeGraph (Fin 4)) u v <
        (completeGraph (Fin 4)).lineGraph.treewidth := by
  have htw : (completeGraph (Fin 4)).lineGraph.treewidth = 4 := by
    rw [← contractionComplexity_eq_treewidth_lineGraph, contractionComplexity_completeGraph_four]
  have hdeg : simpleContractDegree (completeGraph (Fin 4)) u v = 2 := by
    rw [simpleContractDegree]
    have hset : ((completeGraph (Fin 4)).neighborSet u ∪ (completeGraph (Fin 4)).neighborSet v) \
        ({u, v} : Set (Fin 4)) = (({u, v} : Finset (Fin 4))ᶜ : Finset (Fin 4)) := by
      ext w
      simp only [Set.mem_sdiff, Set.mem_union, SimpleGraph.mem_neighborSet,
        SimpleGraph.top_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
        Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨_, hwu, hwv⟩; exact ⟨hwu, hwv⟩
      · rintro ⟨hwu, hwv⟩; exact ⟨Or.inl (Ne.symm hwu), hwu, hwv⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_compl, Finset.card_pair hadj, Fintype.card_fin]
  exact ⟨hdeg, by omega⟩

/-- The remaining cut edges leaving `mergedVertex G σ i` (discarding remaining self-loops whose
both endpoints already lie inside `mergedVertex G σ i`, corresponding to `main.tex:462`). -/
noncomputable def cutIncidentEdges (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet)
    (i : Fin n) : Set G.edgeSet :=
  {e ∈ mergedIncidentEdges G σ i | ∃ w ∉ mergedVertex G σ i, w ∈ (e : Sym2 V)}

/-- The maximum cut-only degree of a merged vertex along `σ` when self-loops are discarded. -/
noncomputable def cutSeqComplexity (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦ (cutIncidentEdges G σ i).ncard

/-- **Formalization Note Witness 3 (`main.tex:374, 395-397, 462`)**:
Even when parallel edges are preserved, automatically discarding self-loops strictly undercounts
`tw(L(G))` on `K₅`: the explicit edge ordering `k5EdgeEquiv` has `cutSeqComplexity ≤ 6`, whereas
`tw(L(K₅)) = 7`. -/
theorem exists_cutSeqComplexity_lt_treewidth_lineGraph_completeGraph_five :
    ∃ σ : Fin 10 ≃ (completeGraph (Fin 5)).edgeSet,
      cutSeqComplexity (completeGraph (Fin 5)) σ ≤ 6 ∧
      cutSeqComplexity (completeGraph (Fin 5)) σ <
        (completeGraph (Fin 5)).lineGraph.treewidth := by
  have htw : (completeGraph (Fin 5)).lineGraph.treewidth = 7 := by
    rw [← contractionComplexity_eq_treewidth_lineGraph, contractionComplexity_completeGraph_five]
  have hle6 : cutSeqComplexity (completeGraph (Fin 5)) k5EdgeEquiv ≤ 6 := by
    rw [cutSeqComplexity, Finset.sup_le_iff]
    intro i _
    by_cases hi3 : 3 ≤ i.val
    · have hcut_le : (cutIncidentEdges (completeGraph (Fin 5)) k5EdgeEquiv i).ncard ≤
          mergedDegree (completeGraph (Fin 5)) k5EdgeEquiv i := by
        rw [mergedDegree_eq_ncard]
        exact Set.ncard_le_ncard fun _ h ↦ h.1
      exact hcut_le.trans ((mergedDegree_le_remaining k5EdgeEquiv i).trans (by omega))
    · have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by
        rcases i with ⟨v, hv⟩
        dsimp only at hi3
        have hv012 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases hv012 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases hi012 with rfl | rfl | rfl
      · exact ncard_le_of_subset_image_k5 (m := 6) (by decide)
          (fun _ h ↦ mergedIncidentEdges_k5_step0_sub h.1)
      · exact ncard_le_of_subset_image_k5 (m := 6) (by decide)
          (fun _ h ↦ mergedIncidentEdges_k5_step1_sub h.1)
      · refine ncard_le_of_subset_image_k5 (S := {6, 7, 8, 9}) (m := 6) (by decide) ?_
        intro e ⟨_, w, hw_not, hw_e⟩
        have h0_in : (prefixGraph (completeGraph (Fin 5)) k5EdgeEquiv 2).Adj 0 1 := by
          rw [prefixGraph_adj]; refine ⟨by decide, ?_⟩
          have hsub : (⟨s(0, 1), by decide⟩ : (completeGraph (Fin 5)).edgeSet) =
              k5EdgeEquiv 0 := rfl
          rw [hsub, Equiv.symm_apply_apply]; decide
        have h1_in : (prefixGraph (completeGraph (Fin 5)) k5EdgeEquiv 2).Adj 2 3 := by
          rw [prefixGraph_adj]; refine ⟨by decide, ?_⟩
          have hsub : (⟨s(2, 3), by decide⟩ : (completeGraph (Fin 5)).edgeSet) =
              k5EdgeEquiv 1 := rfl
          rw [hsub, Equiv.symm_apply_apply]; decide
        have hw4 : w = 4 := by
          have h0_mv : (0 : Fin 5) ∈ mergedVertex (completeGraph (Fin 5)) k5EdgeEquiv 2 :=
            mem_mergedVertex_of_mem_edge (by change (0 : Fin 5) ∈ s(0, 2); decide)
          have h2_mv : (2 : Fin 5) ∈ mergedVertex (completeGraph (Fin 5)) k5EdgeEquiv 2 :=
            mem_mergedVertex_of_mem_edge (by change (2 : Fin 5) ∈ s(0, 2); decide)
          have h1_mv : (1 : Fin 5) ∈ mergedVertex (completeGraph (Fin 5)) k5EdgeEquiv 2 :=
            mem_mergedVertex_iff.mpr
              ⟨0, by change (0 : Fin 5) ∈ s(0, 2); decide, h0_in.reachable⟩
          have h3_mv : (3 : Fin 5) ∈ mergedVertex (completeGraph (Fin 5)) k5EdgeEquiv 2 :=
            mem_mergedVertex_iff.mpr
              ⟨2, by change (2 : Fin 5) ∈ s(0, 2); decide, h1_in.reachable⟩
          fin_cases w
          · exact (hw_not h0_mv).elim
          · exact (hw_not h1_mv).elim
          · exact (hw_not h2_mv).elim
          · exact (hw_not h3_mv).elim
          · rfl
        subst hw4
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k5EdgeEquiv.symm e, ?_,
          k5EdgeEquiv.apply_symm_apply e⟩)
        have hmem_j : (4 : Fin 5) ∈ (k5EdgeEquiv (k5EdgeEquiv.symm e) : Sym2 (Fin 5)) := by
          simpa using hw_e
        generalize k5EdgeEquiv.symm e = j at hmem_j
        fin_cases j
        all_goals
          simp only [Finset.mem_insert, Finset.mem_singleton]
          first
          | exact Or.inl rfl
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr (Or.inl rfl))
          | exact Or.inr (Or.inr (Or.inr rfl))
          | (exfalso; revert hmem_j; decide)
  exact ⟨k5EdgeEquiv, hle6, by omega⟩

end SemanticsSeparations

section Nonvacuity

/-- Concrete non-degenerate `K₄` Boolean tensor network (`3`-regular, `6` edges, non-chordal
octahedral line graph `L(K₄)`) simultaneously witnessing `MatchesSimpleGraph`, optimal contraction
sequence complexity `= 4 = tw(L(K₄))`, nonzero contraction value, and sequential contraction
soundness. -/
theorem nonvacuity_k4_tensorNetwork :
    ∃ (N : TensorNetwork ℕ Bool (Fin 4) (completeGraph (Fin 4)).edgeSet)
      (σ : Fin 6 ≃ (completeGraph (Fin 4)).edgeSet),
      MatchesSimpleGraph N ∧
      contractionSeqComplexity (completeGraph (Fin 4)) σ = 4 ∧
      (completeGraph (Fin 4)).lineGraph.treewidth = 4 ∧
      (completeGraph (Fin 4)).lineGraph.HasTreewidthLe 4 ∧
      0 < N.contraction ∧
      (∀ (v₀ : Fin 4) (y : (completeGraph (Fin 4)).edgeSet → Bool),
        componentTensor N σ 6 ((contractionStateAfter (completeGraph (Fin 4)) σ 6).cluster v₀) y =
          N.contraction) := by
  let srcFun : (completeGraph (Fin 4)).edgeSet → Fin 4 := fun e ↦
    match k4EdgeEquiv.symm e with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 2
  let tgtFun : (completeGraph (Fin 4)).edgeSet → Fin 4 := fun e ↦
    match k4EdgeEquiv.symm e with
    | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 3 | 5 => 3
  let N : TensorNetwork ℕ Bool (Fin 4) (completeGraph (Fin 4)).edgeSet :=
    { src := srcFun
      tgt := tgtFun
      tensor := fun v x ↦
        if (Finset.univ.filter fun e : (completeGraph (Fin 4)).edgeSet ↦
            (srcFun e = v ∨ tgtFun e = v) ∧ x e = true).card % 2 = 0 then 1 else 0
      tensor_congr := fun v x y hxy ↦ by
        congr 1
        refine congrArg (fun s : Finset _ ↦ s.card % 2 = 0) ?_
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hinc, hx⟩ ↦ ⟨hinc, (hxy e hinc) ▸ hx⟩,
          fun ⟨hinc, hy⟩ ↦ ⟨hinc, (hxy e hinc).symm ▸ hy⟩⟩ }
  have hmatch : MatchesSimpleGraph N := matchesSimpleGraph_iff.mpr fun e ↦ by
    have he : e = k4EdgeEquiv (k4EdgeEquiv.symm e) := (k4EdgeEquiv.apply_symm_apply e).symm
    change s(srcFun e, tgtFun e) = (e : Sym2 (Fin 4))
    dsimp only [srcFun, tgtFun]
    conv_rhs => rw [he]
    generalize k4EdgeEquiv.symm e = j
    fin_cases j <;> rfl
  have htw4 : (completeGraph (Fin 4)).lineGraph.treewidth = 4 := by
    rw [← contractionComplexity_eq_treewidth_lineGraph, contractionComplexity_completeGraph_four]
  have hseq4 : contractionSeqComplexity (completeGraph (Fin 4)) k4EdgeEquiv = 4 := by
    apply le_antisymm contractionSeqComplexity_k4EdgeEquiv_le
    have hlo := contractionComplexity_le_contractionSeqComplexity k4EdgeEquiv
    rw [contractionComplexity_completeGraph_four] at hlo
    exact hlo
  have hpos : 0 < N.contraction := by
    change 0 < ∑ x : (completeGraph (Fin 4)).edgeSet → Bool, ∏ v : Fin 4, N.tensor v x
    have hterm : (∏ v : Fin 4, N.tensor v (fun _ ↦ false)) = 1 := by
      refine Finset.prod_eq_one fun v _ ↦ ?_
      change (if (Finset.univ.filter fun e : (completeGraph (Fin 4)).edgeSet ↦
        (srcFun e = v ∨ tgtFun e = v) ∧ false = true).card % 2 = 0 then 1 else 0) = 1
      simp
    have hle : (∏ v : Fin 4, N.tensor v (fun _ ↦ false)) ≤
        ∑ x : (completeGraph (Fin 4)).edgeSet → Bool, ∏ v : Fin 4, N.tensor v x :=
      Finset.single_le_sum (f := fun x ↦ ∏ v : Fin 4, N.tensor v x)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    omega
  have hconn : (completeGraph (Fin 4)).Connected := SimpleGraph.connected_top
  refine ⟨N, k4EdgeEquiv, hmatch, hseq4, htw4,
    SimpleGraph.treewidth_le_iff.mp htw4.le, hpos, fun v₀ y ↦ ?_⟩
  exact componentTensor_final_cluster_eq_contraction hconn N k4EdgeEquiv v₀ y

end Nonvacuity

end Papers.arxiv_1807_04599
