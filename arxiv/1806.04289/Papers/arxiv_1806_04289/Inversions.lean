module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Anton
Dochtermann and Westin King, "Trees, parking functions, and standard monomials of skeleton ideals",
arXiv:1806.04289 (v4), https://arxiv.org/abs/1806.04289. Original paper copyright (c) 2018-2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1806_04289.DfsBurning

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DFS-Burning Bijection and Surface Inversions of Uprooted Trees (Theorem 3.12)

This module proves that Algorithm 1 (`dfsBurnGraph` from `Papers.arxiv_1806_04289.DfsBurning`)
defines a bijection `dfsBurnEquiv : parkingFunctions m ≃ {T : SimpleGraph (Fin (m + 1)) //
T.IsTree}` inverting `dfsBurnInv`, and establishes **Theorem 3.12** of Dochtermann & King
(`arXiv:1806.04289v4`): for every `n ≥ 2` and every `d ≤ n.choose 2 + 1`, the number `D(n, d)` of
spherical parking functions in `∂(stan_n^{n-2})` of degree `d` equals the number of uprooted trees
on `Fin n` with `n.choose 2 + 1 - d` surface inversions.

## Main declarations

- `dfsBurnGraph_dfsBurnInv`, `dfsBurnEquiv`, `sum_add_surfaceInversionCount_dfsBurnEquiv`:
  Algorithm 1 bijection on `parkingFunctions m` and Perkinson–Yang–Yu Theorem 3.
- `dfsBurnInv_pos_above_iff_root_children_lt`: boundary characterization on root children.
- `sphericalDfsUprootedEquiv`, `sphericalDfsUprootedEquiv_degree_add_inversions`,
  `card_sphericalParkingFunctions_degree_eq_surfaceInversions`,
  `card_sphericalParkingFunctions_degree_sub_eq_surfaceInversions`: Theorem 3.12.

## Source correspondence

- `Parking.tex` (arXiv:1806.04289v4):
  - Section 3.1, Algorithm 1 (`dfsBurnEquiv`) and Perkinson–Yang–Yu Theorem 3
    (`sum_add_surfaceInversionCount_dfsBurnEquiv`).
  - Section 3.3, Theorem 3.12 (`D(n, d)` and surface inversions of uprooted trees):
    `sphericalDfsUprootedEquiv`, `sphericalDfsUprootedEquiv_degree_add_inversions`,
    `card_sphericalParkingFunctions_degree_eq_surfaceInversions`,
    `card_sphericalParkingFunctions_degree_sub_eq_surfaceInversions`.
-/

public section

namespace Papers.arxiv_1806_04289

open Combinatorics SimpleGraph

/-! ### 1. Simulation of Algorithm 1 on `dfsBurnInv T hT` and Bijection -/

section DfsSimulation

/-- The edge set of `T` contained inside `treeSubtree hT u`. -/
private noncomputable def subtreeEdges {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    (u : Fin (m + 1)) : Finset (Sym2 (Fin (m + 1))) :=
  let _ := Classical.decPred (fun c : Fin m ↦
    c.succ ∈ treeSubtree hT u ∧ c.succ ≠ u)
  (Finset.univ.filter fun c : Fin m ↦ c.succ ∈ treeSubtree hT u ∧ c.succ ≠ u).image
    fun c ↦ s(hT.rootParent 0 c.succ, c.succ)

/-- Union of `treeSubtree hT c.succ` over all children `c` of `u` with `c.1 < t`. -/
private noncomputable def todoSubtree {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    (u : Fin (m + 1)) (t : ℕ) : Finset (Fin (m + 1)) :=
  let _ := Classical.decPred (fun w : Fin (m + 1) ↦
    ∃ c : Fin m, hT.rootParent 0 c.succ = u ∧ c.1 < t ∧ IsTreeDescendant hT 0 c.succ w)
  Finset.univ.filter fun w ↦
    ∃ c : Fin m, hT.rootParent 0 c.succ = u ∧ c.1 < t ∧ IsTreeDescendant hT 0 c.succ w

/-- Union of `treeSubtree hT c.succ` over all children `c` of `u` with `t ≤ c.1`. -/
private noncomputable def doneSubtree {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    (u : Fin (m + 1)) (t : ℕ) : Finset (Fin (m + 1)) :=
  let _ := Classical.decPred (fun w : Fin (m + 1) ↦
    ∃ c : Fin m, hT.rootParent 0 c.succ = u ∧ t ≤ c.1 ∧ IsTreeDescendant hT 0 c.succ w)
  Finset.univ.filter fun w ↦
    ∃ c : Fin m, hT.rootParent 0 c.succ = u ∧ t ≤ c.1 ∧ IsTreeDescendant hT 0 c.succ w

private lemma treeSubtree_partition {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    (u : Fin (m + 1)) (t : ℕ) :
    treeSubtree hT u = insert u (doneSubtree hT u t ∪ todoSubtree hT u t) ∧
    u ∉ doneSubtree hT u t ∪ todoSubtree hT u t ∧
    Disjoint (doneSubtree hT u t) (todoSubtree hT u t) := by
  classical
  have hnot_u_done : u ∉ doneSubtree hT u t := by
    simp only [doneSubtree, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨c, hc_par, _, hc_u⟩
    have hle := dist_le_of_isTreeDescendant hT hc_u
    have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero c)
    rw [hc_par] at hstep; omega
  have hnot_u_todo : u ∉ todoSubtree hT u t := by
    simp only [todoSubtree, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨c, hc_par, _, hc_u⟩
    have hle := dist_le_of_isTreeDescendant hT hc_u
    have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero c)
    rw [hc_par] at hstep; omega
  have hdisj : Disjoint (doneSubtree hT u t) (todoSubtree hT u t) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [doneSubtree, todoSubtree, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨c₁, hc₁_par, hc₁_ge, hc₁_w⟩
    rcases h2 with ⟨c₂, hc₂_par, hc₂_lt, hc₂_w⟩
    have huw : IsTreeDescendant hT 0 u w := isTreeDescendant_trans hT ⟨1, hc₁_par⟩ hc₁_w
    have hne : u ≠ w := fun heq ↦ hnot_u_done (by
      simp only [doneSubtree, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨c₁, hc₁_par, hc₁_ge, heq ▸ hc₁_w⟩)
    obtain ⟨_, _, hu⟩ := exists_unique_child_descendant hT huw hne
    have hceq : c₁ = c₂ := (hu c₁ ⟨hc₁_par, hc₁_w⟩).trans (hu c₂ ⟨hc₂_par, hc₂_w⟩).symm
    omega
  refine ⟨?_, Finset.notMem_union.mpr ⟨hnot_u_done, hnot_u_todo⟩, hdisj⟩
  ext w
  simp only [mem_treeSubtree, Finset.mem_insert, Finset.mem_union, doneSubtree, todoSubtree,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro huw
    by_cases hwu : w = u
    · exact Or.inl hwu
    · right
      obtain ⟨c, ⟨hc_par, hc_w⟩, _⟩ := exists_unique_child_descendant hT huw (Ne.symm hwu)
      by_cases hct : c.1 < t
      · exact Or.inr ⟨c, hc_par, hct, hc_w⟩
      · exact Or.inl ⟨c, hc_par, not_lt.mp hct, hc_w⟩
  · rintro (rfl | ⟨c, hc_par, _, hc_w⟩ | ⟨c, hc_par, _, hc_w⟩)
    · exact isTreeDescendant_refl hT 0 w
    · exact isTreeDescendant_trans hT ⟨1, hc_par⟩ hc_w
    · exact isTreeDescendant_trans hT ⟨1, hc_par⟩ hc_w

private lemma isDfsBeforeIncomp_subtree_left {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    {u v w : Fin (m + 1)} (huv : IsDfsBeforeIncomp hT u v) (huw : IsTreeDescendant hT 0 u w) :
    IsDfsBeforeIncomp hT w v := by
  rw [isDfsBeforeIncomp_iff] at huv ⊢
  rcases huv with ⟨z, a, b, ha, hb, hau, hbv, hba⟩
  exact ⟨z, a, b, ha, hb, isTreeDescendant_trans hT hau huw, hbv, hba⟩

/-- Suffix of `(List.finRange m).reverse` starting from `t - 1` down to `0`. -/
private def revFinRange (m : ℕ) : (t : ℕ) → t ≤ m → List (Fin m)
  | 0, _ => []
  | t + 1, ht => ⟨t, ht⟩ :: revFinRange m t (Nat.le_of_succ_le ht)

private lemma revFinRange_eq_reverse (m : ℕ) :
    revFinRange m m le_rfl = (List.finRange m).reverse := by
  have haux : ∀ (t : ℕ) (ht : t ≤ m),
      revFinRange m t ht = ((List.finRange m).take t).reverse := by
    intro t
    induction t with
    | zero => intro _; simp [revFinRange]
    | succ t ih =>
      intro ht
      rw [revFinRange, ih (Nat.le_of_succ_le ht)]
      have htake : (List.finRange m).take (t + 1) =
          (List.finRange m).take t ++ [⟨t, ht⟩] := by
        rw [List.take_succ_eq_append_getElem (by simpa using ht)]
        simp
      rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append]
  rw [haux m le_rfl, List.take_of_length_le (by simp)]

/-- Main subtree simulation theorem for Algorithm 1 on `dfsBurnInv T hT`: starting at vertex `u`
with sufficient depth and valid remaining counts `rem`, `dfsFrom` burns every strict descendant of
`u`, adds all edges of `subtreeEdges hT u`, and decrements `rem` on every outside vertex by
`(treeSubtree hT u).card`. -/
private lemma dfsFrom_subtree_spec {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree) :
    ∀ (sz : ℕ) (u : Fin (m + 1)) (depth : ℕ) (rem : Fin m → ℤ)
      (edges : Finset (Sym2 (Fin (m + 1)))),
      (treeSubtree hT u).card = sz →
      sz ≤ depth →
      (∀ k : Fin m, k.succ ∈ treeSubtree hT u → k.succ ≠ u →
        rem k = (((dfsWetSet hT k ∩ treeSubtree hT u).card : ℕ) : ℤ)) →
      (∀ k : Fin m, k.succ ∉ treeSubtree hT u → IsDfsBeforeIncomp hT u k.succ →
        ((sz : ℕ) : ℤ) ≤ rem k) →
      (∀ k : Fin m, k.succ ∉ treeSubtree hT u → ¬ IsDfsBeforeIncomp hT u k.succ →
        rem k < 0) →
      (∀ k : Fin m, k.succ = u → rem k < 0) →
      let res := dfsFrom depth u rem edges
      (∀ k : Fin m, k.succ ∈ treeSubtree hT u → k.succ ≠ u → res.1 k < 0) ∧
      (∀ k : Fin m, k.succ ∉ treeSubtree hT u →
        res.1 k = rem k - ((sz : ℕ) : ℤ)) ∧
      (∀ k : Fin m, k.succ = u → res.1 k = rem k - ((sz : ℕ) : ℤ)) ∧
      res.2 = edges ∪ subtreeEdges hT u := by
  classical
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro u depth rem edges hsz hdepth hIn hOutPos hOutNeg hSelf
    have hsz_pos : 1 ≤ sz := by
      rw [← hsz]
      exact Finset.card_pos.mpr ⟨u, mem_treeSubtree hT |>.mpr (isTreeDescendant_refl hT 0 u)⟩
    obtain ⟨d', rfl⟩ : ∃ d', depth = d' + 1 := ⟨depth - 1, by omega⟩
    rw [dfsFrom_succ]
    rw [← revFinRange_eq_reverse m]
    -- Inner loop induction over `t` from `0` to `m` on `revFinRange m t ht`:
    have hloop : ∀ (t : ℕ) (ht : t ≤ m) (rem_t : Fin m → ℤ) (edges_t : Finset (Sym2 (Fin (m + 1)))),
        (∀ k : Fin m, k.succ ∈ todoSubtree hT u t →
          rem_t k =
            (((dfsWetSet hT k ∩ todoSubtree hT u t).card : ℕ) : ℤ) +
              (if k.1 < t ∧ IsAncestralWet hT u k then 1 else 0)) →
        (∀ k : Fin m, k.succ ∈ doneSubtree hT u t → rem_t k < 0) →
        (∀ k : Fin m, k.succ ∉ treeSubtree hT u → IsDfsBeforeIncomp hT u k.succ →
          rem_t k = rem k - ((doneSubtree hT u t).card : ℤ) - (if t ≤ k.1 then 1 else 0)) →
        (∀ k : Fin m, k.succ ∉ treeSubtree hT u → ¬ IsDfsBeforeIncomp hT u k.succ →
          rem_t k = rem k - ((doneSubtree hT u t).card : ℤ) - (if t ≤ k.1 then 1 else 0)) →
        (∀ k : Fin m, k.succ = u →
          rem_t k = rem k - ((doneSubtree hT u t).card : ℤ) - (if t ≤ k.1 then 1 else 0)) →
        let res := dfsLoop (dfsFrom d') u (revFinRange m t ht) rem_t edges_t
        (∀ k : Fin m, k.succ ∈ treeSubtree hT u → k.succ ≠ u → res.1 k < 0) ∧
        (∀ k : Fin m, k.succ ∉ treeSubtree hT u → res.1 k = rem k - ((sz : ℕ) : ℤ)) ∧
        (∀ k : Fin m, k.succ = u → res.1 k = rem k - ((sz : ℕ) : ℤ)) ∧
        res.2 = edges_t ∪ (Finset.univ.filter fun c : Fin m ↦
            c.succ ∈ todoSubtree hT u t).image (fun c ↦ s(hT.rootParent 0 c.succ, c.succ)) := by
      intro t
      induction t with
      | zero =>
        intro ht rem_t edges_t _ hDone hOut1 hOut2 hSelf_t
        have htodo0 : todoSubtree hT u 0 = ∅ := by
          ext w; simp [todoSubtree]
        have hpart := treeSubtree_partition hT u 0
        have hdone_card : (doneSubtree hT u 0).card + 1 = sz := by
          rw [← hsz, hpart.1, Finset.card_insert_of_notMem hpart.2.1, htodo0, Finset.union_empty]
        simp only [revFinRange, dfsLoop_nil, htodo0, Finset.notMem_empty, Finset.filter_false,
          Finset.image_empty, Finset.union_empty]
        refine ⟨fun k hk hne ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, trivial⟩
        · have hmem : k.succ ∈ doneSubtree hT u 0 := by
            rw [hpart.1, htodo0, Finset.union_empty, Finset.mem_insert] at hk
            exact hk.resolve_left hne
          exact hDone k hmem
        · by_cases hinc : IsDfsBeforeIncomp hT u k.succ
          · have h := hOut1 k hk hinc; simp only [Nat.zero_le, ↓reduceIte] at h; omega
          · have h := hOut2 k hk hinc; simp only [Nat.zero_le, ↓reduceIte] at h; omega
        · have h := hSelf_t k hk; simp only [Nat.zero_le, ↓reduceIte] at h; omega
      | succ t ih_t =>
        intro ht rem_t edges_t hTodo hDone hOut1 hOut2 hSelf_t
        let j : Fin m := ⟨t, ht⟩
        have hpart_t := treeSubtree_partition hT u (t + 1)
        have hcard_part_t : 1 + (doneSubtree hT u (t + 1)).card + (todoSubtree hT u (t + 1)).card =
            sz := by
          rw [← hsz, hpart_t.1, Finset.card_insert_of_notMem hpart_t.2.1,
            Finset.card_union_of_disjoint hpart_t.2.2]
          omega
        simp only [revFinRange, dfsLoop_cons]
        by_cases hj_child : hT.rootParent 0 j.succ = u
        · -- Case A: `j.succ` is a child of `u` in `T` → `rem_t j = 0`, burn `j.succ`!
          have hj_todo : j.succ ∈ todoSubtree hT u (t + 1) := by
            simp only [todoSubtree, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨j, hj_child, Nat.lt_succ_self t, isTreeDescendant_refl hT 0 j.succ⟩
          have hj_anc_false : ¬ IsAncestralWet hT u j := by
            rw [isAncestralWet_iff]
            rintro ⟨c, hc_par, hc_desc, hcj⟩
            have hu_j : IsTreeDescendant hT 0 u j.succ := ⟨1, hj_child⟩
            have hne : u ≠ j.succ := by
              intro h0
              have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero j)
              rw [hj_child, h0] at hstep; omega
            obtain ⟨_, _, hu⟩ := exists_unique_child_descendant hT hu_j hne
            have heq : c = j := (hu c ⟨hc_par, hc_desc⟩).trans (hu j ⟨hj_child, ⟨0, rfl⟩⟩).symm
            exact hcj.ne heq
          have hj_wet_empty : dfsWetSet hT j ∩ todoSubtree hT u (t + 1) = ∅ := by
            ext w
            simp only [Finset.mem_inter, mem_dfsWetSet, isAncestralWet_iff, todoSubtree,
              Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
              not_and]
            rintro (⟨c, hc_par, hc_j, hcj⟩ | hinc) ⟨c', hc'_par, hc'_lt, hc'_w⟩
            · have hc_par_desc : IsTreeDescendant hT 0 u w :=
                isTreeDescendant_trans hT ⟨1, hc'_par⟩ hc'_w
              have huw_ne : u ≠ w := by
                intro h0; have := dist_le_of_isTreeDescendant hT hc'_w
                have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero c')
                rw [hc'_par, h0] at hstep; omega
              have hwc_j : IsTreeDescendant hT 0 w j.succ :=
                isTreeDescendant_trans hT ⟨1, hc_par⟩ hc_j
              have hc'_j : IsTreeDescendant hT 0 c'.succ j.succ :=
                isTreeDescendant_trans hT hc'_w hwc_j
              have hu_j : IsTreeDescendant hT 0 u j.succ := ⟨1, hj_child⟩
              have huj_ne : u ≠ j.succ := by
                intro h0; have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero j)
                rw [hj_child, h0] at hstep; omega
              obtain ⟨_, _, hu⟩ := exists_unique_child_descendant hT hu_j huj_ne
              have hc'_eq : c' = j :=
                (hu c' ⟨hc'_par, hc'_j⟩).trans (hu j ⟨hj_child, ⟨0, rfl⟩⟩).symm
              subst hc'_eq
              have hle1 := dist_le_of_isTreeDescendant hT hc'_w
              have hle2 := dist_le_of_isTreeDescendant hT hwc_j
              have hwj : w = j.succ := isTreeDescendant_antisymm hT hwc_j hc'_w
              subst hwj
              have hle3 := dist_le_of_isTreeDescendant hT hc_j
              have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero c)
              rw [hc_par] at hstep; omega
            · have hj_lt_c' : c' ≠ j := by
                intro h0; subst h0
                exact (not_descendant_of_isDfsBeforeIncomp hT hinc).2 hc'_w
              have hc'_lt_j : c' < j := by
                change c'.1 < t
                have hne_v : c'.1 ≠ j.1 := fun h ↦ hj_lt_c' (Fin.ext h)
                change c'.1 ≠ t at hne_v
                omega
              have hj_before_w : IsDfsBeforeIncomp hT j.succ w :=
                (isDfsBeforeIncomp_iff hT).mpr
                  ⟨u, j, c', hj_child, hc'_par, isTreeDescendant_refl hT 0 j.succ, hc'_w, hc'_lt_j⟩
              exact isDfsBeforeIncomp_asymm hT hinc hj_before_w
          have hrem_j0 : rem_t j = 0 := by
            have hj_eq := hTodo j hj_todo
            rw [hj_wet_empty, Finset.card_empty, ite_eq_right (fun h ↦ hj_anc_false h.2)] at hj_eq
            simpa using hj_eq
          rw [ite_eq_left hrem_j0]
          -- Set up the recursive call `dfsFrom d' j.succ` on `rem1`:
          let rem1 := Function.update rem_t j (rem_t j - 1)
          have hsub_sub : treeSubtree hT j.succ ⊆ todoSubtree hT u (t + 1) := by
            intro w hw
            simp only [todoSubtree, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨j, hj_child, Nat.lt_succ_self t, (mem_treeSubtree hT).mp hw⟩
          have hsub_disj_todo : Disjoint (treeSubtree hT j.succ) (todoSubtree hT u t) := by
            rw [Finset.disjoint_left]
            intro w h1 h2
            simp only [mem_treeSubtree, todoSubtree, Finset.mem_filter, Finset.mem_univ,
              true_and] at h1 h2
            rcases h2 with ⟨c, hc_par, hct, hc_w⟩
            have huw : IsTreeDescendant hT 0 u w := isTreeDescendant_trans hT ⟨1, hj_child⟩ h1
            have hne : u ≠ w := by
              intro h0; have := dist_le_of_isTreeDescendant hT h1
              have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero j)
              rw [hj_child, h0] at hstep; omega
            obtain ⟨_, _, hu⟩ := exists_unique_child_descendant hT huw hne
            have heq : j = c := (hu j ⟨hj_child, h1⟩).trans (hu c ⟨hc_par, hc_w⟩).symm
            have : j.1 = t := rfl
            omega
          have htodo_split :
              todoSubtree hT u (t + 1) = treeSubtree hT j.succ ∪ todoSubtree hT u t := by
            ext w
            simp only [todoSubtree, Finset.mem_union, mem_treeSubtree, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨c, hc_par, hclt, hc_w⟩
              by_cases hct : c.1 < t
              · exact Or.inr ⟨c, hc_par, hct, hc_w⟩
              · have hcj : c = j := Fin.ext (by change c.1 = t; omega)
                exact Or.inl (hcj ▸ hc_w)
            · rintro (hj_w | ⟨c, hc_par, hct, hc_w⟩)
              · exact ⟨j, hj_child, Nat.lt_succ_self t, hj_w⟩
              · exact ⟨c, hc_par, Nat.lt_succ_of_lt hct, hc_w⟩
          have hdone_split :
              doneSubtree hT u t = treeSubtree hT j.succ ∪ doneSubtree hT u (t + 1) := by
            ext w
            simp only [doneSubtree, Finset.mem_union, mem_treeSubtree, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨c, hc_par, hcge, hc_w⟩
              by_cases hct : t + 1 ≤ c.1
              · exact Or.inr ⟨c, hc_par, hct, hc_w⟩
              · have hcj : c = j := Fin.ext (by change c.1 = t; omega)
                exact Or.inl (hcj ▸ hc_w)
            · rintro (hj_w | ⟨c, hc_par, hcge, hc_w⟩)
              · exact ⟨j, hj_child, le_rfl, hj_w⟩
              · exact ⟨c, hc_par, by omega, hc_w⟩
          have hsub_disj_done : Disjoint (treeSubtree hT j.succ) (doneSubtree hT u (t + 1)) :=
            Finset.disjoint_of_subset_left hsub_sub hpart_t.2.2.symm
          have hsub_lt_sz : (treeSubtree hT j.succ).card < sz := by
            have hle : (treeSubtree hT j.succ).card ≤ (todoSubtree hT u (t + 1)).card :=
              Finset.card_le_card hsub_sub
            omega
          -- Verify preconditions of `ih` on `j.succ` with `rem1`:
          have hrec := ih (treeSubtree hT j.succ).card hsub_lt_sz j.succ d' rem1
            (insert s(u, j.succ) edges_t) rfl (by omega)
            (fun k hk hkne ↦ by
              have hkj : k ≠ j := fun h ↦ hkne (congrArg Fin.succ h)
              have hrem1_k : rem1 k = rem_t k := Function.update_of_ne hkj _ _
              rw [hrem1_k, hTodo k (hsub_sub hk)]
              have hno_anc : ¬ (k.1 < t + 1 ∧ IsAncestralWet hT u k) := by
                rw [isAncestralWet_iff]
                rintro ⟨hk_lt, c, hc_par, hc_k, hck⟩
                have huk : IsTreeDescendant hT 0 u k.succ :=
                  isTreeDescendant_trans hT ⟨1, hj_child⟩ ((mem_treeSubtree hT).mp hk)
                have hne_uk : u ≠ k.succ := by
                  intro h0; have := dist_le_of_isTreeDescendant hT ((mem_treeSubtree hT).mp hk)
                  have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero j)
                  rw [hj_child, h0] at hstep; omega
                obtain ⟨_, _, hu⟩ := exists_unique_child_descendant hT huk hne_uk
                have hcj : c = j := (hu c ⟨hc_par, hc_k⟩).trans
                  (hu j ⟨hj_child, (mem_treeSubtree hT).mp hk⟩).symm
                subst hcj
                have : j.1 = t := rfl
                have : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h)
                have : j.1 < k.1 := hck
                omega
              rw [ite_eq_right hno_anc, add_zero]
              congr 2
              ext w
              simp only [Finset.mem_inter, htodo_split, Finset.mem_union]
              constructor
              · rintro ⟨hw_wet, hw_j | hw_t⟩
                · exact ⟨hw_wet, hw_j⟩
                · exfalso
                  simp only [todoSubtree, Finset.mem_filter, Finset.mem_univ, true_and] at hw_t
                  rcases hw_t with ⟨c, hc_par, hct, hc_w⟩
                  have hkj_before_w : IsDfsBeforeIncomp hT k.succ w :=
                    (isDfsBeforeIncomp_iff hT).mpr ⟨u, j, c, hj_child, hc_par,
                      (mem_treeSubtree hT).mp hk, hc_w, by change c.1 < t; exact hct⟩
                  rw [mem_dfsWetSet, isAncestralWet_iff] at hw_wet
                  rcases hw_wet with ⟨c', hc'_par, hc'_k, _⟩ | hinc
                  · exact (not_descendant_of_isDfsBeforeIncomp hT hkj_before_w).2
                      (isTreeDescendant_trans hT ⟨1, hc'_par⟩ hc'_k)
                  · exact isDfsBeforeIncomp_asymm hT hinc hkj_before_w
              · rintro ⟨hw_wet, hw_j⟩
                exact ⟨hw_wet, Or.inl hw_j⟩)
            (fun k hk hinc ↦ by
              have hkj : k ≠ j := fun h ↦ hk (by
                rw [h]; exact (mem_treeSubtree hT).mpr (isTreeDescendant_refl hT 0 j.succ))
              have hrem1_k : rem1 k = rem_t k := Function.update_of_ne hkj _ _
              rw [hrem1_k]
              by_cases hkt : k.succ ∈ todoSubtree hT u t
              · rw [hTodo k (by rw [htodo_split]; exact Finset.mem_union_right _ hkt)]
                have hsub_wet :
                    treeSubtree hT j.succ ⊆ dfsWetSet hT k ∩ todoSubtree hT u (t + 1) := by
                  intro w hw
                  refine Finset.mem_inter.mpr ⟨(mem_dfsWetSet hT).mpr
                    (Or.inr (isDfsBeforeIncomp_subtree_left hT hinc ((mem_treeSubtree hT).mp hw))),
                    hsub_sub hw⟩
                have hle := Finset.card_le_card hsub_wet
                split_ifs <;> omega
              · have hnot_u : k.succ ∉ treeSubtree hT u := by
                  intro hku
                  rw [hpart_t.1, htodo_split, Finset.mem_insert, Finset.mem_union,
                    Finset.mem_union] at hku
                  rcases hku with heq | hdone_k | hj_k | ht_k
                  · exact (not_descendant_of_isDfsBeforeIncomp hT hinc).2 (heq ▸ ⟨1, hj_child⟩)
                  · simp only [doneSubtree, Finset.mem_filter, Finset.mem_univ, true_and] at hdone_k
                    rcases hdone_k with ⟨c, hc_par, hcge, hc_k⟩
                    have hc_gt : j < c := by change t < c.1; omega
                    exact isDfsBeforeIncomp_asymm hT hinc ((isDfsBeforeIncomp_iff hT).mpr
                      ⟨u, c, j, hc_par, hj_child, hc_k, isTreeDescendant_refl hT 0 j.succ, hc_gt⟩)
                  · exact hk hj_k
                  · exact hkt ht_k
                have hu_inc : IsDfsBeforeIncomp hT u k.succ := by
                  rw [isDfsBeforeIncomp_iff] at hinc ⊢
                  rcases hinc with ⟨w, a, b, ha, hb, ha_j, hb_k, hba⟩
                  have hwu : IsTreeDescendant hT 0 w u ∨ IsTreeDescendant hT 0 u w :=
                    ancestors_comparable hT (isTreeDescendant_trans hT ⟨1, ha⟩ ha_j) ⟨1, hj_child⟩
                  rcases hwu with hwu' | huw'
                  · have hne_wu : w ≠ u := by
                      intro h0; subst h0
                      have hne_wj : w ≠ j.succ := by
                        intro h1
                        have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero j)
                        rw [hj_child, h1] at hstep; omega
                      obtain ⟨_, _, hu⟩ := exists_unique_child_descendant hT ⟨1, hj_child⟩ hne_wj
                      have haj : a = j := (hu a ⟨ha, ha_j⟩).trans (hu j ⟨hj_child, ⟨0, rfl⟩⟩).symm
                      exact hnot_u ((mem_treeSubtree hT).mpr
                        (isTreeDescendant_trans hT ⟨1, hb⟩ hb_k))
                    obtain ⟨c, ⟨hc_par, hc_u⟩, _⟩ := exists_unique_child_descendant hT hwu' hne_wu
                    have hc_j : IsTreeDescendant hT 0 c.succ j.succ :=
                      isTreeDescendant_trans hT hc_u ⟨1, hj_child⟩
                    have hne_wj : w ≠ j.succ := by
                      intro h1; have := dist_le_of_isTreeDescendant hT ha_j
                      have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero a)
                      rw [ha, h1] at hstep; omega
                    obtain ⟨_, _, hu⟩ := exists_unique_child_descendant hT
                      (isTreeDescendant_trans hT ⟨1, ha⟩ ha_j) hne_wj
                    have hca : c = a := (hu c ⟨hc_par, hc_j⟩).trans (hu a ⟨ha, ha_j⟩).symm
                    exact ⟨w, a, b, ha, hb, hca ▸ hc_u, hb_k, hba⟩
                  · exact (hnot_u ((mem_treeSubtree hT).mpr (isTreeDescendant_trans hT huw'
                      (isTreeDescendant_trans hT ⟨1, hb⟩ hb_k)))).elim
                have hrem_k := hOut1 k hnot_u hu_inc
                have hrem_ge := hOutPos k hnot_u hu_inc
                have hcard_le : (treeSubtree hT j.succ).card ≤ (todoSubtree hT u (t + 1)).card :=
                  Finset.card_le_card hsub_sub
                split_ifs at hrem_k <;> omega)
            (fun k hk hnot_inc ↦ by
              have hkj : k ≠ j := fun h ↦ hk (by
                rw [h]; exact (mem_treeSubtree hT).mpr (isTreeDescendant_refl hT 0 j.succ))
              have hrem1_k : rem1 k = rem_t k := Function.update_of_ne hkj _ _
              rw [hrem1_k]
              by_cases hku : k.succ ∈ treeSubtree hT u
              · rw [hpart_t.1, htodo_split, Finset.mem_insert, Finset.mem_union,
                  Finset.mem_union] at hku
                rcases hku with heq | hdone_k | hj_k | ht_k
                · have hs := hSelf_t k heq
                  have hs0 := hSelf k heq
                  split_ifs at hs <;> omega
                · exact hDone k hdone_k
                · exact (hk hj_k).elim
                · simp only [todoSubtree, Finset.mem_filter, Finset.mem_univ, true_and] at ht_k
                  rcases ht_k with ⟨c, hc_par, hct, hc_k⟩
                  exact (hnot_inc ((isDfsBeforeIncomp_iff hT).mpr ⟨u, j, c, hj_child, hc_par,
                    isTreeDescendant_refl hT 0 j.succ, hc_k,
                    by change c.1 < t; exact hct⟩)).elim
              · have hnot_u_inc : ¬ IsDfsBeforeIncomp hT u k.succ := fun h ↦
                  hnot_inc (isDfsBeforeIncomp_subtree_left hT h ⟨1, hj_child⟩)
                have hrem_k := hOut2 k hku hnot_u_inc
                have hneg := hOutNeg k hku hnot_u_inc
                split_ifs at hrem_k <;> omega)
            (fun k hk ↦ by
              have hkj : k = j := Fin.succ_injective m hk
              subst hkj
              simp [rem1, hrem_j0])
          -- Now feed `res1 = dfsFrom d' j.succ rem1 (insert s(u, j.succ) edges_t)` into `ih_t`!
          set res1 := dfsFrom d' j.succ rem1 (insert s(u, j.succ) edges_t)
          have hstep_ih := ih_t (Nat.le_of_succ_le ht) res1.1 res1.2
            (fun k hk ↦ by
              have hkj : k ≠ j := fun h ↦
                Finset.disjoint_left.mp hsub_disj_todo
                  ((mem_treeSubtree hT).mpr (by rw [h]; exact isTreeDescendant_refl hT 0 j.succ)) hk
              have hk_not_j : k.succ ∉ treeSubtree hT j.succ :=
                Finset.disjoint_right.mp hsub_disj_todo hk
              have hres1_k := hrec.2.1 k hk_not_j
              have hrem1_k : rem1 k = rem_t k := Function.update_of_ne hkj _ _
              rw [hres1_k, hrem1_k,
                hTodo k (by rw [htodo_split]; exact Finset.mem_union_right _ hk)]
              have hsub_wet : treeSubtree hT j.succ ⊆ dfsWetSet hT k := by
                intro w hw
                simp only [todoSubtree, Finset.mem_filter, Finset.mem_univ, true_and] at hk
                rcases hk with ⟨c, hc_par, hct, hc_k⟩
                exact (mem_dfsWetSet hT).mpr (Or.inr ((isDfsBeforeIncomp_iff hT).mpr
                  ⟨u, j, c, hj_child, hc_par, (mem_treeSubtree hT).mp hw, hc_k,
                    by change c.1 < t; exact hct⟩))
              have hinter : dfsWetSet hT k ∩ todoSubtree hT u (t + 1) =
                  treeSubtree hT j.succ ∪ (dfsWetSet hT k ∩ todoSubtree hT u t) := by
                rw [htodo_split, Finset.inter_union_distrib_left,
                  Finset.inter_eq_right.mpr hsub_wet]
              have hdisj_i : Disjoint (treeSubtree hT j.succ)
                  (dfsWetSet hT k ∩ todoSubtree hT u t) :=
                Finset.disjoint_of_subset_right Finset.inter_subset_right hsub_disj_todo
              rw [hinter, Finset.card_union_of_disjoint hdisj_i]
              have hk_ne_t : k.1 ≠ t := fun h ↦ hkj (Fin.ext h)
              have hiff :
                  (k.1 < t + 1 ∧ IsAncestralWet hT u k) ↔ (k.1 < t ∧ IsAncestralWet hT u k) :=
                ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
              simp only [hiff]
              push_cast
              split_ifs <;> ring)
            (fun k hk ↦ by
              rw [hdone_split, Finset.mem_union] at hk
              rcases hk with hj_k | hdone_k
              · by_cases hkj : k.succ = j.succ
                · rw [hrec.2.2.1 k hkj]
                  have heq : k = j := Fin.succ_injective m hkj
                  subst heq
                  have h1 : rem1 j = -1 := by simp [rem1, hrem_j0]
                  rw [h1]; omega
                · exact hrec.1 k hj_k hkj
              · have hk_not_j : k.succ ∉ treeSubtree hT j.succ :=
                  Finset.disjoint_right.mp hsub_disj_done hdone_k
                have hkj : k ≠ j := fun h ↦ hk_not_j (by
                  rw [h]; exact (mem_treeSubtree hT).mpr (isTreeDescendant_refl hT 0 j.succ))
                rw [hrec.2.1 k hk_not_j]
                dsimp only [rem1]
                rw [Function.update_of_ne hkj]
                have hneg := hDone k hdone_k
                omega)
            (fun k hk hinc ↦ by
              have hk_not_j : k.succ ∉ treeSubtree hT j.succ := fun h ↦
                hk (by
                  rw [hpart_t.1]
                  exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hsub_sub h)))
              have hkj : k ≠ j := fun h ↦ hk_not_j (by
                rw [h]; exact (mem_treeSubtree hT).mpr (isTreeDescendant_refl hT 0 j.succ))
              rw [hrec.2.1 k hk_not_j]
              dsimp only [rem1]
              rw [Function.update_of_ne hkj, hOut1 k hk hinc,
                hdone_split, Finset.card_union_of_disjoint hsub_disj_done]
              have hk_ne_t : k.1 ≠ t := fun h ↦ hkj (Fin.ext h)
              have hiff : (t + 1 ≤ k.1) ↔ (t ≤ k.1) := by omega
              simp only [hiff]; push_cast; split_ifs <;> ring)
            (fun k hk hnot_inc ↦ by
              have hk_not_j : k.succ ∉ treeSubtree hT j.succ := fun h ↦
                hk (by
                  rw [hpart_t.1]
                  exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hsub_sub h)))
              have hkj : k ≠ j := fun h ↦ hk_not_j (by
                rw [h]; exact (mem_treeSubtree hT).mpr (isTreeDescendant_refl hT 0 j.succ))
              rw [hrec.2.1 k hk_not_j]
              dsimp only [rem1]
              rw [Function.update_of_ne hkj, hOut2 k hk hnot_inc,
                hdone_split, Finset.card_union_of_disjoint hsub_disj_done]
              have hk_ne_t : k.1 ≠ t := fun h ↦ hkj (Fin.ext h)
              have hiff : (t + 1 ≤ k.1) ↔ (t ≤ k.1) := by omega
              simp only [hiff]; push_cast; split_ifs <;> ring)
            (fun k hk ↦ by
              have hk_not_j : k.succ ∉ treeSubtree hT j.succ := by
                rw [hk]; intro hj_u
                have hle := dist_le_of_isTreeDescendant hT ((mem_treeSubtree hT).mp hj_u)
                have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero j)
                rw [hj_child] at hstep; omega
              have hkj : k ≠ j := fun h ↦ hk_not_j (by
                rw [h]; exact (mem_treeSubtree hT).mpr (isTreeDescendant_refl hT 0 j.succ))
              rw [hrec.2.1 k hk_not_j]
              dsimp only [rem1]
              rw [Function.update_of_ne hkj, hSelf_t k hk,
                hdone_split, Finset.card_union_of_disjoint hsub_disj_done]
              have hk_ne_t : k.1 ≠ t := fun h ↦ hkj (Fin.ext h)
              have hiff : (t + 1 ≤ k.1) ↔ (t ≤ k.1) := by omega
              simp only [hiff]; push_cast; split_ifs <;> ring)
          refine ⟨hstep_ih.1, hstep_ih.2.1, hstep_ih.2.2.1, ?_⟩
          rw [hstep_ih.2.2.2, hrec.2.2.2]
          ext e
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, subtreeEdges, htodo_split]
          constructor
          · rintro (((rfl | he) | ⟨c, ⟨hc_sub, _⟩, rfl⟩) | ⟨c, hc_todo, rfl⟩)
            · exact Or.inr ⟨j,
                Or.inl ((mem_treeSubtree hT).mpr (isTreeDescendant_refl hT 0 j.succ)),
                by rw [hj_child]⟩
            · exact Or.inl he
            · exact Or.inr ⟨c, Or.inl hc_sub, rfl⟩
            · exact Or.inr ⟨c, Or.inr hc_todo, rfl⟩
          · rintro (he | ⟨c, hc_sub | hc_todo, rfl⟩)
            · exact Or.inl (Or.inl (Or.inr he))
            · by_cases hcj : c.succ = j.succ
              · obtain rfl := Fin.succ_injective m hcj
                exact Or.inl (Or.inl (Or.inl (by rw [hj_child])))
              · exact Or.inl (Or.inr ⟨c, ⟨hc_sub, hcj⟩, rfl⟩)
            · exact Or.inr ⟨c, hc_todo, rfl⟩
        · -- Case B: `j.succ` is NOT a child of `u` → `rem_t j ≠ 0`, decrement `rem_t j` by `1`!
          have htodo_eq : todoSubtree hT u (t + 1) = todoSubtree hT u t := by
            ext w
            simp only [todoSubtree, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨c, hc_par, hclt, hc_w⟩
              have hcj : c ≠ j := fun h ↦ hj_child (h ▸ hc_par)
              have hc_ne_t : c.1 ≠ t := fun h ↦ hcj (Fin.ext h)
              exact ⟨c, hc_par, by omega, hc_w⟩
            · rintro ⟨c, hc_par, hct, hc_w⟩
              exact ⟨c, hc_par, Nat.lt_succ_of_lt hct, hc_w⟩
          have hdone_eq : doneSubtree hT u t = doneSubtree hT u (t + 1) := by
            ext w
            simp only [doneSubtree, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨c, hc_par, hcge, hc_w⟩
              have hcj : c ≠ j := fun h ↦ hj_child (h ▸ hc_par)
              have hc_ne_t : c.1 ≠ t := fun h ↦ hcj (Fin.ext h)
              exact ⟨c, hc_par, by omega, hc_w⟩
            · rintro ⟨c, hc_par, hcge, hc_w⟩
              exact ⟨c, hc_par, by omega, hc_w⟩
          have hrem_jne0 : rem_t j ≠ 0 := by
            by_cases hj_todo : j.succ ∈ todoSubtree hT u (t + 1)
            · rw [hTodo j hj_todo]
              have hj_anc : IsAncestralWet hT u j := by
                rw [htodo_eq] at hj_todo
                simp only [todoSubtree, Finset.mem_filter, Finset.mem_univ, true_and] at hj_todo
                rcases hj_todo with ⟨c, hc_par, hct, hc_j⟩
                exact (isAncestralWet_iff hT).mpr ⟨c, hc_par, hc_j, by change c.1 < t; exact hct⟩
              rw [ite_eq_left ⟨Nat.lt_succ_self t, hj_anc⟩]
              omega
            · by_cases hj_done : j.succ ∈ doneSubtree hT u (t + 1)
              · exact ne_of_lt (hDone j hj_done)
              · by_cases hju : j.succ = u
                · have hs := hSelf_t j hju
                  have hs0 := hSelf j hju
                  split_ifs at hs <;> omega
                · have hj_not_u : j.succ ∉ treeSubtree hT u := by
                    rw [hpart_t.1, Finset.mem_insert, Finset.mem_union]
                    tauto
                  by_cases hinc : IsDfsBeforeIncomp hT u j.succ
                  · have h1 := hOut1 j hj_not_u hinc
                    have h2 := hOutPos j hj_not_u hinc
                    have hnot_le : ¬ (t + 1 ≤ j.1) := by change ¬ (t + 1 ≤ t); omega
                    rw [ite_eq_right hnot_le] at h1
                    omega
                  · have h1 := hOut2 j hj_not_u hinc
                    have h2 := hOutNeg j hj_not_u hinc
                    split_ifs at h1 <;> omega
          rw [ite_eq_right hrem_jne0]
          have hstep_ih := ih_t (Nat.le_of_succ_le ht) (Function.update rem_t j (rem_t j - 1))
            edges_t
            (fun k hk ↦ by
              by_cases hkj : k = j
              · subst hkj
                rw [Function.update_self, hTodo j (htodo_eq ▸ hk), htodo_eq]
                have hj_anc : IsAncestralWet hT u j := by
                  simp only [todoSubtree, Finset.mem_filter, Finset.mem_univ, true_and] at hk
                  rcases hk with ⟨c, hc_par, hct, hc_k⟩
                  exact (isAncestralWet_iff hT).mpr ⟨c, hc_par, hc_k, by change c.1 < t; exact hct⟩
                have hlt1 : j.1 < t + 1 := Nat.lt_succ_self t
                have hnot_lt : ¬ j.1 < t := by change ¬ t < t; omega
                rw [ite_eq_left ⟨hlt1, hj_anc⟩, ite_eq_right (fun h ↦ hnot_lt h.1)]
                ring
              · rw [Function.update_of_ne hkj, hTodo k (htodo_eq ▸ hk), htodo_eq]
                have hk_ne_t : k.1 ≠ t := fun h ↦ hkj (Fin.ext h)
                have hiff : (k.1 < t + 1 ∧ IsAncestralWet hT u k) ↔
                    (k.1 < t ∧ IsAncestralWet hT u k) :=
                  ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
                simp only [hiff])
            (fun k hk ↦ by
              rw [hdone_eq] at hk
              by_cases hkj : k = j
              · subst hkj; rw [Function.update_self]; have := hDone j hk; omega
              · rw [Function.update_of_ne hkj]; exact hDone k hk)
            (fun k hk hinc ↦ by
              rw [hdone_eq]
              by_cases hkj : k = j
              · subst hkj
                rw [Function.update_self, hOut1 j hk hinc]
                have h1 : ¬ (t + 1 ≤ j.1) := by change ¬ (t + 1 ≤ t); omega
                have h2 : t ≤ j.1 := le_rfl
                rw [ite_eq_right h1, ite_eq_left h2]; ring
              · rw [Function.update_of_ne hkj, hOut1 k hk hinc]
                have hk_ne_t : k.1 ≠ t := fun h ↦ hkj (Fin.ext h)
                have hiff : (t + 1 ≤ k.1) ↔ (t ≤ k.1) := by omega
                simp only [hiff])
            (fun k hk hnot_inc ↦ by
              rw [hdone_eq]
              by_cases hkj : k = j
              · subst hkj
                rw [Function.update_self, hOut2 j hk hnot_inc]
                have h1 : ¬ (t + 1 ≤ j.1) := by change ¬ (t + 1 ≤ t); omega
                have h2 : t ≤ j.1 := le_rfl
                rw [ite_eq_right h1, ite_eq_left h2]; ring
              · rw [Function.update_of_ne hkj, hOut2 k hk hnot_inc]
                have hk_ne_t : k.1 ≠ t := fun h ↦ hkj (Fin.ext h)
                have hiff : (t + 1 ≤ k.1) ↔ (t ≤ k.1) := by omega
                simp only [hiff])
            (fun k hk ↦ by
              rw [hdone_eq]
              by_cases hkj : k = j
              · subst hkj
                rw [Function.update_self, hSelf_t j hk]
                have h1 : ¬ (t + 1 ≤ j.1) := by change ¬ (t + 1 ≤ t); omega
                have h2 : t ≤ j.1 := le_rfl
                rw [ite_eq_right h1, ite_eq_left h2]; ring
              · rw [Function.update_of_ne hkj, hSelf_t k hk]
                have hk_ne_t : k.1 ≠ t := fun h ↦ hkj (Fin.ext h)
                have hiff : (t + 1 ≤ k.1) ↔ (t ≤ k.1) := by omega
                simp only [hiff])
          rw [htodo_eq]
          exact hstep_ih
    -- Apply `hloop` at `t = m`:
    have hdone_m : doneSubtree hT u m = ∅ := by
      ext w; simp only [doneSubtree, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨c, _, hcm, _⟩
      have := c.2; omega
    have hpart_m := treeSubtree_partition hT u m
    have htodo_m : todoSubtree hT u m = (treeSubtree hT u).erase u := by
      rw [hpart_m.1, Finset.erase_insert hpart_m.2.1, hdone_m, Finset.empty_union]
    have hres := hloop m le_rfl rem edges
      (fun k hk ↦ by
        rw [htodo_m, Finset.mem_erase] at hk
        rw [hIn k hk.2 hk.1]
        have hu_mem_sub : u ∈ treeSubtree hT u :=
          (mem_treeSubtree hT).mpr (isTreeDescendant_refl hT 0 u)
        have hsplit : dfsWetSet hT k ∩ treeSubtree hT u =
            if IsAncestralWet hT u k then insert u (dfsWetSet hT k ∩ todoSubtree hT u m)
            else dfsWetSet hT k ∩ todoSubtree hT u m := by
          have hu_not_inc : ¬ IsDfsBeforeIncomp hT u k.succ := fun h ↦
            (not_descendant_of_isDfsBeforeIncomp hT h).1 ((mem_treeSubtree hT).mp hk.2)
          by_cases hanc : IsAncestralWet hT u k
          · rw [ite_eq_left hanc]
            ext w
            simp only [Finset.mem_inter, Finset.mem_insert, htodo_m, Finset.mem_erase]
            constructor
            · rintro ⟨hw1, hw2⟩
              by_cases hwu : w = u
              · exact Or.inl hwu
              · exact Or.inr ⟨hw1, hwu, hw2⟩
            · rintro (rfl | ⟨hw1, _, hw2⟩)
              · exact ⟨(mem_dfsWetSet hT).mpr (Or.inl hanc), hu_mem_sub⟩
              · exact ⟨hw1, hw2⟩
          · rw [ite_eq_right hanc]
            ext w
            simp only [Finset.mem_inter, htodo_m, Finset.mem_erase]
            constructor
            · rintro ⟨hw1, hw2⟩
              refine ⟨hw1, ?_, hw2⟩
              intro hwu; subst hwu
              rcases (mem_dfsWetSet hT).mp hw1 with h1 | h2
              · exact hanc h1
              · exact hu_not_inc h2
            · rintro ⟨hw1, _, hw2⟩
              exact ⟨hw1, hw2⟩
        rw [hsplit]
        by_cases hanc : IsAncestralWet hT u k
        · rw [ite_eq_left hanc, ite_eq_left ⟨k.2, hanc⟩, Finset.card_insert_of_notMem (by
            simp [htodo_m])]
          push_cast; ring
        · rw [ite_eq_right hanc, ite_eq_right (fun h ↦ hanc h.2), add_zero])
      (fun k hk ↦ by rw [hdone_m] at hk; exact (Finset.notMem_empty _ hk).elim)
      (fun k _ _ ↦ by
        rw [hdone_m, Finset.card_empty, ite_eq_right (not_le.mpr k.2)]; simp)
      (fun k _ _ ↦ by
        rw [hdone_m, Finset.card_empty, ite_eq_right (not_le.mpr k.2)]; simp)
      (fun k _ ↦ by
        rw [hdone_m, Finset.card_empty, ite_eq_right (not_le.mpr k.2)]; simp)
    refine ⟨hres.1, hres.2.1, hres.2.2.1, ?_⟩
    rw [hres.2.2.2]
    congr 1
    ext e
    simp only [subtreeEdges, htodo_m, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase, and_comm]

/-- Running Algorithm 1 (`dfsBurnGraph`) on `dfsBurnInv T hT` recovers the tree `T`. -/
theorem dfsBurnGraph_dfsBurnInv {m : ℕ} (T : SimpleGraph (Fin (m + 1))) (hT : T.IsTree) :
    dfsBurnGraph (dfsBurnInv T hT) = T := by
  classical
  have hsub0 : treeSubtree hT 0 = Finset.univ := by
    ext v; simp [mem_treeSubtree, isTreeDescendant_root]
  have hcard0 : (treeSubtree hT 0).card = m + 1 := by
    rw [hsub0, Finset.card_univ, Fintype.card_fin]
  have hsim := dfsFrom_subtree_spec hT (m + 1) 0 (m + 1) (fun j ↦ (dfsBurnInv T hT j : ℤ)) ∅
    hcard0 le_rfl
    (fun k _ _ ↦ by rw [hsub0, Finset.inter_univ, dfsBurnInv_eq_card])
    (fun k hk ↦ by rw [hsub0] at hk; exact (hk (Finset.mem_univ _)).elim)
    (fun k hk ↦ by rw [hsub0] at hk; exact (hk (Finset.mem_univ _)).elim)
    (fun k hk ↦ (Fin.succ_ne_zero k hk).elim)
  have hedges : dfsBurnEdges (dfsBurnInv T hT) = subtreeEdges hT 0 := by
    rw [dfsBurnEdges_def, hsim.2.2.2, Finset.empty_union]
  have hT_eq : SimpleGraph.graphOfParentMap (hT.rootParent 0) = T :=
    congrArg Subtype.val ((SimpleGraph.rootedTreeEquivParentMap 0).left_inv ⟨T, hT⟩)
  calc dfsBurnGraph (dfsBurnInv T hT)
      = SimpleGraph.graphOfParentMap (hT.rootParent 0) := by
        ext u v
        rw [dfsBurnGraph_def, SimpleGraph.fromEdgeSet_adj, SimpleGraph.graphOfParentMap_adj, hedges]
        simp only [Finset.mem_coe, subtreeEdges, hsub0, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨c, _, hc⟩, huv⟩
          refine ⟨huv, ?_⟩
          rcases Sym2.eq_iff.mp hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr rfl
          · exact Or.inl rfl
        · rintro ⟨huv, hpar | hpar⟩
          · refine ⟨?_, huv⟩
            have hu0 : u ≠ 0 := by
              intro h0; subst h0; rw [hT.rootParent_self] at hpar; exact huv hpar
            obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.mpr hu0
            exact ⟨c, Fin.succ_ne_zero c, by rw [hpar, Sym2.eq_swap]⟩
          · refine ⟨?_, huv⟩
            have hv0 : v ≠ 0 := by
              intro h0; subst h0; rw [hT.rootParent_self] at hpar; exact huv hpar.symm
            obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.mpr hv0
            exact ⟨c, Fin.succ_ne_zero c, by rw [hpar]⟩
    _ = T := hT_eq

/-- **Algorithm 1 (DFS-burning) bijection**: `dfsBurnEquiv m : parkingFunctions m ≃
{T : SimpleGraph (Fin (m + 1)) // T.IsTree}`, sending `p` to `dfsBurnGraph p` and `T` to
`dfsBurnInv T`. -/
noncomputable def dfsBurnEquiv (m : ℕ) :
    parkingFunctions m ≃ {T : SimpleGraph (Fin (m + 1)) // T.IsTree} := by
  classical
  let g : {T : SimpleGraph (Fin (m + 1)) // T.IsTree} → parkingFunctions m := fun T ↦
    have hpf := isNatParkingFunction_dfsBurnInv T.1 T.2
    have hfin := (isNatParkingFunction_iff_exists_fin (dfsBurnInv T.1 T.2)).mp hpf
    ⟨fun j ↦ ⟨dfsBurnInv T.1 T.2 j, hfin.choose j⟩, mem_parkingFunctions.mpr hfin.choose_spec⟩
  have hginj : Function.Injective g := by
    intro T₁ T₂ h12
    have hinv : dfsBurnInv T₁.1 T₁.2 = dfsBurnInv T₂.1 T₂.2 := by
      funext j
      exact congrArg (fun x : parkingFunctions m ↦ (x.1 j).1) h12
    apply Subtype.ext
    rw [← dfsBurnGraph_dfsBurnInv T₁.1 T₁.2, ← dfsBurnGraph_dfsBurnInv T₂.1 T₂.2, hinv]
  have hcard : Fintype.card {T : SimpleGraph (Fin (m + 1)) // T.IsTree} =
      Fintype.card (parkingFunctions m) := by
    rw [Fintype.card_coe, card_parkingFunctions, ← Nat.card_eq_fintype_card,
      SimpleGraph.natCard_isTree, Nat.card_eq_fintype_card, Fintype.card_fin]
    cases m with
    | zero => simp
    | succ m' => simp
  exact (Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard⟩)).symm

/-- Inverse evaluation of `dfsBurnEquiv` is `dfsBurnInv`. -/
theorem dfsBurnEquiv_symm_apply_val {m : ℕ} (T : {T : SimpleGraph (Fin (m + 1)) // T.IsTree})
    (j : Fin m) :
    (((dfsBurnEquiv m).symm T).1 j).1 = dfsBurnInv T.1 T.2 j := by
  rfl

/-- Forward evaluation of `dfsBurnEquiv` is `dfsBurnGraph`. -/
@[simp]
theorem dfsBurnEquiv_apply {m : ℕ} (p : parkingFunctions m) :
    (dfsBurnEquiv m p).1 = dfsBurnGraph (fun j ↦ (p.1 j).1) := by
  set T := dfsBurnEquiv m p
  have hp : (dfsBurnEquiv m).symm T = p := (dfsBurnEquiv m).symm_apply_apply p
  have hval : (fun j : Fin m ↦ (p.1 j).1) = dfsBurnInv T.1 T.2 := by
    funext j
    rw [← hp]
    exact dfsBurnEquiv_symm_apply_val T j
  rw [hval, dfsBurnGraph_dfsBurnInv T.1 T.2]

/-- Perkinson–Yang–Yu Theorem 3 for `dfsBurnEquiv`: for every `p ∈ parkingFunctions m`,
`∑ j, (p j).1 + surfaceInversionCount (dfsBurnEquiv m p).2 0 = m.choose 2`. -/
theorem sum_add_surfaceInversionCount_dfsBurnEquiv {m : ℕ} (p : parkingFunctions m) :
    (∑ j : Fin m, (p.1 j).1) + surfaceInversionCount (dfsBurnEquiv m p).2 0 = m.choose 2 := by
  set T := dfsBurnEquiv m p
  have hp : (dfsBurnEquiv m).symm T = p := (dfsBurnEquiv m).symm_apply_apply p
  have hval : ∀ j : Fin m, (p.1 j).1 = dfsBurnInv T.1 T.2 j := fun j ↦ by
    rw [← hp]; exact dfsBurnEquiv_symm_apply_val T j
  simp_rw [hval]
  exact sum_dfsBurnInv_add_surfaceInversionCount T.1 T.2

/-- Root-children characterization of `dfsBurnInv`: for `j : Fin (m + 1)`, every entry `p_t` with
`j < j.succAbove t` is strictly positive iff every child `t.succ` of root `0` in `T` satisfies
`j.succAbove t < j`. -/
theorem dfsBurnInv_pos_above_iff_root_children_lt {m : ℕ} (T : SimpleGraph (Fin (m + 1)))
    (hT : T.IsTree) (j : Fin (m + 1)) :
    (∀ t : Fin m, j < j.succAbove t → 0 < dfsBurnInv T hT t) ↔
      ∀ t : Fin m, T.Adj 0 t.succ → j.succAbove t < j := by
  classical
  have hpar0 : ∀ t : Fin m, T.Adj 0 t.succ ↔ hT.rootParent 0 t.succ = 0 := fun t ↦ by
    have hT_eq : SimpleGraph.graphOfParentMap (hT.rootParent 0) = T :=
      congrArg Subtype.val ((SimpleGraph.rootedTreeEquivParentMap 0).left_inv ⟨T, hT⟩)
    have hadj_iff :
        T.Adj 0 t.succ ↔ (SimpleGraph.graphOfParentMap (hT.rootParent 0)).Adj 0 t.succ := by
      rw [hT_eq]
    rw [hadj_iff, SimpleGraph.graphOfParentMap_adj, hT.rootParent_self]
    exact ⟨fun h ↦ h.2.resolve_left (Fin.succ_ne_zero t).symm,
      fun h ↦ ⟨(Fin.succ_ne_zero t).symm, Or.inr h⟩⟩
  constructor
  · intro hpos t hadj
    by_contra hnot
    have hne : j.succAbove t ≠ j := Fin.succAbove_ne j t
    have hgt : j < j.succAbove t := lt_of_le_of_ne (not_lt.mp hnot) hne.symm
    let C : Finset (Fin m) := Finset.univ.filter fun c : Fin m ↦ hT.rootParent 0 c.succ = 0
    have hCne : C.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpar0 t).mp hadj⟩⟩
    let cmax := C.max' hCne
    have hcmax_par : hT.rootParent 0 cmax.succ = 0 :=
      (Finset.mem_filter.mp (Finset.max'_mem C hCne)).2
    have htc : t ≤ cmax := Finset.le_max' C t
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpar0 t).mp hadj⟩)
    have hgt_max : j < j.succAbove cmax :=
      lt_of_lt_of_le hgt (Fin.succAbove_le_succAbove_iff.mpr htc)
    have hwet_empty : dfsWetSet hT cmax = ∅ := by
      ext u
      simp only [mem_dfsWetSet, isAncestralWet_iff, isDfsBeforeIncomp_iff, Finset.notMem_empty,
        iff_false]
      rintro (⟨c, hc_par, hc_desc, hclt⟩ | ⟨w, a, b, ha_par, hb_par, ha_u, hb_c, hba⟩)
      · have hne0 : (0 : Fin (m + 1)) ≠ cmax.succ := (Fin.succ_ne_zero cmax).symm
        have hc_0 : IsTreeDescendant hT 0 c.succ cmax.succ := hc_desc
        have hu_desc : IsTreeDescendant hT 0 u cmax.succ :=
          isTreeDescendant_trans hT ⟨1, hc_par⟩ hc_0
        have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero cmax)
        rw [hcmax_par, SimpleGraph.dist_self] at hstep
        have hle_c := dist_le_of_isTreeDescendant hT hc_0
        have hle_u := dist_le_of_isTreeDescendant hT hu_desc
        have hstep_c := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero c)
        rw [hc_par] at hstep_c
        have hdu : T.dist u 0 = 0 := by omega
        have hu0 : u = 0 := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hdu).resolve_right
          (not_not.mpr (hT.connected u 0))
        subst hu0
        obtain ⟨_, _, hu⟩ := exists_unique_child_descendant hT ⟨1, hcmax_par⟩ hne0
        have heq : c = cmax := (hu c ⟨hc_par, hc_0⟩).trans (hu cmax ⟨hcmax_par, ⟨0, rfl⟩⟩).symm
        exact hclt.ne heq
      · have hstep := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero cmax)
        rw [hcmax_par, SimpleGraph.dist_self] at hstep
        have hle_b := dist_le_of_isTreeDescendant hT hb_c
        have hstep_b := hT.dist_rootParent_add_one (r := 0) (Fin.succ_ne_zero b)
        rw [hb_par] at hstep_b
        have hdw : T.dist w 0 = 0 := by omega
        have hw0 : w = 0 := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hdw).resolve_right
          (not_not.mpr (hT.connected w 0))
        subst hw0
        have ha_mem : a ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_par⟩
        have ha_le : a ≤ cmax := Finset.le_max' C a ha_mem
        obtain ⟨_, _, hu⟩ := exists_unique_child_descendant hT ⟨1, hcmax_par⟩
          (Fin.succ_ne_zero cmax).symm
        have hb_eq : b = cmax := (hu b ⟨hb_par, hb_c⟩).trans (hu cmax ⟨hcmax_par, ⟨0, rfl⟩⟩).symm
        rw [hb_eq] at hba
        exact (not_lt_of_ge ha_le) hba
    have h0 := hpos cmax hgt_max
    rw [dfsBurnInv_eq_card, hwet_empty, Finset.card_empty] at h0
    omega
  · intro hlt t hgt
    obtain ⟨c, ⟨hc_par, hc_t⟩, _⟩ :=
      exists_unique_child_descendant hT (isTreeDescendant_root hT 0 t.succ)
        (Fin.succ_ne_zero t).symm
    have hc_adj : T.Adj 0 c.succ := (hpar0 c).mpr hc_par
    have hc_lt_j : j.succAbove c < j := hlt c hc_adj
    have hc_lt_t : c < t := Fin.succAbove_lt_succAbove_iff.mp (hc_lt_j.trans hgt)
    have h0_wet : (0 : Fin (m + 1)) ∈ dfsWetSet hT t :=
      (mem_dfsWetSet hT).mpr (Or.inl ((isAncestralWet_iff hT).mpr ⟨c, hc_par, hc_t, hc_lt_t⟩))
    rw [dfsBurnInv_eq_card]
    exact Finset.card_pos.mpr ⟨0, h0_wet⟩

end DfsSimulation

/-! ### 2. Theorem 3.12 (Surface Inversions and Degree of `∂(stan_n^{n-2})`) -/

section Theorem312

private lemma surfaceInversionCount_map_rootSwap {m : ℕ} (j : Fin (m + 1))
    {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree) :
    surfaceInversionCount
      ((SimpleGraph.Iso.map (rootSwapEquiv j) T).isTree_iff.mp hT) j =
      surfaceInversionCount hT 0 := by
  classical
  let e : Fin (m + 1) ≃ Fin (m + 1) := rootSwapEquiv j
  let T' : SimpleGraph (Fin (m + 1)) := T.map e.toEmbedding
  have hiso : T ≃g T' := SimpleGraph.Iso.map e T
  have hT' : T'.IsTree := hiso.isTree_iff.mp hT
  have hpar_map : ∀ v : Fin (m + 1), hT'.rootParent j (e v) = e (hT.rootParent 0 v) := by
    let p' : Fin (m + 1) → Fin (m + 1) := fun w ↦ e (hT.rootParent 0 (e.symm w))
    have hp'0 : p' j = j := by
      have h0 : e.symm j = 0 := e.symm_apply_eq.mpr rfl
      simp [p', h0, e]
    have hp'_iter :
        ∀ k : ℕ, ∀ w : Fin (m + 1), p'^[k] w = e ((hT.rootParent 0)^[k] (e.symm w)) := by
      intro k
      induction k with
      | zero => intro w; simp
      | succ k ih =>
        intro w
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        simp [p']
    have hp'_reach : ∀ w : Fin (m + 1), ∃ k : ℕ, p'^[k] w = j := fun w ↦ by
      refine ⟨T.dist (e.symm w) 0, ?_⟩
      rw [hp'_iter, hT.iterate_rootParent_dist 0 (e.symm w)]
      rfl
    have hgr_eq : SimpleGraph.graphOfParentMap p' = T' := by
      have hT_eq : SimpleGraph.graphOfParentMap (hT.rootParent 0) = T :=
        congrArg Subtype.val ((SimpleGraph.rootedTreeEquivParentMap 0).left_inv ⟨T, hT⟩)
      ext x y
      rw [SimpleGraph.graphOfParentMap_adj, SimpleGraph.map_adj]
      constructor
      · rintro ⟨hxy, hpx | hpy⟩
        · refine ⟨e.symm x, e.symm y, ?_, e.apply_symm_apply x, e.apply_symm_apply y⟩
          rw [← hT_eq, SimpleGraph.graphOfParentMap_adj]
          exact ⟨fun h ↦ hxy (by rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, h]),
            Or.inl (e.injective (hpx.trans (e.apply_symm_apply y).symm))⟩
        · refine ⟨e.symm x, e.symm y, ?_, e.apply_symm_apply x, e.apply_symm_apply y⟩
          rw [← hT_eq, SimpleGraph.graphOfParentMap_adj]
          exact ⟨fun h ↦ hxy (by rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, h]),
            Or.inr (e.injective (hpy.trans (e.apply_symm_apply x).symm))⟩
      · rintro ⟨a, b, hab, rfl, rfl⟩
        rw [← hT_eq, SimpleGraph.graphOfParentMap_adj] at hab
        refine ⟨fun h ↦ hab.1 (e.injective h), ?_⟩
        rcases hab.2 with h1 | h2
        · exact Or.inl (by simp [p', h1])
        · exact Or.inr (by simp [p', h2])
    have hpar_eq : hT'.rootParent j = p' := by
      have h1 := rootParent_graphOfParentMap j p' hp'0 hp'_reach
      have hcongr : ∀ {G₁ G₂ : SimpleGraph (Fin (m + 1))} (h : G₁ = G₂)
          (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree), hG₁.rootParent j = hG₂.rootParent j := by
        rintro G₁ _ rfl _ _; rfl
      exact (hcongr hgr_eq.symm hT' _).trans h1
    intro v
    rw [hpar_eq]
    simp [p']
  have hdesc_iff : ∀ a b : Fin (m + 1),
      IsTreeDescendant hT' j (e a) (e b) ↔ IsTreeDescendant hT 0 a b := by
    have hiter : ∀ k : ℕ, ∀ b : Fin (m + 1),
        (hT'.rootParent j)^[k] (e b) = e ((hT.rootParent 0)^[k] b) := by
      intro k
      induction k with
      | zero => intro b; rfl
      | succ k ih =>
        intro b
        rw [Function.iterate_succ_apply', ih, hpar_map, Function.iterate_succ_apply']
    intro a b
    simp only [isTreeDescendant_def, hiter]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, e.injective hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, congrArg e hk⟩
  rw [surfaceInversionCount_eq_card_filter hT' j
      (fun q : Fin (m + 1) × Fin (m + 1) ↦ IsSurfaceInversion hT' j q.1 q.2) (fun _ ↦ Iff.rfl),
    surfaceInversionCount_eq_card_filter hT 0
      (fun q : Fin (m + 1) × Fin (m + 1) ↦ IsSurfaceInversion hT 0 q.1 q.2) (fun _ ↦ Iff.rfl)]
  refine Eq.symm <| Finset.card_bij (fun (q : Fin (m + 1) × Fin (m + 1)) _ ↦ (e q.1, e q.2))
    (fun q hq ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.ext (e.injective (congrArg Prod.fst h))
      (e.injective (congrArg Prod.snd h)))
    (fun q hq ↦ ?_)
  · have hq' := (Finset.mem_filter.mp hq).2
    rw [isSurfaceInversion_def] at hq'
    obtain ⟨h1, h2, hdesc, hlt⟩ := hq'
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq.mpr h1
    obtain ⟨b, hb⟩ := Fin.exists_succ_eq.mpr h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [isSurfaceInversion_def]
    refine ⟨fun h ↦ h1 (e.injective h), fun h ↦ h2 (e.injective h), (hdesc_iff q.1 q.2).mpr hdesc,
      ?_⟩
    rw [← ha, ← hb] at hlt ⊢
    exact (rootSwapEquiv_succ_lt_iff j b a).mpr (Fin.succ_lt_succ_iff.mp hlt)
  · have hq' := (Finset.mem_filter.mp hq).2
    rw [isSurfaceInversion_def] at hq'
    obtain ⟨h1, h2, hdesc, hlt⟩ := hq'
    refine ⟨(e.symm q.1, e.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Prod.ext (e.apply_symm_apply q.1) (e.apply_symm_apply q.2)⟩
    have h1' : e.symm q.1 ≠ 0 :=
      fun h ↦ h1 (e.symm.injective (h.trans (e.symm_apply_eq.mpr rfl).symm))
    have h2' : e.symm q.2 ≠ 0 :=
      fun h ↦ h2 (e.symm.injective (h.trans (e.symm_apply_eq.mpr rfl).symm))
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq.mpr h1'
    obtain ⟨b, hb⟩ := Fin.exists_succ_eq.mpr h2'
    rw [isSurfaceInversion_def]
    refine ⟨h1', h2', (hdesc_iff (e.symm q.1) (e.symm q.2)).mp
      (by simpa [e.apply_symm_apply] using hdesc), ?_⟩
    have hlt' : e b.succ < e a.succ := by
      rw [hb, ha, e.apply_symm_apply, e.apply_symm_apply]; exact hlt
    rw [← ha, ← hb]
    exact Fin.succ_lt_succ_iff.mpr ((rootSwapEquiv_succ_lt_iff j b a).mp hlt')

/-- **Theorem 3.12 (DFS-burning bijection)**: for `m ≥ 1`, `sphericalParkingFunctions (m + 1)` is
in bijection with uprooted trees `(T, r)` on `Fin (m + 1)`, via deleting the last `1`, running
Algorithm 1 (`dfsBurnEquiv`), and relabeling via `rootSwapEquiv`. -/
noncomputable def sphericalDfsUprootedEquiv {m : ℕ} (hm : 1 ≤ m) :
    sphericalParkingFunctions (m + 1) ≃
      {p : SimpleGraph (Fin (m + 1)) × Fin (m + 1) // IsUprootedTree p.1 p.2} := by
  let e1 := sphericalEquivLastOneParking hm
  let e2 : {q : Fin (m + 1) × parkingFunctions m //
        ∀ t : Fin m, q.1 < q.1.succAbove t → 0 < (q.2.1 t).1} ≃
      {p : SimpleGraph (Fin (m + 1)) × Fin (m + 1) // IsUprootedTree p.1 p.2} :=
    { toFun := fun ⟨⟨j, p⟩, hgt⟩ ↦
        let T₀ := dfsBurnEquiv m p
        let T : SimpleGraph (Fin (m + 1)) := T₀.1.map (rootSwapEquiv j).toEmbedding
        have hiso : T₀.1 ≃g T := SimpleGraph.Iso.map (rootSwapEquiv j) T₀.1
        have htree : T.IsTree := hiso.isTree_iff.mp T₀.2
        have hinv_eq : ∀ t : Fin m, dfsBurnInv T₀.1 T₀.2 t = (p.1 t).1 := fun t ↦ by
          rw [← dfsBurnEquiv_symm_apply_val T₀ t, (dfsBurnEquiv m).symm_apply_apply]
        have hup : IsUprootedTree T j := by
          rw [isUprootedTree_iff]
          refine ⟨htree, fun v hadj ↦ ?_⟩
          have hne : v ≠ j := hadj.ne.symm
          obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hne
          have hadj0 : T₀.1.Adj 0 t.succ := by
            rw [SimpleGraph.map_adj] at hadj
            rcases hadj with ⟨a, b, hab, ha, hb⟩
            have ha0 : a = 0 := (rootSwapEquiv j).injective ha
            have hb0 : b = t.succ := (rootSwapEquiv j).injective hb
            rwa [ha0, hb0] at hab
          exact ((dfsBurnInv_pos_above_iff_root_children_lt T₀.1 T₀.2 j).mp
            (fun s hs ↦ by rw [hinv_eq s]; exact hgt s hs)) t hadj0
        ⟨(T, j), hup⟩
      invFun := fun ⟨⟨T, j⟩, hup⟩ ↦
        let T₀ : SimpleGraph (Fin (m + 1)) := T.map (rootSwapEquiv j).symm.toEmbedding
        have hiso : T ≃g T₀ := SimpleGraph.Iso.map (rootSwapEquiv j).symm T
        have htree0 : T₀.IsTree := hiso.isTree_iff.mp hup.1
        let p := (dfsBurnEquiv m).symm ⟨T₀, htree0⟩
        ⟨(j, p), fun t hgt ↦ by
          change 0 < (((dfsBurnEquiv m).symm ⟨T₀, htree0⟩).1 t).1
          rw [dfsBurnEquiv_symm_apply_val]
          refine (dfsBurnInv_pos_above_iff_root_children_lt T₀ htree0 j).mpr
            (fun s hadj0 ↦ ?_) t hgt
          have hadjT : T.Adj j (j.succAbove s) := by
            rw [SimpleGraph.map_adj] at hadj0
            rcases hadj0 with ⟨a, b, hab, ha, hb⟩
            have ha' : a = j := (rootSwapEquiv j).symm.injective
              (ha.trans ((rootSwapEquiv j).symm_apply_eq.mpr rfl).symm)
            have hb' : b = j.succAbove s := (rootSwapEquiv j).symm.injective
              (hb.trans ((rootSwapEquiv j).symm_apply_eq.mpr rfl).symm)
            rwa [ha', hb'] at hab
          exact hup.2 _ hadjT⟩
      left_inv := fun ⟨⟨j, p⟩, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        refine Prod.ext rfl ?_
        dsimp only
        have hmap : ((dfsBurnEquiv m p).1.map (rootSwapEquiv j).toEmbedding).map
            (rootSwapEquiv j).symm.toEmbedding = (dfsBurnEquiv m p).1 := by
          ext u v; simp
        have hsub : ∀ h, (⟨((dfsBurnEquiv m p).1.map (rootSwapEquiv j).toEmbedding).map
            (rootSwapEquiv j).symm.toEmbedding, h⟩ :
            {T : SimpleGraph (Fin (m + 1)) // T.IsTree}) = dfsBurnEquiv m p :=
          fun _ ↦ Subtype.ext hmap
        rw [hsub, (dfsBurnEquiv m).symm_apply_apply]
      right_inv := fun ⟨⟨T, j⟩, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        refine Prod.ext ?_ rfl
        dsimp only
        have h1 : ∀ h, (dfsBurnEquiv m ((dfsBurnEquiv m).symm
            ⟨T.map (rootSwapEquiv j).symm.toEmbedding, h⟩)).1 =
            T.map (rootSwapEquiv j).symm.toEmbedding :=
          fun h ↦ congrArg Subtype.val ((dfsBurnEquiv m).apply_symm_apply ⟨_, h⟩)
        rw [h1]
        ext u v; simp }
  exact e1.trans e2

/-- `sphericalDfsUprootedEquiv` satisfies `sphericalDegree x + surfaceInversionCount T r =
C(m + 1, 2) + 1`. -/
theorem sphericalDfsUprootedEquiv_degree_add_inversions {m : ℕ} (hm : 1 ≤ m)
    (x : sphericalParkingFunctions (m + 1)) :
    sphericalDegree x.1 +
      surfaceInversionCount (sphericalDfsUprootedEquiv hm x).2.1
        (sphericalDfsUprootedEquiv hm x).1.2 =
      (m + 1).choose 2 + 1 := by
  rw [sphericalDegree_eq_sum_lastOneParking_add hm x]
  set q := sphericalEquivLastOneParking hm x
  have hinv := surfaceInversionCount_map_rootSwap q.1.1 (dfsBurnEquiv m q.1.2).2
  have hsurf_eq : surfaceInversionCount (sphericalDfsUprootedEquiv hm x).2.1
      (sphericalDfsUprootedEquiv hm x).1.2 =
      surfaceInversionCount (dfsBurnEquiv m q.1.2).2 0 := hinv
  rw [hsurf_eq]
  have hpyy := sum_add_surfaceInversionCount_dfsBurnEquiv q.1.2
  have hchoose : (m + 1).choose 2 = m.choose 2 + m := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  omega

/-- **Theorem 3.12**: for every `n ≥ 2` and every `d ≤ n.choose 2 + 1`,
the number `D(n, d)` of elements in `∂(stan_n^{n-2})` of degree `d` equals the number of uprooted
trees on `Fin n` with `n.choose 2 + 1 - d` surface inversions. -/
theorem card_sphericalParkingFunctions_degree_eq_surfaceInversions {n d : ℕ} (hn : 2 ≤ n)
    (hd : d ≤ n.choose 2 + 1) :
    ((sphericalParkingFunctions n).filter fun x ↦ sphericalDegree x = d).card =
      Nat.card {p : SimpleGraph (Fin n) × Fin n //
        ∃ h : IsUprootedTree p.1 p.2, surfaceInversionCount h.1 p.2 = n.choose 2 + 1 - d} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  let e : ↥((sphericalParkingFunctions (m + 1)).filter fun x ↦ sphericalDegree x = d) ≃
      {p : SimpleGraph (Fin (m + 1)) × Fin (m + 1) //
        ∃ h : IsUprootedTree p.1 p.2,
          surfaceInversionCount h.1 p.2 = (m + 1).choose 2 + 1 - d} :=
    { toFun := fun ⟨x, hx⟩ ↦
        have hx_mem : x ∈ sphericalParkingFunctions (m + 1) := (Finset.mem_filter.mp hx).1
        have hdeg : sphericalDegree x = d := (Finset.mem_filter.mp hx).2
        have hsum := sphericalDfsUprootedEquiv_degree_add_inversions hm ⟨x, hx_mem⟩
        ⟨(sphericalDfsUprootedEquiv hm ⟨x, hx_mem⟩).1,
          (sphericalDfsUprootedEquiv hm ⟨x, hx_mem⟩).2,
          by dsimp only at hsum; omega⟩
      invFun := fun ⟨p, hp⟩ ↦
        have hup : IsUprootedTree p.1 p.2 := hp.1
        have hinv : surfaceInversionCount hup.1 p.2 = (m + 1).choose 2 + 1 - d := hp.2
        let x := (sphericalDfsUprootedEquiv hm).symm ⟨p, hup⟩
        have hsum := sphericalDfsUprootedEquiv_degree_add_inversions hm x
        have heq := (sphericalDfsUprootedEquiv hm).apply_symm_apply ⟨p, hup⟩
        have hcongr : ∀ {q₁ q₂ : {p : SimpleGraph (Fin (m + 1)) × Fin (m + 1) //
            IsUprootedTree p.1 p.2}}, q₁ = q₂ →
            surfaceInversionCount q₁.2.1 q₁.1.2 = surfaceInversionCount q₂.2.1 q₂.1.2 := by
          rintro q₁ _ rfl; rfl
        have hinv_x : surfaceInversionCount (sphericalDfsUprootedEquiv hm x).2.1
            (sphericalDfsUprootedEquiv hm x).1.2 = (m + 1).choose 2 + 1 - d :=
          (hcongr heq).trans hinv
        ⟨x.1, Finset.mem_filter.mpr ⟨x.2, by omega⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by simp
      right_inv := fun ⟨p, hp⟩ ↦ Subtype.ext <| by simp }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Complementary parameterization of Theorem 3.12 (`k ≤ n.choose 2 + 1`): the number of spherical
parking functions of length `n` of degree `n.choose 2 + 1 - k` equals the number of uprooted trees
on `Fin n` with `k` surface inversions. -/
theorem card_sphericalParkingFunctions_degree_sub_eq_surfaceInversions {n k : ℕ} (hn : 2 ≤ n)
    (hk : k ≤ n.choose 2 + 1) :
    ((sphericalParkingFunctions n).filter fun x ↦ sphericalDegree x = n.choose 2 + 1 - k).card =
      Nat.card {p : SimpleGraph (Fin n) × Fin n //
        ∃ h : IsUprootedTree p.1 p.2, surfaceInversionCount h.1 p.2 = k} := by
  have h := card_sphericalParkingFunctions_degree_eq_surfaceInversions hn (d := n.choose 2 + 1 - k)
    (Nat.sub_le _ _)
  have hsub : n.choose 2 + 1 - (n.choose 2 + 1 - k) = k := Nat.sub_sub_self hk
  rwa [hsub] at h

end Theorem312

end Papers.arxiv_1806_04289
