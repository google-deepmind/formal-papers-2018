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

public import Papers.arxiv_1805_04966.ExteriorMajor
public import Papers.arxiv_1805_04966.PartitionBounds
public import Papers.arxiv_1805_04966.TreeBranches

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# $k$-Metric Dimension of Trees, Trivial Tree Upper Bound, and $O(n)$ Algorithm

This module re-exports the terminal-branch geometry and midpoint separation lemma from
`Papers.arxiv_1805_04966.TreeBranches`, proves the exact $k$-metric dimension formula
$\dim_k(T) = \sum_{w \in \mathcal{M}(T)} I_k(w)$ together with $\dim_k(T) < n$ and
$\mathrm{pd}_k(T) \le \dim_k(T) + 1$, and provides a verified $O(n)$ linear-time algorithm
computing $\dim_k(T)$ on finite non-path trees alongside explicit benchmarks (Figure 2 and
$K_{1,n}$).

## Main declarations

* `Papers.arxiv_1805_04966.treeTermWeight`, `treeTermWeight_eq_min`,
  `k_le_treeTermWeight`, `k_le_treeTermWeight_sub_one`
* `Papers.arxiv_1805_04966.kMetricDim_tree`, `kMetricDim_tree_lt_card`,
  `kPartitionDim_tree_le_kMetricDim_add_one`, `kPartitionDim_tree_le_sum_add_one`
* `Papers.arxiv_1805_04966.computableTreeKMetricDimWithSteps`, `computableTreeKMetricDim`,
  `computableTreeKMetricDimSteps`, `computableTreeKMetricDim_eq`,
  `computableTreeKMetricDimSteps_le`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.04966v2`, Section 4.1):
* Definition of $I_k(w)$ (`main.tex:383-391`): `treeTermWeight`.
* Theorem 25 (`main.tex:395-397`): `kMetricDim_tree`.
* Linear-time $O(n)$ computation of $\dim_k(T)$ (`main.tex:399`):
  `computableTreeKMetricDim`, `computableTreeKMetricDimSteps`, `computableTreeKMetricDim_eq`,
  `computableTreeKMetricDimSteps_le`.
* Equation (2) (`main.tex:399-403`): `kMetricDim_tree_lt_card`,
  `kPartitionDim_tree_le_kMetricDim_add_one`, `kPartitionDim_tree_le_sum_add_one`.
-/

@[expose] public section

namespace Papers.arxiv_1805_04966

open SimpleGraph

/-! ### 1. Weight $I_k(w)$, Tree $k$-Metric Dimension, and Trivial Upper Bound -/

section TreeMetricDim

variable {V : Type*}

/-- Branch-contribution weight `treeTermWeight T k w` ($I_k(w)$) of an exterior major vertex
`w` at parameter `k`. -/
noncomputable def treeTermWeight (T : SimpleGraph V) [T.LocallyFinite] (k : ℕ) (w : V) : ℕ :=
  if minTerminalDist T w ≤ k / 2 then
    (terminalDegree T w - 1) * (k - minTerminalDist T w) + minTerminalDist T w
  else (terminalDegree T w - 1) * ((k + 1) / 2) + k / 2

/-- Definitional expansion of `treeTermWeight`. -/
theorem treeTermWeight_def (T : SimpleGraph V) [T.LocallyFinite] (k : ℕ) (w : V) :
    treeTermWeight T k w =
      if minTerminalDist T w ≤ k / 2 then
        (terminalDegree T w - 1) * (k - minTerminalDist T w) + minTerminalDist T w
      else (terminalDegree T w - 1) * ((k + 1) / 2) + k / 2 := rfl

/-- Uniform min-expression for `treeTermWeight`:
`I_k(w) = (ter(w) - 1) * (k - min l(w) (k / 2)) + min l(w) (k / 2)`. -/
theorem treeTermWeight_eq_min (T : SimpleGraph V) [T.LocallyFinite] (k : ℕ) (w : V) :
    treeTermWeight T k w =
      (terminalDegree T w - 1) * (k - min (minTerminalDist T w) (k / 2)) +
        min (minTerminalDist T w) (k / 2) := by
  rw [treeTermWeight_def]
  split_ifs with h
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h), show k - k / 2 = (k + 1) / 2 by omega]

/-- For every exterior major vertex `w ∈ exteriorMajorSet T`, `k ≤ treeTermWeight T k w`. -/
theorem k_le_treeTermWeight {T : SimpleGraph V} [T.LocallyFinite] {k : ℕ} {w : V}
    (hw : w ∈ exteriorMajorSet T) : k ≤ treeTermWeight T k w := by
  rw [treeTermWeight_eq_min]
  have h2 : 2 ≤ terminalDegree T w := hw.2
  set m := min (minTerminalDist T w) (k / 2)
  have hm : m ≤ k := (min_le_right _ _).trans (Nat.div_le_self k 2)
  have hmul : 1 * (k - m) ≤ (terminalDegree T w - 1) * (k - m) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- When `3 ≤ terminalDegree T w` and `1 ≤ k`, `k ≤ treeTermWeight T k w - 1`. -/
theorem k_le_treeTermWeight_sub_one {T : SimpleGraph V} [T.LocallyFinite] {k : ℕ} {w : V}
    (hter : 3 ≤ terminalDegree T w) (hk1 : 1 ≤ k) : k ≤ treeTermWeight T k w - 1 := by
  rw [treeTermWeight_eq_min]
  set m := min (minTerminalDist T w) (k / 2)
  have hm_half : m ≤ k / 2 := min_le_right _ _
  have hmul : 2 * (k - m) ≤ (terminalDegree T w - 1) * (k - m) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private lemma card_treeBranchFinset_eq_dist {T : SimpleGraph V} (hT : T.IsTree) (w u : V) :
    (treeBranchFinset hT w u).card = T.dist w u := by
  rw [← Set.ncard_coe_finset, coe_treeBranchFinset, ncard_treeBranch_eq_dist]

private lemma treeTermWeight_le_sum_of_branch_cond [Finite V] {T : SimpleGraph V}
    [T.LocallyFinite] {k : ℕ} {w : V} (hw : w ∈ exteriorMajorSet T)
    (a : V → ℕ) (hle_dist : ∀ u ∈ terminalVertices T w, a u ≤ T.dist w u)
    (hpair : ∀ u₁ ∈ terminalVertices T w, ∀ u₂ ∈ terminalVertices T w, u₁ ≠ u₂ →
      k ≤ a u₁ + a u₂) :
    treeTermWeight T k w ≤ ∑ u ∈ (Set.toFinite (terminalVertices T w)).toFinset, a u := by
  have hter2 : 2 ≤ terminalDegree T w := hw.2
  have hter1 : 1 ≤ terminalDegree T w := by omega
  obtain ⟨u_short, hu_short_term, hu_short_dist⟩ :=
    exists_mem_terminalVertices_dist_eq_minTerminalDist hter1
  classical
  let U : Finset V := (Set.toFinite (terminalVertices T w)).toFinset
  have hU_coe : (U : Set V) = terminalVertices T w := Set.Finite.coe_toFinset _
  have hU_card : U.card = terminalDegree T w := by
    rw [terminalDegree_def, ← hU_coe, Set.ncard_coe_finset]
  have hU_ge2 : 2 ≤ U.card := by rw [hU_card]; exact hter2
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀, hu₀_min⟩ := Finset.exists_min_image U a hU_ne
  have hu_short_U : u_short ∈ U := (Set.Finite.mem_toFinset _).mpr hu_short_term
  have ha_le_l : a u₀ ≤ minTerminalDist T w := by
    have h1 := hu₀_min u_short hu_short_U
    have h2 := hle_dist u_short hu_short_term
    rw [SimpleGraph.dist_comm (G := T) (u := u_short) (v := w)] at hu_short_dist
    omega
  have ha_erase : ∀ u ∈ U.erase u₀, max (a u₀) (k - a u₀) ≤ a u := fun u hu ↦ by
    have hmem := Finset.mem_erase.mp hu
    have hmin := hu₀_min u hmem.2
    have hp := hpair u₀ ((Set.Finite.mem_toFinset _).mp hu₀)
      u ((Set.Finite.mem_toFinset _).mp hmem.2) hmem.1.symm
    omega
  have hsum_ge :
      a u₀ + (terminalDegree T w - 1) * max (a u₀) (k - a u₀) ≤ ∑ u ∈ U, a u := by
    have h1 : (U.erase u₀).card * max (a u₀) (k - a u₀) ≤ ∑ u ∈ U.erase u₀, a u := by
      simpa using Finset.sum_le_sum (fun u hu ↦ ha_erase u hu)
    have hcard_er : (U.erase u₀).card = terminalDegree T w - 1 := by
      rw [Finset.card_erase_of_mem hu₀, hU_card]
    rw [hcard_er] at h1
    rw [← Finset.add_sum_erase U a hu₀]
    omega
  refine le_trans ?_ hsum_ge
  rw [treeTermWeight_eq_min]
  set M := min (minTerminalDist T w) (k / 2)
  have hter : 1 ≤ terminalDegree T w - 1 := by omega
  by_cases haM : a u₀ ≤ M
  · have hM_half : M ≤ k / 2 := min_le_right _ _
    have hmul : (terminalDegree T w - 1) * (M - a u₀) ≥ M - a u₀ :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hkm : k - M + (M - a u₀) = k - a u₀ := by omega
    have hdist : (terminalDegree T w - 1) * (k - a u₀) =
        (terminalDegree T w - 1) * (k - M) + (terminalDegree T w - 1) * (M - a u₀) := by
      rw [← mul_add, hkm]
    have hmax : k - a u₀ ≤ max (a u₀) (k - a u₀) := le_max_right _ _
    have hmul2 : (terminalDegree T w - 1) * (k - a u₀) ≤
        (terminalDegree T w - 1) * max (a u₀) (k - a u₀) := Nat.mul_le_mul_left _ hmax
    omega
  · have hM_eq : M = k / 2 := by
      rcases min_cases (minTerminalDist T w) (k / 2) with ⟨h, _⟩ | ⟨h, _⟩
      · omega
      · exact h
    have hhalf_lt : k / 2 < a u₀ := by rw [← hM_eq]; omega
    have hkm_le : k - M ≤ a u₀ := by omega
    have hle_max : k - M ≤ max (a u₀) (k - a u₀) := hkm_le.trans (le_max_left _ _)
    have hmul2 : (terminalDegree T w - 1) * (k - M) ≤
        (terminalDegree T w - 1) * max (a u₀) (k - a u₀) := Nat.mul_le_mul_left _ hle_max
    omega

private lemma sum_treeTermWeight_le_card_of_isKMetricGenerator [Finite V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {k : ℕ} {S : Finset V}
    (hS : IsKMetricGenerator T k (S : Set V)) :
    ∑ w ∈ (Set.toFinite (exteriorMajorSet T)).toFinset, treeTermWeight T k w ≤ S.card := by
  classical
  let Mfin : Finset V := (Set.toFinite (exteriorMajorSet T)).toFinset
  let U (w : V) : Finset V := (Set.toFinite (terminalVertices T w)).toFinset
  let P (w u : V) : Finset V := S ∩ treeBranchFinset hT w u
  have hP_disj : ∀ {w₁ w₂ u₁ u₂}, u₁ ∈ U w₁ → u₂ ∈ U w₂ → (w₁ ≠ w₂ ∨ u₁ ≠ u₂) →
      Disjoint (P w₁ u₁) (P w₂ u₂) := fun {w₁ w₂ u₁ u₂} hu₁ hu₂ hne ↦ by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have h1 : z ∈ treeBranch hT w₁ u₁ := by
      rw [← mem_treeBranchFinset_iff hT]; exact (Finset.mem_inter.mp hz₁).2
    have h2 : z ∈ treeBranch hT w₂ u₂ := by
      rw [← mem_treeBranchFinset_iff hT]; exact (Finset.mem_inter.mp hz₂).2
    exact Set.disjoint_left.mp (disjoint_treeBranch hT ((Set.Finite.mem_toFinset _).mp hu₁)
      ((Set.Finite.mem_toFinset _).mp hu₂) hne) h1 h2
  have hw_le : ∀ w ∈ Mfin, treeTermWeight T k w ≤ ∑ u ∈ U w, (P w u).card := fun w hw ↦ by
    refine treeTermWeight_le_sum_of_branch_cond ((Set.Finite.mem_toFinset _).mp hw)
      (fun u ↦ (P w u).card) ?_ ?_
    · intro u _
      calc (P w u).card ≤ (treeBranchFinset hT w u).card :=
          Finset.card_le_card Finset.inter_subset_right
        _ = T.dist w u := card_treeBranchFinset_eq_dist hT w u
    · intro u₁ hu₁ u₂ hu₂ hu₁₂
      let x₁ := (hT.uniquePath w u₁).snd
      let x₂ := (hT.uniquePath w u₂).snd
      have hx₁_adj : T.Adj w x₁ :=
        (hT.uniquePath w u₁).adj_snd (Walk.not_nil_of_ne (ne_of_mem_terminalVertices hu₁).symm)
      have hx₂_adj : T.Adj w x₂ :=
        (hT.uniquePath w u₂).adj_snd (Walk.not_nil_of_ne (ne_of_mem_terminalVertices hu₂).symm)
      have hx₁_br : x₁ ∈ treeBranch hT w u₁ :=
        ⟨(hT.uniquePath w u₁).getVert_mem_support 1, hx₁_adj.ne.symm⟩
      have hx₂_br : x₂ ∈ treeBranch hT w u₂ :=
        ⟨(hT.uniquePath w u₂).getVert_mem_support 1, hx₂_adj.ne.symm⟩
      have hx₁₂ : x₁ ≠ x₂ := fun h ↦
        Set.disjoint_left.mp (disjoint_treeBranch hT hu₁ hu₂ (Or.inr hu₁₂)) hx₁_br (h ▸ hx₂_br)
      have hsub :
          (S : Set V) ∩ distinguishingSet T x₁ x₂ ⊆ ((P w u₁ ∪ P w u₂ : Finset V) : Set V) := by
        intro z ⟨hzS, hzD⟩
        by_contra hnot
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, P, Finset.mem_inter,
          mem_treeBranchFinset_iff, not_or, not_and] at hnot
        have hz₁ : z ∉ treeBranch hT w u₁ := hnot.1 hzS
        have hz₂ : z ∉ treeBranch hT w u₂ := hnot.2 hzS
        have hd₁ := dist_of_mem_treeBranch_of_notMem hT hu₁ hx₁_br hz₁
        have hd₂ := dist_of_mem_treeBranch_of_notMem hT hu₂ hx₂_br hz₂
        rw [dist_eq_one_iff_adj.mpr hx₁_adj.symm] at hd₁
        rw [dist_eq_one_iff_adj.mpr hx₂_adj.symm] at hd₂
        rw [mem_distinguishingSet_iff_dist hT.connected,
          SimpleGraph.dist_comm (G := T) (u := z) (v := x₁),
          SimpleGraph.dist_comm (G := T) (u := z) (v := x₂)] at hzD
        omega
      have hk_le := (isKMetricGenerator_iff_forall_le_ncard.mp hS) hx₁₂
      have hnc := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint
        (hP_disj ((Set.Finite.mem_toFinset _).mpr hu₁)
          ((Set.Finite.mem_toFinset _).mpr hu₂) (Or.inr hu₁₂))] at hnc
      exact hk_le.trans hnc
  have hsum_w : ∀ w : V, ∑ u ∈ U w, (P w u).card = ((U w).biUnion (P w)).card := fun w ↦
    (Finset.card_biUnion fun u₁ hu₁ u₂ hu₂ hu₁₂ ↦ hP_disj hu₁ hu₂ (Or.inr hu₁₂)).symm
  have hdisj_M : (Mfin : Set V).PairwiseDisjoint (fun w ↦ (U w).biUnion (P w)) := by
    intro w₁ _ w₂ _ hw₁₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨u₁, hu₁, hzu₁⟩ := Finset.mem_biUnion.mp hz₁
    obtain ⟨u₂, hu₂, hzu₂⟩ := Finset.mem_biUnion.mp hz₂
    exact Finset.disjoint_left.mp (hP_disj hu₁ hu₂ (Or.inl hw₁₂)) hzu₁ hzu₂
  calc ∑ w ∈ Mfin, treeTermWeight T k w
      ≤ ∑ w ∈ Mfin, ∑ u ∈ U w, (P w u).card := Finset.sum_le_sum hw_le
    _ = ∑ w ∈ Mfin, ((U w).biUnion (P w)).card := Finset.sum_congr rfl fun w _ ↦ hsum_w w
    _ = (Mfin.biUnion fun w ↦ (U w).biUnion (P w)).card := (Finset.card_biUnion hdisj_M).symm
    _ ≤ S.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun w _ ↦
        Finset.biUnion_subset.mpr fun u _ ↦ Finset.inter_subset_left)

private noncomputable def chooseMinTerminal (T : SimpleGraph V) [T.LocallyFinite] (w : V) : V := by
  classical
  exact if hw : 1 ≤ terminalDegree T w then
    Classical.choose (exists_mem_terminalVertices_dist_eq_minTerminalDist hw)
  else w

private lemma chooseMinTerminal_spec {T : SimpleGraph V} [T.LocallyFinite] {w : V}
    (hw : w ∈ exteriorMajorSet T) :
    chooseMinTerminal T w ∈ terminalVertices T w ∧
      T.dist w (chooseMinTerminal T w) = minTerminalDist T w := by
  have hter1 : 1 ≤ terminalDegree T w := by have := hw.2; omega
  classical
  simp only [chooseMinTerminal, hter1, ↓reduceDIte]
  have h := Classical.choose_spec
    (exists_mem_terminalVertices_dist_eq_minTerminalDist (G := T) (w := w) hter1)
  rwa [SimpleGraph.dist_comm (G := T) (u := w)]

private noncomputable def branchAllocCount (T : SimpleGraph V) [T.LocallyFinite] (k : ℕ)
    (w u : V) : ℕ := by
  classical
  exact if u = chooseMinTerminal T w then min (minTerminalDist T w) (k / 2)
  else k - min (minTerminalDist T w) (k / 2)

private noncomputable def branchAllocFinset {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (k : ℕ) (w u : V) : Finset V := by
  classical
  exact (Finset.Icc 1 (branchAllocCount T k w u)).image fun d ↦ (hT.uniquePath w u).getVert d

private lemma branchAllocCount_le_dist {T : SimpleGraph V} [T.LocallyFinite] {k : ℕ} {w u : V}
    (hw : w ∈ exteriorMajorSet T) (hu : u ∈ terminalVertices T w) (hk2 : k ≤ globalVarsigma T) :
    branchAllocCount T k w u ≤ T.dist w u := by
  have hu_min := chooseMinTerminal_spec hw
  classical
  dsimp only [branchAllocCount]
  split_ifs with h
  · rw [h, hu_min.2]
    exact min_le_left _ _
  · by_cases hl : minTerminalDist T w ≤ k / 2
    · rw [min_eq_left hl]
      have hvar := (globalVarsigma_le_localVarsigma hw).trans
        (localVarsigma_le_add_dist hu_min.1 hu (Ne.symm h))
      rw [SimpleGraph.dist_comm (G := T) (u := chooseMinTerminal T w) (v := w), hu_min.2] at hvar
      omega
    · rw [min_eq_right (le_of_not_ge hl)]
      have hle := minTerminalDist_le_dist hu
      rw [SimpleGraph.dist_comm (G := T) (u := u) (v := w)] at hle
      omega

private lemma branchAllocFinset_subset {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    {k : ℕ} {w u : V} (hw : w ∈ exteriorMajorSet T) (hu : u ∈ terminalVertices T w)
    (hk2 : k ≤ globalVarsigma T) {z : V} (hz : z ∈ branchAllocFinset hT k w u) :
    z ∈ treeBranch hT w u ∧ 1 ≤ T.dist w z ∧ T.dist w z ≤ branchAllocCount T k w u := by
  classical
  rw [branchAllocFinset, Finset.mem_image] at hz
  obtain ⟨d, hd, rfl⟩ := hz
  rw [Finset.mem_Icc] at hd
  have hdu := hd.2.trans (branchAllocCount_le_dist hw hu hk2)
  have hp_len : (hT.uniquePath w u).length = T.dist w u := hT.uniquePath_length_eq_dist w u
  have hdist := dist_uniquePath_getVert hT w u hdu
  have hne : (hT.uniquePath w u).getVert d ≠ w := by
    intro heq
    have h0 : (hT.uniquePath w u).getVert d = (hT.uniquePath w u).getVert 0 := by simpa using heq
    have := (hT.uniquePath_isPath w u).getVert_injOn (by omega : d ≤ (hT.uniquePath w u).length)
      (Nat.zero_le _) h0
    omega
  exact ⟨⟨(hT.uniquePath w u).getVert_mem_support d, hne⟩, by omega, by omega⟩

private lemma card_branchAllocFinset {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    {k : ℕ} {w u : V} (hw : w ∈ exteriorMajorSet T) (hu : u ∈ terminalVertices T w)
    (hk2 : k ≤ globalVarsigma T) :
    (branchAllocFinset hT k w u).card = branchAllocCount T k w u := by
  classical
  have hle := branchAllocCount_le_dist hw hu hk2
  have hp_len : (hT.uniquePath w u).length = T.dist w u := hT.uniquePath_length_eq_dist w u
  rw [branchAllocFinset, Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro a ha b hb heq
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    exact (hT.uniquePath_isPath w u).getVert_injOn
      (ha.2.trans (hle.trans_eq hp_len.symm)) (hb.2.trans (hle.trans_eq hp_len.symm)) heq

private lemma nat_dist_elim {a b : ℕ} :
    (a ≤ b ∧ Nat.dist a b = b - a) ∨ (b ≤ a ∧ Nat.dist a b = a - b) := by
  rcases le_total a b with h | h
  · exact Or.inl ⟨h, Nat.dist_eq_sub_of_le h⟩
  · exact Or.inr ⟨h, by rw [Nat.dist_comm]; exact Nat.dist_eq_sub_of_le h⟩

private lemma no_two_fail_in_weightSet {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    {w u z : V} (hu : u ∈ terminalVertices T w) (hz : z ∈ treeBranch hT w u) {x y : V}
    (hxy_w : T.dist w x ≠ T.dist w y) (heq_z : T.dist z x = T.dist z y) :
    (x ∈ treeBranch hT w u ∧ y ∈ treeBranch hT w u ∧ 2 * T.dist w z = T.dist w x + T.dist w y) ∨
      (x ∈ treeBranch hT w u ∧ y ∉ treeBranch hT w u ∧
        T.dist w y < T.dist w x ∧ 2 * T.dist w z + T.dist w y = T.dist w x) ∨
      (y ∈ treeBranch hT w u ∧ x ∉ treeBranch hT w u ∧
        T.dist w x < T.dist w y ∧ 2 * T.dist w z + T.dist w x = T.dist w y) := by
  have hzw : 1 ≤ T.dist w z := hT.connected.pos_dist_of_ne hz.2.symm
  by_cases hx : x ∈ treeBranch hT w u <;> by_cases hy : y ∈ treeBranch hT w u
  · refine Or.inl ⟨hx, hy, ?_⟩
    have h1 := dist_of_mem_treeBranch_both hT hz hx
    have h2 := dist_of_mem_treeBranch_both hT hz hy
    rcases nat_dist_elim (a := T.dist w z) (b := T.dist w x) with ⟨hlex, hzx⟩ | ⟨hlex, hzx⟩ <;>
      rcases nat_dist_elim (a := T.dist w z) (b := T.dist w y) with ⟨hley, hzy⟩ | ⟨hley, hzy⟩ <;>
      · rw [h1, h2, hzx, hzy] at heq_z; omega
  · refine Or.inr (Or.inl ⟨hx, hy, ?_⟩)
    have h1 := dist_of_mem_treeBranch_both hT hz hx
    have h2 := dist_of_mem_treeBranch_of_notMem hT hu hz hy
    rw [SimpleGraph.dist_comm (G := T) (u := z) (v := w)] at h2
    rcases nat_dist_elim (a := T.dist w z) (b := T.dist w x) with ⟨hlex, hzx⟩ | ⟨hlex, hzx⟩ <;>
      · rw [h1, h2, hzx] at heq_z; omega
  · refine Or.inr (Or.inr ⟨hy, hx, ?_⟩)
    have h1 := dist_of_mem_treeBranch_of_notMem hT hu hz hx
    have h2 := dist_of_mem_treeBranch_both hT hz hy
    rw [SimpleGraph.dist_comm (G := T) (u := z) (v := w)] at h1
    rcases nat_dist_elim (a := T.dist w z) (b := T.dist w y) with ⟨hley, hzy⟩ | ⟨hley, hzy⟩ <;>
      · rw [h1, h2, hzy] at heq_z; omega
  · exfalso
    have h1 := dist_of_mem_treeBranch_of_notMem hT hu hz hx
    have h2 := dist_of_mem_treeBranch_of_notMem hT hu hz hy
    omega

private lemma exists_other_exteriorMajor_of_ter_eq_two [Finite V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {w : V} (hw : w ∈ exteriorMajorSet T)
    (hter : terminalDegree T w < 3) : ∃ w' ∈ exteriorMajorSet T, w' ≠ w := by
  have hmaj : IsMajorVertex T w := hw.1
  classical
  have := Fintype.ofFinite V
  let U : Finset V := (Set.toFinite (terminalVertices T w)).toFinset
  have hU_card : U.card < 3 := by
    have hcoe : (U : Set V) = terminalVertices T w := Set.Finite.coe_toFinset _
    rwa [terminalDegree_def, ← hcoe, Set.ncard_coe_finset] at hter
  have hnb_card : 3 ≤ (T.neighborFinset w).card := by
    rw [card_neighborFinset_eq_degree]; exact hmaj
  let f : V → V := fun u ↦ (hT.uniquePath w u).snd
  have hf_lt : (U.image f).card < (T.neighborFinset w).card :=
    Finset.card_image_le.trans_lt (by omega)
  obtain ⟨c, hc_nb, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hf_lt
  have hc_child : hT.IsChild w w c :=
    ⟨(T.mem_neighborFinset w c).mp hc_nb, hT.isAncestor_root w c⟩
  have hmaj_c : ∃ m ∈ hT.sector w c, IsMajorVertex T m := by
    by_contra hno
    push Not at hno
    obtain ⟨u, hu_term, hu_sec, _⟩ := exists_terminal_in_child_sector hT hmaj hc_child hno
    have hu_U : u ∈ U := (Set.Finite.mem_toFinset _).mpr hu_term
    have hc_snd := (treeBranch_eq_sector_snd hT hu_term).1
    have h1 := (hT.mem_sector_ne_iff_existsUnique_child (o := w) (u := w) (v := u)).mp
      ⟨by simp, ne_of_mem_terminalVertices hu_term⟩
    have hce := ExistsUnique.unique h1 ⟨hc_snd, (hT.uniquePath w u).getVert_mem_support 1⟩
      ⟨hc_child, hu_sec⟩
    exact hc_not (Finset.mem_image.mpr ⟨u, hu_U, hce⟩)
  obtain ⟨w', hw'_ext, hw'_sec⟩ := exists_exteriorMajor_in_sector hT hmaj_c
  exact ⟨w', hw'_ext, fun h ↦ hT.notMem_sector_of_isChild hc_child (h ▸ hw'_sec)⟩

private lemma exists_kMetricGenerator_card_eq_sum_treeTermWeight [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hnp : ¬ Nonempty (T ≃g pathGraph (Fintype.card V)))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ globalVarsigma T) :
    ∃ W : Finset V, W.card = ∑ w ∈ (Set.toFinite (exteriorMajorSet T)).toFinset,
      treeTermWeight T k w ∧ IsKMetricGenerator T k (W : Set V) ∧
      ∀ z ∈ W, ∃ w ∈ exteriorMajorSet T, ∃ u ∈ terminalVertices T w, z ∈ treeBranch hT w u := by
  classical
  let Mfin : Finset V := (Set.toFinite (exteriorMajorSet T)).toFinset
  let U (w : V) : Finset V := (Set.toFinite (terminalVertices T w)).toFinset
  let Sw (w : V) : Finset V := (U w).biUnion fun u ↦ branchAllocFinset hT k w u
  let W : Finset V := Mfin.biUnion Sw
  have hB_disj : ∀ {w₁ w₂ u₁ u₂}, w₁ ∈ Mfin → w₂ ∈ Mfin → u₁ ∈ U w₁ → u₂ ∈ U w₂ →
      (w₁ ≠ w₂ ∨ u₁ ≠ u₂) →
      Disjoint (branchAllocFinset hT k w₁ u₁) (branchAllocFinset hT k w₂ u₂) :=
    fun hw₁ hw₂ hu₁ hu₂ hne ↦ by
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      have h1 := (branchAllocFinset_subset hT ((Set.Finite.mem_toFinset _).mp hw₁)
        ((Set.Finite.mem_toFinset _).mp hu₁) hk2 hz₁).1
      have h2 := (branchAllocFinset_subset hT ((Set.Finite.mem_toFinset _).mp hw₂)
        ((Set.Finite.mem_toFinset _).mp hu₂) hk2 hz₂).1
      exact Set.disjoint_left.mp (disjoint_treeBranch hT ((Set.Finite.mem_toFinset _).mp hu₁)
        ((Set.Finite.mem_toFinset _).mp hu₂) hne) h1 h2
  have hSw_card : ∀ w ∈ Mfin, (Sw w).card = treeTermWeight T k w := fun w hw ↦ by
    have hw_ext := (Set.Finite.mem_toFinset _).mp hw
    have hdisj : (U w : Set V).PairwiseDisjoint (branchAllocFinset hT k w) :=
      fun u₁ hu₁ u₂ hu₂ hu₁₂ ↦ hB_disj hw hw hu₁ hu₂ (Or.inr hu₁₂)
    rw [Finset.card_biUnion hdisj,
      Finset.sum_congr rfl fun u hu ↦
        card_branchAllocFinset hT hw_ext ((Set.Finite.mem_toFinset _).mp hu) hk2]
    have hmin_mem : chooseMinTerminal T w ∈ U w :=
      (Set.Finite.mem_toFinset _).mpr (chooseMinTerminal_spec hw_ext).1
    rw [← Finset.add_sum_erase (U w) (branchAllocCount T k w) hmin_mem]
    have h0 : branchAllocCount T k w (chooseMinTerminal T w) =
        min (minTerminalDist T w) (k / 2) := by simp [branchAllocCount]
    have h1 : ∀ u ∈ (U w).erase (chooseMinTerminal T w),
        branchAllocCount T k w u = k - min (minTerminalDist T w) (k / 2) := fun u hu ↦ by
      simp [branchAllocCount, (Finset.mem_erase.mp hu).1]
    have hU_card : (U w).card = terminalDegree T w := by
      have hcoe : (U w : Set V) = terminalVertices T w := Set.Finite.coe_toFinset _
      rw [terminalDegree_def, ← hcoe, Set.ncard_coe_finset]
    rw [h0, Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hmin_mem,
      hU_card, smul_eq_mul, treeTermWeight_eq_min, add_comm]
  have hW_card : W.card = ∑ w ∈ Mfin, treeTermWeight T k w := by
    have hdisj : (Mfin : Set V).PairwiseDisjoint Sw := fun w₁ hw₁ w₂ hw₂ hw₁₂ ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨u₁, hu₁, hzu₁⟩ := Finset.mem_biUnion.mp hz₁
      obtain ⟨u₂, hu₂, hzu₂⟩ := Finset.mem_biUnion.mp hz₂
      exact Finset.disjoint_left.mp (hB_disj hw₁ hw₂ hu₁ hu₂ (Or.inl hw₁₂)) hzu₁ hzu₂
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl hSw_card
  have hW_mem : ∀ z ∈ W, ∃ w ∈ exteriorMajorSet T, ∃ u ∈ terminalVertices T w,
      z ∈ treeBranch hT w u := fun z hz ↦ by
    obtain ⟨w, hw, hz_Sw⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨u, hu, hz_B⟩ := Finset.mem_biUnion.mp hz_Sw
    have hw_ext := (Set.Finite.mem_toFinset _).mp hw
    have hu_term := (Set.Finite.mem_toFinset _).mp hu
    exact ⟨w, hw_ext, u, hu_term, (branchAllocFinset_subset hT hw_ext hu_term hk2 hz_B).1⟩
  refine ⟨W, hW_card, ?_, hW_mem⟩
  rw [isKMetricGenerator_iff_forall_le_ncard]
  intro x y hxy
  have hfrom_Sw : ∀ {w : V}, w ∈ Mfin →
      k ≤ ((Sw w).filter fun z ↦ T.dist z x ≠ T.dist z y).card →
      k ≤ ((W : Set V) ∩ distinguishingSet T x y).ncard := fun {w} hw hle ↦ by
    have hsub : (((Sw w).filter fun z ↦ T.dist z x ≠ T.dist z y : Finset V) : Set V) ⊆
        (W : Set V) ∩ distinguishingSet T x y := by
      intro z hz
      rw [Finset.mem_coe, Finset.mem_filter] at hz
      exact ⟨Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨w, hw, hz.1⟩),
        (mem_distinguishingSet_iff_dist hT.connected).mpr hz.2⟩
    have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at hnc
    exact hle.trans hnc
  by_cases hex : ∃ w ∈ exteriorMajorSet T, T.dist w x ≠ T.dist w y
  · obtain ⟨w, hw_ext, hdw⟩ := hex
    have hw_M : w ∈ Mfin := (Set.Finite.mem_toFinset _).mpr hw_ext
    by_cases hgood : ∀ z ∈ Sw w, T.dist z x ≠ T.dist z y
    · apply hfrom_Sw hw_M
      rw [Finset.filter_true_of_mem hgood, hSw_card w hw_M]
      exact k_le_treeTermWeight hw_ext
    · push Not at hgood
      obtain ⟨z₀, hz₀_Sw, hz₀_eq⟩ := hgood
      obtain ⟨u₀, hu₀_U, hz₀_B⟩ := Finset.mem_biUnion.mp hz₀_Sw
      have hu₀_term := (Set.Finite.mem_toFinset _).mp hu₀_U
      have hz₀_br := (branchAllocFinset_subset hT hw_ext hu₀_term hk2 hz₀_B).1
      have huniq_bad : ∀ z ∈ Sw w, T.dist z x = T.dist z y → z = z₀ := by
        intro z hz_Sw hz_eq
        obtain ⟨u, hu_U, hz_B⟩ := Finset.mem_biUnion.mp hz_Sw
        have hu_term := (Set.Finite.mem_toFinset _).mp hu_U
        have hz_br := (branchAllocFinset_subset hT hw_ext hu_term hk2 hz_B).1
        have hinfo₀ := no_two_fail_in_weightSet hT hu₀_term hz₀_br hdw hz₀_eq
        have hinfo := no_two_fail_in_weightSet hT hu_term hz_br hdw hz_eq
        have hdisj_or : u = u₀ := by
          by_contra hu_ne
          have hdisj := disjoint_treeBranch hT hu_term hu₀_term (Or.inr hu_ne)
          rcases hinfo₀ with ⟨hx₀, hy₀, _⟩ | ⟨hx₀, _, hlt₀, _⟩ | ⟨hy₀, _, hlt₀, _⟩ <;>
            rcases hinfo with ⟨hx, hy, _⟩ | ⟨hx, _, hlt, _⟩ | ⟨hy, _, hlt, _⟩ <;>
            first
            | exact Set.disjoint_left.mp hdisj hx hx₀
            | exact Set.disjoint_left.mp hdisj hy hy₀
            | omega
        subst hdisj_or
        have hdeq : T.dist w z = T.dist w z₀ := by
          rcases hinfo₀ with ⟨hx₀, hy₀, hd₀⟩ | ⟨hx₀, hy₀, _, hd₀⟩ | ⟨hy₀, hx₀, _, hd₀⟩ <;>
            rcases hinfo with ⟨hx, hy, hd⟩ | ⟨hx, hy, _, hd⟩ | ⟨hy, hx, _, hd⟩ <;>
            first | omega | exact False.elim (hy₀ hy) | exact False.elim (hx₀ hx) |
              exact False.elim (hy hy₀) | exact False.elim (hx hx₀)
        have hzw_pos : 1 ≤ T.dist w z := hT.connected.pos_dist_of_ne hz_br.2.symm
        have hzu : T.dist w z ≤ T.dist w u := by
          rw [hdeq]
          exact (branchAllocFinset_subset hT hw_ext hu_term hk2 hz₀_B).2.2.trans
            (branchAllocCount_le_dist hw_ext hu_term hk2)
        exact (exists_unique_mem_treeBranch_dist_eq hT hzw_pos hzu).unique
          ⟨hz_br, rfl⟩ ⟨hz₀_br, hdeq.symm⟩
      by_cases hter3 : 3 ≤ terminalDegree T w
      · apply hfrom_Sw hw_M
        have hsub_er : (Sw w).erase z₀ ⊆ (Sw w).filter fun z ↦ T.dist z x ≠ T.dist z y := by
          intro z hz
          rw [Finset.mem_erase] at hz
          refine Finset.mem_filter.mpr ⟨hz.2, fun heq ↦ hz.1 (huniq_bad z hz.2 heq)⟩
        have hcard_er : treeTermWeight T k w - 1 ≤ ((Sw w).erase z₀).card := by
          rw [Finset.card_erase_of_mem hz₀_Sw, hSw_card w hw_M]
        exact (k_le_treeTermWeight_sub_one hter3 hk1).trans
          (hcard_er.trans (Finset.card_le_card hsub_er))
      · have hter_lt : terminalDegree T w < 3 := by omega
        obtain ⟨w', hw'_ext, hw'_ne⟩ := exists_other_exteriorMajor_of_ter_eq_two hT hw_ext hter_lt
        have hw'_M : w' ∈ Mfin := (Set.Finite.mem_toFinset _).mpr hw'_ext
        have hinfo₀ := no_two_fail_in_weightSet hT hu₀_term hz₀_br hdw hz₀_eq
        have hw'_not_u₀ : w' ∉ treeBranch hT w u₀ := fun hmem ↦ by
          obtain ⟨_, _, hnoint⟩ := (isTerminalOf_iff_no_internal_major_of_isTree hT).mp hu₀_term
          have hw'_supp : w' ∈ (hT.uniquePath u₀ w).support := by
            rw [← hT.uniquePath_reverse w u₀, Walk.support_reverse, List.mem_reverse]
            exact hmem.1
          exact hnoint w' hw'_supp hw'_ne hw'_ext.1
        have hdw' : T.dist w' x ≠ T.dist w' y := by
          rcases hinfo₀ with ⟨hx₀, hy₀, _⟩ | ⟨hx₀, _, hlt, _⟩ | ⟨hy₀, _, hlt, _⟩
          · have h1 := dist_of_mem_treeBranch_of_notMem hT hu₀_term hx₀ hw'_not_u₀
            have h2 := dist_of_mem_treeBranch_of_notMem hT hu₀_term hy₀ hw'_not_u₀
            rw [SimpleGraph.dist_comm (G := T) (u := x) (v := w'),
              SimpleGraph.dist_comm (G := T) (u := x) (v := w)] at h1
            rw [SimpleGraph.dist_comm (G := T) (u := y) (v := w'),
              SimpleGraph.dist_comm (G := T) (u := y) (v := w)] at h2
            omega
          · have h1 := dist_of_mem_treeBranch_of_notMem hT hu₀_term hx₀ hw'_not_u₀
            have htri : T.dist w' y ≤ T.dist w' w + T.dist w y := hT.connected.dist_triangle
            rw [SimpleGraph.dist_comm (G := T) (u := x) (v := w'),
              SimpleGraph.dist_comm (G := T) (u := x) (v := w),
              SimpleGraph.dist_comm (G := T) (u := w) (v := w')] at h1
            omega
          · have h2 := dist_of_mem_treeBranch_of_notMem hT hu₀_term hy₀ hw'_not_u₀
            have htri : T.dist w' x ≤ T.dist w' w + T.dist w x := hT.connected.dist_triangle
            rw [SimpleGraph.dist_comm (G := T) (u := y) (v := w'),
              SimpleGraph.dist_comm (G := T) (u := y) (v := w),
              SimpleGraph.dist_comm (G := T) (u := w) (v := w')] at h2
            omega
        have hgood' : ∀ z' ∈ Sw w', T.dist z' x ≠ T.dist z' y := by
          intro z' hz'_Sw hz'_eq
          obtain ⟨u', hu'_U, hz'_B⟩ := Finset.mem_biUnion.mp hz'_Sw
          have hu'_term := (Set.Finite.mem_toFinset _).mp hu'_U
          have hz'_br := (branchAllocFinset_subset hT hw'_ext hu'_term hk2 hz'_B).1
          have hinfo' := no_two_fail_in_weightSet hT hu'_term hz'_br hdw' hz'_eq
          have hdisj' := disjoint_treeBranch hT hu₀_term hu'_term (Or.inl hw'_ne.symm)
          rcases hinfo₀ with ⟨hx₀, hy₀, _⟩ | ⟨hx₀, _, hlt₀, _⟩ | ⟨hy₀, _, hlt₀, _⟩
          · rcases hinfo' with ⟨hx', _, _⟩ | ⟨hx', _, _, _⟩ | ⟨hy', _, _, _⟩
            · exact Set.disjoint_left.mp hdisj' hx₀ hx'
            · exact Set.disjoint_left.mp hdisj' hx₀ hx'
            · exact Set.disjoint_left.mp hdisj' hy₀ hy'
          · have h1 := dist_of_mem_treeBranch_of_notMem hT hu₀_term hx₀ hw'_not_u₀
            have htri : T.dist w' y ≤ T.dist w' w + T.dist w y := hT.connected.dist_triangle
            rw [SimpleGraph.dist_comm (G := T) (u := x) (v := w'),
              SimpleGraph.dist_comm (G := T) (u := x) (v := w),
              SimpleGraph.dist_comm (G := T) (u := w) (v := w')] at h1
            rcases hinfo' with ⟨hx', _, _⟩ | ⟨hx', _, hlt', _⟩ | ⟨hy', _, hlt', _⟩
            · exact Set.disjoint_left.mp hdisj' hx₀ hx'
            · exact Set.disjoint_left.mp hdisj' hx₀ hx'
            · omega
          · have h2 := dist_of_mem_treeBranch_of_notMem hT hu₀_term hy₀ hw'_not_u₀
            have htri : T.dist w' x ≤ T.dist w' w + T.dist w x := hT.connected.dist_triangle
            rw [SimpleGraph.dist_comm (G := T) (u := y) (v := w'),
              SimpleGraph.dist_comm (G := T) (u := y) (v := w),
              SimpleGraph.dist_comm (G := T) (u := w) (v := w')] at h2
            rcases hinfo' with ⟨_, hy', _⟩ | ⟨hx', _, hlt', _⟩ | ⟨hy', _, hlt', _⟩
            · exact Set.disjoint_left.mp hdisj' hy₀ hy'
            · omega
            · exact Set.disjoint_left.mp hdisj' hy₀ hy'
        apply hfrom_Sw hw'_M
        rw [Finset.filter_true_of_mem hgood', hSw_card w' hw'_M]
        exact k_le_treeTermWeight hw'_ext
  · push Not at hex
    obtain ⟨w, hw_ext, u₁, hu₁_term, u₂, hu₂_term, hu₁₂, hx_br, hy_br, hdw_eq⟩ :=
      exists_branch_pair_of_forall_dist_eq hT hnp hxy hex
    have hw_M : w ∈ Mfin := (Set.Finite.mem_toFinset _).mpr hw_ext
    have hu₁_U : u₁ ∈ U w := (Set.Finite.mem_toFinset _).mpr hu₁_term
    have hu₂_U : u₂ ∈ U w := (Set.Finite.mem_toFinset _).mpr hu₂_term
    let B₁ := branchAllocFinset hT k w u₁
    let B₂ := branchAllocFinset hT k w u₂
    have hB₁_dist : ∀ z ∈ B₁, z ∈ distinguishingSet T x y := fun z hz ↦ by
      have hz_sub := branchAllocFinset_subset hT hw_ext hu₁_term hk2 hz
      have hzx := dist_of_mem_treeBranch_both hT hz_sub.1 hx_br
      have hzy := dist_of_mem_treeBranch_of_notMem hT hu₁_term hz_sub.1
        (Set.disjoint_left.mp (disjoint_treeBranch hT hu₁_term hu₂_term (Or.inr hu₁₂)) · hy_br)
      have hxw_pos : 1 ≤ T.dist w x := hT.connected.pos_dist_of_ne hx_br.2.symm
      rw [mem_distinguishingSet_iff_dist hT.connected, hzx, hzy, Nat.dist,
        SimpleGraph.dist_comm (G := T) (u := z) (v := w)]
      omega
    have hB₂_dist : ∀ z ∈ B₂, z ∈ distinguishingSet T x y := fun z hz ↦ by
      have hz_sub := branchAllocFinset_subset hT hw_ext hu₂_term hk2 hz
      have hzy := dist_of_mem_treeBranch_both hT hz_sub.1 hy_br
      have hzx := dist_of_mem_treeBranch_of_notMem hT hu₂_term hz_sub.1
        (Set.disjoint_left.mp (disjoint_treeBranch hT hu₂_term hu₁_term (Or.inr hu₁₂.symm)) · hx_br)
      have hyw_pos : 1 ≤ T.dist w y := hT.connected.pos_dist_of_ne hy_br.2.symm
      rw [mem_distinguishingSet_iff_dist hT.connected, hzx, hzy, Nat.dist,
        SimpleGraph.dist_comm (G := T) (u := z) (v := w)]
      omega
    have hsub : ((B₁ ∪ B₂ : Finset V) : Set V) ⊆ (W : Set V) ∩ distinguishingSet T x y := by
      intro z hz
      rw [Finset.mem_coe, Finset.mem_union] at hz
      rcases hz with hz₁ | hz₂
      · exact ⟨Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨w, hw_M, Finset.mem_biUnion.mpr ⟨u₁, hu₁_U, hz₁⟩⟩), hB₁_dist z hz₁⟩
      · exact ⟨Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨w, hw_M, Finset.mem_biUnion.mpr ⟨u₂, hu₂_U, hz₂⟩⟩), hB₂_dist z hz₂⟩
    have hdisj₁₂ : Disjoint B₁ B₂ := hB_disj hw_M hw_M hu₁_U hu₂_U (Or.inr hu₁₂)
    have hcard_sum : k ≤ (B₁ ∪ B₂).card := by
      rw [Finset.card_union_of_disjoint hdisj₁₂,
        card_branchAllocFinset hT hw_ext hu₁_term hk2,
        card_branchAllocFinset hT hw_ext hu₂_term hk2]
      dsimp only [branchAllocCount]
      split_ifs with h1 h2 h2
      · exact False.elim (hu₁₂ (h1.trans h2.symm))
      · have : min (minTerminalDist T w) (k / 2) ≤ k :=
          (min_le_right _ _).trans (Nat.div_le_self k 2)
        omega
      · have : min (minTerminalDist T w) (k / 2) ≤ k :=
          (min_le_right _ _).trans (Nat.div_le_self k 2)
        omega
      · have : min (minTerminalDist T w) (k / 2) ≤ k / 2 := min_le_right _ _
        omega
    have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at hnc
    exact hcard_sum.trans hnc

/-- Exact $k$-metric dimension of a finite non-path tree `T`: for `1 ≤ k ≤ globalVarsigma T`,
`kMetricDim T k = ∑ w ∈ (Set.toFinite (exteriorMajorSet T)).toFinset, treeTermWeight T k w`. -/
theorem kMetricDim_tree [Fintype V] {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    (hnp : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ globalVarsigma T) :
    kMetricDim T k =
      ∑ w ∈ (Set.toFinite (exteriorMajorSet T)).toFinset, treeTermWeight T k w := by
  have hk_min : k ≤ minDistinguishingCard T :=
    hk2.trans_eq (minDistinguishingCard_eq_globalVarsigma_of_isTree hT hnp).symm
  refine le_antisymm ?_ ?_
  · obtain ⟨W, hWcard, hWgen, _⟩ :=
      exists_kMetricGenerator_card_eq_sum_treeTermWeight hT hnp hk1 hk2
    exact (kMetricDim_le_of_isKMetricGenerator hWgen).trans_eq hWcard
  · obtain ⟨S, hScard, hSgen⟩ := exists_finset_card_eq_kMetricDim hk_min
    exact (sum_treeTermWeight_le_card_of_isKMetricGenerator hT hSgen).trans_eq hScard

/-- For any finite non-path tree `T` of order `n` and `1 ≤ k ≤ globalVarsigma T`,
`kMetricDim T k < Fintype.card V`. -/
theorem kMetricDim_tree_lt_card [Fintype V] {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    (hnp : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ globalVarsigma T) : kMetricDim T k < Fintype.card V := by
  obtain ⟨W, hWcard, _, hWmem⟩ :=
    exists_kMetricGenerator_card_eq_sum_treeTermWeight hT hnp hk1 hk2
  obtain ⟨w₀, hw₀⟩ := nonempty_exteriorMajorSet_of_isTree hT hnp
  have hw₀_not : w₀ ∉ W := fun hmem ↦ by
    obtain ⟨w, _, u, hu, hz⟩ := hWmem w₀ hmem
    obtain ⟨_, _, hnoint⟩ := (isTerminalOf_iff_no_internal_major_of_isTree hT).mp hu
    have hsupp : w₀ ∈ (hT.uniquePath u w).support := by
      rw [← hT.uniquePath_reverse w u, Walk.support_reverse, List.mem_reverse]
      exact hz.1
    by_cases heq : w₀ = w
    · exact hz.2 heq
    · exact hnoint w₀ hsupp heq hw₀.1
  have hlt : W.card < Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card ⟨Finset.subset_univ W, fun hsub ↦ hw₀_not (hsub (Finset.mem_univ _))⟩
  rwa [kMetricDim_tree hT hnp hk1 hk2, ← hWcard]

/-- Trivial upper bound on the $k$-partition dimension of a finite non-path tree `T`: for
`1 ≤ k ≤ globalVarsigma T`, `kPartitionDim T k ≤ kMetricDim T k + 1`. -/
theorem kPartitionDim_tree_le_kMetricDim_add_one [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hnp : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ globalVarsigma T) :
    kPartitionDim T k ≤ kMetricDim T k + 1 := by
  have hk_min : k ≤ minDistinguishingCard T :=
    hk2.trans_eq (minDistinguishingCard_eq_globalVarsigma_of_isTree hT hnp).symm
  exact kPartitionDim_le_kMetricDim_add_one hk1 hk_min
    (Or.inr (kMetricDim_tree_lt_card hT hnp hk1 hk2))

/-- Explicit branch-weight upper bound on the $k$-partition dimension of a finite non-path tree
`T`: for `1 ≤ k ≤ globalVarsigma T`, `kPartitionDim T k ≤ ∑ w ∈ M(T), treeTermWeight T k w + 1`. -/
theorem kPartitionDim_tree_le_sum_add_one [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hnp : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ globalVarsigma T) :
    kPartitionDim T k ≤
      (∑ w ∈ (Set.toFinite (exteriorMajorSet T)).toFinset, treeTermWeight T k w) + 1 := by
  rw [← kMetricDim_tree hT hnp hk1 hk2]
  exact kPartitionDim_tree_le_kMetricDim_add_one hT hnp hk1 hk2

end TreeMetricDim

/-! ### 2. Linear-Time Computation of $\dim_k(T)$ on Finite Non-Path Trees -/

section ComputableTreeKMetricDim

/-- Inner loop walking from `prev` starting at `cur` along degree-`2` vertices until reaching a
major vertex (`3 ≤ (A.adj cur).length`), returning `(some (cur, len), steps)`, or a
non-degree-`2` dead end, returning `(none, steps)`. -/
def leafWalkLoop {n : ℕ} (A : AdjListGraph n) :
    ℕ → Fin n → Fin n → ℕ → ℕ → Option (Fin n × ℕ) × ℕ
  | 0, _, _, _, steps => (none, steps)
  | fuel + 1, prev, cur, len, steps =>
    match A.adj cur with
    | [a, b] =>
      let next := if a = prev then b else a
      leafWalkLoop A fuel cur next (len + 1) (steps + 1)
    | _ :: _ :: _ :: _ => (some (cur, len), steps + 1)
    | _ => (none, steps + 1)

/-- Starting from vertex `u`, if `u` is a leaf (`A.adj u = [cur]`), walks along degree-`2`
vertices to find its nearest major vertex and distance, returning `(some (w, d), steps)` or
`(none, steps)`. -/
def leafWalk {n : ℕ} (A : AdjListGraph n) (u : Fin n) : Option (Fin n × ℕ) × ℕ :=
  match A.adj u with
  | [cur] => leafWalkLoop A n u cur 1 1
  | _ => (none, 1)

/-- Inserts a terminal distance `d` into `(cnt, minDist)`, incrementing the terminal-degree
counter `cnt` and updating the minimum terminal distance `minDist`. -/
def insertTermDist (p : ℕ × Option ℕ) (d : ℕ) : ℕ × Option ℕ :=
  let minD := match p.2 with
    | none => d
    | some m => min m d
  (p.1 + 1, some minD)

/-- Single-pass accumulation over `us`, running `leafWalk A u` and updating the per-vertex
`(terminalDegree, minTerminalDist)` table `acc` and step counter. -/
def accumTermDist {n : ℕ} (A : AdjListGraph n) :
    List (Fin n) → (Fin n → ℕ × Option ℕ) → ℕ → (Fin n → ℕ × Option ℕ) × ℕ
  | [], acc, steps => (acc, steps)
  | u :: us, acc, steps =>
    let res := leafWalk A u
    let acc' := match res.1 with
      | some (w, d) => Function.update acc w (insertTermDist (acc w) d)
      | none => acc
    accumTermDist A us acc' (steps + res.2 + 1)

/-- Computes `treeTermWeight` from a table entry `(cnt, minDist)`, returning `0` unless `2 ≤ cnt`
and `minDist = some l`. -/
def treeWeightOfEntry (k : ℕ) : ℕ × Option ℕ → ℕ
  | (cnt, some l) =>
    if 2 ≤ cnt then
      (cnt - 1) * (k - min l (k / 2)) + min l (k / 2)
    else 0
  | _ => 0

/-- Single-pass summation over `ws` of `treeWeightOfEntry k (acc w)`. -/
def sumTreeWeightLoop {n : ℕ} (k : ℕ) (acc : Fin n → ℕ × Option ℕ) :
    List (Fin n) → ℕ → ℕ → ℕ × ℕ
  | [], total, steps => (total, steps)
  | w :: ws, total, steps =>
    sumTreeWeightLoop k acc ws (total + treeWeightOfEntry k (acc w)) (steps + 1)

/-- Linear-time computation returning `(dim_k, steps)` for an adjacency-list tree `A` and
parameter `k`. -/
def computableTreeKMetricDimWithSteps {n : ℕ} (A : AdjListGraph n) (k : ℕ) : ℕ × ℕ :=
  let (acc, s1) := accumTermDist A (List.finRange n) (fun _ ↦ (0, none)) 0
  let (total, s2) := sumTreeWeightLoop k acc (List.finRange n) 0 0
  (total, s1 + s2)

/-- Linear-time computable $k$-metric dimension on an adjacency-list tree `A`. -/
def computableTreeKMetricDim {n : ℕ} (A : AdjListGraph n) (k : ℕ) : ℕ :=
  (computableTreeKMetricDimWithSteps A k).1

/-- Definitional expansion of `computableTreeKMetricDim`. -/
theorem computableTreeKMetricDim_def {n : ℕ} (A : AdjListGraph n) (k : ℕ) :
    computableTreeKMetricDim A k = (computableTreeKMetricDimWithSteps A k).1 := rfl

/-- Total step count of `computableTreeKMetricDim A k`. -/
def computableTreeKMetricDimSteps {n : ℕ} (A : AdjListGraph n) (k : ℕ) : ℕ :=
  (computableTreeKMetricDimWithSteps A k).2

/-- Definitional expansion of `computableTreeKMetricDimSteps`. -/
theorem computableTreeKMetricDimSteps_def {n : ℕ} (A : AdjListGraph n) (k : ℕ) :
    computableTreeKMetricDimSteps A k = (computableTreeKMetricDimWithSteps A k).2 := rfl

private def leafWalkDartsLoop {n : ℕ} (A : AdjListGraph n) :
    ℕ → Fin n → Fin n → List (Fin n × Fin n)
  | 0, _, _ => []
  | fuel + 1, prev, cur =>
    match A.adj cur with
    | [a, b] =>
      let next := if a = prev then b else a
      (prev, cur) :: leafWalkDartsLoop A fuel cur next
    | _ => [(prev, cur)]

private def leafWalkDarts {n : ℕ} (A : AdjListGraph n) (u : Fin n) : List (Fin n × Fin n) :=
  match A.adj u with
  | [cur] => leafWalkDartsLoop A n u cur
  | _ => []

private lemma leafWalkLoop_steps_eq {n : ℕ} (A : AdjListGraph n) :
    ∀ (fuel : ℕ) (prev cur : Fin n) (len steps : ℕ),
      (leafWalkLoop A fuel prev cur len steps).2 =
        steps + (leafWalkDartsLoop A fuel prev cur).length
  | 0, _, _, _, _ => by simp [leafWalkLoop, leafWalkDartsLoop]
  | fuel + 1, prev, cur, len, steps => by
    simp only [leafWalkLoop, leafWalkDartsLoop]
    rcases A.adj cur with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp
    · simp
    · rw [leafWalkLoop_steps_eq A fuel cur (if a = prev then b else a) (len + 1) (steps + 1)]
      simp only [List.length_cons]
      omega
    · simp

private lemma leafWalk_steps_eq {n : ℕ} (A : AdjListGraph n) (u : Fin n) :
    (leafWalk A u).2 = 1 + (leafWalkDarts A u).length := by
  simp only [leafWalk, leafWalkDarts]
  rcases A.adj u with _ | ⟨a, _ | _⟩ <;> simp [leafWalkLoop_steps_eq]

private lemma accumTermDist_steps_eq {n : ℕ} (A : AdjListGraph n) :
    ∀ (us : List (Fin n)) (acc : Fin n → ℕ × Option ℕ) (steps : ℕ),
      (accumTermDist A us acc steps).2 = steps + (us.map fun u ↦ (leafWalk A u).2 + 1).sum
  | [], _, _ => by simp [accumTermDist]
  | u :: us, acc, steps => by
    simp only [accumTermDist, List.map_cons, List.sum_cons]
    rw [accumTermDist_steps_eq A us]
    omega

private lemma sumTreeWeightLoop_fst_eq {n : ℕ} (k : ℕ) (acc : Fin n → ℕ × Option ℕ) :
    ∀ (ws : List (Fin n)) (total steps : ℕ),
      (sumTreeWeightLoop k acc ws total steps).1 =
        total + (ws.map fun w ↦ treeWeightOfEntry k (acc w)).sum
  | [], _, _ => by simp [sumTreeWeightLoop]
  | w :: ws, total, steps => by
    simp only [sumTreeWeightLoop, List.map_cons, List.sum_cons]
    rw [sumTreeWeightLoop_fst_eq k acc ws]
    omega

private lemma sumTreeWeightLoop_steps_eq {n : ℕ} (k : ℕ) (acc : Fin n → ℕ × Option ℕ) :
    ∀ (ws : List (Fin n)) (total steps : ℕ),
      (sumTreeWeightLoop k acc ws total steps).2 = steps + ws.length
  | [], _, _ => by simp [sumTreeWeightLoop]
  | _ :: ws, total, steps => by
    simp only [sumTreeWeightLoop, List.length_cons]
    rw [sumTreeWeightLoop_steps_eq k acc ws]
    omega

private lemma degree_eq_length_adj_fin {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] (hA : A.Represents T) (v : Fin n) : T.degree v = (A.adj v).length := by
  classical
  convert (hA.length_adj_eq_degree v).symm

private def LeafWalkInv {n : ℕ} {T : SimpleGraph (Fin n)} [T.LocallyFinite] (hT : T.IsTree)
    (u prev cur : Fin n) : Prop :=
  T.degree u = 1 ∧ T.Adj prev cur ∧ T.dist u prev + 1 = T.dist u cur ∧
    ∀ z ∈ (hT.uniquePath u prev).support, z ≠ u → T.degree z = 2

private lemma leafWalkInv_init {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] (hT : T.IsTree) (hA : A.Represents T) {u cur : Fin n}
    (hadj : A.adj u = [cur]) : LeafWalkInv hT u u cur := by
  have hdeg : T.degree u = 1 := by rw [degree_eq_length_adj_fin hA, hadj]; rfl
  have huc : T.Adj u cur := (hA.mem_adj_iff u cur).mp (by simp [hadj])
  refine ⟨hdeg, huc, ?_, fun z hz hzu ↦ ?_⟩
  · rw [SimpleGraph.dist_self, dist_eq_one_iff_adj.mpr huc]
  · simp only [IsTree.uniquePath_self, Walk.support_nil, List.mem_singleton] at hz
    exact False.elim (hzu hz)

private lemma leafWalkInv_step {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] {hT : T.IsTree} (hA : A.Represents T) {u prev cur a b : Fin n}
    (hinv : LeafWalkInv hT u prev cur) (hadj_list : A.adj cur = [a, b]) :
    let next := if a = prev then b else a
    next ≠ prev ∧ T.Adj cur next ∧ LeafWalkInv hT u cur next := by
  rcases hinv with ⟨hu_deg, hpc, hdist, hint⟩
  have hnd := hA.nodup cur
  rw [hadj_list, List.nodup_cons, List.mem_singleton] at hnd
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
  have hdeg_cur : T.degree cur = 2 := by rw [degree_eq_length_adj_fin hA, hadj_list]; rfl
  have hconcat := hT.isAcyclic.path_concat (hT.uniquePath_isPath u prev)
    (hT.uniquePath_isPath u cur) hpc hchild_pc.isAncestor
  refine ⟨hnext_ne, hcn, hu_deg, hcn, hdist', fun z hz hzu ↦ ?_⟩
  rw [hconcat, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with hz1 | rfl <;> [exact hint z hz1 hzu; exact hdeg_cur]

private lemma leafWalkDartsLoop_spec {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] {hT : T.IsTree} (hA : A.Represents T) {u : Fin n} :
    ∀ (fuel : ℕ) (prev cur : Fin n), LeafWalkInv hT u prev cur →
      (∀ d ∈ leafWalkDartsLoop A fuel prev cur,
        LeafWalkInv hT u d.1 d.2 ∧ T.dist u cur ≤ T.dist u d.2) ∧
      (leafWalkDartsLoop A fuel prev cur).Nodup
  | 0, _, _, _ => ⟨fun _ h ↦ by simp [leafWalkDartsLoop] at h, by simp [leafWalkDartsLoop]⟩
  | fuel + 1, prev, cur, hinv => by
    simp only [leafWalkDartsLoop]
    rcases h : A.adj cur with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [hinv]
    · simp [hinv]
    · obtain ⟨_, _, hinv'⟩ := leafWalkInv_step hA hinv h
      obtain ⟨hmem, hnd⟩ :=
        leafWalkDartsLoop_spec hA fuel cur (if a = prev then b else a) hinv'
      have hnot : (prev, cur) ∉ leafWalkDartsLoop A fuel cur (if a = prev then b else a) := by
        intro hin
        have hd := (hmem (prev, cur) hin).2
        dsimp only at hd
        have := hinv'.2.2.1
        omega
      refine ⟨fun d hd ↦ ?_, List.nodup_cons.mpr ⟨hnot, hnd⟩⟩
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact ⟨hinv, le_rfl⟩
      · obtain ⟨hw, hle⟩ := hmem d hd'
        exact ⟨hw, by have := hinv'.2.2.1; omega⟩
    · simp [hinv]

private lemma leafWalkDarts_spec {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] (hT : T.IsTree) (hA : A.Represents T) (u : Fin n) :
    (∀ d ∈ leafWalkDarts A u, LeafWalkInv hT u d.1 d.2) ∧ (leafWalkDarts A u).Nodup := by
  simp only [leafWalkDarts]
  rcases hadj : A.adj u with _ | ⟨x, _ | _⟩
  · simp
  · have hs := leafWalkDartsLoop_spec hA n u x (leafWalkInv_init hT hA hadj)
    exact ⟨fun d hd ↦ (hs.1 d hd).1, hs.2⟩
  · simp

private lemma mem_support_ne_of_walk_not_mem_fin {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {u c : V} {p : T.Walk u c} (hp : p.IsPath) (hu_deg : T.degree u = 1)
    (hdeg_le : ∀ x ∈ p.support, x ≠ c → T.degree x ≤ 2) {a b : V} (r : T.Walk a b)
    (ha : a ∈ p.support) (hac : a ≠ c) (hc_not : c ∉ r.support) :
    b ∈ p.support ∧ b ≠ c := by
  induction r with
  | nil => exact ⟨ha, hac⟩
  | @cons x y _ hxy _ ih =>
    have hxc : x ≠ c := fun h ↦ hc_not (h ▸ Walk.start_mem_support _)
    have hyc : y ≠ c := fun h ↦ hc_not (by subst h; simp)
    exact ih (adj_mem_support_of_path_deg_le_two hp hu_deg hdeg_le ha hxc hxy) hyc
      fun h ↦ hc_not (by simp [h])

private lemma leafWalkDarts_inj {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] (hT : T.IsTree) (hA : A.Represents T) {u₁ u₂ p c : Fin n}
    (h₁ : (p, c) ∈ leafWalkDarts A u₁) (h₂ : (p, c) ∈ leafWalkDarts A u₂) : u₁ = u₂ := by
  have inv₁ := (leafWalkDarts_spec hT hA u₁).1 (p, c) h₁
  have inv₂ := (leafWalkDarts_spec hT hA u₂).1 (p, c) h₂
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
  obtain ⟨hu₂_in, hu₂_ne_c⟩ := mem_support_ne_of_walk_not_mem_fin (hT.uniquePath_isPath u₁ c)
    inv₁.1 hdeg_le₁ (hT.uniquePath u₂ p).reverse hc₁.isAncestor inv₁.2.1.ne hc_not_rev
  rw [hconcat₁, Walk.support_concat, List.mem_append, List.mem_singleton] at hu₂_in
  have hu₂_p := hu₂_in.resolve_right hu₂_ne_c
  by_contra hne
  have h2 := inv₁.2.2.2 u₂ hu₂_p (Ne.symm hne)
  have h1 := inv₂.1
  omega

private lemma sum_map_eq_sum_toFinset_fin {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ l : List α, l.Nodup → (l.map f).sum = ∑ a ∈ l.toFinset, f a
  | [], _ => by simp
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.mpr h.1), sum_map_eq_sum_toFinset_fin f l h.2]

/-- `computableTreeKMetricDimSteps A k` executes at most `6 * n` steps on any finite tree of
order `n`. -/
theorem computableTreeKMetricDimSteps_le {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    (hA : A.Represents T) (hT : T.IsTree) (k : ℕ) :
    computableTreeKMetricDimSteps A k ≤ 6 * n := by
  classical
  rw [computableTreeKMetricDimSteps_def, computableTreeKMetricDimWithSteps]
  dsimp only
  rw [accumTermDist_steps_eq, sumTreeWeightLoop_steps_eq]
  simp only [zero_add, List.length_finRange]
  have hwalk_sum : (∑ u : Fin n, (leafWalkDarts A u).length) ≤ 2 * (n - 1) := by
    let mkDart (v : Fin n) : Fin n ↪ Fin n × Fin n :=
      ⟨fun w ↦ (v, w), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
    let allDarts : Finset (Fin n × Fin n) :=
      Finset.univ.biUnion fun v : Fin n ↦ (T.neighborFinset v).map (mkDart v)
    have hall_card : allDarts.card = 2 * (n - 1) := by
      rw [Finset.card_biUnion (fun v₁ _ v₂ _ hv ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        simp only [Finset.mem_map, mkDart] at h₁ h₂
        obtain ⟨_, _, rfl⟩ := h₁
        obtain ⟨_, _, heq⟩ := h₂
        exact hv (Prod.ext_iff.mp heq).1.symm)]
      simp only [Finset.card_map, card_neighborFinset_eq_degree]
      rw [← hA.sum_adj_length_of_isTree hT]
      exact Finset.sum_congr rfl fun u _ ↦ (hA.length_adj_eq_degree u).symm
    have hsub : (Finset.univ.biUnion fun u : Fin n ↦ (leafWalkDarts A u).toFinset) ⊆ allDarts := by
      rintro ⟨p, c⟩ hd
      rw [Finset.mem_biUnion] at hd
      obtain ⟨u, _, hu⟩ := hd
      have hadj := ((leafWalkDarts_spec hT hA u).1 (p, c) (List.mem_toFinset.mp hu)).2.1
      rw [Finset.mem_biUnion]
      exact ⟨p, Finset.mem_univ p,
        Finset.mem_map.mpr ⟨c, (T.mem_neighborFinset p c).mpr hadj, rfl⟩⟩
    calc ∑ u : Fin n, (leafWalkDarts A u).length
        = ∑ u : Fin n, (leafWalkDarts A u).toFinset.card := Finset.sum_congr rfl fun u _ ↦
            (List.toFinset_card_of_nodup (leafWalkDarts_spec hT hA u).2).symm
      _ = (Finset.univ.biUnion fun u : Fin n ↦ (leafWalkDarts A u).toFinset).card :=
            (Finset.card_biUnion (fun u₁ _ u₂ _ hu ↦ Finset.disjoint_left.mpr fun d h₁ h₂ ↦
              hu (leafWalkDarts_inj hT hA (List.mem_toFinset.mp h₁)
                (List.mem_toFinset.mp h₂)))).symm
      _ ≤ allDarts.card := Finset.card_le_card hsub
      _ = 2 * (n - 1) := hall_card
  have hmap_sum : ((List.finRange n).map fun u ↦ (leafWalk A u).2 + 1).sum =
      2 * n + ∑ u : Fin n, (leafWalkDarts A u).length := by
    have h1 : (fun u ↦ (leafWalk A u).2 + 1) = fun u ↦ (leafWalkDarts A u).length + 2 := by
      ext u; rw [leafWalk_steps_eq]; omega
    rw [h1, sum_map_eq_sum_toFinset_fin _ _ (List.nodup_finRange n), List.toFinset_finRange,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  omega

private lemma leafWalkLoop_sound {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] {hT : T.IsTree} (hA : A.Represents T) {u : Fin n} :
    ∀ (fuel : ℕ) (prev cur : Fin n) (len steps : ℕ) {w : Fin n} {d : ℕ},
      LeafWalkInv hT u prev cur → len = T.dist u cur →
      (leafWalkLoop A fuel prev cur len steps).1 = some (w, d) →
      u ∈ terminalVertices T w ∧ d = T.dist u w
  | 0, _, _, _, _, _, _, _, _, h => by simp [leafWalkLoop] at h
  | fuel + 1, prev, cur, len, steps, w, d, hinv, hlen, hres => by
    simp only [leafWalkLoop] at hres
    rcases hadj : A.adj cur with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> rw [hadj] at hres
    · simp at hres
    · simp at hres
    · obtain ⟨_, _, hinv'⟩ := leafWalkInv_step hA hinv hadj
      exact leafWalkLoop_sound hA fuel cur (if a = prev then b else a) (len + 1) (steps + 1)
        hinv' (by have := hinv'.2.2.1; omega) hres
    · simp only [Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨hcur, hd⟩ := hres
      subst hcur hd
      refine ⟨?_, hlen⟩
      rw [mem_terminalVertices_iff, isTerminalOf_iff_no_internal_major_of_isTree hT]
      have hmaj_w : IsMajorVertex T cur := by
        rw [isMajorVertex_def, degree_eq_length_adj_fin hA, hadj]; simp
      have hchild : hT.IsChild u prev cur :=
        hT.isChild_iff_adj_and_dist_eq.mpr ⟨hinv.2.1, hinv.2.2.1.symm⟩
      have hconcat := hT.isAcyclic.path_concat (hT.uniquePath_isPath u prev)
        (hT.uniquePath_isPath u cur) hinv.2.1 hchild.isAncestor
      refine ⟨hinv.1, hmaj_w, fun z hz hzw ↦ ?_⟩
      rw [hconcat, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      have hzp := hz.resolve_right hzw
      rw [isMajorVertex_def]
      by_cases hzu : z = u
      · rw [hzu, hinv.1]; omega
      · rw [hinv.2.2.2 z hzp hzu]; omega

private lemma leafWalkLoop_some_of_not_iso {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] {hT : T.IsTree} (hA : A.Represents T)
    (hnp : ¬ Nonempty (T ≃g pathGraph n)) {u : Fin n} :
    ∀ (fuel : ℕ) (prev cur : Fin n) (len steps : ℕ),
      LeafWalkInv hT u prev cur → len = T.dist u cur → n ≤ fuel + len →
      ∃ w d, (leafWalkLoop A fuel prev cur len steps).1 = some (w, d)
  | 0, prev, cur, len, _, _, hlen, hfuel => by
    have hlt := (hT.uniquePath_isPath u cur).length_lt
    rw [hT.uniquePath_length_eq_dist, Fintype.card_fin] at hlt
    omega
  | fuel + 1, prev, cur, len, steps, hinv, hlen, hfuel => by
    simp only [leafWalkLoop]
    rcases hadj : A.adj cur with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · exfalso
      have := (hA.mem_adj_iff cur prev).mpr hinv.2.1.symm
      simp [hadj] at this
    · exfalso
      have hdeg_cur : T.degree cur = 1 := by rw [degree_eq_length_adj_fin hA, hadj]; rfl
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
        · subst hzc
          obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_cur
          rw [huniq x hzx, ← huniq prev hinv.2.1.symm]
          exact hchild.isAncestor
        · exact adj_mem_support_of_path_deg_le_two (hT.uniquePath_isPath u cur) hinv.1
            (fun y hy _ ↦ hdeg_le y hy) hz hzc hzx
      have hall : ∀ v : Fin n, v ∈ (hT.uniquePath u cur).support := fun v ↦ by
        by_contra hv
        obtain ⟨d, -, ha, hb⟩ := ((hT.connected u v).some).exists_boundary_dart
          {y | y ∈ (hT.uniquePath u cur).support} (hT.uniquePath u cur).start_mem_support hv
        exact hb (hclosed d.fst ha d.snd d.adj)
      have hiso := hT.nonempty_iso_pathGraph_of_degree_le_two (fun v ↦ hdeg_le v (hall v))
      rw [Fintype.card_fin] at hiso
      exact hnp hiso
    · obtain ⟨_, _, hinv'⟩ := leafWalkInv_step hA hinv hadj
      exact leafWalkLoop_some_of_not_iso hA hnp fuel cur (if a = prev then b else a)
        (len + 1) (steps + 1) hinv' (by have := hinv'.2.2.1; omega) (by omega)
    · exact ⟨cur, len, rfl⟩

private lemma leafWalk_eq_some_iff {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] (hT : T.IsTree) (hA : A.Represents T)
    (hnp : ¬ Nonempty (T ≃g pathGraph n)) (u w : Fin n) (d : ℕ) :
    (leafWalk A u).1 = some (w, d) ↔ u ∈ terminalVertices T w ∧ d = T.dist u w := by
  constructor
  · intro h
    simp only [leafWalk] at h
    rcases hadj : A.adj u with _ | ⟨cur, _ | _⟩ <;> rw [hadj] at h
    · simp at h
    · exact leafWalkLoop_sound hA n u cur 1 1 (leafWalkInv_init hT hA hadj)
        (dist_eq_one_iff_adj.mpr ((hA.mem_adj_iff u cur).mp (by simp [hadj]))).symm h
    · simp at h
  · rintro ⟨hu, rfl⟩
    have hdeg1 : (A.adj u).length = 1 := by
      rw [← degree_eq_length_adj_fin hA]
      exact (mem_terminalVertices_iff.mp hu).1
    rcases hadj : A.adj u with _ | ⟨cur, _ | _⟩
    · simp [hadj] at hdeg1
    · have hinv := leafWalkInv_init hT hA hadj
      have hdist1 : 1 = T.dist u cur := (dist_eq_one_iff_adj.mpr hinv.2.1).symm
      obtain ⟨w', d', hw'⟩ := leafWalkLoop_some_of_not_iso hA hnp n u cur 1 1 hinv hdist1
        (by omega)
      have hres : (leafWalk A u).1 = some (w', d') := by simp [leafWalk, hadj, hw']
      obtain ⟨hu', rfl⟩ := leafWalkLoop_sound hA n u cur 1 1 hinv hdist1 hw'
      rwa [← (mem_terminalVertices_iff.mp hu').unique_major (mem_terminalVertices_iff.mp hu)]
    · simp [hadj] at hdeg1

private lemma foldl_insertTermDist_spec (L : List ℕ) :
    (L.foldl insertTermDist (0, none)).1 = L.length ∧
      ((L = [] ∧ (L.foldl insertTermDist (0, none)).2 = none) ∨
        ∃ m, (L.foldl insertTermDist (0, none)).2 = some m ∧ m ∈ L ∧ ∀ x ∈ L, m ≤ x) := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton xs d ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set p := xs.foldl insertTermDist (0, none)
    rcases ih with ⟨hlen, ⟨rfl, hp2⟩ | ⟨m, hp2, hm_mem, hm_le⟩⟩
    · refine ⟨by simp [insertTermDist, hlen], Or.inr ⟨d, ?_, by simp, fun x hx ↦ ?_⟩⟩
      · simp [insertTermDist, hp2]
      · simp only [List.nil_append, List.mem_singleton] at hx
        exact hx ▸ le_rfl
    · refine ⟨by simp [insertTermDist, hlen], Or.inr ⟨min m d, ?_, ?_, fun x hx ↦ ?_⟩⟩
      · simp [insertTermDist, hp2]
      · rcases min_cases m d with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin]; exact List.mem_append_left [d] hm_mem
        · rw [hmin]; exact List.mem_append_right xs (by simp)
      · rcases List.mem_append.mp hx with hxs | hd
        · exact (min_le_left _ _).trans (hm_le x hxs)
        · rw [List.mem_singleton.mp hd]; exact min_le_right _ _

private lemma accumTermDist_fst_apply {n : ℕ} (A : AdjListGraph n) :
    ∀ (us : List (Fin n)) (acc : Fin n → ℕ × Option ℕ) (steps : ℕ) (w : Fin n),
      (accumTermDist A us acc steps).1 w =
        (us.filterMap fun u ↦ match (leafWalk A u).1 with
          | some (w', d) => if w' = w then some d else none
          | none => none).foldl insertTermDist (acc w)
  | [], _, _, _ => by simp [accumTermDist]
  | u :: us, acc, steps, w => by
    simp only [accumTermDist, List.filterMap_cons]
    cases hw : (leafWalk A u).1 with
    | none => simp [accumTermDist_fst_apply A us]
    | some p =>
      rcases p with ⟨w', d⟩
      by_cases hww : w' = w
      · subst hww; simp [accumTermDist_fst_apply A us, Function.update_self]
      · simp [accumTermDist_fst_apply A us, Function.update_of_ne (Ne.symm hww), hww]

/-- On any finite non-path tree `T` represented by `A` and `1 ≤ k ≤ globalVarsigma T`,
`computableTreeKMetricDim A k = kMetricDim T k`. -/
theorem computableTreeKMetricDim_eq {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    [T.LocallyFinite] (hA : A.Represents T) (hT : T.IsTree)
    (hnp : ¬ Nonempty (T ≃g pathGraph n)) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ globalVarsigma T) :
    computableTreeKMetricDim A k = kMetricDim T k := by
  classical
  rw [computableTreeKMetricDim_def, computableTreeKMetricDimWithSteps]
  dsimp only
  rw [sumTreeWeightLoop_fst_eq, zero_add, sum_map_eq_sum_toFinset_fin _ _ (List.nodup_finRange n),
    List.toFinset_finRange]
  let acc := (accumTermDist A (List.finRange n) (fun _ ↦ (0, none)) 0).1
  let Mfin : Finset (Fin n) := (Set.toFinite (exteriorMajorSet T)).toFinset
  have hentry : ∀ w : Fin n,
      treeWeightOfEntry k (acc w) = if w ∈ Mfin then treeTermWeight T k w else 0 := by
    intro w
    let U : List (Fin n) := (List.finRange n).filter fun u ↦ decide (u ∈ terminalVertices T w)
    have hU_nd : U.Nodup := (List.nodup_finRange n).filter _
    have hU_mem : ∀ u, u ∈ U ↔ u ∈ terminalVertices T w := fun u ↦ by simp [U]
    have hU_card : U.length = terminalDegree T w := by
      have hcoe : (U.toFinset : Set (Fin n)) = terminalVertices T w := by ext u; simp [hU_mem]
      rw [terminalDegree_def, ← List.toFinset_card_of_nodup hU_nd, ← Set.ncard_coe_finset, hcoe]
    have hfilt : ∀ us : List (Fin n),
        (us.filterMap fun u ↦ match (leafWalk A u).1 with
          | some (w', d) => if w' = w then some d else none
          | none => none) =
        (us.filter fun u ↦ decide (u ∈ terminalVertices T w)).map (fun u ↦ T.dist u w) := by
      intro us
      induction us with
      | nil => simp
      | cons u us ih =>
        simp only [List.filterMap_cons, List.filter_cons, ih]
        by_cases hu : u ∈ terminalVertices T w
        · rw [(leafWalk_eq_some_iff hT hA hnp u w (T.dist u w)).mpr ⟨hu, rfl⟩]; simp [hu]
        · cases hres : (leafWalk A u).1 with
          | none => simp [hu]
          | some p =>
            rcases p with ⟨w', d⟩
            have hne : w' ≠ w := fun h ↦
              hu ((leafWalk_eq_some_iff hT hA hnp u w d).mp (h ▸ hres)).1
            simp [hu, hne]
    have hacc_eq : acc w = (U.map fun u ↦ T.dist u w).foldl insertTermDist (0, none) := by
      simp only [acc, accumTermDist_fst_apply]; rw [hfilt]
    obtain ⟨hlen, hinv⟩ := foldl_insertTermDist_spec (U.map fun u ↦ T.dist u w)
    rw [← hacc_eq] at hlen hinv
    rw [List.length_map, hU_card] at hlen
    by_cases hwM : w ∈ Mfin
    · have hw_ext : w ∈ exteriorMajorSet T := (Set.Finite.mem_toFinset _).mp hwM
      have hter2 : 2 ≤ terminalDegree T w := hw_ext.2
      have hne_list : (U.map fun u ↦ T.dist u w) ≠ [] :=
        List.ne_nil_of_length_pos (by rw [List.length_map, hU_card]; omega)
      rcases hinv with ⟨hnil, _⟩ | ⟨m, hm2, hm_mem, hm_le⟩
      · exact False.elim (hne_list hnil)
      · have hm_eq : m = minTerminalDist T w := by
          obtain ⟨u, huU, hdist⟩ := List.mem_map.mp hm_mem
          have h1 : minTerminalDist T w ≤ m :=
            hdist ▸ minTerminalDist_le_dist ((hU_mem u).mp huU)
          obtain ⟨v, hv, hdv⟩ :=
            exists_mem_terminalVertices_dist_eq_minTerminalDist (by omega : 1 ≤ terminalDegree T w)
          have h2 : m ≤ minTerminalDist T w :=
            hdv ▸ hm_le (T.dist v w) (List.mem_map.mpr ⟨v, (hU_mem v).mpr hv, rfl⟩)
          exact le_antisymm h2 h1
        have hpair : acc w = ((acc w).1, (acc w).2) := rfl
        rw [hpair, hm2, treeWeightOfEntry, hlen, hm_eq]
        simp only [hwM, ite_true, treeTermWeight_eq_min, hter2]
    · have hlt2 : terminalDegree T w < 2 := by
        by_contra! hle2
        obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil U
          (List.ne_nil_of_length_pos (by rw [hU_card]; omega))
        exact hwM ((Set.Finite.mem_toFinset _).mpr
          ⟨(mem_terminalVertices_iff.mp ((hU_mem u₀).mp hu₀)).2.1, hle2⟩)
      have hpair : acc w = ((acc w).1, (acc w).2) := rfl
      rw [hpair]
      simp only [hwM, ite_false]
      cases h2 : (acc w).2 with
      | none => simp [treeWeightOfEntry]
      | some m => simp [treeWeightOfEntry, hlen]; omega
  rw [Finset.sum_congr rfl fun w _ ↦ hentry w, Finset.sum_ite_mem, Finset.univ_inter]
  have hnp' : ¬ Nonempty (T ≃g pathGraph (Fintype.card (Fin n))) := by rwa [Fintype.card_fin]
  exact (kMetricDim_tree hT hnp' hk1 hk2).symm

end ComputableTreeKMetricDim

end Papers.arxiv_1805_04966
