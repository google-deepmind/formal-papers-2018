module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. Goodrich, Timothy Johnson, "Low
   Ply Drawings of Trees and 2-Trees", arXiv:1808.03139, https://arxiv.org/abs/1808.03139.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log

/-!
# Heavy-Path Decomposition of Finite Rooted Trees

This module formalizes the Sleator–Tarjan heavy-path decomposition used in Section 3 of
Goodrich and Johnson, *Low Ply Drawings of Trees and 2-Trees* (`arXiv:1808.03139`,
`main.tex:230-265`):

- `subtreeSize`, `heavyChild`, `IsHeavyEdge`, `IsLightEdge`: subtree cardinalities and heavy/light
  child classification on any finite rooted tree `(T, r)`.
- `lightDepth`, `pow_lightDepth_mul_subtreeSize_le`, `lightDepth_le_log`: the logarithmic height
  bound `lightDepth v ≤ Nat.log 2 |V|`.
- `pathHead`, `heavyPathFinset`, `heavyPathLen`, `heavyPathVert`, `pathIndex`: linear indexing of
  every heavy path from its head to a leaf.
- `lightChildren`, `anchoredWeight`, `sum_anchoredWeight_heavyPath`: total anchored-subtree weight
  summing along each heavy path to `subtreeSize` of its head.
- `exists_light_branch`: structural branching lemma locating the first light edge below any
  ancestor on a different heavy path.
-/

public section

namespace Papers.arxiv_1808_03139

open SimpleGraph

variable {V : Type*} [Fintype V]

/-- The finite set of vertices in the subtree rooted at `v` in `(T, r)`. -/
noncomputable def subtreeFinset {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w ↦ hT.IsAncestor r v w)

/-- The number of vertices in the subtree rooted at `v` in `(T, r)`. -/
noncomputable def subtreeSize {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : ℕ :=
  (subtreeFinset hT r v).card

/-- The finite set of children of `v` in `(T, r)`. -/
noncomputable def hpChildren {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun c ↦ hT.IsChild r v c)

/-- Membership characterization for `subtreeFinset`. -/
theorem mem_subtreeFinset_iff {T : SimpleGraph V} (hT : T.IsTree) {r v w : V} :
    w ∈ subtreeFinset hT r v ↔ hT.IsAncestor r v w := by
  classical
  simp [subtreeFinset]

/-- Membership characterization for `hpChildren`. -/
theorem mem_hpChildren_iff {T : SimpleGraph V} (hT : T.IsTree) {r v c : V} :
    c ∈ hpChildren hT r v ↔ hT.IsChild r v c := by
  classical
  simp [hpChildren]

/-- Every subtree contains at least its root vertex. -/
theorem one_le_subtreeSize {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    1 ≤ subtreeSize hT r v := by
  unfold subtreeSize
  exact Finset.card_pos.mpr ⟨v, (mem_subtreeFinset_iff hT).mpr (hT.isAncestor_refl r v)⟩

/-- The subtree rooted at `r` has size `Fintype.card V`. -/
theorem subtreeSize_root {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    subtreeSize hT r r = Fintype.card V := by
  unfold subtreeSize
  have heq : subtreeFinset hT r r = Finset.univ := by
    ext w
    simp [mem_subtreeFinset_iff]
  rw [heq, Finset.card_univ]

/-- Subtree cardinality is monotone along ancestry. -/
theorem subtreeSize_le_of_isAncestor {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (hanc : hT.IsAncestor r u v) :
    subtreeSize hT r v ≤ subtreeSize hT r u := by
  unfold subtreeSize
  refine Finset.card_le_card fun z hz ↦ ?_
  rw [mem_subtreeFinset_iff] at hz ⊢
  exact hT.isAncestor_trans hanc hz

/-- Subtree cardinality is bounded by `Fintype.card V`. -/
theorem subtreeSize_le_card {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    subtreeSize hT r v ≤ Fintype.card V :=
  Finset.card_le_univ _

private lemma subtreeFinset_eq_insert_biUnion [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) :
    subtreeFinset hT r v =
      insert v ((hpChildren hT r v).biUnion (fun c ↦ subtreeFinset hT r c)) := by
  ext w
  simp only [mem_subtreeFinset_iff, Finset.mem_insert, Finset.mem_biUnion, mem_hpChildren_iff]
  by_cases hwv : w = v
  · subst hwv
    simp
  · simp only [hwv, false_or]
    constructor
    · intro hanc
      obtain ⟨c, ⟨hvc, hwc⟩, -⟩ :=
        (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := v) (v := w)).mp ⟨hanc, hwv⟩
      exact ⟨c, hvc, hwc⟩
    · rintro ⟨c, hvc, hwc⟩
      exact hT.isAncestor_trans hvc.isAncestor hwc

/-- Subtree size recursion: `subtreeSize v = 1 + ∑ c ∈ children v, subtreeSize c`. -/
theorem subtreeSize_eq_one_add_sum_children {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    subtreeSize hT r v = 1 + ∑ c ∈ hpChildren hT r v, subtreeSize hT r c := by
  classical
  unfold subtreeSize
  rw [subtreeFinset_eq_insert_biUnion hT r v]
  have hv_notmem : v ∉ (hpChildren hT r v).biUnion (fun c ↦ subtreeFinset hT r c) := by
    simp only [Finset.mem_biUnion, mem_hpChildren_iff, mem_subtreeFinset_iff, not_exists, not_and]
    intro c hvc hvanc
    exact hT.notMem_sector_of_isChild hvc hvanc
  rw [Finset.card_insert_of_notMem hv_notmem, Finset.card_biUnion]
  · omega
  · intro c₁ hc₁ c₂ hc₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp
      (hT.disjoint_sector_of_isChild_ne ((mem_hpChildren_iff hT).mp hc₁)
        ((mem_hpChildren_iff hT).mp hc₂) hne)
      ((mem_subtreeFinset_iff hT).mp hx₁) ((mem_subtreeFinset_iff hT).mp hx₂)

/-- A chosen heavy child of `v` in `(T, r)`, maximizing `subtreeSize` among children of `v`
(`none` if `v` is a leaf). -/
noncomputable def heavyChild {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : Option V := by
  classical
  by_cases h : (hpChildren hT r v).Nonempty
  · exact some (Classical.choose ((hpChildren hT r v).exists_max_image (subtreeSize hT r) h))
  · exact none

/-- A tree edge `(u, v)` is a *heavy edge* if `v` is the chosen heavy child of `u`. -/
def IsHeavyEdge {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) : Prop :=
  heavyChild hT r u = some v

/-- A tree edge `(u, v)` is a *light edge* if `v` is a child of `u` other than its heavy child. -/
def IsLightEdge {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) : Prop :=
  hT.IsChild r u v ∧ heavyChild hT r u ≠ some v

/-- Characterization of `IsLightEdge`: a child edge that is not a heavy edge. -/
theorem isLightEdge_iff {T : SimpleGraph V} (hT : T.IsTree) {r u v : V} :
    IsLightEdge hT r u v ↔ hT.IsChild r u v ∧ ¬IsHeavyEdge hT r u v := by
  rfl

/-- Every light edge is a parent-child edge. -/
theorem IsLightEdge.isChild {T : SimpleGraph V} {hT : T.IsTree} {r u v : V}
    (h : IsLightEdge hT r u v) : hT.IsChild r u v :=
  h.1

/-- No light edge is a heavy edge. -/
theorem IsLightEdge.not_isHeavyEdge {T : SimpleGraph V} {hT : T.IsTree} {r u v : V}
    (h : IsLightEdge hT r u v) : ¬IsHeavyEdge hT r u v :=
  h.2

/-- Specification of `IsHeavyEdge`: the heavy child is a child maximizing `subtreeSize`. -/
theorem isHeavyEdge_spec {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (h : IsHeavyEdge hT r u v) :
    hT.IsChild r u v ∧ ∀ c, hT.IsChild r u c → subtreeSize hT r c ≤ subtreeSize hT r v := by
  classical
  unfold IsHeavyEdge heavyChild at h
  split_ifs at h with hne
  have heq := Option.some.inj h
  have hspec := Classical.choose_spec
    ((hpChildren hT r u).exists_max_image (subtreeSize hT r) hne)
  rw [heq] at hspec
  exact ⟨(mem_hpChildren_iff hT).mp hspec.1,
    fun c hc ↦ hspec.2 c ((mem_hpChildren_iff hT).mpr hc)⟩

/-- Each vertex has at most one heavy child. -/
theorem isHeavyEdge_unique {T : SimpleGraph V} (hT : T.IsTree) {r u v₁ v₂ : V}
    (h₁ : IsHeavyEdge hT r u v₁) (h₂ : IsHeavyEdge hT r u v₂) : v₁ = v₂ := by
  unfold IsHeavyEdge at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

/-- A vertex has `heavyChild = none` if and only if it has no children. -/
theorem heavyChild_eq_none_iff {T : SimpleGraph V} (hT : T.IsTree) {r v : V} :
    heavyChild hT r v = none ↔ hpChildren hT r v = ∅ := by
  classical
  unfold heavyChild
  constructor
  · intro h
    split_ifs at h with hne
    exact Finset.not_nonempty_iff_eq_empty.mp hne
  · intro hempty
    have hnot : ¬(hpChildren hT r v).Nonempty := by rw [hempty]; exact Finset.not_nonempty_empty
    split_ifs
    rfl

/-- Every light child `v` of `u` has at most half the subtree size of `u`. -/
theorem two_mul_subtreeSize_le_of_isLightEdge {T : SimpleGraph V} (hT : T.IsTree)
    {r u v : V} (h : IsLightEdge hT r u v) :
    2 * subtreeSize hT r v ≤ subtreeSize hT r u := by
  classical
  have hne : (hpChildren hT r u).Nonempty := ⟨v, (mem_hpChildren_iff hT).mpr h.1⟩
  have hhv : ∃ c, IsHeavyEdge hT r u c := by
    refine ⟨Classical.choose ((hpChildren hT r u).exists_max_image (subtreeSize hT r) hne), ?_⟩
    unfold IsHeavyEdge heavyChild
    split_ifs
    rfl
  obtain ⟨c, hc_heavy⟩ := hhv
  obtain ⟨hc_child, hc_max⟩ := isHeavyEdge_spec hT hc_heavy
  have hvc_ne : v ≠ c := by
    intro heq
    subst heq
    exact h.2 hc_heavy
  have hsum := subtreeSize_eq_one_add_sum_children hT r u
  have hpair_sub : ({v, c} : Finset V) ⊆ hpChildren hT r u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_hpChildren_iff hT).mpr h.1
    · exact (mem_hpChildren_iff hT).mpr hc_child
  have hpair_le : subtreeSize hT r v + subtreeSize hT r c ≤
      ∑ x ∈ hpChildren hT r u, subtreeSize hT r x := by
    calc
      subtreeSize hT r v + subtreeSize hT r c
          = ∑ x ∈ ({v, c} : Finset V), subtreeSize hT r x :=
            (Finset.sum_pair hvc_ne).symm
      _ ≤ ∑ x ∈ hpChildren hT r u, subtreeSize hT r x :=
            Finset.sum_le_sum_of_subset hpair_sub
  have hv_le_c := hc_max v h.1
  omega

/-- The light depth of `v` in `(T, r)`: the number of light edges along the root-to-`v` path
(equivalently, the depth of `v`'s heavy path in the heavy-path decomposition tree). -/
noncomputable def lightDepth {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : ℕ := by
  classical
  exact ((hT.ancestorFinset r v).filter
    (fun w ↦ w ≠ r ∧ IsLightEdge hT r (hT.treeParent r w) w)).card

/-- The root has light depth `0`. -/
theorem lightDepth_root {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    lightDepth hT r r = 0 := by
  classical
  unfold lightDepth
  rw [hT.ancestorFinset_root]
  simp

/-- Heavy edges preserve `lightDepth`. -/
theorem lightDepth_child_heavy {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (h : IsHeavyEdge hT r u v) :
    lightDepth hT r v = lightDepth hT r u := by
  classical
  have hc := (isHeavyEdge_spec hT h).1
  have hvr : v ≠ r := hc.ne_root
  have hpar : hT.treeParent r v = u := hT.isAncestor_treeParent_of_isChild hc
  unfold lightDepth
  have hanc_eq : hT.ancestorFinset r v = insert v (hT.ancestorFinset r u) := by
    ext x
    simp only [hT.mem_ancestorFinset_iff, Finset.mem_insert]
    rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent hvr, hpar]
  have hv_not_light : ¬(v ≠ r ∧ IsLightEdge hT r (hT.treeParent r v) v) := by
    rintro ⟨_, _, hne⟩
    rw [hpar] at hne
    exact hne h
  rw [hanc_eq, Finset.filter_insert, ite_eq_right_iff.mpr (fun hn ↦ (hv_not_light hn).elim)]

/-- Light edges increment `lightDepth` by `1`. -/
theorem lightDepth_child_light {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (h : IsLightEdge hT r u v) :
    lightDepth hT r v = lightDepth hT r u + 1 := by
  classical
  have hvr : v ≠ r := h.1.ne_root
  have hpar : hT.treeParent r v = u := hT.isAncestor_treeParent_of_isChild h.1
  unfold lightDepth
  have hanc_eq : hT.ancestorFinset r v = insert v (hT.ancestorFinset r u) := by
    ext x
    simp only [hT.mem_ancestorFinset_iff, Finset.mem_insert]
    rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent hvr, hpar]
  have hv_light : v ≠ r ∧ IsLightEdge hT r (hT.treeParent r v) v := ⟨hvr, hpar ▸ h⟩
  have hv_notmem : v ∉ (hT.ancestorFinset r u).filter
      (fun w ↦ w ≠ r ∧ IsLightEdge hT r (hT.treeParent r w) w) := by
    intro hmem
    have hvu : hT.IsAncestor r v u := (hT.mem_ancestorFinset_iff).mp (Finset.mem_filter.mp hmem).1
    exact h.1.ne (hT.isAncestor_antisymm h.1.isAncestor hvu)
  rw [hanc_eq, Finset.filter_insert, ite_eq_left_iff.mpr (fun hn ↦ (hn hv_light).elim),
    Finset.card_insert_of_notMem hv_notmem]

/-- `lightDepth` is monotone along ancestry. -/
theorem lightDepth_mono_ancestor {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (hanc : hT.IsAncestor r u v) :
    lightDepth hT r u ≤ lightDepth hT r v := by
  classical
  unfold lightDepth
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  intro w hw
  rw [hT.mem_ancestorFinset_iff] at hw ⊢
  exact hT.isAncestor_trans hw hanc

/-- Sleator–Tarjan multiplicative invariant: `2^(lightDepth v) * subtreeSize v ≤ |V|`. -/
theorem pow_lightDepth_mul_subtreeSize_le {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    2 ^ lightDepth hT r v * subtreeSize hT r v ≤ Fintype.card V := by
  induction hn : T.vertexLength r v generalizing v with
  | zero =>
    have hvr : v = r := (hT.vertexLength_eq_zero_iff).mp hn
    subst hvr
    rw [lightDepth_root, pow_zero, one_mul, subtreeSize_root]
  | succ n ih =>
    have hvr : v ≠ r := by
      rintro rfl
      simp [vertexLength_self] at hn
    set p := hT.treeParent r v
    have hpc : hT.IsChild r p v := hT.isChild_treeParent hvr
    have hplen : T.vertexLength r p = n := by
      have h1 := hT.vertexLength_treeParent_add_one hvr
      change T.vertexLength r p + 1 = T.vertexLength r v at h1
      omega
    have ihp := ih p hplen
    by_cases hheavy : IsHeavyEdge hT r p v
    · rw [lightDepth_child_heavy hT hheavy]
      exact (Nat.mul_le_mul_left _ (subtreeSize_le_of_isAncestor hT hpc.isAncestor)).trans ihp
    · have hlight : IsLightEdge hT r p v := ⟨hpc, hheavy⟩
      rw [lightDepth_child_light hT hlight, pow_succ]
      have h2 := two_mul_subtreeSize_le_of_isLightEdge hT hlight
      calc
        2 ^ lightDepth hT r p * 2 * subtreeSize hT r v
            = 2 ^ lightDepth hT r p * (2 * subtreeSize hT r v) := by rw [Nat.mul_assoc]
        _ ≤ 2 ^ lightDepth hT r p * subtreeSize hT r p := Nat.mul_le_mul_left _ h2
        _ ≤ Fintype.card V := ihp

/-- **Sleator–Tarjan logarithmic bound**: every vertex has `lightDepth ≤ Nat.log 2 |V|`. -/
theorem lightDepth_le_log {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    lightDepth hT r v ≤ Nat.log 2 (Fintype.card V) := by
  have h1 := pow_lightDepth_mul_subtreeSize_le hT r v
  have hsz := one_le_subtreeSize hT r v
  have hpow : 2 ^ lightDepth hT r v ≤ Fintype.card V :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < subtreeSize hT r v)).trans h1
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  exact (Nat.le_log_iff_pow_le (by decide) hcard_pos.ne').mpr hpow

/-- The top vertex (head) of the heavy path containing `v`: the shallowest ancestor of `v` having
the same `lightDepth` as `v`. -/
noncomputable def pathHead {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : V := by
  classical
  let S := (hT.ancestorFinset r v).filter (fun u ↦ lightDepth hT r u = lightDepth hT r v)
  have hne : S.Nonempty := ⟨v, Finset.mem_filter.mpr
    ⟨(hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_refl r v), rfl⟩⟩
  exact Classical.choose (S.exists_min_image (T.vertexLength r) hne)

/-- Specification of `pathHead`: it is an ancestor of `v` of equal `lightDepth` and minimal root
distance. -/
theorem pathHead_spec {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    hT.IsAncestor r (pathHead hT r v) v ∧
    lightDepth hT r (pathHead hT r v) = lightDepth hT r v ∧
    ∀ u, hT.IsAncestor r u v → lightDepth hT r u = lightDepth hT r v →
      T.vertexLength r (pathHead hT r v) ≤ T.vertexLength r u := by
  classical
  unfold pathHead
  set S := (hT.ancestorFinset r v).filter (fun u ↦ lightDepth hT r u = lightDepth hT r v)
  have hne : S.Nonempty := ⟨v, Finset.mem_filter.mpr
    ⟨(hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_refl r v), rfl⟩⟩
  have hspec := Classical.choose_spec (S.exists_min_image (T.vertexLength r) hne)
  have hmem := Finset.mem_filter.mp hspec.1
  exact ⟨(hT.mem_ancestorFinset_iff).mp hmem.1, hmem.2, fun u huv hld ↦
    hspec.2 u (Finset.mem_filter.mpr ⟨(hT.mem_ancestorFinset_iff).mpr huv, hld⟩)⟩

/-- Ancestor-descendant pairs with equal `lightDepth` share the same `pathHead`. -/
theorem pathHead_eq_of_same_anc {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (hanc : hT.IsAncestor r u v) (hld : lightDepth hT r u = lightDepth hT r v) :
    pathHead hT r v = pathHead hT r u := by
  obtain ⟨h1, hld1, hmin1⟩ := pathHead_spec hT r v
  obtain ⟨h2, hld2, hmin2⟩ := pathHead_spec hT r u
  have h2v : hT.IsAncestor r (pathHead hT r u) v := hT.isAncestor_trans h2 hanc
  have hle1 : T.vertexLength r (pathHead hT r v) ≤ T.vertexLength r (pathHead hT r u) :=
    hmin1 (pathHead hT r u) h2v (hld2.trans hld)
  have h1u : hT.IsAncestor r (pathHead hT r v) u := by
    have hle_u : T.vertexLength r (pathHead hT r v) ≤ T.vertexLength r u :=
      hle1.trans (hT.vertexLength_le_of_isAncestor h2)
    have hpath := hT.uniquePath_append_of_mem_support hanc
    have hmem : pathHead hT r v ∈ (hT.uniquePath r v).support := h1
    rw [← hpath, Walk.mem_support_append_iff] at hmem
    rcases hmem with hin | hout
    · exact hin
    · have hd1 := hT.isAncestor_iff_dist_add_dist_eq.mp hanc
      have hd2 := hT.isAncestor_iff_dist_add_dist_eq.mp h1
      have hd3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hout
      rw [vertexLength_def, vertexLength_def] at hle_u
      have heq_len : T.dist u (pathHead hT r v) = 0 := by omega
      rw [← hT.connected.dist_eq_zero_iff.mp heq_len]
      exact hT.isAncestor_refl r u
  have hle2 : T.vertexLength r (pathHead hT r u) ≤ T.vertexLength r (pathHead hT r v) :=
    hmin2 (pathHead hT r v) h1u (hld1.trans hld.symm)
  have h12 : hT.IsAncestor r (pathHead hT r v) (pathHead hT r u) := by
    have hpath := hT.uniquePath_append_of_mem_support h2
    have hmem : pathHead hT r v ∈ (hT.uniquePath r u).support := h1u
    rw [← hpath, Walk.mem_support_append_iff] at hmem
    rcases hmem with hin | hout
    · exact hin
    · have hd1 := hT.isAncestor_iff_dist_add_dist_eq.mp h2
      have hd2 := hT.isAncestor_iff_dist_add_dist_eq.mp h1u
      have hd3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hout
      rw [vertexLength_def, vertexLength_def] at hle1 hle2
      have h0 : T.dist (pathHead hT r u) (pathHead hT r v) = 0 := by omega
      rw [hT.connected.dist_eq_zero_iff.mp h0]
      exact hT.isAncestor_refl r _
  by_contra hne
  have hlt := hT.vertexLength_lt_of_isAncestor_ne h12 hne
  omega

/-- The root is the head of its own heavy path. -/
theorem pathHead_root {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    pathHead hT r r = r :=
  (hT.isAncestor_root_iff).mp (pathHead_spec hT r r).1

/-- `pathHead` is idempotent. -/
theorem pathHead_idemp {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    pathHead hT r (pathHead hT r v) = pathHead hT r v := by
  obtain ⟨hanc, hld, _⟩ := pathHead_spec hT r v
  exact (pathHead_eq_of_same_anc hT hanc hld).symm

/-- Heavy edges preserve `pathHead`. -/
theorem pathHead_child_heavy {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (h : IsHeavyEdge hT r u v) :
    pathHead hT r v = pathHead hT r u :=
  pathHead_eq_of_same_anc hT (isHeavyEdge_spec hT h).1.isAncestor (lightDepth_child_heavy hT h).symm

/-- Every light child starts a new heavy path. -/
theorem pathHead_child_light {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (h : IsLightEdge hT r u v) :
    pathHead hT r v = v := by
  obtain ⟨hanc, hld, _⟩ := pathHead_spec hT r v
  by_contra hne
  have hvr : v ≠ r := h.1.ne_root
  rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hvr).mp hanc with heq | hpar
  · exact hne heq
  · rw [hT.isAncestor_treeParent_of_isChild h.1] at hpar
    have hle := lightDepth_mono_ancestor hT hpar
    have hstep := lightDepth_child_light hT h
    omega

/-- Every non-root path head enters from its parent via a light edge. -/
theorem isLightEdge_of_pathHead_ne_root {T : SimpleGraph V} (hT : T.IsTree) {r u : V}
    (hu : pathHead hT r u = u) (hne : u ≠ r) :
    IsLightEdge hT r (hT.treeParent r u) u := by
  refine ⟨hT.isChild_treeParent hne, fun hheavy ↦ ?_⟩
  have hph := pathHead_child_heavy hT hheavy
  rw [hu] at hph
  have hanc := (pathHead_spec hT r (hT.treeParent r u)).1
  rw [← hph] at hanc
  exact hT.notMem_sector_of_isChild (hT.isChild_treeParent hne) hanc

/-- Structural branching lemma: if `v` is an ancestor of `x` on a different heavy path
(`pathHead v ≠ pathHead x`), then there exist a vertex `w` on `v`'s heavy path (`IsAncestor r v w`)
and a light child `c` of `w` with `IsAncestor r c x`. -/
theorem exists_light_branch {T : SimpleGraph V} (hT : T.IsTree) {r v x : V}
    (hvx : hT.IsAncestor r v x) (hne : pathHead hT r v ≠ pathHead hT r x) :
    ∃ w c, pathHead hT r w = pathHead hT r v ∧ hT.IsAncestor r v w ∧
      IsLightEdge hT r w c ∧ hT.IsAncestor r c x := by
  have hld_lt : lightDepth hT r v < lightDepth hT r x := by
    have hle := lightDepth_mono_ancestor hT hvx
    by_contra hge
    have heq : lightDepth hT r v = lightDepth hT r x := by omega
    exact hne (pathHead_eq_of_same_anc hT hvx heq).symm
  have hfind : ∀ m y, hT.IsAncestor r v y → lightDepth hT r v < lightDepth hT r y →
      T.vertexLength r y - T.vertexLength r v = m →
      ∃ z, hT.IsAncestor r v z ∧ hT.IsAncestor r z y ∧
        lightDepth hT r z = lightDepth hT r v + 1 ∧
        lightDepth hT r (hT.treeParent r z) = lightDepth hT r v := by
    intro m
    induction m with
    | zero =>
      intro y hy hlt hm
      have hle := hT.vertexLength_le_of_isAncestor hy
      have hyv : y = v := by
        by_contra hne'
        have := hT.vertexLength_lt_of_isAncestor_ne hy (Ne.symm hne')
        omega
      subst hyv
      omega
    | succ m ihm =>
      intro y hy hlt hm
      have hyv : y ≠ v := by rintro rfl; omega
      have hyr : y ≠ r := by
        rintro rfl
        exact hyv ((hT.isAncestor_root_iff).mp hy).symm
      have hp_anc : hT.IsAncestor r v (hT.treeParent r y) := by
        rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hyr).mp hy with rfl | hp
        · exact (hyv rfl).elim
        · exact hp
      by_cases hld_p : lightDepth hT r (hT.treeParent r y) = lightDepth hT r v
      · have hlight_y : IsLightEdge hT r (hT.treeParent r y) y := by
          refine ⟨hT.isChild_treeParent hyr, fun hhv ↦ ?_⟩
          have := lightDepth_child_heavy hT hhv
          omega
        exact ⟨y, hy, hT.isAncestor_refl r y,
          by rw [lightDepth_child_light hT hlight_y, hld_p], hld_p⟩
      · have hle_p := lightDepth_mono_ancestor hT hp_anc
        have hplen := hT.vertexLength_treeParent_add_one hyr
        have hvle := hT.vertexLength_le_of_isAncestor hp_anc
        obtain ⟨z, hvz, hzp, hzld, hpld⟩ := ihm (hT.treeParent r y) hp_anc (by omega) (by omega)
        exact ⟨z, hvz, hT.isAncestor_trans hzp (hT.treeParent_isAncestor hyr), hzld, hpld⟩
  obtain ⟨c, hvc, hcx, hcld, hpld⟩ := hfind _ x hvx hld_lt rfl
  have hcv : c ≠ v := by rintro rfl; omega
  have hcr : c ≠ r := by
    rintro rfl
    exact hcv ((hT.isAncestor_root_iff).mp hvc).symm
  set w := hT.treeParent r c
  have hvw : hT.IsAncestor r v w := by
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hcr).mp hvc with rfl | hp
    · exact (hcv rfl).elim
    · exact hp
  have hw_ph : pathHead hT r w = pathHead hT r v := pathHead_eq_of_same_anc hT hvw hpld.symm
  have hlight_wc : IsLightEdge hT r w c := by
    refine ⟨hT.isChild_treeParent hcr, fun hhv ↦ ?_⟩
    have := lightDepth_child_heavy hT hhv
    omega
  exact ⟨w, c, hw_ph, hvw, hlight_wc, hcx⟩

/-- The set of light children anchored at vertex `v`. -/
noncomputable def lightChildren {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : Finset V := by
  classical
  exact (hpChildren hT r v).filter (fun c ↦ IsLightEdge hT r v c)

/-- Membership characterization for `lightChildren`. -/
theorem mem_lightChildren_iff {T : SimpleGraph V} (hT : T.IsTree) {r v c : V} :
    c ∈ lightChildren hT r v ↔ IsLightEdge hT r v c := by
  classical
  simp only [lightChildren, Finset.mem_filter, mem_hpChildren_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Every vertex has at most `Δ - 1` light children when `T.maxDegree ≤ Δ`. -/
theorem card_lightChildren_le {T : SimpleGraph V} (hT : T.IsTree) (r v : V) {Δ : ℕ}
    [DecidableRel T.Adj] (hΔ : T.maxDegree ≤ Δ) :
    (lightChildren hT r v).card ≤ Δ - 1 := by
  classical
  by_cases hne : (hpChildren hT r v).Nonempty
  · have hhv : ∃ c, IsHeavyEdge hT r v c := by
      refine ⟨Classical.choose ((hpChildren hT r v).exists_max_image (subtreeSize hT r) hne), ?_⟩
      unfold IsHeavyEdge heavyChild
      split_ifs
      rfl
    obtain ⟨c, hc⟩ := hhv
    have hc_mem : c ∈ hpChildren hT r v := (mem_hpChildren_iff hT).mpr (isHeavyEdge_spec hT hc).1
    have hsub : lightChildren hT r v ⊆ (hpChildren hT r v).erase c := by
      intro x hx
      have hx' := (mem_lightChildren_iff hT).mp hx
      refine Finset.mem_erase.mpr ⟨?_, (mem_hpChildren_iff hT).mpr hx'.1⟩
      rintro rfl
      exact hx'.2 hc
    have hch_le : (hpChildren hT r v).card ≤ Δ := by
      have hsubN : hpChildren hT r v ⊆ T.neighborFinset v := fun x hx ↦
        (mem_neighborFinset T v x).mpr ((mem_hpChildren_iff hT).mp hx).adj
      exact (Finset.card_le_card hsubN).trans
        ((card_neighborFinset_eq_degree (G := T) (v := v)).le.trans
          ((T.degree_le_maxDegree v).trans hΔ))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hc_mem] at hle
    omega
  · have hempty : lightChildren hT r v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      exact hne ⟨c, (mem_hpChildren_iff hT).mpr ((mem_lightChildren_iff hT).mp hc).1⟩
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- Anchored weight `n_v = 1 + ∑_{c light child of v} subtreeSize c` (counting `v` itself plus all
subtrees anchored at `v`), always `≥ 1`. -/
noncomputable def anchoredWeight {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : ℕ :=
  1 + ∑ c ∈ lightChildren hT r v, subtreeSize hT r c

/-- Every vertex has `anchoredWeight ≥ 1`. -/
theorem one_le_anchoredWeight {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    1 ≤ anchoredWeight hT r v := by
  unfold anchoredWeight
  omega

/-- Every light child has strictly smaller `subtreeSize` than its parent's `anchoredWeight`. -/
theorem subtreeSize_lt_anchoredWeight {T : SimpleGraph V} (hT : T.IsTree) {r a c : V}
    (hc : IsLightEdge hT r a c) :
    subtreeSize hT r c < anchoredWeight hT r a := by
  have hmem : c ∈ lightChildren hT r a := (mem_lightChildren_iff hT).mpr hc
  have hsingle : subtreeSize hT r c ≤ ∑ z ∈ lightChildren hT r a, subtreeSize hT r z :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  unfold anchoredWeight
  omega

/-- At a leaf (`heavyChild = none`), `subtreeSize = anchoredWeight`. -/
theorem subtreeSize_eq_anchoredWeight_of_heavyChild_none {T : SimpleGraph V} (hT : T.IsTree)
    {r v : V} (h : heavyChild hT r v = none) :
    subtreeSize hT r v = anchoredWeight hT r v := by
  have hempty : hpChildren hT r v = ∅ := (heavyChild_eq_none_iff hT).mp h
  have hlempty : lightChildren hT r v = ∅ := by
    classical
    unfold lightChildren
    rw [hempty]
    simp
  rw [subtreeSize_eq_one_add_sum_children, hempty, anchoredWeight, hlempty]

/-- At an internal vertex with heavy child `c`,
`subtreeSize v = anchoredWeight v + subtreeSize c`. -/
theorem subtreeSize_eq_anchoredWeight_add_heavy {T : SimpleGraph V} (hT : T.IsTree)
    {r v c : V} (h : IsHeavyEdge hT r v c) :
    subtreeSize hT r v = anchoredWeight hT r v + subtreeSize hT r c := by
  classical
  have hc_mem : c ∈ hpChildren hT r v := (mem_hpChildren_iff hT).mpr (isHeavyEdge_spec hT h).1
  have hlight_eq : lightChildren hT r v = (hpChildren hT r v).erase c := by
    ext x
    simp only [mem_lightChildren_iff, Finset.mem_erase, mem_hpChildren_iff]
    constructor
    · intro hx
      exact ⟨fun hxc ↦ hx.2 (hxc ▸ h), hx.1⟩
    · rintro ⟨hne, hx⟩
      exact ⟨hx, fun hx' ↦ hne (isHeavyEdge_unique hT hx' h)⟩
  rw [subtreeSize_eq_one_add_sum_children, anchoredWeight, hlight_eq]
  have hsum := Finset.add_sum_erase (hpChildren hT r v) (subtreeSize hT r) hc_mem
  omega

/-- Always `anchoredWeight v ≤ subtreeSize v`. -/
theorem anchoredWeight_le_subtreeSize {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    anchoredWeight hT r v ≤ subtreeSize hT r v := by
  cases hch : heavyChild hT r v with
  | none => rw [subtreeSize_eq_anchoredWeight_of_heavyChild_none hT hch]
  | some c => rw [subtreeSize_eq_anchoredWeight_add_heavy hT hch]; omega

/-- Single step along a heavy path (staying fixed at a leaf). -/
noncomputable def heavyStep {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : V :=
  match heavyChild hT r v with
  | some c => c
  | none => v

/-- The set of vertices on the heavy path headed at `u`. -/
noncomputable def heavyPathFinset {T : SimpleGraph V} (hT : T.IsTree) (r u : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ pathHead hT r v = u)

/-- Membership characterization for `heavyPathFinset`. -/
theorem mem_heavyPathFinset_iff {T : SimpleGraph V} (hT : T.IsTree) {r u v : V} :
    v ∈ heavyPathFinset hT r u ↔ pathHead hT r v = u := by
  classical
  simp [heavyPathFinset]

/-- Number of vertices on the heavy path headed at `u`. -/
noncomputable def heavyPathLen {T : SimpleGraph V} (hT : T.IsTree) (r u : V) : ℕ :=
  (heavyPathFinset hT r u).card

/-- `i`-th vertex along the heavy path starting at `u`. -/
noncomputable def heavyPathVert {T : SimpleGraph V} (hT : T.IsTree) (r u : V) (i : ℕ) : V :=
  (heavyStep hT r)^[i] u

/-- The `0`-th vertex along a heavy path starting at `u` is `u`. -/
theorem heavyPathVert_zero {T : SimpleGraph V} (hT : T.IsTree) (r u : V) :
    heavyPathVert hT r u 0 = u := by
  rfl

/-- Position index of `v` along its heavy path (`0` for the path head). -/
noncomputable def pathIndex {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : ℕ :=
  T.vertexLength r v - T.vertexLength r (pathHead hT r v)

/-- Every vertex reached by `heavyPathVert` from a path head `u` has `pathHead = u`. -/
theorem pathHead_heavyPathVert_eq {T : SimpleGraph V} (hT : T.IsTree) {r u : V}
    (hu : pathHead hT r u = u) (i : ℕ) :
    pathHead hT r (heavyPathVert hT r u i) = u := by
  induction i with
  | zero => simpa [heavyPathVert] using hu
  | succ i ih =>
    have hstep : heavyPathVert hT r u (i + 1) = heavyStep hT r (heavyPathVert hT r u i) := by
      unfold heavyPathVert
      exact Function.iterate_succ_apply' (heavyStep hT r) i u
    rw [hstep]
    conv_lhs => rw [heavyStep]
    cases hc : heavyChild hT r (heavyPathVert hT r u i) with
    | none => exact ih
    | some c =>
      rw [pathHead_child_heavy hT hc]
      exact ih

/-- Every vertex `v` on `u`'s heavy path equals `heavyPathVert hT r u (pathIndex hT r v)`. -/
theorem heavyPathVert_eq_of_pathHead {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (hph : pathHead hT r v = u) :
    heavyPathVert hT r u (pathIndex hT r v) = v := by
  have hu_head : pathHead hT r u = u := by
    rw [← hph, pathHead_idemp]
  induction hm : pathIndex hT r v generalizing v with
  | zero =>
    have hanc := (pathHead_spec hT r v).1
    rw [hph] at hanc
    unfold pathIndex at hm
    rw [hph] at hm
    have hle := hT.vertexLength_le_of_isAncestor hanc
    have heq : v = u := by
      by_contra hne
      have hlt := hT.vertexLength_lt_of_isAncestor_ne hanc (Ne.symm hne)
      omega
    subst heq
    rfl
  | succ m ih =>
    have hvu : v ≠ u := by
      rintro rfl
      unfold pathIndex at hm
      rw [hu_head, Nat.sub_self] at hm
      omega
    have hvr : v ≠ r := by
      rintro rfl
      rw [pathHead_root] at hph
      exact hvu hph
    set p := hT.treeParent r v
    have hpc : hT.IsChild r p v := hT.isChild_treeParent hvr
    have hheavy : IsHeavyEdge hT r p v := by
      by_contra hn
      have hphv := pathHead_child_light hT ⟨hpc, hn⟩
      rw [hphv] at hph
      exact hvu hph
    have hphp : pathHead hT r p = u := by
      rw [← pathHead_child_heavy hT hheavy, hph]
    have hp_anc : hT.IsAncestor r u p := by
      rw [← hphp]
      exact (pathHead_spec hT r p).1
    have hplen : T.vertexLength r p + 1 = T.vertexLength r v :=
      hT.vertexLength_treeParent_add_one hvr
    have hule := hT.vertexLength_le_of_isAncestor hp_anc
    have hm' : pathIndex hT r p = m := by
      unfold pathIndex at hm ⊢
      rw [hph] at hm
      rw [hphp]
      omega
    have ihp := ih hphp hm'
    unfold heavyPathVert at ihp ⊢
    rw [Function.iterate_succ_apply', ihp]
    unfold heavyStep
    change (match heavyChild hT r p with | some c => c | none => p) = v
    rw [show heavyChild hT r p = some v from hheavy]

/-- Every heavy path headed at a path head `u` has positive length. -/
theorem heavyPathLen_pos {T : SimpleGraph V} (hT : T.IsTree) {r u : V}
    (hu : pathHead hT r u = u) :
    0 < heavyPathLen hT r u := by
  unfold heavyPathLen
  exact Finset.card_pos.mpr ⟨u, (mem_heavyPathFinset_iff hT).mpr hu⟩

/-- Linear chain structure of `heavyPathVert` along the heavy path headed at `u`. -/
theorem heavyPath_step_chain {T : SimpleGraph V} (hT : T.IsTree) {r u : V}
    (hu : pathHead hT r u = u) :
    (∀ i, i < heavyPathLen hT r u →
      T.vertexLength r (heavyPathVert hT r u i) = T.vertexLength r u + i) ∧
    (∀ i, i + 1 < heavyPathLen hT r u →
      IsHeavyEdge hT r (heavyPathVert hT r u i) (heavyPathVert hT r u (i + 1))) ∧
    heavyChild hT r (heavyPathVert hT r u (heavyPathLen hT r u - 1)) = none := by
  classical
  have hne : (heavyPathFinset hT r u).Nonempty := ⟨u, (mem_heavyPathFinset_iff hT).mpr hu⟩
  obtain ⟨vMax, hvMax_mem, hvMax_max⟩ :=
    (heavyPathFinset hT r u).exists_max_image (pathIndex hT r) hne
  have hvMax_ph : pathHead hT r vMax = u := (mem_heavyPathFinset_iff hT).mp hvMax_mem
  set L := pathIndex hT r vMax
  have hchain : ∀ i ≤ L,
      T.vertexLength r (heavyPathVert hT r u i) = T.vertexLength r u + i ∧
      (i < L → IsHeavyEdge hT r (heavyPathVert hT r u i) (heavyPathVert hT r u (i + 1))) := by
    have hstep_rev : ∀ i ≤ L, ∃ w, pathHead hT r w = u ∧ pathIndex hT r w = i := by
      have hdesc : ∀ d, d ≤ L → ∃ w, pathHead hT r w = u ∧ pathIndex hT r w = L - d := by
        intro d
        induction d with
        | zero => intro _; exact ⟨vMax, hvMax_ph, by omega⟩
        | succ d ihd =>
          intro hd
          obtain ⟨w, hw_ph, hw_idx⟩ := ihd (by omega)
          have hwu : w ≠ u := by
            rintro rfl
            unfold pathIndex at hw_idx
            rw [hu, Nat.sub_self] at hw_idx
            omega
          have hwr : w ≠ r := by
            rintro rfl
            rw [pathHead_root] at hw_ph
            exact hwu hw_ph
          set p := hT.treeParent r w
          have hpc := hT.isChild_treeParent hwr
          have hheavy : IsHeavyEdge hT r p w := by
            by_contra hn
            have hphw := pathHead_child_light hT ⟨hpc, hn⟩
            rw [hphw] at hw_ph
            exact hwu hw_ph
          have hphp : pathHead hT r p = u := by
            rw [← pathHead_child_heavy hT hheavy, hw_ph]
          have hp_anc : hT.IsAncestor r u p := by
            rw [← hphp]; exact (pathHead_spec hT r p).1
          have hplen : T.vertexLength r p + 1 = T.vertexLength r w :=
            hT.vertexLength_treeParent_add_one hwr
          have hule := hT.vertexLength_le_of_isAncestor hp_anc
          refine ⟨p, hphp, ?_⟩
          unfold pathIndex at hw_idx ⊢
          rw [hw_ph] at hw_idx
          rw [hphp]
          omega
      intro i hi
      obtain ⟨w, hw_ph, hw_idx⟩ := hdesc (L - i) (by omega)
      exact ⟨w, hw_ph, by omega⟩
    intro i hi
    obtain ⟨w, hw_ph, hw_idx⟩ := hstep_rev i hi
    have hw_eq : heavyPathVert hT r u i = w := by
      rw [← hw_idx]
      exact heavyPathVert_eq_of_pathHead hT hw_ph
    have hw_anc : hT.IsAncestor r u w := by
      rw [← hw_ph]; exact (pathHead_spec hT r w).1
    have hule := hT.vertexLength_le_of_isAncestor hw_anc
    have hlen_w : T.vertexLength r (heavyPathVert hT r u i) = T.vertexLength r u + i := by
      rw [hw_eq]
      unfold pathIndex at hw_idx
      rw [hw_ph] at hw_idx
      omega
    refine ⟨hlen_w, fun hilt ↦ ?_⟩
    obtain ⟨w', hw'_ph, hw'_idx⟩ := hstep_rev (i + 1) (by omega)
    have hw'_eq : heavyPathVert hT r u (i + 1) = w' := by
      rw [← hw'_idx]
      exact heavyPathVert_eq_of_pathHead hT hw'_ph
    have hw'_anc : hT.IsAncestor r u w' := by
      rw [← hw'_ph]; exact (pathHead_spec hT r w').1
    have hlen_w' : T.vertexLength r w' = T.vertexLength r u + (i + 1) := by
      have := hT.vertexLength_le_of_isAncestor hw'_anc
      unfold pathIndex at hw'_idx
      rw [hw'_ph] at hw'_idx
      omega
    have hw'_step : heavyPathVert hT r u (i + 1) = heavyStep hT r (heavyPathVert hT r u i) := by
      unfold heavyPathVert
      exact Function.iterate_succ_apply' (heavyStep hT r) i u
    rw [heavyStep] at hw'_step
    cases hc : heavyChild hT r (heavyPathVert hT r u i) with
    | none =>
      rw [hc] at hw'_step
      dsimp only at hw'_step
      have hlen_eq := congrArg (T.vertexLength r) (hw'_eq.symm.trans hw'_step)
      omega
    | some c =>
      rw [hc] at hw'_step
      dsimp only at hw'_step
      rw [hw'_step]
      exact hc
  have hleaf : heavyChild hT r (heavyPathVert hT r u L) = none := by
    have hvMax_eq : heavyPathVert hT r u L = vMax := heavyPathVert_eq_of_pathHead hT hvMax_ph
    rw [hvMax_eq]
    cases hc : heavyChild hT r vMax with
    | none => rfl
    | some c =>
      exfalso
      have hc_child := (isHeavyEdge_spec hT hc).1
      have hc_ph : pathHead hT r c = u := by
        rw [pathHead_child_heavy hT hc, hvMax_ph]
      have hc_le : pathIndex hT r c ≤ L := hvMax_max c ((mem_heavyPathFinset_iff hT).mpr hc_ph)
      have hv_anc : hT.IsAncestor r u vMax := by
        rw [← hvMax_ph]; exact (pathHead_spec hT r vMax).1
      have hule := hT.vertexLength_le_of_isAncestor hv_anc
      have hclen := hc_child.vertexLength_eq
      dsimp only [L] at hc_le
      unfold pathIndex at hc_le
      rw [hc_ph, hvMax_ph] at hc_le
      omega
  have hlen_eq : heavyPathLen hT r u = L + 1 := by
    have hbij : heavyPathFinset hT r u = (Finset.range (L + 1)).image (heavyPathVert hT r u) := by
      ext w
      simp only [mem_heavyPathFinset_iff, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hw_ph
        have hw_le : pathIndex hT r w ≤ L := hvMax_max w ((mem_heavyPathFinset_iff hT).mpr hw_ph)
        exact ⟨pathIndex hT r w, by omega, heavyPathVert_eq_of_pathHead hT hw_ph⟩
      · rintro ⟨i, _, rfl⟩
        exact pathHead_heavyPathVert_eq hT hu i
    unfold heavyPathLen
    rw [hbij, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    have ha' : a ≤ L := by simp only [Finset.coe_range, Set.mem_Iio] at ha; omega
    have hb' : b ≤ L := by simp only [Finset.coe_range, Set.mem_Iio] at hb; omega
    have h1 := (hchain a ha').1
    have h2 := (hchain b hb').1
    have hlen_ab := congrArg (T.vertexLength r) hab
    omega
  rw [hlen_eq]
  refine ⟨fun i hi ↦ (hchain i (by omega)).1, fun i hi ↦ (hchain i (by omega)).2 (by omega), ?_⟩
  simpa using hleaf

/-- Every vertex's `pathIndex` is strictly less than the length of its heavy path. -/
theorem pathIndex_lt_heavyPathLen {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    pathIndex hT r v < heavyPathLen hT r (pathHead hT r v) := by
  set u := pathHead hT r v
  have hu : pathHead hT r u = u := pathHead_idemp hT r v
  obtain ⟨hlen, _, hleaf⟩ := heavyPath_step_chain hT hu
  by_contra hge
  push Not at hge
  have hpos := heavyPathLen_pos hT hu
  have hstay : ∀ k, heavyPathVert hT r u (heavyPathLen hT r u - 1 + k) =
      heavyPathVert hT r u (heavyPathLen hT r u - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : heavyPathLen hT r u - 1 + (k + 1) = (heavyPathLen hT r u - 1 + k) + 1 := by omega
      rw [this]
      have hstep :
          heavyPathVert hT r u (heavyPathLen hT r u - 1 + k + 1) =
            heavyStep hT r (heavyPathVert hT r u (heavyPathLen hT r u - 1 + k)) := by
        unfold heavyPathVert
        exact Function.iterate_succ_apply' (heavyStep hT r) _ u
      rw [hstep, ih, heavyStep, hleaf]
  have hveq : v = heavyPathVert hT r u (heavyPathLen hT r u - 1) := by
    have h1 := (heavyPathVert_eq_of_pathHead hT (r := r) (u := u) (v := v) rfl).symm
    have hidx : pathIndex hT r v = heavyPathLen hT r u - 1 +
        (pathIndex hT r v - (heavyPathLen hT r u - 1)) := by omega
    rw [hidx, hstay] at h1
    exact h1
  have hlen_last := hlen (heavyPathLen hT r u - 1) (by omega)
  rw [← hveq] at hlen_last
  dsimp only [u] at hlen_last hge hpos
  unfold pathIndex at hge
  omega

/-- Index of a path head is `0`. -/
theorem pathIndex_of_pathHead {T : SimpleGraph V} (hT : T.IsTree) {r u : V}
    (hu : pathHead hT r u = u) :
    pathIndex hT r u = 0 := by
  unfold pathIndex
  rw [hu, Nat.sub_self]

/-- Index of `heavyPathVert hT r u i` equals `i` for `i < heavyPathLen hT r u`. -/
theorem pathIndex_heavyPathVert {T : SimpleGraph V} (hT : T.IsTree) {r u : V}
    (hu : pathHead hT r u = u) {i : ℕ} (hi : i < heavyPathLen hT r u) :
    pathIndex hT r (heavyPathVert hT r u i) = i := by
  unfold pathIndex
  rw [pathHead_heavyPathVert_eq hT hu i, (heavyPath_step_chain hT hu).1 i hi]
  omega

/-- Along a heavy edge `(u, v)`, `pathIndex v = pathIndex u + 1`. -/
theorem pathIndex_child_heavy {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (h : IsHeavyEdge hT r u v) :
    pathIndex hT r v = pathIndex hT r u + 1 := by
  have hc := (isHeavyEdge_spec hT h).1
  have hph := pathHead_child_heavy hT h
  have hu_anc := (pathHead_spec hT r u).1
  have hle := hT.vertexLength_le_of_isAncestor hu_anc
  unfold pathIndex
  rw [hph, hc.vertexLength_eq]
  omega

/-- The sum of `anchoredWeight` along a heavy path equals the `subtreeSize` of its head. -/
theorem sum_anchoredWeight_heavyPath {T : SimpleGraph V} (hT : T.IsTree) {r u : V}
    (hu : pathHead hT r u = u) :
    ∑ i : Fin (heavyPathLen hT r u), anchoredWeight hT r (heavyPathVert hT r u i.val) =
      subtreeSize hT r u := by
  obtain ⟨_, hheavy, hleaf⟩ := heavyPath_step_chain hT hu
  set k := heavyPathLen hT r u
  have hk : 0 < k := heavyPathLen_pos hT hu
  have htail : ∀ j : ℕ, j < k →
      ∑ i ∈ Finset.Ico j k, anchoredWeight hT r (heavyPathVert hT r u i) =
        subtreeSize hT r (heavyPathVert hT r u j) := by
    intro j
    induction hd : k - 1 - j generalizing j with
    | zero =>
      intro hj
      have hjeq : j = k - 1 := by omega
      subst hjeq
      have hico : Finset.Ico (k - 1) k = {k - 1} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hico, Finset.sum_singleton]
      exact (subtreeSize_eq_anchoredWeight_of_heavyChild_none hT hleaf).symm
    | succ d ih =>
      intro hj
      have hjp : j + 1 < k := by omega
      have hico : Finset.Ico j k = insert j (Finset.Ico (j + 1) k) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hjnot : j ∉ Finset.Ico (j + 1) k := by simp
      rw [hico, Finset.sum_insert hjnot, ih (j + 1) (by omega) hjp]
      exact (subtreeSize_eq_anchoredWeight_add_heavy hT (hheavy j hjp)).symm
  have hfin : ∑ i : Fin k, anchoredWeight hT r (heavyPathVert hT r u i.val) =
      ∑ i ∈ Finset.Ico 0 k, anchoredWeight hT r (heavyPathVert hT r u i) := by
    rw [Nat.Ico_zero_eq_range]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ anchoredWeight hT r (heavyPathVert hT r u i)) k
  rw [hfin, htail 0 hk]
  rfl

end Papers.arxiv_1808_03139
