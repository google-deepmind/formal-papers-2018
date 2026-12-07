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
public import Mathlib.Data.Nat.Dist

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Terminal Branches and Midpoint Separation in Non-Path Trees

This module develops the terminal-branch geometry and midpoint separation lemma for finite
non-path trees needed to compute their $k$-metric dimension and tree upper bounds in
`Papers.arxiv_1805_04966.TreeMetricDim` and `Papers.arxiv_1805_04966.TreeUpperBound`.

## Main declarations

* `Papers.arxiv_1805_04966.treeBranch`, `treeBranchFinset`, `treeBranch_eq_sector_snd`
* `Papers.arxiv_1805_04966.ne_of_mem_terminalVertices`,
  `Papers.arxiv_1805_04966.ncard_treeBranch_eq_dist`,
  `Papers.arxiv_1805_04966.exists_unique_mem_treeBranch_dist_eq`
* `Papers.arxiv_1805_04966.dist_of_mem_treeBranch_of_notMem`,
  `Papers.arxiv_1805_04966.dist_of_mem_treeBranch_both`,
  `Papers.arxiv_1805_04966.disjoint_treeBranch`
* `Papers.arxiv_1805_04966.exists_terminal_in_child_sector`,
  `Papers.arxiv_1805_04966.exists_exteriorMajor_in_sector`,
  `Papers.arxiv_1805_04966.exists_child_exteriorMajor_of_notMem_branches`,
  `Papers.arxiv_1805_04966.exists_branch_pair_of_forall_dist_eq`

## Source correspondence

Supports `main.tex` (`arXiv:1805.04966v2`), Section 4.1
(Theorem 25 and Theorem 26).
-/

@[expose] public section

namespace Papers.arxiv_1805_04966

open SimpleGraph

section TreeBranches

variable {V : Type*}

/-- The terminal branch `treeBranch hT w u` from `w` to `u`, consisting of all vertices on the
unique `w`--`u` path except `w` itself. -/
def treeBranch {T : SimpleGraph V} (hT : T.IsTree) (w u : V) : Set V :=
  {z : V | z ∈ (hT.uniquePath w u).support ∧ z ≠ w}

/-- Definitional expansion of `treeBranch`. -/
theorem treeBranch_def {T : SimpleGraph V} (hT : T.IsTree) (w u : V) :
    treeBranch hT w u = {z : V | z ∈ (hT.uniquePath w u).support ∧ z ≠ w} := rfl

@[simp, grind =]
theorem mem_treeBranch_iff {T : SimpleGraph V} (hT : T.IsTree) {w u z : V} :
    z ∈ treeBranch hT w u ↔ z ∈ (hT.uniquePath w u).support ∧ z ≠ w := Iff.rfl

/-- Finset version of `treeBranch hT w u`. -/
noncomputable def treeBranchFinset {T : SimpleGraph V} (hT : T.IsTree) (w u : V) : Finset V := by
  classical
  exact (hT.uniquePath w u).support.toFinset.erase w

@[simp, grind =]
theorem mem_treeBranchFinset_iff {T : SimpleGraph V} (hT : T.IsTree) {w u z : V} :
    z ∈ treeBranchFinset hT w u ↔ z ∈ treeBranch hT w u := by
  classical
  simp [treeBranchFinset, treeBranch, and_comm]

@[simp, norm_cast]
theorem coe_treeBranchFinset {T : SimpleGraph V} (hT : T.IsTree) (w u : V) :
    (treeBranchFinset hT w u : Set V) = treeBranch hT w u := by
  ext z
  simp

/-- Any terminal vertex of a major vertex `w` is distinct from `w`. -/
theorem ne_of_mem_terminalVertices {T : SimpleGraph V} [T.LocallyFinite] {w u : V}
    (hu : u ∈ terminalVertices T w) : u ≠ w := by
  have hu' := mem_terminalVertices_iff.mp hu
  have h1 : T.degree u = 1 := hu'.1
  have h3 : 3 ≤ T.degree w := hu'.2.1
  intro heq
  rw [heq] at h1
  omega

private lemma internal_path_adj_pair {T : SimpleGraph V} {u w z : V} {p : T.Walk u w}
    (hp : p.IsPath) (hz : z ∈ p.support) (hzu : z ≠ u) (hzw : z ≠ w) :
    ∃ p₁ p₂ : V, p₁ ∈ p.support ∧ p₂ ∈ p.support ∧ p₁ ≠ p₂ ∧ T.Adj z p₁ ∧ T.Adj z p₂ := by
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
  · have h := p.adj_getVert_succ hi_lt
    rwa [hi_eq] at h

private lemma two_le_degree_of_internal_path {T : SimpleGraph V} [T.LocallyFinite] {u w z : V}
    {p : T.Walk u w} (hp : p.IsPath) (hz : z ∈ p.support) (hzu : z ≠ u) (hzw : z ≠ w) :
    2 ≤ T.degree z := by
  classical
  obtain ⟨p₁, p₂, _, _, hp₁₂, hp₁, hp₂⟩ := internal_path_adj_pair hp hz hzu hzw
  have hsub : ({p₁, p₂} : Finset V) ⊆ T.neighborFinset z := fun a ha ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      [simp [mem_neighborFinset, hp₁]; simp [Finset.mem_singleton.mp ha, mem_neighborFinset, hp₂]]
  calc 2 = ({p₁, p₂} : Finset V).card := (Finset.card_pair hp₁₂).symm
    _ ≤ (T.neighborFinset z).card := Finset.card_le_card hsub
    _ = T.degree z := card_neighborFinset_eq_degree T z

/-- On a path `p : T.Walk u w` whose vertices other than `w` have degree at most `2`, any
neighbor of a vertex in `p.support \ {w}` stays in `p.support`. -/
theorem adj_mem_support_of_path_deg_le_two {T : SimpleGraph V} [T.LocallyFinite]
    {u w z a : V} {p : T.Walk u w} (hp : p.IsPath) (hu_deg : T.degree u = 1)
    (hdeg_le : ∀ x ∈ p.support, x ≠ w → T.degree x ≤ 2) (hz : z ∈ p.support) (hzw : z ≠ w)
    (hadj : T.Adj z a) : a ∈ p.support := by
  classical
  by_cases hzu : z = u
  · subst hzu
    obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hu_deg
    rw [huniq a hadj, ← huniq p.snd (p.adj_snd (Walk.not_nil_of_ne hzw))]
    exact p.getVert_mem_support 1
  · obtain ⟨p₁, p₂, hp₁_m, hp₂_m, hp₁₂, hp₁, hp₂⟩ := internal_path_adj_pair hp hz hzu hzw
    have hsub : ({p₁, p₂} : Finset V) ⊆ T.neighborFinset z := fun b hb ↦ by
      rcases Finset.mem_insert.mp hb with rfl | hb <;>
        [simp [mem_neighborFinset, hp₁]; simp [Finset.mem_singleton.mp hb, mem_neighborFinset, hp₂]]
    have hcard : (T.neighborFinset z).card ≤ ({p₁, p₂} : Finset V).card := by
      rw [Finset.card_pair hp₁₂, card_neighborFinset_eq_degree]
      exact hdeg_le z hz hzw
    have ha_mem : a ∈ ({p₁, p₂} : Finset V) := by
      rw [Finset.eq_of_subset_of_card_le hsub hcard, mem_neighborFinset]
      exact hadj
    rcases Finset.mem_insert.mp ha_mem with rfl | ha <;>
      [exact hp₁_m; exact Finset.mem_singleton.mp ha ▸ hp₂_m]

private lemma mem_support_ne_of_walk_not_mem {T : SimpleGraph V} [T.LocallyFinite] {u w : V}
    {p : T.Walk u w} (hp : p.IsPath) (hu_deg : T.degree u = 1)
    (hdeg_le : ∀ x ∈ p.support, x ≠ w → T.degree x ≤ 2) {a b : V} (r : T.Walk a b)
    (ha : a ∈ p.support) (haw : a ≠ w) (hw : w ∉ r.support) :
    b ∈ p.support ∧ b ≠ w := by
  induction r with
  | nil => exact ⟨ha, haw⟩
  | @cons x y _ hxy _ ih =>
    have hxw : x ≠ w := fun h ↦ hw (h ▸ Walk.start_mem_support _)
    have hyw : y ≠ w := fun h ↦ hw (by subst h; simp)
    exact ih (adj_mem_support_of_path_deg_le_two hp hu_deg hdeg_le ha hxw hxy) hyw
      fun h ↦ hw (by simp [h])

private lemma mem_sector_of_mem_uniquePath_child {T : SimpleGraph V} (hT : T.IsTree)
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

/-- For a terminal vertex `u` of `w`, `c := (hT.uniquePath w u).snd` is a child of `w` (rooted
at `w`) whose sector `hT.sector w c` equals `treeBranch hT w u`. -/
theorem treeBranch_eq_sector_snd {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    {w u : V} (hu : u ∈ terminalVertices T w) :
    hT.IsChild w w (hT.uniquePath w u).snd ∧
      treeBranch hT w u = hT.sector w (hT.uniquePath w u).snd := by
  classical
  have huw : u ≠ w := ne_of_mem_terminalVertices hu
  set p := hT.uniquePath w u
  set c := p.snd
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne huw.symm
  have hwc : T.Adj w c := p.adj_snd hnil
  have hc : hT.IsChild w w c := ⟨hwc, hT.isAncestor_root w c⟩
  have hcw : c ≠ w := hwc.ne.symm
  refine ⟨hc, Set.Subset.antisymm ?_ ?_⟩
  · intro z hz
    rw [mem_treeBranch_iff] at hz
    have hc_wz : c ∈ (hT.uniquePath w z).support := by
      have hcons : p = Walk.cons hwc p.tail := (p.cons_tail_eq hnil).symm
      have hz_tail : z ∈ p.tail.support := by
        have hz' := hz.1
        change z ∈ p.support at hz'
        rw [hcons, Walk.support_cons, List.mem_cons] at hz'
        exact hz'.resolve_left hz.2
      have hnd := (hT.uniquePath_isPath w u).support_nodup
      change p.support.Nodup at hnd
      rw [hcons, Walk.support_cons, List.nodup_cons] at hnd
      have hw_not : w ∉ (p.tail.takeUntil z hz_tail).support := fun h ↦
        hnd.1 (p.tail.support_takeUntil_subset_support hz_tail h)
      have hpath_tail : p.tail.IsPath := by
        have hp := hT.uniquePath_isPath w u
        change p.IsPath at hp
        rw [hcons] at hp
        exact hp.of_cons
      have hpath_wz : (Walk.cons hwc (p.tail.takeUntil z hz_tail)).IsPath :=
        (Walk.cons_isPath_iff hwc _).mpr ⟨hpath_tail.takeUntil hz_tail, hw_not⟩
      rw [← hT.uniquePath_eq_of_isPath hpath_wz, Walk.support_cons]
      exact List.mem_cons_of_mem w (p.tail.takeUntil z hz_tail).start_mem_support
    exact hc_wz
  · intro z hz
    have hzw : z ≠ w := fun h ↦ by rw [h] at hz; exact hT.notMem_sector_of_isChild hc hz
    have hsplit := hT.uniquePath_append_of_mem_support hz
    have hwc_walk : hT.uniquePath w c = Walk.cons hwc Walk.nil :=
      (hT.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hwc)).symm
    have hw_not_cz : w ∉ (hT.uniquePath c z).support := by
      have hnd := (hT.uniquePath_isPath w z).support_nodup
      rw [← hsplit, hwc_walk, Walk.cons_append, Walk.nil_append, Walk.support_cons,
        List.nodup_cons] at hnd
      exact hnd.1
    obtain ⟨hdeg_u, _, hnoint⟩ := (isTerminalOf_iff_no_internal_major_of_isTree hT).mp hu
    have hdeg_le : ∀ x ∈ (hT.uniquePath u w).support, x ≠ w → T.degree x ≤ 2 := by
      intro x hx hxw
      have hnm := hnoint x hx hxw
      rw [isMajorVertex_def] at hnm
      omega
    have hc_uw : c ∈ (hT.uniquePath u w).support := by
      rw [← hT.uniquePath_reverse w u, Walk.support_reverse, List.mem_reverse]
      exact p.getVert_mem_support 1
    obtain ⟨hz_uw, _⟩ := mem_support_ne_of_walk_not_mem (hT.uniquePath_isPath u w) hdeg_u
      hdeg_le (hT.uniquePath c z) hc_uw hcw hw_not_cz
    refine ⟨?_, hzw⟩
    rwa [← hT.uniquePath_reverse u w, Walk.support_reverse, List.mem_reverse]

/-- Exact cardinality of a tree branch: `(treeBranch hT w u).ncard = T.dist w u`. -/
theorem ncard_treeBranch_eq_dist {T : SimpleGraph V} (hT : T.IsTree) (w u : V) :
    (treeBranch hT w u).ncard = T.dist w u := by
  classical
  have hcard : (treeBranchFinset hT w u).card = T.dist w u := by
    rw [treeBranchFinset, Finset.card_erase_of_mem
        (List.mem_toFinset.mpr (hT.uniquePath w u).start_mem_support),
      List.toFinset_card_of_nodup (hT.uniquePath_isPath w u).support_nodup,
      Walk.length_support, hT.uniquePath_length_eq_dist]
    omega
  rw [← coe_treeBranchFinset hT w u, Set.ncard_coe_finset, hcard]

/-- For `d ≤ T.dist w u`, the `d`-th vertex along `hT.uniquePath w u` has distance `d` from
`w`. -/
theorem dist_uniquePath_getVert {T : SimpleGraph V} (hT : T.IsTree) (w u : V)
    {d : ℕ} (hd : d ≤ T.dist w u) : T.dist w ((hT.uniquePath w u).getVert d) = d := by
  have hlen : (hT.uniquePath w u).length = T.dist w u := hT.uniquePath_length_eq_dist w u
  have hpk := hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath w u).take d)
  rw [← hT.uniquePath_length_eq_dist, ← hpk, Walk.take_length, min_eq_left (by omega)]

/-- On any terminal branch `treeBranch hT w u`, for every `1 ≤ d ≤ T.dist w u`, there is a
unique vertex `v ∈ treeBranch hT w u` at distance `d` from `w`. -/
theorem exists_unique_mem_treeBranch_dist_eq {T : SimpleGraph V} (hT : T.IsTree) {w u : V}
    {d : ℕ} (hd1 : 1 ≤ d) (hdu : d ≤ T.dist w u) :
    ∃! v : V, v ∈ treeBranch hT w u ∧ T.dist w v = d := by
  let p := hT.uniquePath w u
  have hlen : p.length = T.dist w u := hT.uniquePath_length_eq_dist w u
  refine ⟨p.getVert d, ⟨⟨p.getVert_mem_support d, fun heq ↦ ?_⟩,
      dist_uniquePath_getVert hT w u hdu⟩, fun v ⟨hv_mem, hvd⟩ ↦ ?_⟩
  · have h0 : p.getVert d = p.getVert 0 := by simpa using heq
    have := (hT.uniquePath_isPath w u).getVert_injOn (by omega : d ≤ p.length)
      (Nat.zero_le _) h0
    omega
  · obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv_mem.1
    have hdi : T.dist w (p.getVert i) = i :=
      dist_uniquePath_getVert hT w u (hi_le.trans_eq hlen)
    rw [hi_eq, hvd] at hdi
    rw [← hi_eq, hdi]

/-- If `u ∈ terminalVertices T w`, `v ∈ treeBranch hT w u`, and `z ∉ treeBranch hT w u`, then
the unique `v`--`z` path passes through `w`, so `T.dist v z = T.dist v w + T.dist w z`. -/
theorem dist_of_mem_treeBranch_of_notMem {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    {w u v z : V} (hu : u ∈ terminalVertices T w) (hv : v ∈ treeBranch hT w u)
    (hz : z ∉ treeBranch hT w u) : T.dist v z = T.dist v w + T.dist w z := by
  obtain ⟨hc, hsec⟩ := treeBranch_eq_sector_snd hT hu
  set c := (hT.uniquePath w u).snd
  have hv_sec : v ∈ hT.sector w c := hsec ▸ hv
  have hz_not : z ∉ hT.sector w c := fun h ↦ hz (hsec ▸ h)
  have hclosed : ∀ a ∈ hT.sector w c, ∀ b : V, T.Adj a b → b ≠ w → b ∈ hT.sector w c := by
    intro a ha b hab hbw
    rcases (hT.adj_iff_isChild_or_isChild (o := w)).mp hab with hchild | hpar
    · exact hT.isAncestor_trans ha hchild.isAncestor
    · have ha_ne : a ≠ w := fun h ↦ by rw [h] at ha; exact hT.notMem_sector_of_isChild hc ha
      have hb_par : b = hT.treeParent w a := ((hT.treeParent_eq_iff ha_ne).mpr hpar).symm
      rw [hb_par]
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent ha_ne).mp ha with hca | hanc
      · exact False.elim (hbw (hb_par.trans (hca ▸ hT.isAncestor_treeParent_of_isChild hc)))
      · exact hanc
  have hw_supp : w ∈ (hT.uniquePath v z).support := by
    by_contra hw_not
    have hind : ∀ {a b : V} (r : T.Walk a b), a ∈ hT.sector w c → w ∉ r.support →
        b ∈ hT.sector w c := fun r ha hr ↦ by
      induction r with
      | nil => exact ha
      | @cons x y _ hxy _ ih =>
        have hyw : y ≠ w := fun h ↦ hr (by subst h; simp)
        exact ih (hclosed x ha y hxy hyw) fun h ↦ hr (by simp [h])
    exact hz_not (hind (hT.uniquePath v z) hv_sec hw_not)
  exact (hT.dist_add_dist_eq_of_mem_uniquePath_support hw_supp).symm

private lemma exists_walk_getVert_to_getVert {T : SimpleGraph V} :
    ∀ {x y : V} (p : T.Walk x y) {a b : ℕ}, a ≤ b → b ≤ p.length →
      ∃ q : T.Walk (p.getVert a) (p.getVert b), q.length = b - a
  | _, _, .nil, 0, 0, _, _ => ⟨.nil, rfl⟩
  | _, _, .nil, _ + 1, _, _, hb => by simp at hb; omega
  | _, _, .nil, 0, _ + 1, _, hb => by simp at hb
  | _, _, .cons _ _, 0, 0, _, _ => ⟨.nil, rfl⟩
  | _, _, .cons hadj p', 0, b + 1, _, hb => by
    obtain ⟨q', hq'⟩ := exists_walk_getVert_to_getVert p' (Nat.zero_le b) (by simp at hb; omega)
    let q := (Walk.cons hadj (q'.copy (Walk.getVert_zero p') rfl)).copy
      (Walk.getVert_zero (Walk.cons hadj p')).symm rfl
    exact ⟨q, by simp [q, hq']⟩
  | _, _, .cons _ p', a + 1, b + 1, hab, hb => by
    obtain ⟨q, hq⟩ :=
      exists_walk_getVert_to_getVert p' (Nat.succ_le_succ_iff.mp hab) (by simp at hb; omega)
    exact ⟨q, by simp [hq]⟩

/-- For any two vertices `v₁, v₂ ∈ treeBranch hT w u`, their distance equals
`Nat.dist (T.dist w v₁) (T.dist w v₂)`. -/
theorem dist_of_mem_treeBranch_both {T : SimpleGraph V} (hT : T.IsTree) {w u v₁ v₂ : V}
    (hv₁ : v₁ ∈ treeBranch hT w u) (hv₂ : v₂ ∈ treeBranch hT w u) :
    T.dist v₁ v₂ = Nat.dist (T.dist w v₁) (T.dist w v₂) := by
  let p := hT.uniquePath w u
  have hlen : p.length = T.dist w u := hT.uniquePath_length_eq_dist w u
  obtain ⟨i₁, hi₁, hle₁⟩ := Walk.mem_support_iff_exists_getVert.mp hv₁.1
  obtain ⟨i₂, hi₂, hle₂⟩ := Walk.mem_support_iff_exists_getVert.mp hv₂.1
  have hd₁ : T.dist w v₁ = i₁ := by
    rw [← hi₁]; exact dist_uniquePath_getVert hT w u (hle₁.trans_eq hlen)
  have hd₂ : T.dist w v₂ = i₂ := by
    rw [← hi₂]; exact dist_uniquePath_getVert hT w u (hle₂.trans_eq hlen)
  have hseg : ∀ {a b : ℕ}, a ≤ b → b ≤ p.length → T.dist (p.getVert a) (p.getVert b) = b - a := by
    intro a b hab hbp
    obtain ⟨q, hq⟩ := exists_walk_getVert_to_getVert p hab hbp
    have hda : T.dist w (p.getVert a) = a :=
      dist_uniquePath_getVert hT w u ((hab.trans hbp).trans_eq hlen)
    have hdb : T.dist w (p.getVert b) = b :=
      dist_uniquePath_getVert hT w u (hbp.trans_eq hlen)
    have hle_ba : T.dist (p.getVert a) (p.getVert b) ≤ b - a := (dist_le q).trans_eq hq
    have htri :
        T.dist w (p.getVert b) ≤ T.dist w (p.getVert a) + T.dist (p.getVert a) (p.getVert b) :=
      hT.connected.dist_triangle
    omega
  rw [hd₁, hd₂, ← hi₁, ← hi₂]
  rcases le_total i₁ i₂ with h | h
  · rw [hseg h hle₂]; exact (Nat.dist_eq_sub_of_le h).symm
  · rw [SimpleGraph.dist_comm, hseg h hle₁, Nat.dist_comm]; exact (Nat.dist_eq_sub_of_le h).symm

/-- Terminal branches of distinct exterior-major/terminal pairs `(w₁, u₁) ≠ (w₂, u₂)` are
disjoint. -/
theorem disjoint_treeBranch {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    {w₁ w₂ u₁ u₂ : V} (hu₁ : u₁ ∈ terminalVertices T w₁) (hu₂ : u₂ ∈ terminalVertices T w₂)
    (hne : w₁ ≠ w₂ ∨ u₁ ≠ u₂) : Disjoint (treeBranch hT w₁ u₁) (treeBranch hT w₂ u₂) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  by_cases hw : w₁ = w₂
  · subst hw
    have hu12 : u₁ ≠ u₂ := hne.resolve_left (not_not.mpr rfl)
    obtain ⟨hc₁, hsec₁⟩ := treeBranch_eq_sector_snd hT hu₁
    obtain ⟨hc₂, hsec₂⟩ := treeBranch_eq_sector_snd hT hu₂
    have hc12 : (hT.uniquePath w₁ u₁).snd ≠ (hT.uniquePath w₁ u₂).snd := by
      intro hceq
      have hu₁_br : u₁ ∈ treeBranch hT w₁ u₂ := by
        rw [hsec₂, ← hceq, ← hsec₁]
        exact ⟨(hT.uniquePath w₁ u₁).end_mem_support, ne_of_mem_terminalVertices hu₁⟩
      have hu₁_deg := (mem_terminalVertices_iff.mp hu₁).1
      have h2 := two_le_degree_of_internal_path (hT.uniquePath_isPath w₁ u₂) hu₁_br.1
        hu₁_br.2 hu12
      omega
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hc12)
      (hsec₁ ▸ hz₁) (hsec₂ ▸ hz₂)
  · have hw₂_not : w₂ ∉ treeBranch hT w₁ u₁ := by
      intro hmem
      rw [mem_treeBranch_iff] at hmem
      obtain ⟨_, _, hnoint⟩ := (isTerminalOf_iff_no_internal_major_of_isTree hT).mp hu₁
      have hw₂_supp : w₂ ∈ (hT.uniquePath u₁ w₁).support := by
        rw [← hT.uniquePath_reverse w₁ u₁, Walk.support_reverse, List.mem_reverse]
        exact hmem.1
      exact hnoint w₂ hw₂_supp (Ne.symm hw) (mem_terminalVertices_iff.mp hu₂).2.1
    have hw₁_not : w₁ ∉ treeBranch hT w₂ u₂ := by
      intro hmem
      rw [mem_treeBranch_iff] at hmem
      obtain ⟨_, _, hnoint⟩ := (isTerminalOf_iff_no_internal_major_of_isTree hT).mp hu₂
      have hw₁_supp : w₁ ∈ (hT.uniquePath u₂ w₂).support := by
        rw [← hT.uniquePath_reverse w₂ u₂, Walk.support_reverse, List.mem_reverse]
        exact hmem.1
      exact hnoint w₁ hw₁_supp hw (mem_terminalVertices_iff.mp hu₁).2.1
    have h1 := dist_of_mem_treeBranch_of_notMem hT hu₁ hz₁ hw₂_not
    have h2 := dist_of_mem_treeBranch_of_notMem hT hu₂ hz₂ hw₁_not
    rw [SimpleGraph.dist_comm (G := T) (u := w₂) (v := w₁)] at h2
    have hpos := hT.connected.pos_dist_of_ne hw
    omega

private lemma two_le_card_childrenFinset_of_isMajorVertex {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (o w : V) (hw : IsMajorVertex T w) :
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
      have : 3 ≤ T.degree w := hw
      omega
    exact hcard.trans (Finset.card_le_card hsub)

/-- If `w` is a major vertex with child `c` (rooted at `o`) whose sector contains no major
vertices, then that sector contains a terminal vertex of `w` whose entire path from `w` stays
in `hT.sector o c`. -/
theorem exists_terminal_in_child_sector [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {o w c : V} (hw : IsMajorVertex T w) (hc : hT.IsChild o w c)
    (hnomaj : ∀ z ∈ hT.sector o c, ¬ IsMajorVertex T z) :
    ∃ u ∈ terminalVertices T w, u ∈ hT.sector o c ∧
      (∀ z ∈ (hT.uniquePath w u).support, z ≠ w → z ∈ hT.sector o c) := by
  classical
  have := Fintype.ofFinite V
  let Sc : Finset V := Finset.univ.filter (· ∈ hT.sector o c)
  obtain ⟨u, huSc, hu_max⟩ := Finset.exists_max_image Sc (T.dist o)
    ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hT.self_mem_sector o c⟩⟩
  have hu_sec : u ∈ hT.sector o c := (Finset.mem_filter.mp huSc).2
  have hu_ne_o : u ≠ o := fun huo ↦ by
    have := (hT.isChild_iff_adj_and_dist_eq.mp hc).2
    have hanc := hT.isAncestor_iff_dist_add_dist_eq.mp hu_sec
    rw [huo, SimpleGraph.dist_self] at hanc
    omega
  have hu_deg : T.degree u = 1 := by
    rw [degree_eq_one_iff_existsUnique_adj]
    refine ⟨hT.treeParent o u, (hT.adj_treeParent hu_ne_o).symm, fun x hux ↦ ?_⟩
    rcases hT.adj_iff_isChild_or_isChild.mp hux with hx | hx
    · have hle := hu_max x (Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        hT.isAncestor_trans hu_sec hx.isAncestor⟩)
      have := (hT.isChild_iff_adj_and_dist_eq.mp hx).2
      omega
    · exact ((hT.treeParent_eq_iff hu_ne_o).mpr hx).symm
  have hsub_sec : ∀ z ∈ (hT.uniquePath w u).support, z ≠ w → z ∈ hT.sector o c :=
    fun z hz hzw ↦ mem_sector_of_mem_uniquePath_child hT hc hu_sec hz hzw
  refine ⟨u, ?_, hu_sec, hsub_sec⟩
  rw [mem_terminalVertices_iff, isTerminalOf_iff_no_internal_major_of_isTree hT]
  refine ⟨hu_deg, hw, fun z hz_supp hzw ↦ hnomaj z (hsub_sec z (by
    rwa [← hT.uniquePath_reverse u w, Walk.support_reverse, List.mem_reverse]) hzw)⟩

/-- Every sector containing at least one major vertex contains an exterior major vertex in
`exteriorMajorSet T`. -/
theorem exists_exteriorMajor_in_sector [Finite V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {o s : V} (hmaj_s : ∃ m ∈ hT.sector o s, IsMajorVertex T m) :
    ∃ w ∈ exteriorMajorSet T, w ∈ hT.sector o s := by
  classical
  have := Fintype.ofFinite V
  let M : Finset V := Finset.univ.filter fun m ↦ m ∈ hT.sector o s ∧ IsMajorVertex T m
  have hM_ne : M.Nonempty :=
    let ⟨m, hm1, hm2⟩ := hmaj_s; ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm1, hm2⟩⟩
  obtain ⟨w, hwM, hw_max⟩ := Finset.exists_max_image M (T.dist o) hM_ne
  have hw_sec := (Finset.mem_filter.mp hwM).2.1
  have hw_maj := (Finset.mem_filter.mp hwM).2.2
  have hcard2 := two_le_card_childrenFinset_of_isMajorVertex hT o w hw_maj
  obtain ⟨c₁, hc₁, c₂, hc₂, hc₁₂⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (hT.childrenFinset o w).card)
  have hc₁' := hT.mem_childrenFinset_iff.mp hc₁
  have hc₂' := hT.mem_childrenFinset_iff.mp hc₂
  have hno_maj : ∀ c, hT.IsChild o w c → ∀ z ∈ hT.sector o c, ¬ IsMajorVertex T z :=
    fun c hc z hz hzm ↦ by
      have hle := hw_max z (Finset.mem_filter.mpr ⟨Finset.mem_univ z,
        hT.isAncestor_trans hw_sec (hT.isAncestor_trans hc.isAncestor hz), hzm⟩)
      have := (hT.isChild_iff_adj_and_dist_eq.mp hc).2
      have := hT.isAncestor_iff_dist_add_dist_eq.mp hz
      omega
  obtain ⟨u₁, hu₁_term, hu₁_sec, _⟩ :=
    exists_terminal_in_child_sector hT hw_maj hc₁' (hno_maj c₁ hc₁')
  obtain ⟨u₂, hu₂_term, hu₂_sec, _⟩ :=
    exists_terminal_in_child_sector hT hw_maj hc₂' (hno_maj c₂ hc₂')
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁' hc₂' hc₁₂) hu₁_sec (h ▸ hu₂_sec)
  refine ⟨w, mem_exteriorMajorSet_iff.mpr ⟨hw_maj, ?_⟩, hw_sec⟩
  rw [terminalDegree_def, ← Set.ncard_pair hu₁₂]
  exact Set.ncard_le_ncard (Set.insert_subset hu₁_term (Set.singleton_subset_iff.mpr hu₂_term))
    (Set.toFinite _)

/-- If `w ∈ exteriorMajorSet T` and `y ≠ w` lies outside every terminal branch of `w`, then
`y` lies in `hT.sector w c` for a child `c` of `w` containing another exterior major vertex
`w' ≠ w`, which separates `y` from every terminal branch of `w`. -/
theorem exists_child_exteriorMajor_of_notMem_branches [Finite V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {w y : V} (hw : w ∈ exteriorMajorSet T) (hyw : y ≠ w)
    (hy_not : y ∉ ⋃ u ∈ terminalVertices T w, treeBranch hT w u) :
    ∃ c : V, hT.IsChild w w c ∧ y ∈ hT.sector w c ∧
      ∃ w' ∈ exteriorMajorSet T, w' ∈ hT.sector w c ∧ w' ≠ w ∧
        T.dist w' y < T.dist w' w + T.dist w y ∧
        ∀ u ∈ terminalVertices T w, ∀ x ∈ treeBranch hT w u,
          T.dist w' x = T.dist w' w + T.dist w x := by
  obtain ⟨c, ⟨hc, hy_sec⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := w) (u := w) (v := y)).mp
      ⟨by simp, hyw⟩
  have hmaj_sec : ∃ m ∈ hT.sector w c, IsMajorVertex T m := by
    by_contra hno
    push Not at hno
    obtain ⟨u, hu_term, hu_sec, _⟩ := exists_terminal_in_child_sector hT hw.1 hc hno
    obtain ⟨hc_snd, hbr⟩ := treeBranch_eq_sector_snd hT hu_term
    have hce : (hT.uniquePath w u).snd = c := by
      have h1 := (hT.mem_sector_ne_iff_existsUnique_child (o := w) (u := w) (v := u)).mp
        ⟨by simp, ne_of_mem_terminalVertices hu_term⟩
      exact ExistsUnique.unique h1 ⟨hc_snd, (hT.uniquePath w u).getVert_mem_support 1⟩ ⟨hc, hu_sec⟩
    apply hy_not
    exact Set.mem_iUnion₂.mpr ⟨u, hu_term, by rw [hbr, hce]; exact hy_sec⟩
  obtain ⟨w', hw'_ext, hw'_sec⟩ := exists_exteriorMajor_in_sector hT hmaj_sec
  have hw'_ne : w' ≠ w := fun h ↦ hT.notMem_sector_of_isChild hc (h ▸ hw'_sec)
  have hlt : T.dist w' y < T.dist w' w + T.dist w y := by
    have hcw' : T.dist w c + T.dist c w' = T.dist w w' :=
      hT.isAncestor_iff_dist_add_dist_eq.mp hw'_sec
    have hcy : T.dist w c + T.dist c y = T.dist w y :=
      hT.isAncestor_iff_dist_add_dist_eq.mp hy_sec
    have hwc : T.dist w c = 1 := dist_eq_one_iff_adj.mpr hc.adj
    have htri : T.dist w' y ≤ T.dist w' c + T.dist c y := hT.connected.dist_triangle
    rw [SimpleGraph.dist_comm (G := T) (u := w') (v := c)] at htri
    rw [SimpleGraph.dist_comm (G := T) (u := w') (v := w)]
    omega
  refine ⟨c, hc, hy_sec, w', hw'_ext, hw'_sec, hw'_ne, hlt, fun u hu x hx ↦ ?_⟩
  have hw'_not : w' ∉ treeBranch hT w u := fun hmem ↦ by
    rw [mem_treeBranch_iff] at hmem
    obtain ⟨_, _, hnoint⟩ := (isTerminalOf_iff_no_internal_major_of_isTree hT).mp hu
    have hw'_supp : w' ∈ (hT.uniquePath u w).support := by
      rw [← hT.uniquePath_reverse w u, Walk.support_reverse, List.mem_reverse]
      exact hmem.1
    exact hnoint w' hw'_supp hw'_ne hw'_ext.1
  have hdist := dist_of_mem_treeBranch_of_notMem hT hu hx hw'_not
  rw [SimpleGraph.dist_comm (G := T) (u := x) (v := w'),
    SimpleGraph.dist_comm (G := T) (u := x) (v := w),
    SimpleGraph.dist_comm (G := T) (u := w) (v := w')] at hdist
  omega

private lemma add_dist_add_walk_length_mod_two_of_isTree {T : SimpleGraph V} (hT : T.IsTree)
    (z : V) : ∀ {x y : V} (p : T.Walk x y), (T.dist z x + T.dist z y + p.length) % 2 = 0
  | _, _, .nil => by simp; omega
  | _, _, .cons hadj q => by
    have ih := add_dist_add_walk_length_mod_two_of_isTree hT z q
    rcases hT.dist_eq_dist_add_one_of_adj z hadj with _ | _ <;>
      [rw [Walk.length_cons]; rw [Walk.length_cons]] <;> omega

private lemma dist_add_dist_eq_of_disjoint_child_sectors {T : SimpleGraph V} (hT : T.IsTree)
    {c x₁ y₁ z y : V} (hx₁ : hT.IsChild c c x₁) (hy₁ : hT.IsChild c c y₁) (hx₁y₁ : x₁ ≠ y₁)
    (hz : z ∈ hT.sector c x₁) (hy : y ∈ hT.sector c y₁) :
    T.dist z y = T.dist c z + T.dist c y := by
  have hdisj := hT.disjoint_sector_of_isChild_ne hx₁ hy₁ hx₁y₁
  let p := (hT.uniquePath z c).append (hT.uniquePath c y)
  have hp : p.IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hT.uniquePath_isPath z c, (hT.uniquePath_isPath c y).tail, List.disjoint_left.mpr ?_⟩
    intro a ha_zc ha_cy_tail
    have ha_cy := List.mem_of_mem_tail ha_cy_tail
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

/-- **Midpoint Lemma**: in a finite non-path tree `T`, if distinct vertices `x ≠ y` are
equidistant from every exterior major vertex `w ∈ exteriorMajorSet T`, then there exist
`w ∈ exteriorMajorSet T` and distinct `u₁, u₂ ∈ terminalVertices T w` such that
`x ∈ treeBranch hT w u₁`, `y ∈ treeBranch hT w u₂`, and `T.dist w x = T.dist w y`. -/
theorem exists_branch_pair_of_forall_dist_eq [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hnp : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) {x y : V}
    (hxy : x ≠ y) (heq : ∀ w ∈ exteriorMajorSet T, T.dist w x = T.dist w y) :
    ∃ w ∈ exteriorMajorSet T, ∃ u₁ ∈ terminalVertices T w, ∃ u₂ ∈ terminalVertices T w,
      u₁ ≠ u₂ ∧ x ∈ treeBranch hT w u₁ ∧ y ∈ treeBranch hT w u₂ ∧ T.dist w x = T.dist w y := by
  classical
  obtain ⟨w₀, hw₀⟩ := nonempty_exteriorMajorSet_of_isTree hT hnp
  have heven : T.dist x y % 2 = 0 := by
    have hpar := add_dist_add_walk_length_mod_two_of_isTree hT w₀ (hT.uniquePath x y)
    have heq0 := heq w₀ hw₀
    rw [hT.uniquePath_length_eq_dist] at hpar
    omega
  obtain ⟨d, hd⟩ : ∃ d : ℕ, T.dist x y = 2 * d := ⟨T.dist x y / 2, by omega⟩
  have hd_pos : 1 ≤ d := by have := hT.connected.pos_dist_of_ne hxy; omega
  let p := hT.uniquePath x y
  have hp_len : p.length = 2 * d := (hT.uniquePath_length_eq_dist x y).trans hd
  let m := p.getVert d
  let c₁ := p.getVert (d - 1)
  let c₂ := p.getVert (d + 1)
  have hmc₁ : T.Adj m c₁ := by
    have h := (p.adj_getVert_succ (by omega : d - 1 < p.length)).symm
    have hidx : d - 1 + 1 = d := by omega
    rwa [hidx] at h
  have hmc₂ : T.Adj m c₂ := p.adj_getVert_succ (by omega : d < p.length)
  have hc₁₂ : c₁ ≠ c₂ := fun h ↦ by
    have := (hT.uniquePath_isPath x y).getVert_injOn (by omega : d - 1 ≤ p.length)
      (by omega : d + 1 ≤ p.length) h
    omega
  have hdist_take : ∀ k ≤ p.length, T.dist x (p.getVert k) = k := fun k hk ↦
    dist_uniquePath_getVert hT x y (hk.trans_eq (hT.uniquePath_length_eq_dist x y))
  have hdist_xm : T.dist x m = d := hdist_take d (by omega)
  have hdist_xc₁ : T.dist x c₁ = d - 1 := hdist_take (d - 1) (by omega)
  have hdist_my : T.dist m y = d := by
    have h := hT.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support d)
    change T.dist x m + T.dist m y = T.dist x y at h
    omega
  have hdist_c₂y : T.dist c₂ y = d - 1 := by
    have h := hT.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support (d + 1))
    have hd1 : T.dist x c₂ = d + 1 := hdist_take (d + 1) (by omega)
    change T.dist x c₂ + T.dist c₂ y = T.dist x y at h
    omega
  have hchild₁ : hT.IsChild m m c₁ :=
    hT.isChild_iff_adj_and_dist_eq.mpr ⟨hmc₁, by simp [dist_eq_one_iff_adj.mpr hmc₁]⟩
  have hchild₂ : hT.IsChild m m c₂ :=
    hT.isChild_iff_adj_and_dist_eq.mpr ⟨hmc₂, by simp [dist_eq_one_iff_adj.mpr hmc₂]⟩
  have hx_sec : x ∈ hT.sector m c₁ := by
    rw [hT.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq, dist_eq_one_iff_adj.mpr hmc₁,
      SimpleGraph.dist_comm (G := T) (u := c₁) (v := x),
      SimpleGraph.dist_comm (G := T) (u := m) (v := x), hdist_xc₁, hdist_xm]
    omega
  have hy_sec : y ∈ hT.sector m c₂ := by
    rw [hT.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq, dist_eq_one_iff_adj.mpr hmc₂,
      hdist_c₂y, hdist_my]
    omega
  have hno_ext₁ : ∀ w ∈ hT.sector m c₁, w ∉ exteriorMajorSet T := fun w hw hwm ↦ by
    have hwy := dist_add_dist_eq_of_disjoint_child_sectors hT hchild₁ hchild₂ hc₁₂ hw hy_sec
    have hwm_anc := hT.isAncestor_iff_dist_add_dist_eq.mp hw
    have htri : T.dist w x ≤ T.dist w c₁ + T.dist c₁ x := hT.connected.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hmc₁] at hwm_anc
    rw [SimpleGraph.dist_comm (G := T) (u := c₁) (v := x),
      SimpleGraph.dist_comm (G := T) (u := w) (v := c₁)] at htri
    have heqw := heq w hwm
    omega
  have hno_ext₂ : ∀ w ∈ hT.sector m c₂, w ∉ exteriorMajorSet T := fun w hw hwm ↦ by
    have hwx := dist_add_dist_eq_of_disjoint_child_sectors hT hchild₂ hchild₁ hc₁₂.symm hw hx_sec
    have hwm_anc := hT.isAncestor_iff_dist_add_dist_eq.mp hw
    have htri : T.dist w y ≤ T.dist w c₂ + T.dist c₂ y := hT.connected.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hmc₂] at hwm_anc
    rw [SimpleGraph.dist_comm (G := T) (u := w) (v := c₂)] at htri
    rw [SimpleGraph.dist_comm (G := T) (u := m) (v := x)] at hwx
    have heqw := heq w hwm
    omega
  have hno_maj₁ : ∀ z ∈ hT.sector m c₁, ¬ IsMajorVertex T z := fun z hz hzm ↦
    let ⟨w, hw_ext, hw_sec⟩ := exists_exteriorMajor_in_sector hT ⟨z, hz, hzm⟩
    hno_ext₁ w hw_sec hw_ext
  have hno_maj₂ : ∀ z ∈ hT.sector m c₂, ¬ IsMajorVertex T z := fun z hz hzm ↦
    let ⟨w, hw_ext, hw_sec⟩ := exists_exteriorMajor_in_sector hT ⟨z, hz, hzm⟩
    hno_ext₂ w hw_sec hw_ext
  have hm_maj : IsMajorVertex T m := by
    by_contra hm_not
    have hm_le : T.degree m ≤ 2 := by rw [isMajorVertex_def] at hm_not; omega
    have hsub_nb : ({c₁, c₂} : Finset V) ⊆ T.neighborFinset m := fun v hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact (T.mem_neighborFinset m c₁).mpr hmc₁
      · exact (T.mem_neighborFinset m _).mpr (Finset.mem_singleton.mp hv ▸ hmc₂)
    have heq_nb := Finset.eq_of_subset_of_card_le hsub_nb
      (by rw [Finset.card_pair hc₁₂, card_neighborFinset_eq_degree]; exact hm_le)
    refine hnp (hT.nonempty_iso_pathGraph_of_degree_le_two fun v ↦ ?_)
    by_cases hvm : v = m
    · exact hvm ▸ hm_le
    · let q := hT.uniquePath m v
      have hs_nb : q.snd ∈ ({c₁, c₂} : Finset V) := by
        rw [heq_nb, mem_neighborFinset]
        exact q.adj_snd (Walk.not_nil_of_ne (Ne.symm hvm))
      have hvm_anc : q.snd ∈ q.support := q.getVert_mem_support 1
      rcases Finset.mem_insert.mp hs_nb with hsc | hsc
      · have hnot := hno_maj₁ v (hsc ▸ hvm_anc)
        rw [isMajorVertex_def] at hnot
        omega
      · have hnot := hno_maj₂ v (Finset.mem_singleton.mp hsc ▸ hvm_anc)
        rw [isMajorVertex_def] at hnot
        omega
  obtain ⟨u₁, hu₁_term, hu₁_sec, _⟩ :=
    exists_terminal_in_child_sector hT hm_maj hchild₁ hno_maj₁
  obtain ⟨u₂, hu₂_term, hu₂_sec, _⟩ :=
    exists_terminal_in_child_sector hT hm_maj hchild₂ hno_maj₂
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦
    Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hchild₁ hchild₂ hc₁₂)
      hu₁_sec (h ▸ hu₂_sec)
  have hm_ext : m ∈ exteriorMajorSet T := by
    refine mem_exteriorMajorSet_iff.mpr ⟨hm_maj, ?_⟩
    rw [terminalDegree_def, ← Set.ncard_pair hu₁₂]
    exact Set.ncard_le_ncard (Set.insert_subset hu₁_term (Set.singleton_subset_iff.mpr hu₂_term))
      (Set.toFinite _)
  have huniq_child : ∀ {u c : V}, u ∈ terminalVertices T m → hT.IsChild m m c →
      u ∈ hT.sector m c → treeBranch hT m u = hT.sector m c := fun {u c} hu hc hu_s ↦ by
    obtain ⟨hc_snd, hbr⟩ := treeBranch_eq_sector_snd hT hu
    have h1 := (hT.mem_sector_ne_iff_existsUnique_child (o := m) (u := m) (v := u)).mp
      ⟨by simp, ne_of_mem_terminalVertices hu⟩
    have hce := ExistsUnique.unique h1 ⟨hc_snd, (hT.uniquePath m u).getVert_mem_support 1⟩
      ⟨hc, hu_s⟩
    rwa [← hce]
  refine ⟨m, hm_ext, u₁, hu₁_term, u₂, hu₂_term, hu₁₂, ?_, ?_, heq m hm_ext⟩
  · rw [huniq_child hu₁_term hchild₁ hu₁_sec]; exact hx_sec
  · rw [huniq_child hu₂_term hchild₂ hu₂_sec]; exact hy_sec

end TreeBranches

end Papers.arxiv_1805_04966
