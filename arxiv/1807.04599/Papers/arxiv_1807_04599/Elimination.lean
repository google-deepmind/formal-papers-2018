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

public import Papers.arxiv_1807_04599.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# Elimination Orderings, Fill-In Graphs, and Treewidth

This module proves the elimination-ordering characterization of treewidth stated in the Background
section (`main.tex:399-403`, citing Bodlaender 1998) of `arXiv:1807.04599`, together with the
Rose–Tarjan–Lueker fill-in path characterization and chordal completion properties used in our
proof of the Markov–Shi theorem.

## Main results

* `Papers.arxiv_1807_04599.fillInGraph_adj_iff_exists_walk`,
  `Papers.arxiv_1807_04599.fillInGraph_adj_of_lt_iff`:
  Rose–Tarjan–Lueker path characterization of edges in the fill-in graph `G_π`.
* `Papers.arxiv_1807_04599.isPerfectElimination_fillInGraph`,
  `Papers.arxiv_1807_04599.isChordal_fillInGraph`,
  `Papers.arxiv_1807_04599.fillInGraph_le_of_isPerfectElimination`:
  `G_π` is the minimum chordal supergraph of `G` admitting `π` as a perfect elimination ordering.
* `Papers.arxiv_1807_04599.cliqueNum_fillInGraph_sub_one_eq_elimWidth`:
  `G_π.cliqueNum - 1 = elimWidth G π`.
* `Papers.arxiv_1807_04599.treewidth_le_iff_exists_elimWidth_le`,
  `Papers.arxiv_1807_04599.treewidth_eq_minElimWidth`:
  `G.treewidth ≤ k` iff `G` has an elimination ordering `π` with at most `k` higher-numbered
  neighbors per vertex in `G_π` (`main.tex:403`).
* `Papers.arxiv_1807_04599.minDegree_le_treewidth`:
  minimum degree lower bound on treewidth via elimination orderings.
-/

public section

namespace Papers.arxiv_1807_04599

open SimpleGraph

section FillInProperties

variable {V : Type*}

/-- Each stage of `fillInStage` adds edges only. -/
theorem fillInStage_le_succ (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) (k : ℕ) :
    fillInStage G π k ≤ fillInStage G π (k + 1) := by
  by_cases hk : k < n
  · rw [fillInStage_succ_of_lt G π hk]
    exact le_elimStep _ _ _
  · rw [fillInStage_succ_of_le G π (Nat.le_of_not_lt hk)]

/-- Monotonicity of `fillInStage` in the stage index. -/
theorem fillInStage_mono (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) {k m : ℕ} (hkm : k ≤ m) :
    fillInStage G π k ≤ fillInStage G π m := by
  induction hkm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (fillInStage_le_succ G π _)

/-- The fill-in graph `G_π` is a supergraph of `G`. -/
theorem le_fillInGraph (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) : G ≤ fillInGraph G π := by
  rw [fillInGraph_eq_fillInStage]
  exact (fillInStage_zero G π).symm.le.trans (fillInStage_mono G π (Nat.zero_le n))

/-- Every graph `G` satisfies `G.Adj x y` iff `x ≠ y` and there is a walk from `x` to `y` whose
support is contained in `{x, y}`. -/
private lemma adj_iff_exists_walk_two {G : SimpleGraph V} {x y : V} :
    G.Adj x y ↔ x ≠ y ∧ ∃ p : G.Walk x y, ∀ w ∈ p.support, w = x ∨ w = y := by
  classical
  refine ⟨fun h ↦ ⟨h.ne, h.toWalk, fun w hw ↦ by
      simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hw
      exact hw⟩,
    fun ⟨hne, p, hp⟩ ↦ ?_⟩
  have hq_supp : ∀ w ∈ p.bypass.support, w = x ∨ w = y := fun w hw ↦
    hp w (p.support_bypass_subset_support hw)
  generalize p.bypass = q at hq_supp
  cases q with
  | nil => exact (hne rfl).elim
  | @cons _ z _ hadj r =>
    have hz : z = x ∨ z = y :=
      hq_supp z (List.mem_cons_of_mem x r.start_mem_support)
    rcases hz with rfl | rfl
    · exact (G.loopless.irrefl _ hadj).elim
    · exact hadj

/-- **Rose–Tarjan–Lueker Stage Path Characterization**: at stage `k` of eliminating `π`, two
vertices `x, y` are adjacent in `fillInStage G π k` iff `x ≠ y` and there is a walk in `G` from
`x` to `y` whose internal vertices all precede `k` and precede both `x` and `y` in `π`. -/
theorem fillInStage_adj_iff_exists_walk (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V)
    {k : ℕ} (hk : k ≤ n) {x y : V} :
    (fillInStage G π k).Adj x y ↔
      x ≠ y ∧ ∃ p : G.Walk x y, ∀ w ∈ p.support,
        w = x ∨ w = y ∨ ((π.symm w).val < k ∧ π.symm w < min (π.symm x) (π.symm y)) := by
  induction k generalizing x y with
  | zero =>
    simp only [fillInStage_zero, Nat.not_lt_zero, false_and, or_false]
    exact adj_iff_exists_walk_two
  | succ k ih =>
    have hklt : k < n := Nat.lt_of_succ_le hk
    have hkle : k ≤ n := Nat.le_of_lt hklt
    let v : V := π ⟨k, hklt⟩
    have hv_idx : π.symm v = ⟨k, hklt⟩ := π.symm_apply_apply ⟨k, hklt⟩
    rw [fillInStage_succ_of_lt G π hklt, elimStep_adj]
    constructor
    · rintro (hprev | ⟨hne, hxrem, hyrem, hvx, hvy⟩)
      · obtain ⟨hne, p, hp⟩ := (ih hkle).mp hprev
        refine ⟨hne, p, fun w hw ↦ ?_⟩
        rcases hp w hw with rfl | rfl | ⟨hwk, hwmin⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨Nat.lt_succ_of_lt hwk, hwmin⟩)
      · have hkx : k < (π.symm x).val := hxrem
        have hky : k < (π.symm y).val := hyrem
        obtain ⟨_, p₁, hp₁⟩ := (ih hkle).mp hvx.symm
        obtain ⟨_, p₂, hp₂⟩ := (ih hkle).mp hvy
        refine ⟨hne, p₁.append p₂, fun w hw ↦ ?_⟩
        rw [Walk.mem_support_append_iff] at hw
        rcases hw with hw₁ | hw₂
        · rcases hp₁ w hw₁ with rfl | rfl | ⟨hwk, _⟩
          · exact Or.inl rfl
          · refine Or.inr (Or.inr ⟨by rw [hv_idx]; exact Nat.lt_succ_self k, ?_⟩)
            rw [lt_min_iff, hv_idx]
            exact ⟨hkx, hky⟩
          · refine Or.inr (Or.inr ⟨Nat.lt_succ_of_lt hwk, ?_⟩)
            rw [lt_min_iff]
            exact ⟨Fin.lt_def.mpr (lt_trans hwk hkx), Fin.lt_def.mpr (lt_trans hwk hky)⟩
        · rcases hp₂ w hw₂ with rfl | rfl | ⟨hwk, _⟩
          · refine Or.inr (Or.inr ⟨by rw [hv_idx]; exact Nat.lt_succ_self k, ?_⟩)
            rw [lt_min_iff, hv_idx]
            exact ⟨hkx, hky⟩
          · exact Or.inr (Or.inl rfl)
          · refine Or.inr (Or.inr ⟨Nat.lt_succ_of_lt hwk, ?_⟩)
            rw [lt_min_iff]
            exact ⟨Fin.lt_def.mpr (lt_trans hwk hkx), Fin.lt_def.mpr (lt_trans hwk hky)⟩
    · rintro ⟨hne, p, hp⟩
      classical
      let q := p.bypass
      have hq_path : q.IsPath := p.bypass_isPath
      have hq_supp : ∀ w ∈ q.support,
          w = x ∨ w = y ∨ ((π.symm w).val < k + 1 ∧ π.symm w < min (π.symm x) (π.symm y)) :=
        fun w hw ↦ hp w (p.support_bypass_subset_support hw)
      by_cases hvq : v ∈ q.support ∧ v ≠ x ∧ v ≠ y
      · obtain ⟨hv_mem, hvx_ne, hvy_ne⟩ := hvq
        have hv_lt : π.symm v < min (π.symm x) (π.symm y) := by
          rcases hq_supp v hv_mem with h | h | ⟨_, hmin⟩
          · exact (hvx_ne h).elim
          · exact (hvy_ne h).elim
          · exact hmin
        rw [lt_min_iff, hv_idx] at hv_lt
        have hkx : k < (π.symm x).val := hv_lt.1
        have hky : k < (π.symm y).val := hv_lt.2
        have hq_nodup : q.support.Nodup := hq_path.support_nodup
        let q₁ := q.takeUntil v hv_mem
        let q₂ := q.dropUntil v hv_mem
        have hsplit : q₁.append q₂ = q := q.take_spec hv_mem
        have hq₁_adj : (fillInStage G π k).Adj x v := by
          refine (ih hkle).mpr ⟨hvx_ne.symm, q₁, fun w hw ↦ ?_⟩
          have hwq : w ∈ q.support := (q.isSubwalk_takeUntil hv_mem).support_subset hw
          by_cases hwx : w = x
          · exact Or.inl hwx
          · by_cases hwv : w = v
            · exact Or.inr (Or.inl hwv)
            · have hwy : w ≠ y := by
                intro hwy
                have hcount := Walk.support_append_eq_support_dropLast_append q₁ q₂
                rw [hsplit] at hcount
                have hmem_drop : y ∈ q₁.support.dropLast := by
                  have hlast : q₁.support.getLast (Walk.support_ne_nil q₁) = v :=
                    Walk.getLast_support q₁
                  have hne_last : y ≠ q₁.support.getLast (Walk.support_ne_nil q₁) := by
                    rw [hlast]; exact hvy_ne.symm
                  exact List.mem_dropLast_of_mem_of_ne_getLast (hwy ▸ hw) hne_last
                have hmem_q₂ : y ∈ q₂.support := q₂.end_mem_support
                have hdisj := List.nodup_append.mp (hcount ▸ hq_nodup)
                exact hdisj.2.2 y hmem_drop y hmem_q₂ rfl
              rcases hq_supp w hwq with h | h | ⟨hwk1, _⟩
              · exact (hwx h).elim
              · exact (hwy h).elim
              · have hne_k : (π.symm w).val ≠ k := by
                  intro heq
                  apply hwv
                  have hfin : π.symm w = ⟨k, hklt⟩ := Fin.ext heq
                  simpa [v] using congrArg π hfin
                have hwk : (π.symm w).val < k := by omega
                refine Or.inr (Or.inr ⟨hwk, ?_⟩)
                rw [lt_min_iff, hv_idx]
                exact ⟨Fin.lt_def.mpr (lt_trans hwk hkx), Fin.lt_def.mpr hwk⟩
        have hq₂_adj : (fillInStage G π k).Adj v y := by
          refine (ih hkle).mpr ⟨hvy_ne, q₂, fun w hw ↦ ?_⟩
          have hwq : w ∈ q.support := (q.isSubwalk_dropUntil hv_mem).support_subset hw
          by_cases hwv : w = v
          · exact Or.inl hwv
          · by_cases hwy : w = y
            · exact Or.inr (Or.inl hwy)
            · have hwx : w ≠ x := by
                intro hwx
                have hcount := Walk.support_append_eq_support_dropLast_append q₁ q₂
                rw [hsplit] at hcount
                have hmem_drop : x ∈ q₁.support.dropLast := by
                  have hlast : q₁.support.getLast (Walk.support_ne_nil q₁) = v :=
                    Walk.getLast_support q₁
                  have hne_last : x ≠ q₁.support.getLast (Walk.support_ne_nil q₁) := by
                    rw [hlast]; exact hvx_ne.symm
                  exact List.mem_dropLast_of_mem_of_ne_getLast q₁.start_mem_support hne_last
                have hdisj := List.nodup_append.mp (hcount ▸ hq_nodup)
                exact hdisj.2.2 x hmem_drop x (hwx ▸ hw) rfl
              rcases hq_supp w hwq with h | h | ⟨hwk1, _⟩
              · exact (hwx h).elim
              · exact (hwy h).elim
              · have hne_k : (π.symm w).val ≠ k := by
                  intro heq
                  apply hwv
                  have hfin : π.symm w = ⟨k, hklt⟩ := Fin.ext heq
                  simpa [v] using congrArg π hfin
                have hwk : (π.symm w).val < k := by omega
                refine Or.inr (Or.inr ⟨hwk, ?_⟩)
                rw [lt_min_iff, hv_idx]
                exact ⟨Fin.lt_def.mpr hwk, Fin.lt_def.mpr (lt_trans hwk hky)⟩
        exact Or.inr ⟨hne, hkx, hky, hq₁_adj.symm, hq₂_adj⟩
      · refine Or.inl ((ih hkle).mpr ⟨hne, q, fun w hw ↦ ?_⟩)
        rcases hq_supp w hw with rfl | rfl | ⟨hwk1, hwmin⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · by_cases hwx : w = x
          · exact Or.inl hwx
          · by_cases hwy : w = y
            · exact Or.inr (Or.inl hwy)
            · have hwv : w ≠ v := fun h ↦ hvq ⟨h ▸ hw, h ▸ hwx, h ▸ hwy⟩
              have hne_k : (π.symm w).val ≠ k := by
                intro heq
                apply hwv
                have hfin : π.symm w = ⟨k, hklt⟩ := Fin.ext heq
                simpa [v] using congrArg π hfin
              exact Or.inr (Or.inr ⟨by omega, hwmin⟩)

/-- **Rose–Tarjan–Lueker Fill-In Path Characterization**: two vertices `x, y` are adjacent in
the fill-in graph `fillInGraph G π` iff `x ≠ y` and there is a walk in `G` from `x` to `y`
whose internal vertices all have strictly smaller `π`-index than both `x` and `y`. -/
theorem fillInGraph_adj_iff_exists_walk (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) {x y : V} :
    (fillInGraph G π).Adj x y ↔
      x ≠ y ∧ ∃ p : G.Walk x y, ∀ w ∈ p.support,
        w = x ∨ w = y ∨ π.symm w < min (π.symm x) (π.symm y) := by
  rw [fillInGraph_eq_fillInStage, fillInStage_adj_iff_exists_walk G π le_rfl]
  simp only [Fin.is_lt, true_and]

/-- Specialized fill-in characterization for ordered endpoints `i < j`: `π i` and `π j` are
adjacent in `fillInGraph G π` iff there is a walk in `G` from `π i` to `π j` whose internal
vertices all precede `i` in `π`. -/
theorem fillInGraph_adj_of_lt_iff (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) {i j : Fin n}
    (hij : i < j) :
    (fillInGraph G π).Adj (π i) (π j) ↔
      ∃ p : G.Walk (π i) (π j), ∀ w ∈ p.support, w = π i ∨ w = π j ∨ π.symm w < i := by
  rw [fillInGraph_adj_iff_exists_walk]
  have hne : π i ≠ π j := π.injective.ne (ne_of_lt hij)
  have hmin : min (π.symm (π i)) (π.symm (π j)) = i := by
    simp only [Equiv.symm_apply_apply, min_eq_left (le_of_lt hij)]
  simp only [hne, ne_eq, not_false_eq_true, true_and, hmin]

/-- The ordering `π` is a perfect elimination ordering of its own fill-in graph `fillInGraph G π`.
-/
theorem isPerfectElimination_fillInGraph (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) :
    (fillInGraph G π).IsPerfectElimination π := by
  intro i j k hij hik hjk hadj_ij hadj_ik
  obtain ⟨p₁, hp₁⟩ := (fillInGraph_adj_of_lt_iff G π hij).mp hadj_ij
  obtain ⟨p₂, hp₂⟩ := (fillInGraph_adj_of_lt_iff G π hik).mp hadj_ik
  rw [fillInGraph_adj_iff_exists_walk]
  refine ⟨π.injective.ne hjk, p₁.reverse.append p₂, fun w hw ↦ ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
  have hlt_min : i < min (π.symm (π j)) (π.symm (π k)) := by
    simp only [Equiv.symm_apply_apply, lt_min_iff]
    exact ⟨hij, hik⟩
  rcases hw with hw₁ | hw₂
  · rcases hp₁ w hw₁ with rfl | rfl | hwi
    · exact Or.inr (Or.inr (by simpa using hlt_min))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (lt_trans hwi hlt_min))
  · rcases hp₂ w hw₂ with rfl | rfl | hwi
    · exact Or.inr (Or.inr (by simpa using hlt_min))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (lt_trans hwi hlt_min))

/-- Every fill-in graph `fillInGraph G π` is chordal. -/
theorem isChordal_fillInGraph (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) :
    (fillInGraph G π).IsChordal := by
  let _ : Fintype V := Fintype.ofEquiv (Fin n) π
  have hcard : Fintype.card V = n := by
    simpa using (Fintype.card_congr π.symm)
  let π' : Fin (Fintype.card V) ≃ V := (finCongr hcard).trans π
  have hpeo : (fillInGraph G π).IsPerfectElimination π' := by
    intro i j k hij hik hjk hadj_ij hadj_ik
    exact isPerfectElimination_fillInGraph G π
      (show finCongr hcard i < finCongr hcard j from hij)
      (show finCongr hcard i < finCongr hcard k from hik)
      ((finCongr hcard).injective.ne hjk) hadj_ij hadj_ik
  exact SimpleGraph.isChordal_iff_exists_isPerfectElimination.mpr ⟨π', hpeo⟩

/-- Minimality of the fill-in graph: if `H ≥ G` has `π` as a perfect elimination ordering, then
`fillInGraph G π ≤ H`. -/
theorem fillInGraph_le_of_isPerfectElimination {G H : SimpleGraph V} {n : ℕ} {π : Fin n ≃ V}
    (hGH : G ≤ H) (hpeo : H.IsPerfectElimination π) :
    fillInGraph G π ≤ H := by
  suffices hstage : ∀ k : ℕ, fillInStage G π k ≤ H from by
    rw [fillInGraph_eq_fillInStage]; exact hstage n
  intro k
  induction k with
  | zero => rw [fillInStage_zero]; exact hGH
  | succ k ih =>
    by_cases hk : k < n
    · rw [fillInStage_succ_of_lt G π hk]
      intro x y hxy
      rcases elimStep_adj.mp hxy with hprev | ⟨hne, hx, hy, hvx, hvy⟩
      · exact ih hprev
      · have hkx : (⟨k, hk⟩ : Fin n) < π.symm x := hx
        have hky : (⟨k, hk⟩ : Fin n) < π.symm y := hy
        have hxy_ne : π.symm x ≠ π.symm y := π.symm.injective.ne hne
        have hadj_x : H.Adj (π ⟨k, hk⟩) (π (π.symm x)) := by simpa using ih hvx
        have hadj_y : H.Adj (π ⟨k, hk⟩) (π (π.symm y)) := by simpa using ih hvy
        simpa using hpeo hkx hky hxy_ne hadj_x hadj_y
    · rw [fillInStage_succ_of_le G π (Nat.le_of_not_lt hk)]
      exact ih

/-- Monotonicity of `fillInGraph` with respect to spanning subgraphs. -/
theorem fillInGraph_mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {n : ℕ} (π : Fin n ≃ V) :
    fillInGraph G₁ π ≤ fillInGraph G₂ π :=
  fillInGraph_le_of_isPerfectElimination (hle.trans (le_fillInGraph G₂ π))
    (isPerfectElimination_fillInGraph G₂ π)

/-- Monotonicity of `elimWidth` with respect to spanning subgraphs. -/
theorem elimWidth_mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {n : ℕ} (π : Fin n ≃ V) :
    elimWidth G₁ π ≤ elimWidth G₂ π := by
  rw [elimWidth_le_iff]
  intro i
  have hsub : higherNeighbors G₁ π i ⊆ higherNeighbors G₂ π i := by
    intro j hj
    rw [mem_higherNeighbors] at hj ⊢
    exact ⟨hj.1, fillInGraph_mono hle π hj.2⟩
  exact (Finset.card_le_card hsub).trans (card_higherNeighbors_le_elimWidth G₂ π i)

/-- Every clique of `fillInGraph G π` has size at most `elimWidth G π + 1`. -/
theorem card_le_elimWidth_add_one_of_isClique (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V)
    {s : Finset V} (hs : (fillInGraph G π).IsClique (s : Set V)) :
    s.card ≤ elimWidth G π + 1 := by
  classical
  by_cases hne : s.Nonempty
  · let idx : Finset (Fin n) := s.image π.symm
    have hidx_ne : idx.Nonempty := hne.image π.symm
    let i₀ : Fin n := idx.min' hidx_ne
    have hi₀_mem : π i₀ ∈ s := by
      obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp (idx.min'_mem hidx_ne)
      change π (idx.min' hidx_ne) ∈ s
      rw [← hveq, π.apply_symm_apply]
      exact hv
    have hsub : s.erase (π i₀) ⊆ (higherNeighbors G π i₀).image π := by
      intro v hv
      have hv_ne : v ≠ π i₀ := (Finset.mem_erase.mp hv).1
      have hv_s : v ∈ s := (Finset.mem_erase.mp hv).2
      have hle : i₀ ≤ π.symm v := idx.min'_le _ (Finset.mem_image_of_mem _ hv_s)
      have hlt : i₀ < π.symm v := lt_of_le_of_ne hle fun heq ↦
        hv_ne (by simp [heq])
      have hadj : (fillInGraph G π).Adj (π i₀) (π (π.symm v)) := by
        simpa using hs hi₀_mem hv_s hv_ne.symm
      exact Finset.mem_image.mpr ⟨π.symm v, mem_higherNeighbors.mpr ⟨hlt, hadj⟩,
        π.apply_symm_apply v⟩
    have hcard_erase : (s.erase (π i₀)).card ≤ (higherNeighbors G π i₀).card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    have hcard_s : s.card = (s.erase (π i₀)).card + 1 :=
      (Finset.card_erase_add_one hi₀_mem).symm
    have hle_w := card_higherNeighbors_le_elimWidth G π i₀
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- The clique number of `fillInGraph G π` is at most `elimWidth G π + 1`. -/
theorem cliqueNum_fillInGraph_le (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) :
    (fillInGraph G π).cliqueNum ≤ elimWidth G π + 1 := by
  let _ : Finite V := Finite.of_equiv (Fin n) π
  obtain ⟨s, hs⟩ := (fillInGraph G π).exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  exact card_le_elimWidth_add_one_of_isClique G π hs.isClique

/-- For every index `i`, `{π i} ∪ {π j | j ∈ higherNeighbors G π i}` is a clique in
`fillInGraph G π`, so `elimWidth G π ≤ (fillInGraph G π).cliqueNum - 1`. -/
theorem elimWidth_le_cliqueNum_fillInGraph_sub_one (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) :
    elimWidth G π ≤ (fillInGraph G π).cliqueNum - 1 := by
  classical
  let _ : Finite V := Finite.of_equiv (Fin n) π
  rw [elimWidth_le_iff]
  intro i
  let s : Finset V := insert (π i) ((higherNeighbors G π i).image π)
  have hnotMem : π i ∉ (higherNeighbors G π i).image π := by
    simp only [Finset.mem_image, mem_higherNeighbors, not_exists, not_and]
    rintro j ⟨hlt, _⟩ heq
    exact (ne_of_lt hlt) (π.injective heq).symm
  have hcard : s.card = (higherNeighbors G π i).card + 1 := by
    rw [Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injective _ π.injective]
  have hcl : (fillInGraph G π).IsClique (s : Set V) := by
    rw [Finset.coe_insert, isClique_insert]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      rw [mem_higherNeighbors] at hj hk
      exact isPerfectElimination_fillInGraph G π hj.1 hk.1 (fun h ↦ hxy (congrArg π h))
        hj.2 hk.2
    · intro y hy _
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact (mem_higherNeighbors.mp hj).2
  have hle : s.card ≤ (fillInGraph G π).cliqueNum := hcl.card_le_cliqueNum
  omega

/-- Exact identity between the elimination width of `π` and the clique number of `fillInGraph G π`:
`(fillInGraph G π).cliqueNum - 1 = elimWidth G π`. -/
theorem cliqueNum_fillInGraph_sub_one_eq_elimWidth (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) :
    (fillInGraph G π).cliqueNum - 1 = elimWidth G π := by
  have h1 := cliqueNum_fillInGraph_le G π
  have h2 := elimWidth_le_cliqueNum_fillInGraph_sub_one G π
  omega

/-- The treewidth of the fill-in graph `fillInGraph G π` equals `elimWidth G π`. -/
theorem treewidth_fillInGraph_eq_elimWidth [Finite V] (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) :
    (fillInGraph G π).treewidth = elimWidth G π := by
  rw [(isChordal_fillInGraph G π).treewidth_eq_cliqueNum_sub_one,
    cliqueNum_fillInGraph_sub_one_eq_elimWidth]

end FillInProperties

section TreewidthEliminationCharacterization

variable {V : Type*}

/-- On a finite vertex type, `G.HasTreewidthLe k` iff `G` admits an elimination ordering of width
at most `k` (`main.tex:403`, citing Bodlaender 1998). -/
theorem hasTreewidthLe_iff_hasElimWidthLe [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.HasTreewidthLe k ↔ HasElimWidthLe G k := by
  rw [SimpleGraph.hasTreewidthLe_iff_exists_isChordal_supergraph, hasElimWidthLe_iff]
  constructor
  · rintro ⟨H, hGH, hHch, hHcl⟩
    let _ : Fintype V := Fintype.ofFinite V
    obtain ⟨π, hpeo⟩ := SimpleGraph.isChordal_iff_exists_isPerfectElimination.mp hHch
    refine ⟨Fintype.card V, π, ?_⟩
    have hle : fillInGraph G π ≤ H := fillInGraph_le_of_isPerfectElimination hGH hpeo
    have hcl_le : (fillInGraph G π).cliqueNum ≤ H.cliqueNum := by
      obtain ⟨s, hs⟩ := (fillInGraph G π).exists_isNClique_cliqueNum
      rw [← hs.card_eq]
      exact (hs.isClique.mono hle).card_le_cliqueNum
    have heq := cliqueNum_fillInGraph_sub_one_eq_elimWidth G π
    omega
  · rintro ⟨n, π, hπ⟩
    exact ⟨fillInGraph G π, le_fillInGraph G π, isChordal_fillInGraph G π,
      (cliqueNum_fillInGraph_le G π).trans (Nat.add_le_add_right hπ 1)⟩

/-- **Elimination-Ordering Characterization of Treewidth** (`main.tex:403`, Bodlaender 1998):
a finite graph `G` has treewidth at most `k` if and only if there exists an elimination ordering
`π` such that every vertex has at most `k` higher-numbered neighbors in the fill-in graph `G_π`. -/
theorem treewidth_le_iff_exists_elimWidth_le [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.treewidth ≤ k ↔ ∃ (n : ℕ) (π : Fin n ≃ V), elimWidth G π ≤ k := by
  rw [SimpleGraph.treewidth_le_iff, hasTreewidthLe_iff_hasElimWidthLe, hasElimWidthLe_iff]

/-- The treewidth of any finite graph `G` equals its minimum elimination width `minElimWidth G`. -/
theorem treewidth_eq_minElimWidth [Finite V] (G : SimpleGraph V) :
    G.treewidth = minElimWidth G := by
  apply le_antisymm
  · exact SimpleGraph.treewidth_le_iff.mpr
      ((hasTreewidthLe_iff_hasElimWidthLe G _).mpr (hasElimWidthLe_minElimWidth G))
  · exact minElimWidth_le_iff.mpr
      ((hasTreewidthLe_iff_hasElimWidthLe G _).mp G.hasTreewidthLe_treewidth)

/-- In any elimination ordering `π` of a nonempty finite graph `G`, the degree of the first
eliminated vertex is at most `elimWidth G π`. -/
theorem degree_first_le_elimWidth [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (π : Fin n ≃ V) (hn : 0 < n) :
    G.degree (π ⟨0, hn⟩) ≤ elimWidth G π := by
  classical
  have hsub : G.neighborFinset (π ⟨0, hn⟩) ⊆ (higherNeighbors G π ⟨0, hn⟩).image π := by
    intro w hw
    have hadj : G.Adj (π ⟨0, hn⟩) w := (G.mem_neighborFinset _ _).mp hw
    have hne : π.symm w ≠ ⟨0, hn⟩ := by
      intro h
      have hw0 : w = π ⟨0, hn⟩ := by rw [← h, π.apply_symm_apply]
      exact G.loopless.irrefl (π ⟨0, hn⟩) (hw0 ▸ hadj)
    have hlt : (⟨0, hn⟩ : Fin n) < π.symm w :=
      Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0))
    have hadj_fill : (fillInGraph G π).Adj (π ⟨0, hn⟩) (π (π.symm w)) := by
      simpa using le_fillInGraph G π hadj
    exact Finset.mem_image.mpr ⟨π.symm w, mem_higherNeighbors.mpr ⟨hlt, hadj_fill⟩,
      π.apply_symm_apply w⟩
  calc G.degree (π ⟨0, hn⟩)
      = (G.neighborFinset (π ⟨0, hn⟩)).card := (G.card_neighborFinset_eq_degree _).symm
    _ ≤ ((higherNeighbors G π ⟨0, hn⟩).image π).card := Finset.card_le_card hsub
    _ ≤ (higherNeighbors G π ⟨0, hn⟩).card := Finset.card_image_le
    _ ≤ elimWidth G π := card_higherNeighbors_le_elimWidth G π ⟨0, hn⟩

/-- The minimum degree of any finite graph `G` is a lower bound on its treewidth. -/
theorem minDegree_le_treewidth [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minDegree ≤ G.treewidth := by
  by_cases hne : Nonempty V
  · obtain ⟨n, π, hπ⟩ := (treewidth_le_iff_exists_elimWidth_le G G.treewidth).mp le_rfl
    have hn : 0 < n := by
      have hcard : n = Fintype.card V := by simpa using Fintype.card_congr π
      rw [hcard]
      exact Fintype.card_pos
    exact (G.minDegree_le_degree (π ⟨0, hn⟩)).trans ((degree_first_le_elimWidth π hn).trans hπ)
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp [SimpleGraph.minDegree]

end TreewidthEliminationCharacterization

end Papers.arxiv_1807_04599
