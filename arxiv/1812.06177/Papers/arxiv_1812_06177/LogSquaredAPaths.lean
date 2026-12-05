module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Cliff Liu, Robert E. Tarjan, "Simple
   Concurrent Labeling Algorithms for Connected Components", arXiv:1812.06177,
   https://arxiv.org/abs/1812.06177. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1812_06177.DiameterBounds

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Forest Path and Level Lemmas for Algorithm `A` (Section 5.2)

This module formalizes Lemmas 13–16 (and the Remark after Lemma 13) of S. Cliff Liu and Robert E.
Tarjan, *Simple Concurrent Labeling Algorithms for Connected Components* (`arXiv:1812.06177`).

## Main definitions

* `noGreenChild`: vertices in a `p`-closed subset `S` having no child in `S`.
* `treePathVerts`: the upward tree path `{v, p v, ..., p^[L-1] v}` of length `L`.
* `greenRank`, `greenLevel`: 0-based order-preserving renumbering of a green vertex set `S` and
  the Tarjan–van Leeuwen level `⌊lg(rank v - rank (p v))⌋`.

## Main results

* `non_green_non_root`: Lemma 13, showing that a non-minimum root
  with no green children just before `shortcut` in round `i` becomes a non-root in round `i + 1`'s
  `connect`.
* `non_green_non_root_fails_R_P_E`: Remark after Lemma 13 (`main.tex:611–613`), refuting Lemma 13
  simultaneously for algorithms `R`, `P`, and `E` on a 5-vertex path graph.
* `long_green_path`: Lemma 14.
* `disjoint_green_path`: Lemma 15.
* `level_sum_increase_nat`, `level_sum_increase`: Lemma 16.
-/

namespace Papers.arxiv_1812_06177

public section

/-! ### Lemma 13 (`non_green_non_root`) and Remark (`R`, `P`, `E` Counterexample) -/

section LemmaNonGreenNonRoot

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **Lemma 13**: in algorithm `A` (with loops retained for
analysis), if `v` is a non-minimum root with no green children just before the `shortcut` in round
`k`, then the `connect` in round `k + 1` makes `v` a non-root. -/
theorem non_green_non_root (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {v : V}
    (hroot : isRoot (stateAfterConnectA G k).parent v)
    (hne_min : v ≠ compMin G v)
    (hno : ∀ w, isGreenAltering (stateAfterConnectA G k) w →
      ¬ isChildOf (stateAfterConnectA G k).parent w v) :
    ¬ isRoot (stateAfterConnectA G (k + 1)).parent v := by
  set s := runRounds .A G k true
  set s₁ := stateAfterConnectA G k
  set s₃ := runRounds .A G (k + 1) true
  have hp1_eq : s₁.parent = connectStep .A s := stateAfterConnectA_parent G k
  have hp1_min : IsMinLabeling s₁.parent := by
    rw [hp1_eq]
    exact isMinLabeling_connectStep .A (isMinLabeling_runRounds .A G k true)
  have hcol := A_color G k
  have hp1_v : s₁.parent v = v := isRoot_iff.mp hroot
  have hp3_v : s₃.parent v = v := by
    rw [runRounds_A_succ_parent, stateAfterShortcutA_parent, shortcut_eq, ← hp1_eq, hp1_v, hp1_v]
  -- Every vertex `x ≠ v` in `treeVerts s₁.parent v` is red in `s₁`.
  have htree_red : ∀ x ∈ treeVerts s₁.parent v, x ≠ v → ¬ isGreenAltering s₁ x := by
    intro x hx hxv hxg
    have hroot_x : treeRoot s₁.parent x = v := mem_treeVerts.mp hx
    have hd_pos : 0 < treeDepth s₁.parent x := by
      by_contra h0
      have hd0 : treeDepth s₁.parent x = 0 := by omega
      have hrx : s₁.parent x = x := (treeDepth_eq_zero_iff hp1_min).mp hd0
      have hxv' : x = v := by rw [← hroot_x, treeRoot_of_isRoot hp1_min hrx]
      exact hxv hxv'
    have hiter_green : ∀ m, isGreenAltering s₁ (s₁.parent^[m] x) := by
      intro m
      induction m with
      | zero => exact hxg
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        rcases hcol.2.1 _ ih with hr | hg
        · rwa [isRoot_iff.mp hr]
        · exact hg
    set m := treeDepth s₁.parent x - 1
    set y := s₁.parent^[m] x
    have hy_green : isGreenAltering s₁ y := hiter_green m
    have hy_depth : treeDepth s₁.parent y = 1 := by
      dsimp only [y, m]
      rw [iterate_treeDepth_sub hp1_min x (treeDepth s₁.parent x - 1)]
      omega
    have hy_ne : y ≠ v := by
      intro heq
      rw [heq, treeDepth_of_isRoot hp1_v] at hy_depth
      omega
    have hy_par : s₁.parent y = v := by
      rw [← hroot_x, treeRoot_eq_iterate_treeDepth hp1_min x]
      have hm1 : m + 1 = treeDepth s₁.parent x := by omega
      rw [← hm1, Function.iterate_succ_apply']
    exact hno y hy_green (isChildOf_iff.mpr ⟨hy_ne, hy_par⟩)
  -- Find an edge `(v, w) ∈ s.edges` with `w ∉ treeVerts s₁.parent v`.
  set u := compMin G v
  have hr_v0 : isRoot s.parent v :=
    isRoot_before_of_isRoot_connectStep .A (isMinLabeling_runRounds .A G k true)
      (hp1_eq ▸ hroot)
  have hr_u0 : isRoot s.parent u :=
    isRoot_iff.mpr (parent_runRounds_compMin .A G k true v)
  have hreach_vu : EdgeReachable s.edges v u :=
    path_lemma .A G k true (compMin_reachable G v) hr_v0 hr_u0
  have hv_in : v ∈ treeVerts s₁.parent v :=
    mem_treeVerts.mpr (treeRoot_of_isRoot hp1_min hp1_v)
  have hu_notin : u ∉ treeVerts s₁.parent v := by
    intro hu_in
    have hru : s₁.parent u = u := by
      rw [hp1_eq]; exact connectStep_compMin .A G k true v
    have heq : u = v := by
      rw [← mem_treeVerts.mp hu_in, treeRoot_of_isRoot hp1_min hru]
    exact hne_min heq.symm
  obtain ⟨a, w, ha_in, hw_notin, haw⟩ :=
    exists_crossing_edge_of_edgeReachable hreach_vu hv_in hu_notin
  have ha_green : isGreenAltering s₁ a := by
    rw [isGreenAltering_iff, stateAfterConnectA_edges]
    exact Or.inr ⟨s(a, w), haw, Sym2.mem_mk_left a w⟩
  have ha_eq : a = v := by
    by_contra hne
    exact htree_red a ha_in hne ha_green
  subst a
  -- Show `s₃.parent w < v`.
  have hw_green : isGreenAltering s₁ w := by
    rw [isGreenAltering_iff, stateAfterConnectA_edges]
    exact Or.inr ⟨s(v, w), haw, Sym2.mem_mk_right v w⟩
  have hw_ne : w ≠ v := fun h ↦ hw_notin (h ▸ hv_in)
  have hp3_w_lt : s₃.parent w < v := by
    have hshort_le : s₃.parent w ≤ s₁.parent w := by
      rw [runRounds_A_succ_parent, stateAfterShortcutA_parent, shortcut_eq, ← hp1_eq]
      exact hp1_min.le (s₁.parent w)
    rcases lt_or_gt_of_ne hw_ne with hwv | hvw
    · exact lt_of_le_of_lt (hshort_le.trans (hp1_min.le w)) hwv
    · have hp1_w_le : s₁.parent w ≤ v := by
        rw [hp1_eq, connectStep_A]
        exact updateParents_le_of_mem _ _ (mem_connectMsgs.mpr ⟨hvw.le, haw⟩)
      have hp1_w_ne : s₁.parent w ≠ v := fun heq ↦
        hno w hw_green (isChildOf_iff.mpr ⟨hw_ne, heq⟩)
      exact lt_of_le_of_lt hshort_le (lt_of_le_of_ne hp1_w_le hp1_w_ne)
  -- The altered edge `s(v, s₃.parent w)` is in `s₃.edges`, so round `k + 1`'s `connect` drops `v`.
  have hedge3 : s(s₃.parent w, v) ∈ s₃.edges := by
    rw [runRounds_A_succ_edges, mem_alterEdgesKeepLoops]
    refine ⟨s(w, v), by rwa [Sym2.eq_swap], ?_⟩
    rw [Sym2.map_mk, ← runRounds_A_succ_parent, hp3_v]
  have hdrop : (stateAfterConnectA G (k + 1)).parent v ≤ s₃.parent w := by
    rw [stateAfterConnectA_parent, connectStep_A]
    exact updateParents_le_of_mem _ _ (mem_connectMsgs.mpr ⟨hp3_w_lt.le, hedge3⟩)
  intro hroot_next
  rw [isRoot_iff] at hroot_next
  rw [hroot_next] at hdrop
  exact not_lt_of_ge hdrop hp3_w_lt

/-- Decidable adjacency of the 5-vertex path `0 - 4 - 2 - 3 - 1` refuting Lemma 13 for `R`, `P`,
and `E` (Remark after Lemma 13, `main.tex:611–613`). -/
@[expose] def remark13Adj (u v : Fin 5) : Bool :=
  (u == 0 && v == 4) || (u == 4 && v == 0) ||
  (u == 4 && v == 2) || (u == 2 && v == 4) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 3 && v == 1) || (u == 1 && v == 3)

/-- Concrete 5-vertex path `0 - 4 - 2 - 3 - 1` witnessing the Remark after Lemma 13. -/
@[expose] def remark13Graph : SimpleGraph (Fin 5) where
  Adj u v := remark13Adj u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

instance instDecidableRelRemark13Graph : DecidableRel remark13Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (remark13Adj u v = true))

/-- **Remark after Lemma 13 (`main.tex:611–613`)**: Lemma 13 does *not* hold for algorithms `R`,
`P`, and `E`. On the connected 5-vertex path `0 - 4 - 2 - 3 - 1`, vertex `1` is a non-minimum root
with no green children just before `shortcut` in round `0`, yet remains a root after `connect` in
round `1` for all three algorithms `R`, `P`, and `E`. -/
theorem non_green_non_root_fails_R_P_E :
    remark13Graph.Connected ∧
    ∀ alg : Algo, alg = .R ∨ alg = .P ∨ alg = .E →
      let p0 := connectStep alg (runRounds alg remark13Graph 0 false)
      let p1 := connectStep alg (runRounds alg remark13Graph 1 false)
      isRoot p0 1 ∧ (1 : Fin 5) ≠ compMin remark13Graph 1 ∧
        (∀ w : Fin 5, isGreenNonAltering p0 w → ¬ isChildOf p0 w 1) ∧
        isRoot p1 1 := by
  have hconn : remark13Graph.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ w : Fin 5, remark13Graph.Reachable 0 w := by
      intro w
      fin_cases w
      · exact .refl 0
      · exact (((SimpleGraph.Adj.reachable (by decide : remark13Graph.Adj 0 4)).trans
          (SimpleGraph.Adj.reachable (by decide : remark13Graph.Adj 4 2))).trans
          (SimpleGraph.Adj.reachable (by decide : remark13Graph.Adj 2 3))).trans
          (SimpleGraph.Adj.reachable (by decide : remark13Graph.Adj 3 1))
      · exact (SimpleGraph.Adj.reachable (by decide : remark13Graph.Adj 0 4)).trans
          (SimpleGraph.Adj.reachable (by decide : remark13Graph.Adj 4 2))
      · exact ((SimpleGraph.Adj.reachable (by decide : remark13Graph.Adj 0 4)).trans
          (SimpleGraph.Adj.reachable (by decide : remark13Graph.Adj 4 2))).trans
          (SimpleGraph.Adj.reachable (by decide : remark13Graph.Adj 2 3))
      · exact SimpleGraph.Adj.reachable (by decide : remark13Graph.Adj 0 4)
    exact (h0 u).symm.trans (h0 v)
  have hmin1 : compMin remark13Graph 1 = 0 :=
    le_antisymm (compMin_le_of_reachable remark13Graph (hconn 1 0)) (Fin.zero_le _)
  let f : Fin 5 → Fin 5 := ![0, 1, 2, 1, 0]
  have hf_flat : ∀ v : Fin 5, f (f v) = f v := by decide
  refine ⟨hconn, fun alg halg ↦ ?_⟩
  have hno_alt : alg.usesAlter = false := by
    rcases halg with rfl | rfl | rfl
    · exact usesAlter_R
    · exact usesAlter_P
    · exact usesAlter_E
  have hshort_eq : shortcutStep alg = (shortcut : (Fin 5 → Fin 5) → Fin 5 → Fin 5) := by
    rcases halg with rfl | rfl | rfl
    · funext p; exact shortcutStep_R p
    · funext p; exact shortcutStep_P p
    · funext p; exact shortcutStep_E p
  have hp0 : ∀ v : Fin 5, connectStep alg (initState remark13Graph) v = f v := by
    intro v
    have hle : connectStep alg (initState remark13Graph) v ≤ f v := by
      rcases halg with rfl | rfl | rfl
      · rw [connectStep_R, initState_parent, initState_edges, rootUpdateParents_of_root _ _ rfl]
        fin_cases v
        · exact updateParents_le_self _ _ _
        · exact updateParents_le_self _ _ _
        · exact updateParents_le_self _ _ _
        · exact updateParents_le_of_mem _ _ (mem_parentConnectMsgs.mpr
            ⟨by decide, 1, 3, SimpleGraph.mem_edgeFinset.mpr
              (by decide : remark13Graph.Adj 1 3), rfl⟩)
        · exact updateParents_le_of_mem _ _ (mem_parentConnectMsgs.mpr
            ⟨by decide, 0, 4, SimpleGraph.mem_edgeFinset.mpr
              (by decide : remark13Graph.Adj 0 4), rfl⟩)
      · rw [connectStep_P, initState_parent, initState_edges]
        fin_cases v
        · exact updateParents_le_self _ _ _
        · exact updateParents_le_self _ _ _
        · exact updateParents_le_self _ _ _
        · exact updateParents_le_of_mem _ _ (mem_parentConnectMsgs.mpr
            ⟨by decide, 1, 3, SimpleGraph.mem_edgeFinset.mpr
              (by decide : remark13Graph.Adj 1 3), rfl⟩)
        · exact updateParents_le_of_mem _ _ (mem_parentConnectMsgs.mpr
            ⟨by decide, 0, 4, SimpleGraph.mem_edgeFinset.mpr
              (by decide : remark13Graph.Adj 0 4), rfl⟩)
      · rw [connectStep_E, initState_parent, initState_edges]
        fin_cases v
        · exact updateParents_le_self _ _ _
        · exact updateParents_le_self _ _ _
        · exact updateParents_le_self _ _ _
        · exact updateParents_le_of_mem _ _ (mem_extendedConnectMsgs.mpr
            ⟨3, 1, SimpleGraph.mem_edgeFinset.mpr (by decide : remark13Graph.Adj 3 1),
              by decide, rfl, Or.inl rfl⟩)
        · exact updateParents_le_of_mem _ _ (mem_extendedConnectMsgs.mpr
            ⟨4, 0, SimpleGraph.mem_edgeFinset.mpr (by decide : remark13Graph.Adj 4 0),
              by decide, rfl, Or.inl rfl⟩)
    have hge : f v ≤ connectStep alg (initState remark13Graph) v := by
      have hpc0 : ∀ v a b w : Fin 5, remark13Adj a b = true →
          s(a, b) = s(w, v) → f v ≤ w := by decide
      have hec0 : ∀ v a b : Fin 5, remark13Adj a b = true →
          (v = a ∨ v = a) → f v ≤ b := by decide
      rcases halg with rfl | rfl | rfl
      · rw [connectStep_R, initState_parent, initState_edges, rootUpdateParents_of_root _ _ rfl,
          le_updateParents_iff]
        refine ⟨by fin_cases v <;> decide, fun w hw ↦ ?_⟩
        rcases mem_parentConnectMsgs.mp hw with ⟨_, a, b, hab, hmap⟩
        have hadj : remark13Adj a b = true := by
          simpa [remark13Graph] using SimpleGraph.mem_edgeFinset.mp hab
        exact hpc0 v a b w hadj hmap
      · rw [connectStep_P, initState_parent, initState_edges, le_updateParents_iff]
        refine ⟨by fin_cases v <;> decide, fun w hw ↦ ?_⟩
        rcases mem_parentConnectMsgs.mp hw with ⟨_, a, b, hab, hmap⟩
        have hadj : remark13Adj a b = true := by
          simpa [remark13Graph] using SimpleGraph.mem_edgeFinset.mp hab
        exact hpc0 v a b w hadj hmap
      · rw [connectStep_E, initState_parent, initState_edges, le_updateParents_iff]
        refine ⟨by fin_cases v <;> decide, fun w hw ↦ ?_⟩
        rcases mem_extendedConnectMsgs.mp hw with ⟨a, b, hab, _, rfl, hcases⟩
        have hadj : remark13Adj a w = true := by
          simpa [remark13Graph] using SimpleGraph.mem_edgeFinset.mp hab
        exact hec0 v a w hadj hcases
    exact le_antisymm hle hge
  have hpar1 : (runRounds alg remark13Graph 1 false).parent = f := by
    funext v
    rw [runRounds_succ alg 0 false, runRounds_zero alg false, roundStep_parent, hshort_eq,
      shortcut_eq, hp0 v, hp0 (f v), hf_flat v]
  have hedg1 : (runRounds alg remark13Graph 1 false).edges = remark13Graph.edgeFinset :=
    runRounds_edges_of_not_usesAlter alg hno_alt remark13Graph 1 false
  have hp1_1 : connectStep alg (runRounds alg remark13Graph 1 false) 1 = 1 := by
    have hpc1 : ∀ a b w : Fin 5, remark13Adj a b = true →
        s(f a, f b) = s(w, 1) → (1 : Fin 5) ≤ w := by decide
    have hec1 : ∀ a b : Fin 5, remark13Adj a b = true →
        f b ≤ f a → ((1 : Fin 5) = a ∨ (1 : Fin 5) = f a) → (1 : Fin 5) ≤ f b := by decide
    apply le_antisymm
    · exact (connectStep_le alg _ 1).trans (by rw [hpar1]; rfl)
    · rcases halg with rfl | rfl | rfl
      · rw [connectStep_R, hpar1, hedg1, rootUpdateParents_of_root _ _ rfl, le_updateParents_iff]
        refine ⟨le_rfl, fun w hw ↦ ?_⟩
        rcases mem_parentConnectMsgs.mp hw with ⟨_, a, b, hab, hmap⟩
        have hadj : remark13Adj a b = true := by
          simpa [remark13Graph] using SimpleGraph.mem_edgeFinset.mp hab
        exact hpc1 a b w hadj hmap
      · rw [connectStep_P, hpar1, hedg1, le_updateParents_iff]
        refine ⟨le_rfl, fun w hw ↦ ?_⟩
        rcases mem_parentConnectMsgs.mp hw with ⟨_, a, b, hab, hmap⟩
        have hadj : remark13Adj a b = true := by
          simpa [remark13Graph] using SimpleGraph.mem_edgeFinset.mp hab
        exact hpc1 a b w hadj hmap
      · rw [connectStep_E, hpar1, hedg1, le_updateParents_iff]
        refine ⟨le_rfl, fun w hw ↦ ?_⟩
        rcases mem_extendedConnectMsgs.mp hw with ⟨a, b, hab, hle, rfl, hcases⟩
        have hadj : remark13Adj a b = true := by
          simpa [remark13Graph] using SimpleGraph.mem_edgeFinset.mp hab
        exact hec1 a b hadj hle hcases
  have hp0_eq : connectStep alg (runRounds alg remark13Graph 0 false) = f := by
    funext v; rw [runRounds_zero alg false]; exact hp0 v
  refine ⟨by rw [isRoot_iff, hp0_eq]; rfl, by rw [hmin1]; decide, ?_,
    isRoot_iff.mpr hp1_1⟩
  intro w hgw hchild
  rw [hp0_eq] at hgw hchild
  rw [isChildOf_iff] at hchild
  have hw3 : w = 3 := by
    fin_cases w <;> simp_all [f]
  subst hw3
  rw [isGreenNonAltering_iff, isLeaf_iff] at hgw
  exact hgw ⟨by decide, fun x ↦ by fin_cases x <;> decide⟩

end LemmaNonGreenNonRoot

/-! ### Lemmas 14–16: Long Paths, Disjoint Paths, and Level-Sum Increase -/

section ForestOrderLemmas

variable {V : Type*} [LinearOrder V]

omit [LinearOrder V] in
/-- Vertices in `S` that have no child in `S` under parent map `p`. -/
noncomputable def noGreenChild (p : V → V) (S : Finset V) : Finset V :=
  let _ : DecidablePred (fun v ↦ ∀ w ∈ S, ¬ isChildOf p w v) := Classical.decPred _
  S.filter (fun v ↦ ∀ w ∈ S, ¬ isChildOf p w v)

omit [LinearOrder V] in
lemma mem_noGreenChild {p : V → V} {S : Finset V} {v : V} :
    v ∈ noGreenChild p S ↔ v ∈ S ∧ ∀ w ∈ S, ¬ isChildOf p w v := by
  classical
  simp [noGreenChild]

/-- The upward tree path of `L` vertices `{b, p b, ..., p^[L-1] b}` under parent map `p`. -/
def treePathVerts (p : V → V) (b : V) (L : ℕ) : Finset V :=
  (Finset.range L).image (fun i ↦ p^[i] b)

lemma mem_treePathVerts {p : V → V} {b : V} {L : ℕ} {v : V} :
    v ∈ treePathVerts p b L ↔ ∃ i < L, p^[i] b = v := by
  simp [treePathVerts]

/-- Induced parent map on a subset `R`: keeps `p x` when `p x ∈ R`, otherwise makes `x` a root. -/
private def restrictParent (p : V → V) (R : Finset V) (v : V) : V :=
  if p v ∈ R then p v else v

private lemma isMinLabeling_restrictParent {p : V → V} (hp : IsMinLabeling p) (R : Finset V) :
    IsMinLabeling (restrictParent p R) := by
  rw [isMinLabeling_iff]
  intro v
  unfold restrictParent
  split_ifs
  · exact hp.le v
  · exact le_rfl

private lemma restrictParent_closed (p : V → V) (R : Finset V) :
    ∀ v ∈ R, restrictParent p R v ∈ R := by
  intro v hv
  unfold restrictParent
  split_ifs with h
  · exact h
  · exact hv

/-- 0-based order-preserving rank of a vertex `v` inside a finset `S`. -/
def greenRank (S : Finset V) (v : V) : ℕ :=
  (S.filter (· < v)).card

/-- Tarjan–van Leeuwen level `⌊lg(rank v - rank (p v))⌋` of `v` with respect to reference green
set `S` and parent map `p` (Section 5.2, line 634). -/
def greenLevel (S : Finset V) (p : V → V) (v : V) : ℕ :=
  Nat.log 2 (greenRank S v - greenRank S (p v))

lemma greenRank_lt_card {S : Finset V} {v : V} (hv : v ∈ S) :
    greenRank S v < S.card := by
  unfold greenRank
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩)
  have hmem : v ∈ S.filter (· < v) := by rw [heq]; exact hv
  exact lt_irrefl v (Finset.mem_filter.mp hmem).2

lemma greenRank_strictMono {S : Finset V} {u v : V} (hu : u ∈ S) (huv : u < v) :
    greenRank S u < greenRank S v := by
  unfold greenRank
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩)
  · rcases Finset.mem_filter.mp hx with ⟨hxS, hxu⟩
    exact Finset.mem_filter.mpr ⟨hxS, hxu.trans huv⟩
  · have hu_in : u ∈ S.filter (· < v) := Finset.mem_filter.mpr ⟨hu, huv⟩
    rw [← heq] at hu_in
    exact lt_irrefl u (Finset.mem_filter.mp hu_in).2

lemma greenRank_mono {S : Finset V} {u v : V} (huv : u ≤ v) :
    greenRank S u ≤ greenRank S v := by
  unfold greenRank
  exact Finset.card_le_card fun x hx ↦ by
    rcases Finset.mem_filter.mp hx with ⟨hxS, hxu⟩
    exact Finset.mem_filter.mpr ⟨hxS, lt_of_lt_of_le hxu huv⟩

lemma greenLevel_mono_parent {S : Finset V} {p₁ p₂ : V → V} {v : V} (h : p₂ v ≤ p₁ v) :
    greenLevel S p₁ v ≤ greenLevel S p₂ v := by
  unfold greenLevel
  exact Nat.log_mono_right (Nat.sub_le_sub_left (greenRank_mono h) _)

lemma greenLevel_lt_clog {S : Finset V} (p : V → V) {v : V} (hv : v ∈ S) (hpos : 2 ≤ S.card) :
    greenLevel S p v < Nat.clog 2 S.card := by
  unfold greenLevel
  have hlt : greenRank S v - greenRank S (p v) < 2 ^ Nat.clog 2 S.card := by
    have hr := greenRank_lt_card hv
    have hpow : S.card ≤ 2 ^ Nat.clog 2 S.card :=
      (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp le_rfl
    omega
  by_cases h0 : greenRank S v - greenRank S (p v) = 0
  · rw [h0, Nat.log_zero_right]
    by_contra h
    have hc0 : Nat.clog 2 S.card = 0 := by omega
    have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp (Nat.le_of_eq hc0)
    simp at this
    omega
  · exact (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) h0).mpr hlt

lemma greenLevel_lt_logb {S : Finset V} (p : V → V) {v : V} (hv : v ∈ S) (hpos : 2 ≤ S.card) :
    (greenLevel S p v : ℝ) < Real.logb 2 (S.card : ℝ) := by
  have hr : greenRank S v - greenRank S (p v) < S.card := by
    have := greenRank_lt_card hv
    omega
  by_cases h0 : greenRank S v - greenRank S (p v) = 0
  · unfold greenLevel
    rw [h0, Nat.log_zero_right, Nat.cast_zero]
    exact Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 1 < S.card))
  · have hpow : (2 : ℕ) ^ greenLevel S p v ≤ greenRank S v - greenRank S (p v) :=
      Nat.pow_log_le_self 2 h0
    have hlt_nat : (2 : ℕ) ^ greenLevel S p v < S.card := lt_of_le_of_lt hpow hr
    have hlt_real : (2 : ℝ) ^ (greenLevel S p v : ℝ) < (S.card : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hlt_nat
    exact (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < S.card)).mpr hlt_real

/-- Pointwise shortcut level jump on two consecutive strict parent steps `w < v < u` in `S`. -/
private lemma greenLevel_shortcut_jump {S : Finset V} {p : V → V} (hp : IsMinLabeling p)
    {u : V} (_huS : u ∈ S) (hpS : p u ∈ S) (hppS : p (p u) ∈ S)
    (h1 : p u < u) (h2 : p (p u) < p u) :
    let i := greenLevel S p u
    let j := greenLevel S p (p u)
    let i' := greenLevel S (shortcut p) u
    i ≤ i' ∧ (i < j → j ≤ i') ∧ (i = j → i + 1 ≤ i') := by
  have hru_v : greenRank S (p u) < greenRank S u := greenRank_strictMono hpS h1
  have hrv_w : greenRank S (p (p u)) < greenRank S (p u) := greenRank_strictMono hppS h2
  have ha : 2 ^ greenLevel S p u ≤ greenRank S u - greenRank S (p u) :=
    Nat.pow_log_le_self 2 (by omega)
  have hb : 2 ^ greenLevel S p (p u) ≤ greenRank S (p u) - greenRank S (p (p u)) :=
    Nat.pow_log_le_self 2 (by omega)
  have hsum : 2 ^ greenLevel S p u + 2 ^ greenLevel S p (p u) ≤
      greenRank S u - greenRank S (p (p u)) := by omega
  have hmono : greenLevel S p u ≤ greenLevel S (shortcut p) u :=
    greenLevel_mono_parent (hp.le (p u))
  refine ⟨hmono, fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · unfold greenLevel
    rw [shortcut_eq]
    exact (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega)).mpr
      (le_trans (Nat.le_add_left _ _) hsum)
  · unfold greenLevel at heq ⊢
    rw [shortcut_eq]
    have hpow : 2 ^ (Nat.log 2 (greenRank S u - greenRank S (p u)) + 1) ≤
        greenRank S u - greenRank S (p (p u)) := by
      have h2 : 2 ^ (Nat.log 2 (greenRank S u - greenRank S (p u)) + 1) =
          2 ^ Nat.log 2 (greenRank S u - greenRank S (p u)) +
          2 ^ Nat.log 2 (greenRank S u - greenRank S (p u)) := by ring
      dsimp only [greenLevel] at hsum
      rw [← heq] at hsum
      omega
    exact (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega)).mpr hpow

end ForestOrderLemmas

section ForestPathLemmas

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **Lemma 14**: in a `p`-closed finset `S` of vertices (representing
green vertices), if `k ≥ 1` and `k * (noGreenChild p S).card < S.card`, then there is a vertex
`v ∈ S` with `treeDepth p v ≥ k`. -/
theorem long_green_path {p : V → V} (hp : IsMinLabeling p) {S : Finset V}
    (_hclosed : ∀ v ∈ S, p v ∈ S) {k : ℕ} (_hk : 1 ≤ k)
    (hsmall : k * (noGreenChild p S).card < S.card) :
    ∃ v ∈ S, k ≤ treeDepth p v := by
  classical
  have hex_desc : ∀ v ∈ S, ∃ u ∈ noGreenChild p S, ∃ m : ℕ, p^[m] u = v := by
    intro v hv
    let sub := S.filter (fun u ↦ ∃ m : ℕ, p^[m] u = v)
    have hne : sub.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hv, 0, rfl⟩⟩
    obtain ⟨u, hu_sub, hu_max⟩ := Finset.exists_max_image sub (treeDepth p) hne
    rcases Finset.mem_filter.mp hu_sub with ⟨huS, m, hm⟩
    refine ⟨u, mem_noGreenChild.mpr ⟨huS, fun w hwS hchild ↦ ?_⟩, m, hm⟩
    rcases isChildOf_iff.mp hchild with ⟨hwu, hpw⟩
    have hw_sub : w ∈ sub := Finset.mem_filter.mpr
      ⟨hwS, m + 1, by rw [Function.iterate_succ_apply, hpw, hm]⟩
    have hle := hu_max w hw_sub
    have hdw : treeDepth p w = treeDepth p u + 1 := by
      have hne_w : p w ≠ w := fun heq ↦ hwu (heq.symm.trans hpw)
      rw [treeDepth_of_ne hp hne_w, hpw]
    omega
  let desc : V → V := fun v ↦
    if h : v ∈ S then (hex_desc v h).choose else v
  have hslice_le : ∀ d : ℕ, (S.filter (fun v ↦ treeDepth p v = d)).card ≤
      (noGreenChild p S).card := by
    intro d
    refine Finset.card_le_card_of_injOn desc ?_ ?_
    · intro v hv
      have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
      rw [Finset.mem_coe]
      simpa only [desc, dite_eq_left_of_eq_true (eq_true hvS)] using (hex_desc v hvS).choose_spec.1
    · intro v₁ hv₁ v₂ hv₂ heq
      rcases Finset.mem_filter.mp hv₁ with ⟨hv₁S, hd₁⟩
      rcases Finset.mem_filter.mp hv₂ with ⟨hv₂S, hd₂⟩
      dsimp only [desc] at heq
      rw [dite_eq_left_of_eq_true (eq_true hv₁S),
        dite_eq_left_of_eq_true (eq_true hv₂S)] at heq
      obtain ⟨m₁, hm₁⟩ := (hex_desc v₁ hv₁S).choose_spec.2
      obtain ⟨m₂, hm₂⟩ := (hex_desc v₂ hv₂S).choose_spec.2
      set u := (hex_desc v₁ hv₁S).choose
      rw [← heq] at hm₂
      have hsub₁ := iterate_treeDepth_sub hp u m₁
      have hsub₂ := iterate_treeDepth_sub hp u m₂
      rw [hm₁, hd₁] at hsub₁
      rw [hm₂, hd₂] at hsub₂
      by_cases hd0 : d = 0
      · subst hd0
        have hr₁ : p v₁ = v₁ := (treeDepth_eq_zero_iff hp).mp hd₁
        have hr₂ : p v₂ = v₂ := (treeDepth_eq_zero_iff hp).mp hd₂
        have h1 : treeRoot p u = v₁ := by
          rw [← treeRoot_iterate hp m₁ u, hm₁, treeRoot_of_isRoot hp hr₁]
        have h2 : treeRoot p u = v₂ := by
          rw [← treeRoot_iterate hp m₂ u, hm₂, treeRoot_of_isRoot hp hr₂]
        exact h1.symm.trans h2
      · have hm_eq : m₁ = m₂ := by omega
        rw [← hm₁, hm_eq, hm₂]
  by_contra hnone
  push Not at hnone
  have hcover : S ⊆ (Finset.range k).biUnion (fun d ↦ S.filter (fun v ↦ treeDepth p v = d)) := by
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨treeDepth p v, Finset.mem_range.mpr (hnone v hv),
      Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  have hcard_le : S.card ≤ k * (noGreenChild p S).card := by
    calc S.card
        ≤ ((Finset.range k).biUnion (fun d ↦ S.filter (fun v ↦ treeDepth p v = d))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ d ∈ Finset.range k, (S.filter (fun v ↦ treeDepth p v = d)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Finset.range k, (noGreenChild p S).card :=
          Finset.sum_le_sum fun d _ ↦ hslice_le d
      _ = k * (noGreenChild p S).card := by simp
  omega

lemma card_treePathVerts {p : V → V} (hp : IsMinLabeling p) {b : V} {L : ℕ}
    (hL : L ≤ treeDepth p b + 1) :
    (treePathVerts p b L).card = L := by
  unfold treePathVerts
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  dsimp only at hij
  have hdi := iterate_treeDepth_sub hp b i
  have hdj := iterate_treeDepth_sub hp b j
  rw [hij] at hdi
  omega

private lemma restrictParent_iterate_eq {p : V → V} (hp : IsMinLabeling p) (R : Finset V) (b : V) :
    ∀ i ≤ treeDepth (restrictParent p R) b, (restrictParent p R)^[i] b = p^[i] b := by
  have hpR := isMinLabeling_restrictParent hp R
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev]
    have hdep_pos : 0 < treeDepth (restrictParent p R) (p^[i] b) := by
      rw [← hprev, iterate_treeDepth_sub hpR b i]
      omega
    have hne : restrictParent p R (p^[i] b) ≠ p^[i] b := by
      intro hroot
      rw [treeDepth_of_isRoot hroot] at hdep_pos
      omega
    unfold restrictParent at hne ⊢
    by_cases h : p (p^[i] b) ∈ R
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte] at hne
      exact (hne rfl).elim

/-- **Lemma 15**: in a `p`-closed finset `S` with `k ≥ 1` and
`2 * k * (noGreenChild p S).card < S.card`, there exists a finite list of pairs `(b, L)` giving
pairwise vertex-disjoint `p`-tree paths inside `S`, each with `k + 1 ≤ L ≤ treeDepth p b + 1`,
whose union covers at least `S.card / 2` vertices (`S.card ≤ 2 * ∑ L`). -/
theorem disjoint_green_path {p : V → V} (hp : IsMinLabeling p) {S : Finset V}
    (hclosed : ∀ v ∈ S, p v ∈ S) {k : ℕ} (hk : 1 ≤ k)
    (hsmall : 2 * k * (noGreenChild p S).card < S.card) :
    ∃ paths : List (V × ℕ),
      (∀ x ∈ paths, k + 1 ≤ x.2 ∧ x.2 ≤ treeDepth p x.1 + 1 ∧ treePathVerts p x.1 x.2 ⊆ S) ∧
      paths.Pairwise (fun a b ↦ Disjoint (treePathVerts p a.1 a.2) (treePathVerts p b.1 b.2)) ∧
      S.card ≤ 2 * (paths.map Prod.snd).sum := by
  classical
  suffices hgen : ∀ (n : ℕ) (R : Finset V), R.card ≤ n → R ⊆ S →
      (noGreenChild (restrictParent p R) R).card ≤ (noGreenChild p S).card →
      ∃ paths : List (V × ℕ),
        (∀ x ∈ paths, k + 1 ≤ x.2 ∧ x.2 ≤ treeDepth p x.1 + 1 ∧ treePathVerts p x.1 x.2 ⊆ R) ∧
        paths.Pairwise (fun a b ↦ Disjoint (treePathVerts p a.1 a.2) (treePathVerts p b.1 b.2)) ∧
        S.card ≤ 2 * ((S.card - R.card) + (paths.map Prod.snd).sum) by
    have hno_eq : noGreenChild (restrictParent p S) S = noGreenChild p S := by
      ext v
      simp only [mem_noGreenChild, isChildOf_iff]
      refine and_congr_right fun _ ↦ forall₂_congr fun w hwS ↦ ?_
      have hpw : restrictParent p S w = p w := by
        unfold restrictParent
        simp only [hclosed w hwS, ↓reduceIte]
      rw [hpw]
    obtain ⟨paths, hmem, hdisj, hcov⟩ :=
      hgen S.card S le_rfl (Finset.Subset.refl S) (by rw [hno_eq])
    refine ⟨paths, hmem, hdisj, ?_⟩
    simpa only [Nat.sub_self, zero_add] using hcov
  intro n
  induction n with
  | zero =>
    intro R hcard _ _
    have hR0 : R.card = 0 := Nat.eq_zero_of_le_zero hcard
    exact ⟨[], by simp, List.Pairwise.nil, by rw [hR0, Nat.sub_zero]; omega⟩
  | succ n ih =>
    intro R hcard hRS hnoR
    by_cases hdone : 2 * R.card ≤ S.card
    · refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
      have hRS_card : R.card ≤ S.card := Finset.card_le_card hRS
      omega
    · set pR := restrictParent p R
      have hpR : IsMinLabeling pR := isMinLabeling_restrictParent hp R
      have hsmallR : k * (noGreenChild pR R).card < R.card := by
        have h1 : 2 * k * (noGreenChild pR R).card ≤ 2 * k * (noGreenChild p S).card :=
          Nat.mul_le_mul_left _ hnoR
        have h2 : 2 * (k * (noGreenChild pR R).card) = 2 * k * (noGreenChild pR R).card := by ring
        omega
      obtain ⟨v₀, hv₀R, hv₀_depth⟩ :=
        long_green_path hpR (restrictParent_closed p R) hk hsmallR
      obtain ⟨v, hvR, hv_max⟩ := Finset.exists_max_image R (treeDepth pR) ⟨v₀, hv₀R⟩
      have hv_depth : k ≤ treeDepth pR v := hv₀_depth.trans (hv_max v₀ hv₀R)
      set L := treeDepth pR v + 1
      set P := treePathVerts pR v L
      have hP_eq : P = treePathVerts p v L := by
        unfold P treePathVerts
        ext x
        simp only [Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hi' : i ≤ treeDepth (restrictParent p R) v := by
            dsimp only [L] at hi; change i < treeDepth (restrictParent p R) v + 1 at hi; omega
          exact ⟨i, hi, (restrictParent_iterate_eq hp R v i hi').symm⟩
        · rintro ⟨i, hi, rfl⟩
          have hi' : i ≤ treeDepth (restrictParent p R) v := by
            dsimp only [L] at hi; change i < treeDepth (restrictParent p R) v + 1 at hi; omega
          exact ⟨i, hi, restrictParent_iterate_eq hp R v i hi'⟩
      have hP_sub : P ⊆ R := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
        clear hx
        induction i with
        | zero => exact hvR
        | succ i ihi =>
          rw [Function.iterate_succ_apply']
          exact restrictParent_closed p R _ ihi
      have hL_le_p : L ≤ treeDepth p v + 1 := by
        have hdp : treeDepth pR v ≤ treeDepth p v := by
          have hgen_d : ∀ (d : ℕ) (x : V), treeDepth pR x = d → d ≤ treeDepth p x := by
            intro d
            induction d with
            | zero => intro _ _; exact Nat.zero_le _
            | succ d ihd =>
              intro x hx
              have hneR : pR x ≠ x := by
                intro hr; rw [treeDepth_of_isRoot hr] at hx; omega
              have hpx_eq : pR x = p x := by
                dsimp only [pR, restrictParent] at hneR ⊢
                by_cases h : p x ∈ R
                · simp only [h, ↓reduceIte]
                · simp only [h, ↓reduceIte] at hneR
                  exact (hneR rfl).elim
              have hne : p x ≠ x := hpx_eq ▸ hneR
              have hchild_d : treeDepth pR (p x) = d := by
                rw [treeDepth_of_ne hpR hneR, hpx_eq] at hx
                omega
              rw [treeDepth_of_ne hp hne]
              exact Nat.succ_le_succ (ihd (p x) hchild_d)
          exact hgen_d (treeDepth pR v) v rfl
        omega
      have hP_card : P.card = L := card_treePathVerts hpR le_rfl
      set R' := R \ P
      have hR'_card : R'.card = R.card - L := by
        rw [Finset.card_sdiff_of_subset hP_sub, hP_card]
      have hR'_le : R'.card ≤ n := by omega
      have hnoR'_sub : noGreenChild (restrictParent p R') R' ⊆ noGreenChild pR R := by
        intro u hu
        rcases mem_noGreenChild.mp hu with ⟨huR', hno_u⟩
        have huR : u ∈ R := (Finset.mem_sdiff.mp huR').1
        have hu_notP : u ∉ P := (Finset.mem_sdiff.mp huR').2
        refine mem_noGreenChild.mpr ⟨huR, fun w hwR hchild ↦ ?_⟩
        rcases isChildOf_iff.mp hchild with ⟨hwu, hpwR⟩
        have hpw_eq : p w = u := by
          dsimp only [pR, restrictParent] at hpwR
          split_ifs at hpwR with h
          · exact hpwR
          · exact (hwu hpwR).elim
        have hw_notP : w ∉ P := by
          intro hwP
          rcases Finset.mem_image.mp hwP with ⟨i, hi, rfl⟩
          rw [Finset.mem_range] at hi
          apply hu_notP
          by_cases hlt : i < treeDepth pR v
          · exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), by
              rw [Function.iterate_succ_apply', hpwR]⟩
          · have hieq : i = treeDepth pR v := by omega
            subst hieq
            have hroot_w : pR (pR^[treeDepth pR v] v) = pR^[treeDepth pR v] v :=
              iterate_treeDepth_isRoot hpR v
            exact (hwu (hroot_w.symm.trans hpwR)).elim
        have hwR' : w ∈ R' := Finset.mem_sdiff.mpr ⟨hwR, hw_notP⟩
        have hpwR' : restrictParent p R' w = u := by
          unfold restrictParent
          rw [hpw_eq]
          simp only [huR', ↓reduceIte]
        exact hno_u w hwR' (isChildOf_iff.mpr ⟨hwu, hpwR'⟩)
      have hnoR' : (noGreenChild (restrictParent p R') R').card ≤ (noGreenChild p S).card :=
        (Finset.card_le_card hnoR'_sub).trans hnoR
      obtain ⟨rest, hrest_mem, hrest_disj, hrest_cov⟩ :=
        ih R' hR'_le (Finset.sdiff_subset.trans hRS) hnoR'
      refine ⟨(v, L) :: rest, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨by omega, hL_le_p, hP_eq ▸ hP_sub⟩
        · rcases hrest_mem x hx' with ⟨h1, h2, h3⟩
          exact ⟨h1, h2, h3.trans Finset.sdiff_subset⟩
      · rw [List.pairwise_cons]
        refine ⟨fun x hx ↦ ?_, hrest_disj⟩
        have hsubR' : treePathVerts p x.1 x.2 ⊆ R' := (hrest_mem x hx).2.2
        rw [← hP_eq]
        exact Finset.disjoint_left.mpr fun z hzP hzx ↦ (Finset.mem_sdiff.mp (hsubR' hzx)).2 hzP
      · simp only [List.map_cons, List.sum_cons]
        have hRS_card : R.card ≤ S.card := Finset.card_le_card hRS
        have hL_le_R : L ≤ R.card := by rw [← hP_card]; exact Finset.card_le_card hP_sub
        omega

/-- **Lemma 16 (`\label{level_sum_increase}`, integer form)**: on a green tree path
`b, p b, ..., p^[k + 1] b` of `k + 2` vertices inside `S`, `shortcut` increases the sum of levels
of the first `k` children by at least `(k - ℓ_0) / 2`. -/
theorem level_sum_increase_nat {p : V → V} (hp : IsMinLabeling p) {S : Finset V}
    (_hcard : 2 ≤ S.card) {b : V} {k : ℕ}
    (hdepth : k + 1 ≤ treeDepth p b)
    (hpath : treePathVerts p b (k + 2) ⊆ S) :
    2 * (∑ i ∈ Finset.range k,
        (greenLevel S (shortcut p) (p^[i] b) - greenLevel S p (p^[i] b))) +
      greenLevel S p b ≥ k + greenLevel S p (p^[k] b) := by
  let ℓ : ℕ → ℕ := fun i ↦ greenLevel S p (p^[i] b)
  let ℓ' : ℕ → ℕ := fun i ↦ greenLevel S (shortcut p) (p^[i] b)
  have hmem : ∀ i < k + 2, p^[i] b ∈ S := fun i hi ↦
    hpath (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  have hpt : ∀ i ∈ Finset.range k,
      (1 : ℤ) + ((ℓ (i + 1) : ℤ) - (ℓ i : ℤ)) ≤ 2 * ((ℓ' i - ℓ i : ℕ) : ℤ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    set u := p^[i] b
    have huS : u ∈ S := hmem i (by omega)
    have hpS : p u ∈ S := by
      have : p u = p^[i + 1] b := (Function.iterate_succ_apply' p i b).symm
      rw [this]; exact hmem (i + 1) (by omega)
    have hppS : p (p u) ∈ S := by
      have : p (p u) = p^[i + 2] b := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [this]; exact hmem (i + 2) (by omega)
    have hd1 : 2 ≤ treeDepth p u := by
      dsimp only [u]; rw [iterate_treeDepth_sub hp b i]; omega
    have h1 : p u < u := by
      apply hp.lt_of_ne
      intro hr; rw [treeDepth_of_isRoot hr] at hd1; omega
    have hd2 : 1 ≤ treeDepth p (p u) := by
      have := treeDepth_of_ne hp h1.ne; omega
    have h2 : p (p u) < p u := by
      apply hp.lt_of_ne
      intro hr; rw [treeDepth_of_isRoot hr] at hd2; omega
    have hjump := greenLevel_shortcut_jump hp huS hpS hppS h1 h2
    have hℓ1 : ℓ (i + 1) = greenLevel S p (p u) := by
      dsimp only [ℓ, u]; rw [Function.iterate_succ_apply']
    rw [hℓ1]
    change (1 : ℤ) + ((greenLevel S p (p u) : ℤ) - (greenLevel S p u : ℤ)) ≤
      2 * ((greenLevel S (shortcut p) u - greenLevel S p u : ℕ) : ℤ)
    rcases lt_trichotomy (greenLevel S p u) (greenLevel S p (p u)) with hlt | heq | hgt
    · have := hjump.2.1 hlt; omega
    · have := hjump.2.2 heq; omega
    · have := hjump.1; omega
  have hsum := Finset.sum_le_sum hpt
  have htel : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((ℓ (i + 1) : ℤ) - (ℓ i : ℤ)) =
      (ℓ m : ℤ) - (ℓ 0 : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm]
      ring
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    htel k, ← Finset.mul_sum] at hsum
  have hsum_nat : (∑ i ∈ Finset.range k, ((ℓ' i - ℓ i : ℕ) : ℤ)) =
      ((∑ i ∈ Finset.range k, (ℓ' i - ℓ i) : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hsum_nat] at hsum
  have h0 : ℓ 0 = greenLevel S p b := rfl
  have hk_eq : ℓ k = greenLevel S p (p^[k] b) := rfl
  rw [h0, hk_eq] at hsum
  dsimp only [ℓ', ℓ] at hsum
  omega

/-- **Lemma 16**: let `n' = S.card` be the number of green vertices
and consider a tree path of `k + 2` green vertices with `(k : ℝ) ≥ 2 * Real.logb 2 n'`. Then
`shortcut` increases the sum of the levels of the children on the path by more than `k / 4` (hence
at least `k / 4`). -/
theorem level_sum_increase {p : V → V} (hp : IsMinLabeling p) {S : Finset V}
    (hcard : 2 ≤ S.card) {b : V} {k : ℕ}
    (hk : 2 * Real.logb 2 (S.card : ℝ) ≤ (k : ℝ))
    (hdepth : k + 1 ≤ treeDepth p b)
    (hpath : treePathVerts p b (k + 2) ⊆ S) :
    (k : ℝ) / 4 <
      ((∑ i ∈ Finset.range (k + 1), greenLevel S (shortcut p) (p^[i] b) : ℕ) : ℝ) -
      ((∑ i ∈ Finset.range (k + 1), greenLevel S p (p^[i] b) : ℕ) : ℝ) := by
  have hnat := level_sum_increase_nat hp hcard hdepth hpath
  have hbS : b ∈ S := hpath (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
  have hℓ0 : (greenLevel S p b : ℝ) < Real.logb 2 (S.card : ℝ) :=
    greenLevel_lt_logb p hbS hcard
  have hle_each : ∀ i ∈ Finset.range (k + 1),
      greenLevel S p (p^[i] b) ≤ greenLevel S (shortcut p) (p^[i] b) := fun i _ ↦
    greenLevel_mono_parent (hp.le _)
  have hdiff_sum :
      (∑ i ∈ Finset.range (k + 1),
        (greenLevel S (shortcut p) (p^[i] b) - greenLevel S p (p^[i] b))) +
        (∑ i ∈ Finset.range (k + 1), greenLevel S p (p^[i] b)) =
      ∑ i ∈ Finset.range (k + 1), greenLevel S (shortcut p) (p^[i] b) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ Nat.sub_add_cancel (hle_each i hi)
  have hmono_range :
      ∑ i ∈ Finset.range k, (greenLevel S (shortcut p) (p^[i] b) - greenLevel S p (p^[i] b)) ≤
      ∑ i ∈ Finset.range (k + 1),
        (greenLevel S (shortcut p) (p^[i] b) - greenLevel S p (p^[i] b)) := by
    rw [Finset.sum_range_succ]
    exact Nat.le_add_right _ _
  have hnat_real : (k : ℝ) ≤
      2 * ((∑ i ∈ Finset.range k,
        (greenLevel S (shortcut p) (p^[i] b) - greenLevel S p (p^[i] b)) : ℕ) : ℝ) +
      (greenLevel S p b : ℝ) := by
    have : k ≤ 2 * (∑ i ∈ Finset.range k,
        (greenLevel S (shortcut p) (p^[i] b) - greenLevel S p (p^[i] b))) +
        greenLevel S p b := by omega
    exact_mod_cast this
  have hdiff_real :
      ((∑ i ∈ Finset.range (k + 1),
        (greenLevel S (shortcut p) (p^[i] b) - greenLevel S p (p^[i] b)) : ℕ) : ℝ) =
      ((∑ i ∈ Finset.range (k + 1), greenLevel S (shortcut p) (p^[i] b) : ℕ) : ℝ) -
      ((∑ i ∈ Finset.range (k + 1), greenLevel S p (p^[i] b) : ℕ) : ℝ) := by
    have : ((∑ i ∈ Finset.range (k + 1),
        (greenLevel S (shortcut p) (p^[i] b) - greenLevel S p (p^[i] b)) : ℕ) : ℝ) +
      ((∑ i ∈ Finset.range (k + 1), greenLevel S p (p^[i] b) : ℕ) : ℝ) =
      ((∑ i ∈ Finset.range (k + 1), greenLevel S (shortcut p) (p^[i] b) : ℕ) : ℝ) := by
      exact_mod_cast hdiff_sum
    linarith
  have hmono_real :
      ((∑ i ∈ Finset.range k,
        (greenLevel S (shortcut p) (p^[i] b) - greenLevel S p (p^[i] b)) : ℕ) : ℝ) ≤
      ((∑ i ∈ Finset.range (k + 1),
        (greenLevel S (shortcut p) (p^[i] b) - greenLevel S p (p^[i] b)) : ℕ) : ℝ) := by
    exact_mod_cast hmono_range
  linarith

end ForestPathLemmas

end

end Papers.arxiv_1812_06177
