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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Logarithmic-Bound Potential Engine for Algorithms `R` and `RA`

This module formalizes the foundational definitions and single-round potential lemmas of Section 5.3
(Lemmas 19, 21, 24, 25, Definitions 20, 22, 23, and Corollary 26) of S. Cliff Liu and Robert E.
Tarjan, *Simple Concurrent Labeling Algorithms for Connected Components* (`arXiv:1812.06177`).

Because Theorem 2 is false (refuted in `Algorithms.lean`), every result in this
module is proved directly and unconditionally for **both** `Algo.R` and `Algo.RA`.

## Main definitions

* `isPassiveTree`, `isActiveTree`: Definition 20.
* `treePotential`: Definition 22, the modified Awerbuch–Shiloach
  potential `φ_k(T)`.
* `constituentRoots`, `treePotentialAt`: Definition 23, constituent trees of `T`
  in round `i` and their total potential `Φ_i(T)`.

## Main results

* `no_singleton`: Lemma 19, showing every non-isolated vertex belongs to
  a tree of size at least `2` (height at least `1`) after round `2` for both `R` and `RA`.
* `no_consecutive_passive`: Lemma 21, showing no edge connects
  two passive trees from round `k - 1`, and round `k`'s `connect` does not link them, for both `R`
  and `RA`.
* `const_tree`: Lemma 24.
* `connect_tree_height_bound`: key height bound on `T'` formed by `connect` in round `k`
  (`treeHeight p' r ≤ h + t + 1`, and `≤ h + t` if `r` is an active root from round `k - 1`).
* `high_tree`, `high_tree_case`: Lemma 25 and Corollary 26.
-/

namespace Papers.arxiv_1812_06177

public section

variable {V : Type*} [Fintype V] [LinearOrder V]

/-! ### Shared Root-Update Monotonicity and No-Link-to-Leaf API for `R` and `RA` -/

section RootUpdateEngine

/-- In `R` and `RA`, `connect` leaves every non-root's parent unchanged. -/
lemma connectStep_eq_of_not_root_R_RA {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (s : AlgState V) {v : V} (hnr : s.parent v ≠ v) :
    connectStep alg s v = s.parent v := by
  rcases hR with rfl | rfl
  · rw [connectStep_R, rootUpdateParents_eq_of_not_root _ _ hnr]
  · rw [connectStep_RA, rootUpdateParents_eq_of_not_root _ _ hnr]

omit [LinearOrder V] in
/-- In `R` and `RA`, `shortcutStep` is a single `shortcut`. -/
lemma shortcutStep_R_RA {alg : Algo} (hR : alg = .R ∨ alg = .RA) (p : V → V) :
    shortcutStep alg p = shortcut p := by
  rcases hR with rfl | rfl
  · exact shortcutStep_R p
  · exact shortcutStep_RA p

/-- In `R` and `RA`, if `v` is in the tree rooted at `r` at round `k`, then after `connect` in
round `k + 1` (and at round `k + 1`), `v` and `r` have the same tree root. -/
lemma treeRoot_connectStep_eq_of_treeRoot {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    {s : AlgState V} (hp : IsMinLabeling s.parent) (v : V) :
    treeRoot (connectStep alg s) v = treeRoot (connectStep alg s) (treeRoot s.parent v) := by
  have hpc : IsMinLabeling (connectStep alg s) := isMinLabeling_connectStep alg hp
  have hgen : ∀ d (u : V), treeDepth s.parent u = d →
      treeRoot (connectStep alg s) u = treeRoot (connectStep alg s) (treeRoot s.parent u) := by
    intro d
    induction d with
    | zero =>
      intro u hu
      have hr : s.parent u = u := (treeDepth_eq_zero_iff hp).mp hu
      rw [treeRoot_of_isRoot hp hr]
    | succ d ih =>
      intro u hu
      have hne : s.parent u ≠ u := by
        intro hr; rw [treeDepth_of_isRoot hr] at hu; omega
      have hsame : connectStep alg s u = s.parent u := connectStep_eq_of_not_root_R_RA hR s hne
      have hd_par : treeDepth s.parent (s.parent u) = d := by
        rw [treeDepth_of_ne hp hne] at hu; omega
      rw [← treeRoot_parent hpc u, hsame, ih (s.parent u) hd_par, treeRoot_parent hp u]
  exact hgen (treeDepth s.parent v) v rfl

lemma treeRoot_runRounds_step_eq {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V) :
    treeRoot (runRounds alg G (k + 1) true).parent v =
      treeRoot (runRounds alg G (k + 1) true).parent
        (treeRoot (runRounds alg G k true).parent v) := by
  have hp : IsMinLabeling (runRounds alg G k true).parent :=
    isMinLabeling_runRounds alg G k true
  have hpc : IsMinLabeling (connectStep alg (runRounds alg G k true)) :=
    isMinLabeling_connectStep alg hp
  rw [runRounds_succ alg k true, roundStep_parent, shortcutStep_R_RA hR,
    treeRoot_shortcut hpc, treeRoot_shortcut hpc]
  exact treeRoot_connectStep_eq_of_treeRoot hR hp v

lemma treeRoot_runRounds_mono_eq {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {i k : ℕ} (hik : i ≤ k) (v : V) :
    treeRoot (runRounds alg G k true).parent v =
      treeRoot (runRounds alg G k true).parent
        (treeRoot (runRounds alg G i true).parent v) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  induction d with
  | zero =>
    rw [Nat.add_zero]
    have hp := isMinLabeling_runRounds alg G i true
    rw [treeRoot_of_isRoot hp (isRoot_treeRoot hp v)]
  | succ d ih =>
    have h1 := treeRoot_runRounds_step_eq hR G (i + d) v
    have h2 := treeRoot_runRounds_step_eq hR G (i + d)
      (treeRoot (runRounds alg G i true).parent v)
    rw [← Nat.add_assoc, h1, ih (by omega), ← h2]

lemma treeVerts_subset_of_treeRoot_eq {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {i k : ℕ} (hik : i ≤ k) {q r : V}
    (hq : treeRoot (runRounds alg G k true).parent q = r) :
    treeVerts (runRounds alg G i true).parent q ⊆ treeVerts (runRounds alg G k true).parent r := by
  intro v hv
  rw [mem_treeVerts] at hv ⊢
  rw [treeRoot_runRounds_mono_eq hR G hik v, hv, hq]

/-- In both `R` and `RA`, if `connect` in round `k` changes a vertex `v`'s parent to `w`
(`w ≠ p_k v`), then `w` is NOT a leaf of `p_k`. -/
lemma not_isLeaf_of_connectStep_change {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {v w : V}
    (hchg : connectStep alg (runRounds alg G k true) v ≠ (runRounds alg G k true).parent v)
    (hw : connectStep alg (runRounds alg G k true) v = w) :
    ¬ isLeaf (runRounds alg G k true).parent w := by
  rcases hR with rfl | rfl
  · have hg := connect_green .R hchg hw
    simpa only [isGreen_iff, usesAlter_R, Bool.false_eq_true, ↓reduceIte,
      isGreenNonAltering_iff] using hg
  · -- For `RA`: `w` is an endpoint of an edge in `E_k`.
    cases k with
    | zero =>
      rw [isLeaf_iff, runRounds_zero .RA true, initState_parent]
      intro h; exact h.1 rfl
    | succ k =>
      have hg := connect_green .RA hchg hw
      simp only [isGreen_iff, usesAlter_RA, ↓reduceIte, isGreenAltering_iff] at hg
      rcases hg with hroot | ⟨e, he, hwe⟩
      · intro hleaf
        exact (isLeaf_iff.mp hleaf).1 (isRoot_iff.mp hroot)
      · induction e using Sym2.ind with
        | _ a' b' =>
          have hpair := altering_edge_endpoints_in_range .RA usesAlter_RA G (k + 1) true he
          rcases Sym2.mem_iff.mp hwe with rfl | rfl
          · obtain ⟨y, hy⟩ := hpair.1
            intro hleaf; exact (isLeaf_iff.mp hleaf).2 y hy
          · obtain ⟨y, hy⟩ := hpair.2
            intro hleaf; exact (isLeaf_iff.mp hleaf).2 y hy

/-- In `RA` with `keepLoops = true`, after round `k ≥ 1`, every endpoint of a current edge in a
flat tree rooted at `r` MUST be `r` itself! -/
lemma edge_endpoint_eq_root_of_flat_RA (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hk : 1 ≤ k) {r a : V} (hflat : treeHeight (runRounds .RA G k true).parent r ≤ 1)
    (ha_in : a ∈ treeVerts (runRounds .RA G k true).parent r)
    {e : Sym2 V} (he : e ∈ (runRounds .RA G k true).edges) (hae : a ∈ e) :
    a = r := by
  have hp := isMinLabeling_runRounds .RA G k true
  have hex : ∃ y, (runRounds .RA G k true).parent y = a := by
    induction e using Sym2.ind with
    | _ a' b' =>
      have hpair := altering_edge_endpoints_in_range .RA usesAlter_RA G k true he
      rcases Sym2.mem_iff.mp hae with rfl | rfl
      · exact hpair.1
      · exact hpair.2
  obtain ⟨y, hy⟩ := hex
  have hy_in : y ∈ treeVerts (runRounds .RA G k true).parent r := by
    rw [mem_treeVerts, ← treeRoot_parent hp y, hy]
    exact mem_treeVerts.mp ha_in
  have hd_y : treeDepth (runRounds .RA G k true).parent y ≤ 1 :=
    (treeDepth_le_treeHeight hy_in).trans hflat
  have hd_a : treeDepth (runRounds .RA G k true).parent a = 0 := by
    by_cases hya : y = a
    · subst hya
      exact treeDepth_of_isRoot hy
    · have hne : (runRounds .RA G k true).parent y ≠ y := fun h ↦ hya (h.symm.trans hy)
      have := treeDepth_of_ne hp hne
      rw [hy] at this
      omega
  have hra : (runRounds .RA G k true).parent a = a := (treeDepth_eq_zero_iff hp).mp hd_a
  have _ := hk
  rw [← mem_treeVerts.mp ha_in, treeRoot_of_isRoot hp hra]

/-- In `RA` with `keepLoops = true`, edges evolve by `Sym2.map` of the new parent map. -/
lemma runRounds_RA_succ_edges (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (runRounds .RA G (k + 1) true).edges =
      alterEdgesKeepLoops (runRounds .RA G (k + 1) true).parent
        (runRounds .RA G k true).edges := by
  rw [runRounds_succ .RA k true, roundStep_edges, alterStep_RA]
  simp only [↓reduceIte]

/-- In `R`, edges stay equal to `G.edgeFinset` in every round. -/
lemma runRounds_R_edges (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (runRounds .R G k true).edges = G.edgeFinset :=
  runRounds_edges_of_not_usesAlter .R usesAlter_R G k true

/-- In both `R` and `RA`, if `r₁ < r₂` are roots at round `k`, `r₁` and `r₂` are connected by an
edge in round `k`, and `r₂`'s tree is flat (or for `RA`, the edge is incident to `r₂`), then `r₂`
becomes a non-root in round `k + 1`'s `connect`! -/
lemma connectStep_lt_of_edge_R_RA {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    {r₁ r₂ a b : V} (hr₁ : isRoot (runRounds alg G k true).parent r₁)
    (hr₂ : isRoot (runRounds alg G k true).parent r₂)
    (hlt : r₁ < r₂) (he : s(a, b) ∈ (runRounds alg G k true).edges)
    (ha : (runRounds alg G k true).parent a = r₁)
    (hb : (runRounds alg G k true).parent b = r₂)
    (hRA_end : alg = .RA → a = r₁ ∧ b = r₂) :
    connectStep alg (runRounds alg G k true) r₂ ≤ r₁ := by
  rcases hR with rfl | rfl
  · rw [connectStep_R, rootUpdateParents_of_root _ _ (isRoot_iff.mp hr₂)]
    refine updateParents_le_of_mem _ _ (mem_parentConnectMsgs.mpr ⟨hlt.le, a, b, he, ?_⟩)
    rw [ha, hb]
  · rcases hRA_end rfl with ⟨rfl, rfl⟩
    rw [connectStep_RA, rootUpdateParents_of_root _ _ (isRoot_iff.mp hr₂)]
    exact updateParents_le_of_mem _ _ (mem_connectMsgs.mpr ⟨hlt.le, he⟩)

end RootUpdateEngine

/-! ### Lemma 19 (`no_singleton`) -/

section LemmaNoSingleton

/-- **Lemma 19**: for both algorithms `R` and `RA`, after two rounds
(and in every round `k ≥ 2`), every non-isolated vertex `v` belongs to a tree containing at least
two vertices (so every tree in a non-singleton component has height at least `1`). -/
theorem no_singleton {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hdeg : ∃ w : V, G.Adj v w)
    {k : ℕ} (hk : 2 ≤ k) :
    2 ≤ (treeVerts (runRounds alg G k true).parent
      (treeRoot (runRounds alg G k true).parent v)).card := by
  -- Suffices to show `2 ≤ (treeVerts p_2 (treeRoot p_2 v)).card`, then apply monotonicity!
  suffices h2 : 2 ≤ (treeVerts (runRounds alg G 2 true).parent
      (treeRoot (runRounds alg G 2 true).parent v)).card by
    have hsub : treeVerts (runRounds alg G 2 true).parent
        (treeRoot (runRounds alg G 2 true).parent v) ⊆
        treeVerts (runRounds alg G k true).parent
        (treeRoot (runRounds alg G k true).parent v) :=
      treeVerts_subset_of_treeRoot_eq hR G hk (treeRoot_runRounds_mono_eq hR G hk v).symm
    exact h2.trans (Finset.card_le_card hsub)
  obtain ⟨w, hadj⟩ := hdeg
  have hne_vw : v ≠ w := hadj.ne
  have he0 : s(v, w) ∈ (runRounds alg G 0 true).edges := by
    rw [runRounds_zero alg true, initState_edges, SimpleGraph.mem_edgeFinset]
    exact hadj
  have hp0 : (runRounds alg G 0 true).parent = id := by
    rw [runRounds_zero alg true, initState_parent]
  -- Helper: if `v` is a non-root at round `2`, `{treeRoot p_2 v, v}` gives 2 distinct vertices.
  have hof_not_root : (runRounds alg G 2 true).parent v ≠ v →
      2 ≤ (treeVerts (runRounds alg G 2 true).parent
        (treeRoot (runRounds alg G 2 true).parent v)).card := by
    intro hnr
    have hp2 := isMinLabeling_runRounds alg G 2 true
    set r := treeRoot (runRounds alg G 2 true).parent v
    have hrv : r ≠ v := by
      intro heq
      have hr_root : (runRounds alg G 2 true).parent r = r := isRoot_treeRoot hp2 v
      rw [heq] at hr_root
      exact hnr hr_root
    have hpair : ({r, v} : Finset V) ⊆ treeVerts (runRounds alg G 2 true).parent r := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact mem_treeVerts.mpr (treeRoot_of_isRoot hp2 (isRoot_treeRoot hp2 v))
      · rw [Finset.mem_singleton.mp hx']; exact mem_treeVerts.mpr rfl
    calc 2 = ({r, v} : Finset V).card := (Finset.card_pair hrv).symm
      _ ≤ (treeVerts (runRounds alg G 2 true).parent r).card := Finset.card_le_card hpair
  by_cases hnr2 : (runRounds alg G 2 true).parent v ≠ v
  · exact hof_not_root hnr2
  push Not at hnr2
  -- So `v` is still a root at round `2`, hence also at round `1` and after round `0`'s `connect`.
  have hrv1 : (runRounds alg G 1 true).parent v = v := by
    have h1 := (parent_monotone alg G true v).1 (by omega : 1 ≤ 2)
    have h2 := (isMinLabeling_runRounds alg G 1 true).le v
    dsimp only at h1
    exact le_antisymm h2 (le_trans (le_of_eq hnr2.symm) h1)
  have hrv0c : connectStep alg (runRounds alg G 0 true) v = v := by
    have h1 : (runRounds alg G 1 true).parent v ≤ connectStep alg (runRounds alg G 0 true) v := by
      rw [runRounds_succ alg 0 true, roundStep_parent]
      exact shortcutStep_le alg
        (isMinLabeling_connectStep alg (isMinLabeling_runRounds alg G 0 true)) v
    have h2 : connectStep alg (runRounds alg G 0 true) v ≤ v := by
      have := connectStep_le alg (runRounds alg G 0 true) v
      rwa [hp0] at this
    exact le_antisymm h2 (le_trans (le_of_eq hrv1.symm) h1)
  -- Since `v` stayed a root in round `0`, we MUST have `v < w`!
  have hvw : v < w := by
    rcases lt_or_gt_of_ne hne_vw with hlt | hgt
    · exact hlt
    · exfalso
      have hle : connectStep alg (runRounds alg G 0 true) v ≤ w :=
        connectStep_lt_of_edge_R_RA hR G 0 (by rw [isRoot_iff, hp0]; rfl)
          (by rw [isRoot_iff, hp0]; rfl) hgt (by rwa [Sym2.eq_swap])
          (by rw [hp0]; rfl) (by rw [hp0]; rfl) (fun _ ↦ ⟨rfl, rfl⟩)
      rw [hrv0c] at hle
      exact not_lt_of_ge hle hgt
  -- In round `0`, `connect` gives `w` parent `≤ v`, so `p_1 w ≤ v`.
  have hp1_w_le : (runRounds alg G 1 true).parent w ≤ v := by
    have hcw : connectStep alg (runRounds alg G 0 true) w ≤ v :=
      connectStep_lt_of_edge_R_RA hR G 0 (by rw [isRoot_iff, hp0]; rfl)
        (by rw [isRoot_iff, hp0]; rfl) hvw he0
        (by rw [hp0]; rfl) (by rw [hp0]; rfl) (fun _ ↦ ⟨rfl, rfl⟩)
    rw [runRounds_succ alg 0 true, roundStep_parent]
    exact (shortcutStep_le alg
      (isMinLabeling_connectStep alg (isMinLabeling_runRounds alg G 0 true)) w).trans hcw
  -- Can `p_1 w < v`? If so, round `1`'s `connect` would lower `v` below `v`, contradicting `hnr2`!
  have hp1_w_eq : (runRounds alg G 1 true).parent w = v := by
    apply le_antisymm hp1_w_le
    by_contra hlt
    push Not at hlt
    have hdrop :
        connectStep alg (runRounds alg G 1 true) v ≤ (runRounds alg G 1 true).parent w := by
      rcases hR with rfl | rfl
      · rw [connectStep_R, rootUpdateParents_of_root _ _ hrv1]
        refine updateParents_le_of_mem _ _ (mem_parentConnectMsgs.mpr ⟨hlt.le, w, v, ?_, ?_⟩)
        · rw [runRounds_R_edges, SimpleGraph.mem_edgeFinset]; exact hadj.symm
        · rw [hrv1]
      · rw [connectStep_RA, rootUpdateParents_of_root _ _ hrv1]
        refine updateParents_le_of_mem _ _ (mem_connectMsgs.mpr ⟨hlt.le, ?_⟩)
        rw [runRounds_RA_succ_edges, mem_alterEdgesKeepLoops]
        refine ⟨s(w, v), by rwa [Sym2.eq_swap], ?_⟩
        rw [Sym2.map_mk, hrv1]
    have hp2_v : (runRounds alg G 2 true).parent v ≤ (runRounds alg G 1 true).parent w := by
      rw [runRounds_succ alg 1 true, roundStep_parent]
      exact (shortcutStep_le alg
        (isMinLabeling_connectStep alg (isMinLabeling_runRounds alg G 1 true)) v).trans hdrop
    rw [hnr2] at hp2_v
    exact not_lt_of_ge hp2_v hlt
  -- Therefore `p_1 w = v`, so `w ∈ treeVerts p_1 v ⊆ treeVerts p_2 v`, giving `{v, w}`!
  have hp1 := isMinLabeling_runRounds alg G 1 true
  have hp2 := isMinLabeling_runRounds alg G 2 true
  have hw_in1 : w ∈ treeVerts (runRounds alg G 1 true).parent v := by
    rw [mem_treeVerts, ← treeRoot_parent hp1 w, hp1_w_eq, treeRoot_of_isRoot hp1 hrv1]
  have hsub12 : treeVerts (runRounds alg G 1 true).parent v ⊆
      treeVerts (runRounds alg G 2 true).parent v :=
    treeVerts_subset_of_treeRoot_eq hR G (by omega : 1 ≤ 2) (treeRoot_of_isRoot hp2 hnr2)
  have hpair : ({v, w} : Finset V) ⊆
      treeVerts (runRounds alg G 2 true).parent (treeRoot (runRounds alg G 2 true).parent v) := by
    rw [treeRoot_of_isRoot hp2 hnr2]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact mem_treeVerts.mpr (treeRoot_of_isRoot hp2 hnr2)
    · rw [Finset.mem_singleton.mp hx']; exact hsub12 hw_in1
  calc 2 = ({v, w} : Finset V).card := (Finset.card_pair hne_vw).symm
    _ ≤ (treeVerts (runRounds alg G 2 true).parent
        (treeRoot (runRounds alg G 2 true).parent v)).card := Finset.card_le_card hpair

lemma treeHeight_pos_of_non_isolated {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : V} (hdeg : ∃ w : V, G.Adj r w)
    {k : ℕ} (hk : 2 ≤ k) (hr : isRoot (runRounds alg G k true).parent r) :
    1 ≤ treeHeight (runRounds alg G k true).parent r := by
  have hp := isMinLabeling_runRounds alg G k true
  have hcard := no_singleton hR G hdeg hk
  rw [treeRoot_of_isRoot hp (isRoot_iff.mp hr)] at hcard
  exact treeHeight_pos_of_two_le_card hp hr hcard

end LemmaNoSingleton

/-! ### Definitions 20, 22, 23 and Lemmas 21, 24 (`no_consecutive_passive`, `const_tree`) -/

section PotentialDefinitions

/-- **Definition 20 (`\label{active_passive_def}`, passive)**: a tree rooted at `r` in round `k`
is *passive* if `k > 2` and round `k` leaves the tree (root, vertex set, and all parent pointers
inside it) unchanged from round `k - 1`. -/
def isPassiveTree (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (r : V) : Prop :=
  2 < k ∧
    isRoot (runRounds alg G k true).parent r ∧
    isRoot (runRounds alg G (k - 1) true).parent r ∧
    treeVerts (runRounds alg G k true).parent r =
      treeVerts (runRounds alg G (k - 1) true).parent r ∧
    ∀ v ∈ treeVerts (runRounds alg G k true).parent r,
      (runRounds alg G k true).parent v = (runRounds alg G (k - 1) true).parent v

/-- **Definition 20 (`\label{active_passive_def}`, active)**: a tree rooted at `r` in round `k`
is *active* if `r` is a root in round `k` and the tree is not passive (in particular, all trees in
round `2` are active). -/
def isActiveTree (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (r : V) : Prop :=
  isRoot (runRounds alg G k true).parent r ∧ ¬ isPassiveTree alg G k r

lemma isPassiveTree_iff {alg : Algo} {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {r : V} :
    isPassiveTree alg G k r ↔
      2 < k ∧
        isRoot (runRounds alg G k true).parent r ∧
        isRoot (runRounds alg G (k - 1) true).parent r ∧
        treeVerts (runRounds alg G k true).parent r =
          treeVerts (runRounds alg G (k - 1) true).parent r ∧
        ∀ v ∈ treeVerts (runRounds alg G k true).parent r,
          (runRounds alg G k true).parent v = (runRounds alg G (k - 1) true).parent v :=
  Iff.rfl

lemma isActiveTree_iff {alg : Algo} {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {r : V} :
    isActiveTree alg G k r ↔
      isRoot (runRounds alg G k true).parent r ∧ ¬ isPassiveTree alg G k r :=
  Iff.rfl

lemma isActiveTree_two (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj] {r : V}
    (hr : isRoot (runRounds alg G 2 true).parent r) :
    isActiveTree alg G 2 r :=
  ⟨hr, fun h ↦ by unfold isPassiveTree at h; omega⟩

/-- Every passive tree in round `k` is flat (height `≤ 1`) both at the start and end of round `k`,
and `connect` in round `k` fixes every vertex inside it. -/
lemma isPassiveTree_flat_and_connect {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {r : V}
    (hpass : isPassiveTree alg G k r) :
    treeHeight (runRounds alg G (k - 1) true).parent r ≤ 1 ∧
    treeHeight (runRounds alg G k true).parent r ≤ 1 ∧
    (∀ v ∈ treeVerts (runRounds alg G (k - 1) true).parent r,
      connectStep alg (runRounds alg G (k - 1) true) v =
        (runRounds alg G (k - 1) true).parent v) ∧
    (∀ v ∈ treeVerts (runRounds alg G (k - 1) true).parent r,
      (runRounds alg G (k - 1) true).parent v = r) := by
  rcases hpass with ⟨hk2, hrk, hrk1, hverts, hpar⟩
  have hk_eq : k - 1 + 1 = k := by omega
  have hp_prev := isMinLabeling_runRounds alg G (k - 1) true
  have hpc := isMinLabeling_connectStep alg hp_prev
  have hconn_eq : ∀ v ∈ treeVerts (runRounds alg G (k - 1) true).parent r,
      connectStep alg (runRounds alg G (k - 1) true) v =
        (runRounds alg G (k - 1) true).parent v := by
    intro v hv
    have hvk : v ∈ treeVerts (runRounds alg G k true).parent r := hverts ▸ hv
    have hpeq := hpar v hvk
    have hle1 : (runRounds alg G k true).parent v ≤
        connectStep alg (runRounds alg G (k - 1) true) v := by
      rw [← hk_eq, runRounds_succ alg (k - 1) true, roundStep_parent, shortcutStep_R_RA hR]
      exact hpc.le _
    have hle2 : connectStep alg (runRounds alg G (k - 1) true) v ≤
        (runRounds alg G (k - 1) true).parent v :=
      connectStep_le alg _ v
    exact le_antisymm hle2 (hpeq ▸ hle1)
  have hpar_r : ∀ v ∈ treeVerts (runRounds alg G (k - 1) true).parent r,
      (runRounds alg G (k - 1) true).parent v = r := by
    intro v hv
    have hvk : v ∈ treeVerts (runRounds alg G k true).parent r := hverts ▸ hv
    have hpeq := hpar v hvk
    rw [← hk_eq, runRounds_succ alg (k - 1) true, roundStep_parent, shortcutStep_R_RA hR,
      shortcut_eq] at hpeq
    have hcv := hconn_eq v hv
    have hpv_in : (runRounds alg G (k - 1) true).parent v ∈
        treeVerts (runRounds alg G (k - 1) true).parent r := by
      rw [mem_treeVerts, treeRoot_parent hp_prev v]
      exact mem_treeVerts.mp hv
    have hcpv := hconn_eq _ hpv_in
    rw [hcv, hcpv] at hpeq
    -- So `p_{k-1} (p_{k-1} v) = p_{k-1} v`, meaning `p_{k-1} v` is a root!
    have hr_pv : (runRounds alg G (k - 1) true).parent
        ((runRounds alg G (k - 1) true).parent v) =
        (runRounds alg G (k - 1) true).parent v := hpeq
    have hroot_eq := treeRoot_of_isRoot hp_prev hr_pv
    rw [treeRoot_parent hp_prev v] at hroot_eq
    exact hroot_eq.symm.trans (mem_treeVerts.mp hv)
  have hflat1 : treeHeight (runRounds alg G (k - 1) true).parent r ≤ 1 := by
    rw [treeHeight_le_iff]
    intro v hv
    by_cases hvr : v = r
    · subst hvr; rw [treeDepth_of_isRoot (isRoot_iff.mp hrk1)]; omega
    · have hne : (runRounds alg G (k - 1) true).parent v ≠ v := by
        rw [hpar_r v hv]; exact Ne.symm hvr
      rw [treeDepth_of_ne hp_prev hne, hpar_r v hv, treeDepth_of_isRoot (isRoot_iff.mp hrk1)]
  have hflat2 : treeHeight (runRounds alg G k true).parent r ≤ 1 := by
    have hpk := isMinLabeling_runRounds alg G k true
    rw [treeHeight_le_iff]
    intro v hv
    have hpeq : (runRounds alg G k true).parent v = r :=
      (hpar v hv).trans (hpar_r v (hverts ▸ hv))
    by_cases hvr : v = r
    · subst hvr; rw [treeDepth_of_isRoot (isRoot_iff.mp hrk)]; omega
    · have hne : (runRounds alg G k true).parent v ≠ v := by
        rw [hpeq]; exact Ne.symm hvr
      rw [treeDepth_of_ne hpk hne, hpeq, treeDepth_of_isRoot (isRoot_iff.mp hrk)]
  exact ⟨hflat1, hflat2, hconn_eq, hpar_r⟩

/-- If every root in round `k > 2` is passive, then `p_k = p_{k - 1}`. -/
lemma parent_eq_of_all_passive {alg : Algo} (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hall : ∀ r, isRoot (runRounds alg G k true).parent r → isPassiveTree alg G k r) :
    (runRounds alg G k true).parent = (runRounds alg G (k - 1) true).parent := by
  have hpk := isMinLabeling_runRounds alg G k true
  funext v
  set r := treeRoot (runRounds alg G k true).parent v
  have hr : isRoot (runRounds alg G k true).parent r := isRoot_iff.mpr (isRoot_treeRoot hpk v)
  have hpass := hall r hr
  exact hpass.2.2.2.2 v (mem_treeVerts.mpr rfl)

/-- **Lemma 21**: for both `R` and `RA` and any `k > 2`, if two
distinct trees rooted at `r₁` and `r₂` are passive in round `k - 1`, then at the end of round
`k - 1` there is no current edge with one endpoint in `T₁` and the other in `T₂`, and the `connect`
in round `k` does not link `r₁` and `r₂`. -/
theorem no_consecutive_passive {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 < k) {r₁ r₂ : V} (hne : r₁ ≠ r₂)
    (h1 : isPassiveTree alg G (k - 1) r₁) (h2 : isPassiveTree alg G (k - 1) r₂) :
    (∀ a b : V, a ∈ treeVerts (runRounds alg G (k - 1) true).parent r₁ →
      b ∈ treeVerts (runRounds alg G (k - 1) true).parent r₂ →
      s(a, b) ∉ (runRounds alg G (k - 1) true).edges) ∧
    (connectStep alg (runRounds alg G (k - 1) true) r₁ ∉
      treeVerts (runRounds alg G (k - 1) true).parent r₂) ∧
    (connectStep alg (runRounds alg G (k - 1) true) r₂ ∉
      treeVerts (runRounds alg G (k - 1) true).parent r₁) := by
  have hfc1 := isPassiveTree_flat_and_connect hR G h1
  have hfc2 := isPassiveTree_flat_and_connect hR G h2
  have hk3 : 2 < k - 1 := h1.1
  have hk1_eq : (k - 1) - 1 + 1 = k - 1 := by omega
  have hno_edge : ∀ a b : V,
      a ∈ treeVerts (runRounds alg G (k - 1) true).parent r₁ →
      b ∈ treeVerts (runRounds alg G (k - 1) true).parent r₂ →
      s(a, b) ∉ (runRounds alg G (k - 1) true).edges := by
    intro a b ha hb he
    -- WLOG reduce to an edge between `r₁` and `r₂` in round `k - 2`.
    have hcontra : ∀ {x y a' b' : V}, x < y →
        isPassiveTree alg G (k - 1) x → isPassiveTree alg G (k - 1) y →
        a' ∈ treeVerts (runRounds alg G (k - 1) true).parent x →
        b' ∈ treeVerts (runRounds alg G (k - 1) true).parent y →
        s(a', b') ∈ (runRounds alg G (k - 1) true).edges → False := by
      intro x y a' b' hxy hx hy ha' hb' he'
      have hfcx := isPassiveTree_flat_and_connect hR G hx
      have hfcy := isPassiveTree_flat_and_connect hR G hy
      have ha_prev : a' ∈ treeVerts (runRounds alg G (k - 1 - 1) true).parent x :=
        hx.2.2.2.1 ▸ ha'
      have hb_prev : b' ∈ treeVerts (runRounds alg G (k - 1 - 1) true).parent y :=
        hy.2.2.2.1 ▸ hb'
      have hdrop : connectStep alg (runRounds alg G (k - 1 - 1) true) y ≤ x := by
        rcases hR with rfl | rfl
        · rw [runRounds_R_edges] at he'
          have he_prev : s(a', b') ∈ (runRounds .R G (k - 1 - 1) true).edges := by
            rw [runRounds_R_edges]; exact he'
          exact connectStep_lt_of_edge_R_RA (Or.inl rfl) G (k - 1 - 1) hx.2.2.1 hy.2.2.1 hxy
            he_prev (hfcx.2.2.2 a' ha_prev) (hfcy.2.2.2 b' hb_prev) (fun h ↦ by cases h)
        · rw [← hk1_eq, runRounds_RA_succ_edges, mem_alterEdgesKeepLoops] at he'
          rcases he' with ⟨e_prev, he_prev, hmap⟩
          induction e_prev using Sym2.ind with
          | _ u' v' =>
            rw [Sym2.map_mk] at hmap
            have hpk1 := isMinLabeling_runRounds .RA G (k - 1) true
            have h_same_root : ∀ {z w r : V},
                (runRounds .RA G (k - 1) true).parent z = w →
                w ∈ treeVerts (runRounds .RA G (k - 1) true).parent r →
                z ∈ treeVerts (runRounds .RA G (k - 1) true).parent r := by
              intro z w r hz hw
              rw [mem_treeVerts, ← treeRoot_parent hpk1 z, hz]
              exact mem_treeVerts.mp hw
            have hge1 : 1 ≤ k - 1 - 1 := by omega
            have h_edge_xy : s(x, y) ∈ (runRounds .RA G (k - 1 - 1) true).edges := by
              rcases Sym2.eq_iff.mp hmap with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · rw [hk1_eq] at hu hv
                have hu_in : u' ∈ treeVerts (runRounds .RA G (k - 1 - 1) true).parent x :=
                  hx.2.2.2.1 ▸ h_same_root hu ha'
                have hv_in : v' ∈ treeVerts (runRounds .RA G (k - 1 - 1) true).parent y :=
                  hy.2.2.2.1 ▸ h_same_root hv hb'
                have hux : u' = x := edge_endpoint_eq_root_of_flat_RA G (k - 1 - 1) hge1
                  hfcx.1 hu_in he_prev (Sym2.mem_mk_left u' v')
                have hvy : v' = y := edge_endpoint_eq_root_of_flat_RA G (k - 1 - 1) hge1
                  hfcy.1 hv_in he_prev (Sym2.mem_mk_right u' v')
                rwa [hux, hvy] at he_prev
              · rw [hk1_eq] at hu hv
                have hu_in : u' ∈ treeVerts (runRounds .RA G (k - 1 - 1) true).parent y :=
                  hy.2.2.2.1 ▸ h_same_root hu hb'
                have hv_in : v' ∈ treeVerts (runRounds .RA G (k - 1 - 1) true).parent x :=
                  hx.2.2.2.1 ▸ h_same_root hv ha'
                have huy : u' = y := edge_endpoint_eq_root_of_flat_RA G (k - 1 - 1) hge1
                  hfcy.1 hu_in he_prev (Sym2.mem_mk_left u' v')
                have hvx : v' = x := edge_endpoint_eq_root_of_flat_RA G (k - 1 - 1) hge1
                  hfcx.1 hv_in he_prev (Sym2.mem_mk_right u' v')
                rw [huy, hvx, Sym2.eq_swap] at he_prev
                exact he_prev
            exact connectStep_lt_of_edge_R_RA (Or.inr rfl) G (k - 1 - 1) hx.2.2.1 hy.2.2.1 hxy
              h_edge_xy (isRoot_iff.mp hx.2.2.1) (isRoot_iff.mp hy.2.2.1) (fun _ ↦ ⟨rfl, rfl⟩)
      have hfix : connectStep alg (runRounds alg G (k - 1 - 1) true) y = y := by
        have hp_prev := isMinLabeling_runRounds alg G (k - 1 - 1) true
        have hy_in : y ∈ treeVerts (runRounds alg G (k - 1 - 1) true).parent y :=
          mem_treeVerts.mpr (treeRoot_of_isRoot hp_prev (isRoot_iff.mp hy.2.2.1))
        exact (hfcy.2.2.1 y hy_in).trans (isRoot_iff.mp hy.2.2.1)
      rw [hfix] at hdrop
      exact not_lt_of_ge hdrop hxy
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra hlt h1 h2 ha hb he
    · exact hcontra hgt h2 h1 hb ha (by rwa [Sym2.eq_swap])
  -- Deduce that round `k`'s `connect` cannot link `r₁` to `T₂` or `r₂` to `T₁`.
  have hno_link : ∀ {x y : V}, x ≠ y →
      isPassiveTree alg G (k - 1) x → isPassiveTree alg G (k - 1) y →
      (∀ a b, a ∈ treeVerts (runRounds alg G (k - 1) true).parent x →
        b ∈ treeVerts (runRounds alg G (k - 1) true).parent y →
        s(a, b) ∉ (runRounds alg G (k - 1) true).edges) →
      connectStep alg (runRounds alg G (k - 1) true) x ∉
        treeVerts (runRounds alg G (k - 1) true).parent y := by
    intro x y hxy hx hy hne_edge hmem
    have hpk1 := isMinLabeling_runRounds alg G (k - 1) true
    have hx_not_in_y : x ∉ treeVerts (runRounds alg G (k - 1) true).parent y := by
      intro hxy_in
      have := mem_treeVerts.mp hxy_in
      rw [treeRoot_of_isRoot hpk1 (isRoot_iff.mp hx.2.1)] at this
      exact hxy this
    have hchg : connectStep alg (runRounds alg G (k - 1) true) x ≠ x := fun h ↦
      hx_not_in_y (h ▸ hmem)
    rcases hR with rfl | rfl
    · rw [connectStep_R, rootUpdateParents_of_root _ _ (isRoot_iff.mp hx.2.1)] at hmem hchg
      rcases updateParents_mem (runRounds .R G (k - 1) true).parent
          (parentConnectMsgs (runRounds .R G (k - 1) true).edges
            (runRounds .R G (k - 1) true).parent) x with h | h
      · exact hchg (h.trans (isRoot_iff.mp hx.2.1))
      · rcases mem_parentConnectMsgs.mp h with ⟨_, a, b, hab, hmap⟩
        rcases Sym2.eq_iff.mp hmap with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · have ha_y : a ∈ treeVerts (runRounds .R G (k - 1) true).parent y := by
            rw [mem_treeVerts, ← treeRoot_parent hpk1 a, h1']
            exact mem_treeVerts.mp hmem
          have hb_x : b ∈ treeVerts (runRounds .R G (k - 1) true).parent x := by
            rw [mem_treeVerts, ← treeRoot_parent hpk1 b, h2']
            exact treeRoot_of_isRoot hpk1 (isRoot_iff.mp hx.2.1)
          exact hne_edge b a hb_x ha_y (by rwa [Sym2.eq_swap])
        · have ha_x : a ∈ treeVerts (runRounds .R G (k - 1) true).parent x := by
            rw [mem_treeVerts, ← treeRoot_parent hpk1 a, h1']
            exact treeRoot_of_isRoot hpk1 (isRoot_iff.mp hx.2.1)
          have hb_y : b ∈ treeVerts (runRounds .R G (k - 1) true).parent y := by
            rw [mem_treeVerts, ← treeRoot_parent hpk1 b, h2']
            exact mem_treeVerts.mp hmem
          exact hne_edge a b ha_x hb_y hab
    · rw [connectStep_RA, rootUpdateParents_of_root _ _ (isRoot_iff.mp hx.2.1)] at hmem hchg
      rcases updateParents_mem (runRounds .RA G (k - 1) true).parent
          (connectMsgs (runRounds .RA G (k - 1) true).edges) x with h | h
      · exact hchg (h.trans (isRoot_iff.mp hx.2.1))
      · rcases mem_connectMsgs.mp h with ⟨_, he⟩
        have hx_in : x ∈ treeVerts (runRounds .RA G (k - 1) true).parent x :=
          mem_treeVerts.mpr (treeRoot_of_isRoot hpk1 (isRoot_iff.mp hx.2.1))
        exact hne_edge x _ hx_in hmem (by rwa [Sym2.eq_swap])
  exact ⟨hno_edge, hno_link hne h1 h2 hno_edge,
    hno_link hne.symm h2 h1 (fun a b ha hb he ↦ hno_edge b a hb ha (by rwa [Sym2.eq_swap]))⟩

/-- **Definition 22**: potential `φ_k(T)` of the tree rooted at `r` in
round `k`: `0` if passive, `3` if active and flat, and `h + 1` if active of height `h ≥ 2`. -/
noncomputable def treePotential (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (r : V) : ℕ :=
  let _ : Decidable (isPassiveTree alg G k r) := Classical.dec _
  if isPassiveTree alg G k r then 0
  else max 3 (treeHeight (runRounds alg G k true).parent r + 1)

lemma treePotential_of_passive {alg : Algo} {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {r : V} (h : isPassiveTree alg G k r) :
    treePotential alg G k r = 0 := by
  classical
  simp [treePotential, h]

lemma treePotential_of_active {alg : Algo} {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {r : V} (h : isActiveTree alg G k r) :
    treePotential alg G k r = max 3 (treeHeight (runRounds alg G k true).parent r + 1) := by
  classical
  simp [treePotential, h.2]

/-- **Definition 23 (`\label{def_ps}`, constituent roots)**: roots of the constituent trees in
round `i` whose vertices end up in the tree rooted at `r` in round `k`. -/
noncomputable def constituentRoots (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (i k : ℕ) (r : V) : Finset V :=
  Finset.univ.filter (fun q ↦
    isRoot (runRounds alg G i true).parent q ∧
    treeRoot (runRounds alg G k true).parent q = r)

lemma mem_constituentRoots {alg : Algo} {G : SimpleGraph V} [DecidableRel G.Adj]
    {i k : ℕ} {r q : V} :
    q ∈ constituentRoots alg G i k r ↔
      isRoot (runRounds alg G i true).parent q ∧
      treeRoot (runRounds alg G k true).parent q = r := by
  simp [constituentRoots]

/-- **Definition 23 (`\label{def_ps}`, potential `Φ_i(T)`)**: sum of the potentials of all
constituent trees of `T` (rooted at `r` in round `k`) in round `i`. -/
noncomputable def treePotentialAt (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (i k : ℕ) (r : V) : ℕ :=
  ∑ q ∈ constituentRoots alg G i k r, treePotential alg G i q

lemma treePotentialAt_eq {alg : Algo} {G : SimpleGraph V} [DecidableRel G.Adj]
    (i k : ℕ) (r : V) :
    treePotentialAt alg G i k r =
      ∑ q ∈ constituentRoots alg G i k r, treePotential alg G i q := by
  unfold treePotentialAt
  rfl

lemma treePotentialAt_self {alg : Algo} {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {r : V} (hr : isRoot (runRounds alg G k true).parent r) :
    treePotentialAt alg G k k r = treePotential alg G k r := by
  have hpk := isMinLabeling_runRounds alg G k true
  have hsing : constituentRoots alg G k k r = {r} := by
    ext q
    simp only [mem_constituentRoots, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hroot⟩
      rw [treeRoot_of_isRoot hpk (isRoot_iff.mp hq)] at hroot
      exact hroot
    · rintro rfl
      exact ⟨hr, treeRoot_of_isRoot hpk (isRoot_iff.mp hr)⟩
  unfold treePotentialAt
  rw [hsing, Finset.sum_singleton]

/-- Constituent trees partition `treeVerts p_k r` into pairwise disjoint finsets. -/
lemma card_treeVerts_eq_sum_constituent {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {i k : ℕ} (hik : i ≤ k) (r : V) :
    (treeVerts (runRounds alg G k true).parent r).card =
      ∑ q ∈ constituentRoots alg G i k r,
        (treeVerts (runRounds alg G i true).parent q).card := by
  have hpi := isMinLabeling_runRounds alg G i true
  have hunion : treeVerts (runRounds alg G k true).parent r =
      (constituentRoots alg G i k r).biUnion (treeVerts (runRounds alg G i true).parent) := by
    ext v
    simp only [mem_treeVerts, Finset.mem_biUnion, mem_constituentRoots]
    constructor
    · intro hv
      refine ⟨treeRoot (runRounds alg G i true).parent v,
        ⟨isRoot_iff.mpr (isRoot_treeRoot hpi v), ?_⟩, rfl⟩
      rw [← treeRoot_runRounds_mono_eq hR G hik v, hv]
    · rintro ⟨q, ⟨_, hqr⟩, hvq⟩
      rw [treeRoot_runRounds_mono_eq hR G hik v, hvq, hqr]
  rw [hunion, Finset.card_biUnion]
  intro q₁ _ q₂ _ hne
  refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hne ?_
  rw [mem_treeVerts] at hv1 hv2
  exact hv1.symm.trans hv2

/-- Linearity / transitivity of constituent potentials across rounds `i ≤ j ≤ k`. -/
lemma treePotentialAt_trans {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j k : ℕ} (_hij : i ≤ j) (hjk : j ≤ k) (r : V) :
    treePotentialAt alg G i k r =
      ∑ s ∈ constituentRoots alg G j k r, treePotentialAt alg G i j s := by
  have hpj := isMinLabeling_runRounds alg G j true
  unfold treePotentialAt
  have hpart : constituentRoots alg G i k r =
      (constituentRoots alg G j k r).biUnion (constituentRoots alg G i j) := by
    ext q
    simp only [mem_constituentRoots, Finset.mem_biUnion]
    constructor
    · rintro ⟨hqi, hqk⟩
      refine ⟨treeRoot (runRounds alg G j true).parent q,
        ⟨isRoot_iff.mpr (isRoot_treeRoot hpj q), ?_⟩, ⟨hqi, rfl⟩⟩
      rw [← treeRoot_runRounds_mono_eq hR G hjk q, hqk]
    · rintro ⟨s, ⟨_, hsk⟩, ⟨hqi, hqj⟩⟩
      exact ⟨hqi, by rw [treeRoot_runRounds_mono_eq hR G hjk q, hqj, hsk]⟩
  rw [hpart, Finset.sum_biUnion]
  intro s₁ _ s₂ _ hne
  refine Finset.disjoint_left.mpr fun q hq1 hq2 ↦ hne ?_
  exact (mem_constituentRoots.mp hq1).2.symm.trans (mem_constituentRoots.mp hq2).2

/-- **Lemma 24**: for both `R` and `RA`, if a tree rooted at `r` is active
in round `k > 2`, then for every `2 ≤ i < k`, at least one of its constituent trees in round `i`
is active. -/
theorem const_tree {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 < k) {r : V}
    (hact : isActiveTree alg G k r) :
    ∀ i : ℕ, 2 ≤ i → i < k →
      ∃ q ∈ constituentRoots alg G i k r, isActiveTree alg G i q := by
  -- Prove one step backward: any active tree at `m > 2` has an active constituent tree at `m - 1`.
  have hstep : ∀ {m : ℕ} {x : V}, 2 < m → isActiveTree alg G m x →
      ∃ q ∈ constituentRoots alg G (m - 1) m x, isActiveTree alg G (m - 1) q := by
    intro m x hm hx
    by_cases hm3 : m = 3
    · subst hm3
      have hp2 := isMinLabeling_runRounds alg G 2 true
      have hx2 : isRoot (runRounds alg G 2 true).parent x := by
        have hpm := isMinLabeling_runRounds alg G 2 true
        have hr3 := hx.1
        rw [show (3 : ℕ) = 2 + 1 from rfl, runRounds_succ alg 2 true, roundStep_parent,
          shortcutStep_R_RA hR] at hr3
        have hrc : isRoot (connectStep alg (runRounds alg G 2 true)) x := by
          have hr' : isRoot (shortcutStep alg (connectStep alg (runRounds alg G 2 true))) x := by
            rwa [shortcutStep_R_RA hR]
          exact (isRoot_shortcutStep_iff alg (isMinLabeling_connectStep alg hpm) x).mp hr'
        exact isRoot_before_of_isRoot_connectStep alg hpm hrc
      exact ⟨x, mem_constituentRoots.mpr
        ⟨hx2, treeRoot_of_isRoot (isMinLabeling_runRounds alg G 3 true) (isRoot_iff.mp hx.1)⟩,
        isActiveTree_two alg G hx2⟩
    · -- `m ≥ 4`: assume all constituent trees in round `m - 1` are passive; derive `x` passive!
      by_contra hall_pass
      push Not at hall_pass
      have hpass_all : ∀ q ∈ constituentRoots alg G (m - 1) m x, isPassiveTree alg G (m - 1) q := by
        intro q hq
        have hnot := hall_pass q hq
        unfold isActiveTree at hnot
        push Not at hnot
        exact hnot (mem_constituentRoots.mp hq).1
      have hm_eq : m - 1 + 1 = m := by omega
      have hpm1 := isMinLabeling_runRounds alg G (m - 1) true
      have hpm := isMinLabeling_runRounds alg G m true
      have hx_prev : isRoot (runRounds alg G (m - 1) true).parent x := by
        have hr := hx.1
        rw [← hm_eq, runRounds_succ alg (m - 1) true, roundStep_parent, shortcutStep_R_RA hR] at hr
        have hr' : isRoot (shortcutStep alg
            (connectStep alg (runRounds alg G (m - 1) true))) x := by
          rwa [shortcutStep_R_RA hR]
        exact isRoot_before_of_isRoot_connectStep alg hpm1
          ((isRoot_shortcutStep_iff alg (isMinLabeling_connectStep alg hpm1) x).mp hr')
      have hx_mem : x ∈ constituentRoots alg G (m - 1) m x :=
        mem_constituentRoots.mpr ⟨hx_prev, treeRoot_of_isRoot hpm (isRoot_iff.mp hx.1)⟩
      -- Every constituent root `q` in round `m - 1` must equal `x` (no two passive trees link!).
      have honly : ∀ q ∈ constituentRoots alg G (m - 1) m x, q = x := by
        intro q hq
        by_contra hqx
        -- Since `treeRoot p_m q = x` and `q ≠ x`, `q` becomes a non-root in round `m`'s `connect`.
        have hpc := isMinLabeling_connectStep alg hpm1
        have hroot_c : treeRoot (connectStep alg (runRounds alg G (m - 1) true)) q = x := by
          have := (mem_constituentRoots.mp hq).2
          rw [← hm_eq, runRounds_succ alg (m - 1) true, roundStep_parent, shortcutStep_R_RA hR,
            treeRoot_shortcut hpc] at this
          exact this
        have hq_not_root_c : connectStep alg (runRounds alg G (m - 1) true) q ≠ q := by
          intro hrq
          rw [treeRoot_of_isRoot hpc hrq] at hroot_c
          exact hqx hroot_c
        -- Let `z = connectStep alg s_{m-1} q`, and `q' = treeRoot p_{m-1} z`.
        set z := connectStep alg (runRounds alg G (m - 1) true) q
        set q' := treeRoot (runRounds alg G (m - 1) true).parent z
        have hq'_root : isRoot (runRounds alg G (m - 1) true).parent q' :=
          isRoot_iff.mpr (isRoot_treeRoot hpm1 z)
        have hq'_ne : q' ≠ q := by
          intro heq
          have hz_le : z < q := hpc.lt_of_ne hq_not_root_c
          have hq_le_z : q ≤ z := by
            rw [← heq]; exact treeRoot_le hpm1 z
          exact not_lt_of_ge hq_le_z hz_le
        have hq'_mem : q' ∈ constituentRoots alg G (m - 1) m x := by
          refine mem_constituentRoots.mpr ⟨hq'_root, ?_⟩
          rw [← hm_eq]
          dsimp only [q']
          rw [← treeRoot_runRounds_step_eq hR G (m - 1) z, runRounds_succ alg (m - 1) true,
            roundStep_parent, shortcutStep_R_RA hR, treeRoot_shortcut hpc, treeRoot_parent hpc q]
          exact hroot_c
        have hnl := (no_consecutive_passive hR G hm hq'_ne.symm
          (hpass_all q hq) (hpass_all q' hq'_mem)).2.1
        exact hnl (mem_treeVerts.mpr rfl)
      -- Now `treeVerts p_m x = treeVerts p_{m-1} x` and every vertex inside is fixed in round `m`!
      have hverts_eq : treeVerts (runRounds alg G m true).parent x =
          treeVerts (runRounds alg G (m - 1) true).parent x := by
        ext v
        simp only [mem_treeVerts]
        constructor
        · intro hv
          set q := treeRoot (runRounds alg G (m - 1) true).parent v
          have hq_mem : q ∈ constituentRoots alg G (m - 1) m x := by
            refine mem_constituentRoots.mpr ⟨isRoot_iff.mpr (isRoot_treeRoot hpm1 v), ?_⟩
            rw [← treeRoot_runRounds_mono_eq hR G (by omega : m - 1 ≤ m) v, hv]
          exact honly q hq_mem
        · intro hv
          rw [treeRoot_runRounds_mono_eq hR G (by omega : m - 1 ≤ m) v, hv,
            treeRoot_of_isRoot hpm (isRoot_iff.mp hx.1)]
      have hflat_x := (isPassiveTree_flat_and_connect hR G (hpass_all x hx_mem)).2.1
      have hpar_eq : ∀ v ∈ treeVerts (runRounds alg G m true).parent x,
          (runRounds alg G m true).parent v = (runRounds alg G (m - 1) true).parent v := by
        intro v hv
        have hv1 : v ∈ treeVerts (runRounds alg G (m - 1) true).parent x := hverts_eq ▸ hv
        have hpc := isMinLabeling_connectStep alg hpm1
        have hrx_c : connectStep alg (runRounds alg G (m - 1) true) x = x := by
          have hr := hx.1
          rw [← hm_eq, runRounds_succ alg (m - 1) true, roundStep_parent,
            shortcutStep_R_RA hR] at hr
          have hr' : isRoot (shortcutStep alg
              (connectStep alg (runRounds alg G (m - 1) true))) x := by
            rwa [shortcutStep_R_RA hR]
          exact isRoot_iff.mp ((isRoot_shortcutStep_iff alg hpc x).mp hr')
        have hp_prev_v : (runRounds alg G (m - 1) true).parent v = x := by
          have hd := (treeDepth_le_treeHeight hv1).trans hflat_x
          by_cases hvx : v = x
          · subst hvx; exact isRoot_iff.mp hx_prev
          · have hne : (runRounds alg G (m - 1) true).parent v ≠ v := by
              intro hr
              have := mem_treeVerts.mp hv1
              rw [treeRoot_of_isRoot hpm1 hr] at this
              exact hvx this
            have h0 : treeDepth (runRounds alg G (m - 1) true).parent
                ((runRounds alg G (m - 1) true).parent v) = 0 := by
              rw [treeDepth_of_ne hpm1 hne] at hd; omega
            have hrp := (treeDepth_eq_zero_iff hpm1).mp h0
            have hrt := treeRoot_of_isRoot hpm1 hrp
            rw [treeRoot_parent hpm1 v] at hrt
            exact hrt.symm.trans (mem_treeVerts.mp hv1)
        rw [hp_prev_v, ← hm_eq, runRounds_succ alg (m - 1) true, roundStep_parent,
          shortcutStep_R_RA hR, shortcut_eq]
        by_cases hvx : v = x
        · subst hvx; rw [hrx_c, hrx_c]
        · have hne : (runRounds alg G (m - 1) true).parent v ≠ v := by
            rw [hp_prev_v]; exact Ne.symm hvx
          rw [connectStep_eq_of_not_root_R_RA hR _ hne, hp_prev_v, hrx_c]
      exact hx.2 ⟨hm, hx.1, hx_prev, hverts_eq, hpar_eq⟩
  -- Induct downward from `k` to `i` by inducting on `d = k - i`.
  intro i hi2 hik
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hik.le
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst hd0
      have hieq : i = k - 1 := by omega
      subst hieq
      exact hstep hk hact
    · obtain ⟨s, hs_mem, hs_act⟩ := ih (i + 1) (by omega) (by omega) (by omega)
      have hs_m : 2 < i + 1 := by omega
      obtain ⟨q, hq_mem, hq_act⟩ := hstep hs_m hs_act
      have hq_in : q ∈ constituentRoots alg G i k r := by
        refine mem_constituentRoots.mpr ⟨(mem_constituentRoots.mp hq_mem).1, ?_⟩
        have h1 : treeRoot (runRounds alg G (i + 1) true).parent q = s :=
          (mem_constituentRoots.mp hq_mem).2
        rw [treeRoot_runRounds_mono_eq hR G (by omega : i + 1 ≤ k) q, h1]
        exact (mem_constituentRoots.mp hs_mem).2
      exact ⟨q, hq_in, hq_act⟩

end PotentialDefinitions

/-! ### Lemma 25 (`high_tree`) and Corollary 26 (`high_tree_case`) -/

section LemmaHighTree

/-- Key structural height bound from the proof of Lemma 25: for both `R`
and `RA`, let `T` (root `r`) be active in round `k > 2`, let `Act` be the active constituent roots
of `T` in round `k - 1`, `h = ∑ q ∈ Act, treeHeight p_{k-1} q`, and `t = Act.card`.
Then the intermediate tree `T'` formed by `connect` in round `k` has height at most `h + t + 1`;
moreover, if `r ∈ Act` (i.e., `r` is the root of an active constituent tree in round `k - 1`), then
`T'` has height at most `h + t`! -/
theorem connect_tree_height_bound {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 < k) {r : V}
    (hpos_all : ∀ q ∈ constituentRoots alg G (k - 1) k r,
      1 ≤ treeHeight (runRounds alg G (k - 1) true).parent q) :
    let _ : DecidablePred (isActiveTree alg G (k - 1)) := Classical.decPred _
    let Act := (constituentRoots alg G (k - 1) k r).filter (isActiveTree alg G (k - 1))
    let p' := connectStep alg (runRounds alg G (k - 1) true)
    let h := ∑ q ∈ Act, treeHeight (runRounds alg G (k - 1) true).parent q
    treeHeight p' r ≤ h + Act.card + (if r ∈ Act then 0 else 1) := by
  classical
  set C := constituentRoots alg G (k - 1) k r
  set Act := C.filter (isActiveTree alg G (k - 1))
  set p := (runRounds alg G (k - 1) true).parent
  set p' := connectStep alg (runRounds alg G (k - 1) true)
  set h := ∑ q ∈ Act, treeHeight p q
  have hp : IsMinLabeling p := isMinLabeling_runRounds alg G (k - 1) true
  have hp' : IsMinLabeling p' := isMinLabeling_connectStep alg hp
  have hk_eq : k - 1 + 1 = k := by omega
  have htv_eq : treeVerts p' r = treeVerts (runRounds alg G k true).parent r := by
    ext v
    rw [mem_treeVerts, mem_treeVerts, ← hk_eq, runRounds_succ alg (k - 1) true, roundStep_parent,
      shortcutStep_R_RA hR, treeRoot_shortcut hp']
  rw [treeHeight_le_iff]
  intro v hv
  set D := treeDepth p' v
  -- Consider the `D` proper ancestors `x m = p'^[m] v` for `m ∈ {1, ..., D}`.
  let x : ℕ → V := fun m ↦ p'^[m] v
  have hx_depth : ∀ m ≤ D, treeDepth p' (x m) = D - m := fun m _ ↦
    iterate_treeDepth_sub hp' v m
  have hx_strict : ∀ m₁ m₂, m₁ < m₂ → m₂ ≤ D → x m₂ < x m₁ := by
    intro m₁ m₂ hlt hle
    have hanti : x m₂ ≤ x m₁ := hp'.iterate_antitone v hlt.le
    refine lt_of_le_of_ne hanti fun heq ↦ ?_
    have h1 := hx_depth m₁ (by omega)
    have h2 := hx_depth m₂ hle
    rw [heq] at h2
    omega
  -- Every `x m` (`m ≤ D`) lies in `treeVerts p' r`, so its round-`k-1` tree root `q m` lies in `C`.
  let q : ℕ → V := fun m ↦ treeRoot p (x m)
  have hq_mem : ∀ m ≤ D, q m ∈ C := by
    intro m _
    refine mem_constituentRoots.mpr ⟨isRoot_iff.mpr (isRoot_treeRoot hp (x m)), ?_⟩
    rw [← treeRoot_runRounds_mono_eq hR G (by omega : k - 1 ≤ k) (x m)]
    have hxm_in : x m ∈ treeVerts p' r := by
      rw [mem_treeVerts, treeRoot_iterate hp' m v]
      exact mem_treeVerts.mp hv
    exact mem_treeVerts.mp (htv_eq ▸ hxm_in)
  -- For `1 ≤ m ≤ D`, `x m` is NOT a leaf of `p`!
  have hx_not_leaf : ∀ m, 1 ≤ m → m ≤ D → ¬ isLeaf p (x m) := by
    intro m hm1 hmD
    have hstep_eq : p' (x (m - 1)) = x m := by
      dsimp only [x]
      have : m = (m - 1) + 1 := by omega
      conv_rhs => rw [this, Function.iterate_succ_apply']
    have hne : x (m - 1) ≠ x m := (hx_strict (m - 1) m (by omega) hmD).ne'
    by_cases hchg : p' (x (m - 1)) = p (x (m - 1))
    · intro hleaf
      exact (isLeaf_iff.mp hleaf).2 (x (m - 1)) (hchg.symm.trans hstep_eq)
    · exact not_isLeaf_of_connectStep_change hR G (k - 1) hchg hstep_eq
  -- For `1 ≤ m ≤ D`, if `q m` is passive in `k - 1`, then `x m = q m`!
  have hx_eq_root_of_passive : ∀ m, 1 ≤ m → m ≤ D →
      isPassiveTree alg G (k - 1) (q m) → x m = q m := by
    intro m hm1 hmD hpass
    have hflat := (isPassiveTree_flat_and_connect hR G hpass).2.1
    have hd_le : treeDepth p (x m) ≤ 1 :=
      (treeDepth_le_treeHeight (mem_treeVerts.mpr rfl : x m ∈ treeVerts p (q m))).trans hflat
    by_cases hroot : p (x m) = x m
    · exact (treeRoot_of_isRoot hp hroot).symm
    · exfalso
      apply hx_not_leaf m hm1 hmD
      rw [isLeaf_iff]
      refine ⟨hroot, fun w hw ↦ ?_⟩
      have hw_in : w ∈ treeVerts p (q m) := by
        rw [mem_treeVerts, ← treeRoot_parent hp w, hw]
      have hdw_le : treeDepth p w ≤ 1 := (treeDepth_le_treeHeight hw_in).trans hflat
      have hne_w : p w ≠ w := fun hr ↦
        hroot (by have : w = x m := hr.symm.trans hw; rw [← this, hr])
      have hdw : treeDepth p w = treeDepth p (x m) + 1 := by
        rw [treeDepth_of_ne hp hne_w, hw]
      have hdx_pos : 1 ≤ treeDepth p (x m) := by
        by_contra h0
        have hd0 : treeDepth p (x m) = 0 := by omega
        exact hroot ((treeDepth_eq_zero_iff hp).mp hd0)
      omega
  -- Partition `Idx` into active indices `IA` and passive indices `IP`.
  let Idx := (Finset.range D).image (· + 1)
  let IA := Idx.filter (fun m ↦ q m ∈ Act)
  let IP := Idx.filter (fun m ↦ q m ∉ Act)
  -- Helper: any `m ∈ Idx` satisfies `1 ≤ m ≤ D`.
  have hIdx_bounds : ∀ m ∈ Idx, 1 ≤ m ∧ m ≤ D := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    omega
  -- Bound 1: `IA.card ≤ h`.
  -- For each `u ∈ Act`, indices `m ∈ IA` with `q m = u` have distinct depths `< height u`.
  have hIA_le : IA.card ≤ h := by
    have hslice : ∀ u ∈ Act, (IA.filter (fun m ↦ q m = u)).card ≤ treeHeight p u := by
      intro u hu
      have hmaps : ∀ m ∈ IA.filter (fun m ↦ q m = u),
          treeDepth p (x m) ∈ Finset.range (treeHeight p u) := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmIA, hqu⟩
        have ⟨hm1, hmD⟩ := hIdx_bounds m (Finset.mem_filter.mp hmIA).1
        rw [Finset.mem_range]
        have hnl := hx_not_leaf m hm1 hmD
        by_cases hrt : p (x m) = x m
        · rw [treeDepth_of_isRoot hrt]
          exact hpos_all u (Finset.mem_filter.mp hu).1
        · rw [isLeaf_iff] at hnl
          push Not at hnl
          obtain ⟨w, hw⟩ := hnl hrt
          have hw_in : w ∈ treeVerts p u := by
            rw [mem_treeVerts, ← treeRoot_parent hp w, hw]; exact hqu
          have hne_w : p w ≠ w := fun hr ↦
            hrt (by have : w = x m := hr.symm.trans hw; rw [← this, hr])
          have hdw : treeDepth p w = treeDepth p (x m) + 1 := by
            rw [treeDepth_of_ne hp hne_w, hw]
          have hle := treeDepth_le_treeHeight hw_in
          omega
      have hinj : Set.InjOn (fun m ↦ treeDepth p (x m))
          (IA.filter (fun m ↦ q m = u) : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ hdeq
        rcases Finset.mem_filter.mp hm₁ with ⟨hm₁IA, hq₁⟩
        rcases Finset.mem_filter.mp hm₂ with ⟨hm₂IA, hq₂⟩
        have ⟨_, hm₁D⟩ := hIdx_bounds m₁ (Finset.mem_filter.mp hm₁IA).1
        have ⟨_, hm₂D⟩ := hIdx_bounds m₂ (Finset.mem_filter.mp hm₂IA).1
        -- Show: if `m₁ < m₂` and `q m₁ = q m₂ = u`, then `x m₂ < x m₁` and `p` agrees with `p'`
        -- along non-roots of `u`, so `treeDepth p (x m₂) < treeDepth p (x m₁)`!
        have hlt_depth : ∀ a b, a < b → b ≤ D → q a = u → q b = u →
            treeDepth p (x b) < treeDepth p (x a) := by
          intro a b hab hbD hqa hqb
          -- As `j` runs from `a` to `b - 1`, `x j` stays in `treeVerts p u` and is a non-root!
          have hstay_in : ∀ s, a + s < b → q (a + s) = u := by
            intro s
            induction s with
            | zero => intro _; simpa using hqa
            | succ s ihs =>
              intro hs
              have hprev_in : q (a + s) = u := ihs (by omega)
              have hprev_ne : x (a + s) ≠ u := by
                intro hEq
                have hlt_b : x b < u := hEq ▸ hx_strict (a + s) b (by omega) hbD
                have hu_le_b : u ≤ x b := hqb ▸ treeRoot_le hp (x b)
                exact not_lt_of_ge hu_le_b hlt_b
              have hprev_nr : p (x (a + s)) ≠ x (a + s) := by
                intro hr
                exact hprev_ne ((treeRoot_of_isRoot hp hr).symm.trans hprev_in)
              have hnext_eq : x (a + (s + 1)) = p (x (a + s)) := by
                dsimp only [x]
                rw [← Nat.add_assoc, Function.iterate_succ_apply']
                exact connectStep_eq_of_not_root_R_RA hR _ hprev_nr
              dsimp only [q]
              rw [hnext_eq, treeRoot_parent hp, ← hprev_in]
          have hstay : ∀ j, a ≤ j → j < b → p (x j) ≠ x j ∧ p' (x j) = p (x j) := by
            intro j haj hjb
            have hne_u : x j ≠ u := by
              intro hju
              have hlt_b : x b < u := hju ▸ hx_strict j b hjb hbD
              have hu_le_b : u ≤ x b := hqb ▸ treeRoot_le hp (x b)
              exact not_lt_of_ge hu_le_b hlt_b
            obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le haj
            have hj_in : q (a + s) = u := hstay_in s hjb
            have hnr : p (x (a + s)) ≠ x (a + s) := by
              intro hr
              exact hne_u ((treeRoot_of_isRoot hp hr).symm.trans hj_in)
            exact ⟨hnr, connectStep_eq_of_not_root_R_RA hR _ hnr⟩
          -- Induct on `b - a` to see `treeDepth p (x b) + (b - a) = treeDepth p (x a)`.
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab.le
          have ht : 1 ≤ t := by omega
          have hsub : ∀ s ≤ t, treeDepth p (x (a + s)) + s = treeDepth p (x a) := by
            intro s
            induction s with
            | zero => intro _; simp
            | succ s ihs =>
              intro hs
              have hstep := hstay (a + s) (by omega) (by omega)
              have hnext : x (a + (s + 1)) = p (x (a + s)) := by
                dsimp only [x]
                rw [← Nat.add_assoc, Function.iterate_succ_apply']
                exact hstep.2
              have hd := treeDepth_of_ne hp hstep.1
              rw [← hnext] at hd
              have := ihs (by omega)
              omega
          have := hsub t le_rfl
          omega
        rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
        · exact absurd hdeq (hlt_depth m₁ m₂ hlt hm₂D hq₁ hq₂).ne'
        · exact heq
        · exact absurd hdeq (hlt_depth m₂ m₁ hgt hm₁D hq₂ hq₁).ne
      calc (IA.filter (fun m ↦ q m = u)).card
          ≤ (Finset.range (treeHeight p u)).card :=
            Finset.card_le_card_of_injOn (fun m ↦ treeDepth p (x m)) hmaps hinj
        _ = treeHeight p u := Finset.card_range _
    have hcover : IA ⊆ Act.biUnion (fun u ↦ IA.filter (fun m ↦ q m = u)) := by
      intro m hm
      exact Finset.mem_biUnion.mpr ⟨q m, (Finset.mem_filter.mp hm).2,
        Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
    calc IA.card
        ≤ (Act.biUnion (fun u ↦ IA.filter (fun m ↦ q m = u))).card := Finset.card_le_card hcover
      _ ≤ ∑ u ∈ Act, (IA.filter (fun m ↦ q m = u)).card := Finset.card_biUnion_le
      _ ≤ ∑ u ∈ Act, treeHeight p u := Finset.sum_le_sum hslice
  -- Bound 2: `IP.card ≤ Act.card + (if r ∈ Act then 0 else 1)`.
  have hIP_le : IP.card ≤ Act.card + (if r ∈ Act then 0 else 1) := by
    let IP_lt := IP.filter (fun m ↦ m < D)
    -- For every `m ∈ IP_lt`, `q (m + 1) ∈ Act`!
    have hnext_act : ∀ m ∈ IP_lt, q (m + 1) ∈ Act := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmIP, hm_lt⟩
      rcases Finset.mem_filter.mp hmIP with ⟨hmIdx, hqm_notAct⟩
      have ⟨hm1, hmD⟩ := hIdx_bounds m hmIdx
      have hqm_pass : isPassiveTree alg G (k - 1) (q m) := by
        by_contra hnp
        exact hqm_notAct (Finset.mem_filter.mpr ⟨hq_mem m hmD,
          (mem_constituentRoots.mp (hq_mem m hmD)).1, hnp⟩)
      have hxm_eq : x m = q m := hx_eq_root_of_passive m hm1 hmD hqm_pass
      have hq1_mem : q (m + 1) ∈ C := hq_mem (m + 1) (by omega)
      refine Finset.mem_filter.mpr ⟨hq1_mem, (mem_constituentRoots.mp hq1_mem).1, ?_⟩
      intro hq1_pass
      have hne_q : q m ≠ q (m + 1) := by
        intro heq
        have hlt := hx_strict m (m + 1) (Nat.lt_succ_self m) (by omega)
        have hle : q (m + 1) ≤ x (m + 1) := treeRoot_le hp (x (m + 1))
        rw [hxm_eq, heq] at hlt
        exact not_lt_of_ge hle hlt
      have hnl := (no_consecutive_passive hR G hk hne_q hqm_pass hq1_pass).2.1
      have hstep : p' (q m) = x (m + 1) := by
        rw [← hxm_eq]; exact (Function.iterate_succ_apply' p' m v).symm
      have hmem : p' (q m) ∈ treeVerts p (q (m + 1)) := by
        rw [hstep]; exact mem_treeVerts.mpr rfl
      exact hnl hmem
    -- Moreover, `m ↦ q (m + 1)` is injective on `IP_lt`!
    have hinj_IP : Set.InjOn (fun m ↦ q (m + 1)) (IP_lt : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ hqeq
      have hne_lt : ∀ a b, a ∈ IP_lt → b ∈ IP_lt → a < b → q (a + 1) ≠ q (b + 1) := by
        intro a b ha hb hab heq
        have ha_lt := (Finset.mem_filter.mp ha).2
        have hb_lt := (Finset.mem_filter.mp hb).2
        have ⟨hb1, hbD⟩ := hIdx_bounds b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
        have hqb_notAct := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
        have hqb_pass : isPassiveTree alg G (k - 1) (q b) := by
          by_contra hnp
          exact hqb_notAct (Finset.mem_filter.mpr ⟨hq_mem b hbD,
            (mem_constituentRoots.mp (hq_mem b hbD)).1, hnp⟩)
        have hxb_eq : x b = q b := hx_eq_root_of_passive b hb1 hbD hqb_pass
        -- `a + 1 ≤ b`, and `q (a + 1) ∈ Act` while `q b ∉ Act`, so `a + 1 < b`!
        have ha1_lt_b : a + 1 < b := by
          by_contra hge
          have heq' : a + 1 = b := by omega
          have h1 := hnext_act a ha
          rw [heq'] at h1
          exact hqb_notAct h1
        -- `x (a + 1)` lies in `treeVerts p (q (a + 1))`, and `x b` is passive (not in that tree),
        -- so the path left `treeVerts p (q (a + 1))` at or before `b`, forcing `x b < q (a + 1)`!
        have hlt_qa1 : x b < q (a + 1) := by
          -- Walk from `x (a + 1)` up to `x b`: the first time we leave `treeVerts p (q (a + 1))`,
          -- we must be at `q (a + 1)`, so the very next vertex is `< q (a + 1)`!
          have hxb_notin : q b ≠ q (a + 1) := fun h ↦ hqb_notAct (h ▸ hnext_act a ha)
          by_contra hge
          push Not at hge
          -- Induct on `j` from `a + 1` to `b`: since `q (a + 1) ≤ x b ≤ x j`, `x j` stays in
          -- `treeVerts p (q (a + 1))`!
          have hstay : ∀ s, a + 1 + s ≤ b → q (a + 1 + s) = q (a + 1) := by
            intro s
            induction s with
            | zero => intro _; simp
            | succ s ihs =>
              intro hs
              have hprev : q (a + 1 + s) = q (a + 1) := ihs (by omega)
              have hprev_ne : x (a + 1 + s) ≠ q (a + 1) := by
                intro hEq
                have hlt := hx_strict (a + 1 + s) b (by omega) hbD
                rw [hEq] at hlt
                exact not_lt_of_ge hge hlt
              have hprev_nr : p (x (a + 1 + s)) ≠ x (a + 1 + s) := by
                intro hr
                exact hprev_ne ((treeRoot_of_isRoot hp hr).symm.trans hprev)
              have hnext_eq : x (a + 1 + (s + 1)) = p (x (a + 1 + s)) := by
                dsimp only [x]
                rw [← Nat.add_assoc, Function.iterate_succ_apply']
                exact connectStep_eq_of_not_root_R_RA hR _ hprev_nr
              dsimp only [q]
              rw [hnext_eq, treeRoot_parent hp]
              exact hprev
          have := hstay (b - (a + 1)) (by omega)
          have hidx : a + 1 + (b - (a + 1)) = b := by omega
          rw [hidx] at this
          exact hxb_notin this
        -- Now `x (b + 1) < x b < q (a + 1) = q (b + 1) ≤ x (b + 1)`, contradiction!
        have hlt2 := hx_strict b (b + 1) (Nat.lt_succ_self b) (by omega)
        have hle_b1 : q (b + 1) ≤ x (b + 1) := treeRoot_le hp (x (b + 1))
        rw [← heq] at hle_b1
        exact not_lt_of_ge hle_b1 (hlt2.trans hlt_qa1)
      rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
      · exact absurd hqeq (hne_lt m₁ m₂ hm₁ hm₂ hlt)
      · exact heq
      · exact absurd hqeq.symm (hne_lt m₂ m₁ hm₂ hm₁ hgt)
    have hIP_lt_le : IP_lt.card ≤ Act.card :=
      Finset.card_le_card_of_injOn (fun m ↦ q (m + 1)) hnext_act hinj_IP
    by_cases hrA : r ∈ Act
    · simp only [hrA, ↓reduceIte, add_zero]
      -- If `r ∈ Act`, then `D ∉ IP` (since `x D = r`, so `q D = r ∈ Act`!), hence `IP = IP_lt`!
      have hIP_eq : IP = IP_lt := by
        ext m
        simp only [IP_lt, Finset.mem_filter]
        refine ⟨fun hmIP ↦ ⟨hmIP, ?_⟩, And.left⟩
        have ⟨_, hmD⟩ := hIdx_bounds m (Finset.mem_filter.mp hmIP).1
        by_contra hge
        have hm_eq : m = D := by omega
        subst hm_eq
        have hxD : x D = r := by
          dsimp only [x, D]
          rw [← treeRoot_eq_iterate_treeDepth hp' v]
          exact mem_treeVerts.mp hv
        have hqD : q D = r := by
          dsimp only [q]
          rw [hxD]
          exact treeRoot_of_isRoot hp (isRoot_iff.mp (mem_constituentRoots.mp
            (Finset.mem_filter.mp hrA).1).1)
        exact (Finset.mem_filter.mp hmIP).2 (hqD ▸ hrA)
      rw [hIP_eq]; exact hIP_lt_le
    · simp only [hrA, ↓reduceIte]
      have hsub : IP ⊆ insert D IP_lt := by
        intro m hm
        have ⟨_, hmD⟩ := hIdx_bounds m (Finset.mem_filter.mp hm).1
        by_cases hlt : m < D
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hm, hlt⟩)
        · exact Finset.mem_insert.mpr (Or.inl (by omega))
      calc IP.card
          ≤ (insert D IP_lt).card := Finset.card_le_card hsub
        _ ≤ IP_lt.card + 1 := Finset.card_insert_le _ _
        _ ≤ Act.card + 1 := Nat.add_le_add_right hIP_lt_le 1
  -- Combine `D = Idx.card = IA.card + IP.card`!
  have hIdx_card : Idx.card = D := by
    unfold Idx
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.succ.inj h), Finset.card_range]
  have hsplit : IA.card + IP.card = Idx.card :=
    Finset.card_filter_add_card_filter_not _
  convert (by omega : treeDepth p' v ≤
    (∑ q ∈ Act, treeHeight p q) + Act.card + (if r ∈ Act then 0 else 1))

/-- **Lemma 25**: for both `R` and `RA`, let `T` (root `r`) be active in
round `k > 2` in a non-singleton component (every constituent tree at round `k - 1` has height
`≥ 1`). Then `Φ_{k-1}(T) ≥ Φ_k(T)`, and if `Φ_k(T) ≥ 5` then `5 * Φ_{k-1}(T) ≥ 6 * Φ_k(T)`. -/
theorem high_tree {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 < k) {r : V}
    (hact : isActiveTree alg G k r)
    (hpos_all : ∀ q ∈ constituentRoots alg G (k - 1) k r,
      1 ≤ treeHeight (runRounds alg G (k - 1) true).parent q) :
    treePotentialAt alg G k k r ≤ treePotentialAt alg G (k - 1) k r ∧
    (5 ≤ treePotentialAt alg G k k r →
      6 * treePotentialAt alg G k k r ≤ 5 * treePotentialAt alg G (k - 1) k r) := by
  classical
  set C := constituentRoots alg G (k - 1) k r
  set Act := C.filter (isActiveTree alg G (k - 1))
  set p := (runRounds alg G (k - 1) true).parent
  set p' := connectStep alg (runRounds alg G (k - 1) true)
  set h := ∑ q ∈ Act, treeHeight p q
  set t := Act.card
  set FlatAct := Act.filter (fun q ↦ treeHeight p q ≤ 1)
  set f := FlatAct.card
  have hp : IsMinLabeling p := isMinLabeling_runRounds alg G (k - 1) true
  have hp' : IsMinLabeling p' := isMinLabeling_connectStep alg hp
  have hk_eq : k - 1 + 1 = k := by omega
  -- 1. `Φ_{k-1}(T) = h + t + f`.
  have hPhi_prev : treePotentialAt alg G (k - 1) k r = h + t + f := by
    unfold treePotentialAt
    have hsplit : ∑ q ∈ C, treePotential alg G (k - 1) q =
        ∑ q ∈ Act, treePotential alg G (k - 1) q := by
      rw [← Finset.sum_filter_add_sum_filter_not C (isActiveTree alg G (k - 1))]
      have hzero : ∑ q ∈ C.filter (fun q ↦ ¬ isActiveTree alg G (k - 1) q),
          treePotential alg G (k - 1) q = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        rcases Finset.mem_filter.mp hq with ⟨hqC, hnot⟩
        have hpass : isPassiveTree alg G (k - 1) q := by
          by_contra hnp
          exact hnot ⟨(mem_constituentRoots.mp hqC).1, hnp⟩
        exact treePotential_of_passive hpass
      rw [hzero, add_zero]
    rw [hsplit]
    have hterm : ∀ q ∈ Act, treePotential alg G (k - 1) q =
        treeHeight p q + 1 + (if treeHeight p q ≤ 1 then 1 else 0) := by
      intro q hq
      rw [treePotential_of_active (Finset.mem_filter.mp hq).2]
      have h1 := hpos_all q (Finset.mem_filter.mp hq).1
      dsimp only [p] at h1 ⊢
      split_ifs with hle <;> omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id]
  -- 2. `1 ≤ t`, `t ≤ h` (so `2 ≤ h + t`), and if `h + t = 2` then `f = 1`.
  have ht_pos : 1 ≤ t := by
    obtain ⟨q, hqC, hq_act⟩ := const_tree hR G hk hact (k - 1) (by omega) (by omega)
    exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqC, hq_act⟩⟩
  have ht_le_h : t ≤ h := by
    calc t = ∑ _q ∈ Act, 1 := by simp [t]
      _ ≤ ∑ q ∈ Act, treeHeight p q := Finset.sum_le_sum fun q hq ↦
          hpos_all q (Finset.mem_filter.mp hq).1
  have hf_eq_of_2 : h + t = 2 → f = 1 := by
    intro h2
    have ht1 : t = 1 := by omega
    have hh1 : h = 1 := by omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp ht1
    have hq_ht : treeHeight p q = 1 := by
      have : h = treeHeight p q := by dsimp only [h]; rw [hq, Finset.sum_singleton]
      omega
    have hFlat_eq : FlatAct = {q} := by
      dsimp only [FlatAct]; rw [hq]
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; omega
    dsimp only [f]; rw [hFlat_eq, Finset.card_singleton]
  -- 3. `treeHeight p_k r = (treeHeight p' r + 1) / 2 ≤ (h + t + 2) / 2`.
  have hht_k : treeHeight (runRounds alg G k true).parent r ≤ (h + t + 2) / 2 := by
    have hbound := connect_tree_height_bound hR G hk hpos_all
    have hbd1 : treeHeight p' r ≤ h + t + 1 := by
      dsimp only [p', p, h, t, Act, C] at hbound ⊢
      split_ifs at hbound <;> omega
    have hsh : treeHeight (runRounds alg G k true).parent r = (treeHeight p' r + 1) / 2 := by
      rw [← hk_eq, runRounds_succ alg (k - 1) true, roundStep_parent, shortcutStep_R_RA hR,
        treeHeight_shortcut hp']
    omega
  have hPhi_k : treePotentialAt alg G k k r =
      max 3 (treeHeight (runRounds alg G k true).parent r + 1) := by
    rw [treePotentialAt_self hact.1, treePotential_of_active hact]
  -- 4. Pure integer arithmetic closes both inequalities!
  have hle_case : h + t = 2 ∨ h + t = 3 ∨ 4 ≤ h + t := by omega
  rcases hle_case with h2 | h3 | h4
  · have hf1 := hf_eq_of_2 h2
    omega
  · omega
  · omega

/-- **Corollary 26**: for both `R` and `RA`, if `T` (root `r`) is an
active tree of height at least `4` in round `k ≥ 3` (in a non-singleton component), then
`5 * Φ_{k-1}(T) ≥ 6 * Φ_k(T)`. -/
theorem high_tree_case {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 < k) {r : V}
    (hact : isActiveTree alg G k r)
    (hpos_all : ∀ q ∈ constituentRoots alg G (k - 1) k r,
      1 ≤ treeHeight (runRounds alg G (k - 1) true).parent q)
    (h4 : 4 ≤ treeHeight (runRounds alg G k true).parent r) :
    6 * treePotentialAt alg G k k r ≤ 5 * treePotentialAt alg G (k - 1) k r := by
  have hge5 : 5 ≤ treePotentialAt alg G k k r := by
    rw [treePotentialAt_self hact.1, treePotential_of_active hact]
    omega
  exact (high_tree hR G hk hact hpos_all).2 hge5

/-- Monotonicity of `treePotentialAt`: `Φ_k(T) ≤ Φ_i(T)` for all `2 ≤ i ≤ k` in a non-singleton
component. -/
lemma treePotentialAt_anti {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {i k : ℕ} (hi : 2 ≤ i) (hik : i ≤ k) {r : V}
    (hdeg : ∀ v ∈ treeVerts (runRounds alg G k true).parent r, ∃ w : V, G.Adj v w) :
    treePotentialAt alg G k k r ≤ treePotentialAt alg G i k r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  induction d generalizing r with
  | zero => simp
  | succ d ih =>
    have hstep_le : ∀ s ∈ constituentRoots alg G (i + d) (i + (d + 1)) r,
        treePotentialAt alg G (i + d) (i + d) s ≤ treePotentialAt alg G i (i + d) s := by
      intro s hs
      refine ih (by omega) fun v hv ↦ hdeg v (treeVerts_subset_of_treeRoot_eq hR G (by omega)
        (mem_constituentRoots.mp hs).2 hv)
    have hsum_le : treePotentialAt alg G (i + d) (i + (d + 1)) r ≤
        treePotentialAt alg G i (i + (d + 1)) r := by
      rw [treePotentialAt_trans hR G (by omega : i ≤ i + d) (by omega : i + d ≤ i + (d + 1)) r]
      unfold treePotentialAt
      refine Finset.sum_le_sum fun s hs ↦ ?_
      rw [← treePotentialAt_self (mem_constituentRoots.mp hs).1]
      exact hstep_le s hs
    refine le_trans ?_ hsum_le
    by_cases hr : isRoot (runRounds alg G (i + (d + 1)) true).parent r
    · by_cases hact : isActiveTree alg G (i + (d + 1)) r
      · have hpos : ∀ q ∈ constituentRoots alg G (i + d) (i + (d + 1)) r,
            1 ≤ treeHeight (runRounds alg G (i + d) true).parent q := by
          intro q hq
          have hq_in : q ∈ treeVerts (runRounds alg G (i + (d + 1)) true).parent r :=
            mem_treeVerts.mpr (mem_constituentRoots.mp hq).2
          exact treeHeight_pos_of_non_isolated hR G (hdeg q hq_in) (by omega)
            (mem_constituentRoots.mp hq).1
        have hsub_eq : i + (d + 1) - 1 = i + d := by omega
        have hpos' : ∀ q ∈ constituentRoots alg G (i + (d + 1) - 1) (i + (d + 1)) r,
            1 ≤ treeHeight (runRounds alg G (i + (d + 1) - 1) true).parent q := by
          simpa only [hsub_eq] using hpos
        have h1 := (high_tree hR G (by omega : 2 < i + (d + 1)) hact hpos').1
        rwa [hsub_eq] at h1
      · have hpass : isPassiveTree alg G (i + (d + 1)) r := by
          by_contra hnp; exact hact ⟨hr, hnp⟩
        rw [treePotentialAt_self hr, treePotential_of_passive hpass]
        exact Nat.zero_le _
    · have hempty : constituentRoots alg G (i + (d + 1)) (i + (d + 1)) r = ∅ := by
        ext q
        simp only [mem_constituentRoots, Finset.notMem_empty, iff_false, not_and]
        intro hq hqr
        have hp := isMinLabeling_runRounds alg G (i + (d + 1)) true
        rw [treeRoot_of_isRoot hp (isRoot_iff.mp hq)] at hqr
        subst hqr
        exact hr hq
      unfold treePotentialAt
      rw [hempty, Finset.sum_empty]
      exact Nat.zero_le _

end LemmaHighTree

end

end Papers.arxiv_1812_06177
