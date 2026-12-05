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

public import Papers.arxiv_1812_06177.Algorithms

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases

/-!
# Diameter-Based `O(d)` Bounds for Algorithms `E` and `A`

This module formalizes Section 5.1 (Theorem 8, Lemma 9, Lemma 10, and Theorem 11) of S. Cliff Liu
and Robert E. Tarjan, *Simple Concurrent Labeling Algorithms for Connected Components*
(`arXiv:1812.06177`).

## Main definitions

* `compMin`: minimum vertex of the connected component containing a given vertex `v`.
* `EdgePath`, `HasEdgePathLe`: paths of bounded length using the current edge multiset `E`.
* `path5Graph`: the 5-vertex path witness `0 - 1 - 2 - 3 - 4` used to refute the literal `d - i`
  round-count typo in Lemma 10.

## Main results

* `parent_E_eq_min_of_dist_le`, `e_diameter`, `e_diameter_connected`: Theorem 8, proving that
  algorithm `E` terminates in at most
  `maxComponentDiam G + 1` rounds (`G.diam + 1` on connected graphs).
* `A_color`, `A_color_before_shortcut`: Lemma 9, establishing the three color
  invariants of algorithm `A` (with loops retained for analysis).
* `A_edge_reduce_literal_false`: disproof of the literal `main.tex:566` wording of Lemma 10
  ("after `d - i` rounds").
* `A_edge_reduce`: repaired Lemma 10, showing that after `i ≤ d` rounds
  of `A` (with loops retained), every green vertex has a path of at most `d - i` current edges to
  its component minimum.
* `A_diameter`, `A_diameter_connected`: Theorem 11, proving that algorithm
  `A` terminates in at most `maxComponentDiam G + 2` rounds (`G.diam + 2` on connected graphs).
-/

namespace Papers.arxiv_1812_06177

public section

/-! ### Component-Minimum Helper API -/

section CompMin

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Minimum vertex of the connected component of `v` in `G`. -/
noncomputable def compMin (G : SimpleGraph V) (v : V) : V :=
  let _ : DecidablePred (G.Reachable v) := Classical.decPred _
  (Finset.univ.filter (G.Reachable v)).min'
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩⟩

lemma compMin_reachable (G : SimpleGraph V) (v : V) :
    G.Reachable v (compMin G v) := by
  classical
  have hmem := Finset.min'_mem (Finset.univ.filter (G.Reachable v))
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩⟩
  simpa [compMin] using (Finset.mem_filter.mp hmem).2

lemma compMin_le_of_reachable (G : SimpleGraph V) {v w : V} (h : G.Reachable v w) :
    compMin G v ≤ w := by
  classical
  have hw : w ∈ Finset.univ.filter (G.Reachable v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩
  simpa [compMin] using Finset.min'_le _ w hw

lemma compMin_le_self (G : SimpleGraph V) (v : V) :
    compMin G v ≤ v :=
  compMin_le_of_reachable G (SimpleGraph.Reachable.refl v)

lemma compMin_eq_of_reachable (G : SimpleGraph V) {v w : V} (h : G.Reachable v w) :
    compMin G v = compMin G w := by
  apply le_antisymm
  · exact compMin_le_of_reachable G (h.trans (compMin_reachable G w))
  · exact compMin_le_of_reachable G (h.symm.trans (compMin_reachable G v))

lemma compMin_eq_of_isMin (G : SimpleGraph V) {u : V}
    (hu : ∀ x, G.Reachable u x → u ≤ x) :
    compMin G u = u :=
  le_antisymm (compMin_le_self G u) (hu _ (compMin_reachable G u))

lemma compMin_le_parent_runRounds (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (keepLoops : Bool) (v : V) :
    compMin G v ≤ (runRounds alg G k keepLoops).parent v := by
  have hreach := (preservesComponents_runRounds alg G k keepLoops).parent_reachable v
  exact compMin_le_of_reachable G hreach

lemma parent_runRounds_compMin (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (keepLoops : Bool) (v : V) :
    (runRounds alg G k keepLoops).parent (compMin G v) = compMin G v := by
  apply le_antisymm
  · exact (isMinLabeling_runRounds alg G k keepLoops).le _
  · calc compMin G v
        = compMin G (compMin G v) := compMin_eq_of_reachable G (compMin_reachable G v)
      _ ≤ (runRounds alg G k keepLoops).parent (compMin G v) :=
          compMin_le_parent_runRounds alg G k keepLoops (compMin G v)

lemma compMin_le_connectStep (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (keepLoops : Bool) (v : V) :
    compMin G v ≤ connectStep alg (runRounds alg G k keepLoops) v := by
  have hle := shortcutStep_le alg
    (isMinLabeling_connectStep alg (isMinLabeling_runRounds alg G k keepLoops)) v
  have hmin := compMin_le_parent_runRounds alg G (k + 1) keepLoops v
  rw [runRounds_succ alg k keepLoops, roundStep_parent] at hmin
  exact hmin.trans hle

lemma connectStep_compMin (alg : Algo) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (keepLoops : Bool) (v : V) :
    connectStep alg (runRounds alg G k keepLoops) (compMin G v) = compMin G v := by
  apply le_antisymm
  · exact (connectStep_le alg _ _).trans (parent_runRounds_compMin alg G k keepLoops v).le
  · calc compMin G v
        = compMin G (compMin G v) := compMin_eq_of_reachable G (compMin_reachable G v)
      _ ≤ connectStep alg (runRounds alg G k keepLoops) (compMin G v) :=
          compMin_le_connectStep alg G k keepLoops (compMin G v)

end CompMin

/-! ### Theorem 8: `O(d)` Step Bound for Algorithm `E` -/

section AlgorithmE

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Inductive core of Theorem 8: after `i` rounds of algorithm `E`, every
vertex at distance at most `i` from its component minimum `u` has parent `u`. -/
theorem parent_E_eq_min_of_dist_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {u : V} (hu : ∀ x, G.Reachable u x → u ≤ x) :
    ∀ i : ℕ, ∀ w : V, G.Reachable u w → G.dist u w ≤ i →
      (runRounds .E G i false).parent w = u := by
  intro i
  induction i with
  | zero =>
    intro w hreach hdist
    have h0 : G.dist u w = 0 := Nat.eq_zero_of_le_zero hdist
    have heq : u = w := by
      rcases (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).mp h0 with h | h
      · exact h
      · exact (h hreach).elim
    subst heq
    rw [runRounds_zero .E false, initState_parent]
    rfl
  | succ i ih =>
    intro w hreach hdist
    have hlow : u ≤ (runRounds .E G (i + 1) false).parent w := by
      have hp := (preservesComponents_runRounds .E G (i + 1) false).parent_reachable w
      exact hu _ (hreach.trans hp)
    by_cases hle : G.dist u w ≤ i
    · have hprev := ih w hreach hle
      have hmono := (parent_monotone .E G false w).1 (Nat.le_succ i)
      dsimp only at hmono
      rw [hprev] at hmono
      exact le_antisymm hmono hlow
    · have hdeq : G.dist w u = i + 1 := by
        rw [SimpleGraph.dist_comm]
        omega
      obtain ⟨q, hqlen⟩ := hreach.symm.exists_walk_length_eq_dist
      rw [hdeq] at hqlen
      cases q with
      | nil => simp at hqlen
      | @cons _ v _ hadj q' =>
        simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hqlen
        have hreach_v : G.Reachable u v := q'.reachable.symm
        have hdist_v : G.dist u v ≤ i := by
          rw [SimpleGraph.dist_comm]
          exact hqlen ▸ SimpleGraph.dist_le q'
        have hpv : (runRounds .E G i false).parent v = u := ih v hreach_v hdist_v
        set s := runRounds .E G i false
        have hedges : s.edges = G.edgeFinset :=
          runRounds_edges_of_not_usesAlter .E usesAlter_E G i false
        have hpw_ge : u ≤ s.parent w := by
          have hp := (preservesComponents_runRounds .E G i false).parent_reachable w
          exact hu _ (hreach.trans hp)
        have hmsg : u ∈ extendedConnectMsgs s.edges s.parent w := by
          rw [mem_extendedConnectMsgs]
          refine ⟨w, v, ?_, ?_, hpv.symm, Or.inl rfl⟩
          · rw [hedges, SimpleGraph.mem_edgeFinset]
            exact hadj
          · rw [hpv]
            exact hpw_ge
        have hconn : connectStep .E s w ≤ u := by
          rw [connectStep_E]
          exact updateParents_le_of_mem _ _ hmsg
        have hnext : (runRounds .E G (i + 1) false).parent w ≤ u := by
          rw [runRounds_succ .E i false, roundStep_parent]
          exact (shortcutStep_le .E
            (isMinLabeling_connectStep .E (isMinLabeling_runRounds .E G i false)) w).trans hconn
        exact le_antisymm hnext hlow

/-- **Theorem 8**: on any finite simple graph `G`, algorithm `E` terminates
in at most `maxComponentDiam G + 1` rounds (`O(d)` steps). -/
theorem e_diameter (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalRounds .E G ≤ maxComponentDiam G + 1 := by
  set d := maxComponentDiam G
  have hall : ∀ k ≥ d, ∀ w : V, (runRounds .E G k false).parent w = compMin G w := by
    intro k hk w
    have hreach : G.Reachable (compMin G w) w := (compMin_reachable G w).symm
    have hmin : ∀ x, G.Reachable (compMin G w) x → compMin G w ≤ x := fun x hx ↦
      compMin_le_of_reachable G ((compMin_reachable G w).trans hx)
    have hd : G.dist (compMin G w) w ≤ k :=
      (dist_le_maxComponentDiam G (compMin G w) w).trans hk
    exact parent_E_eq_min_of_dist_le G hmin k w hreach hd
  have heq : (runRounds .E G (d + 1) false).parent = (runRounds .E G d false).parent := by
    funext w
    rw [hall (d + 1) (Nat.le_succ d) w, hall d le_rfl w]
  exact totalRounds_le_of_eq .E G false heq

/-- **Theorem 8 (`\label{e_diameter}`, connected form)**: on a finite connected graph `G`,
algorithm `E` terminates in at most `G.diam + 1` rounds. -/
theorem e_diameter_connected [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) :
    totalRounds .E G ≤ G.diam + 1 := by
  rw [← maxComponentDiam_eq_diam hconn]
  exact e_diameter G

end AlgorithmE

/-! ### Lemma 9: Color Invariants of Algorithm `A` -/

section LemmaAColor

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- State just after `connect` (and just before `shortcut`) in round `k` of algorithm `A`
(with loops retained for analysis). -/
def stateAfterConnectA (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : AlgState V :=
  let s := runRounds .A G k true
  ⟨connectStep .A s, s.edges⟩

/-- State just after `shortcut` (and just before `alter`) in round `k` of algorithm `A`
(with loops retained for analysis). -/
def stateAfterShortcutA (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : AlgState V :=
  let s := runRounds .A G k true
  ⟨shortcut (connectStep .A s), s.edges⟩

lemma stateAfterConnectA_parent (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (stateAfterConnectA G k).parent = connectStep .A (runRounds .A G k true) := by rfl

lemma stateAfterConnectA_edges (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (stateAfterConnectA G k).edges = (runRounds .A G k true).edges := by rfl

lemma stateAfterShortcutA_parent (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (stateAfterShortcutA G k).parent = shortcut (connectStep .A (runRounds .A G k true)) := by rfl

lemma stateAfterShortcutA_edges (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (stateAfterShortcutA G k).edges = (runRounds .A G k true).edges := by rfl

lemma runRounds_A_succ_parent (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (runRounds .A G (k + 1) true).parent = (stateAfterShortcutA G k).parent := by
  rw [runRounds_succ .A k true, roundStep_parent, shortcutStep_A, stateAfterShortcutA_parent]

lemma runRounds_A_succ_edges (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (runRounds .A G (k + 1) true).edges =
      alterEdgesKeepLoops (stateAfterShortcutA G k).parent (runRounds .A G k true).edges := by
  rw [runRounds_succ .A k true, roundStep_edges, alterStep_A]
  simp only [↓reduceIte, roundStep_parent, shortcutStep_A, stateAfterShortcutA_parent]

/-- In algorithm `A`, `connect` preserves the color of every vertex. -/
lemma isGreenAltering_connectStep_A_iff {s : AlgState V} (hp : IsMinLabeling s.parent) (v : V) :
    isGreenAltering ⟨connectStep .A s, s.edges⟩ v ↔ isGreenAltering s v := by
  simp only [isGreenAltering_iff]
  constructor
  · rintro (hr | he)
    · exact Or.inl (isRoot_before_of_isRoot_connectStep .A hp hr)
    · exact Or.inr he
  · rintro (hr | he)
    · by_cases hedg : ∃ e ∈ s.edges, v ∈ e
      · exact Or.inr hedg
      · left
        rw [isRoot_iff, connectStep_A]
        have hmsg : connectMsgs s.edges v = ∅ := by
          ext w
          simp only [mem_connectMsgs, Finset.notMem_empty, iff_false, not_and]
          intro _ he'
          exact hedg ⟨s(w, v), he', Sym2.mem_mk_right w v⟩
        rcases updateParents_mem s.parent (connectMsgs s.edges) v with h | h
        · exact h.trans (isRoot_iff.mp hr)
        · rw [hmsg] at h; exact (Finset.notMem_empty _ h).elim
    · exact Or.inr he

/-- In algorithm `A`, `connect` does not change the parent of any red vertex. -/
lemma connectStep_A_eq_of_not_isGreen {s : AlgState V} {v : V}
    (hred : ¬ isGreenAltering s v) :
    connectStep .A s v = s.parent v := by
  rw [connectStep_A]
  rcases updateParents_mem s.parent (connectMsgs s.edges) v with h | h
  · exact h
  · rcases mem_connectMsgs.mp h with ⟨_, he⟩
    exact (hred (isGreenAltering_iff.mpr (Or.inr ⟨s(_, v), he, Sym2.mem_mk_right _ v⟩))).elim

omit [Fintype V] in
/-- `shortcut` preserves the color of every vertex in any altering algorithm. -/
private lemma isGreenAltering_shortcut_iff {s : AlgState V} (hp : IsMinLabeling s.parent) (v : V) :
    isGreenAltering ⟨shortcut s.parent, s.edges⟩ v ↔ isGreenAltering s v := by
  simp only [isGreenAltering_iff, isRoot_iff, shortcut_eq]
  have hroot : s.parent (s.parent v) = v ↔ s.parent v = v :=
    ⟨fun h ↦ le_antisymm (hp.le v) (le_trans (le_of_eq h.symm) (hp.le (s.parent v))),
      fun h ↦ by rw [h, h]⟩
  rw [hroot]

lemma isGreenAltering_stateAfterConnectA_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (v : V) :
    isGreenAltering (stateAfterConnectA G k) v ↔ isGreenAltering (runRounds .A G k true) v :=
  isGreenAltering_connectStep_A_iff (isMinLabeling_runRounds .A G k true) v

lemma isGreenAltering_stateAfterShortcutA_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (v : V) :
    isGreenAltering (stateAfterShortcutA G k) v ↔ isGreenAltering (runRounds .A G k true) v := by
  have hp1 : IsMinLabeling (stateAfterConnectA G k).parent :=
    isMinLabeling_connectStep .A (isMinLabeling_runRounds .A G k true)
  exact (isGreenAltering_shortcut_iff hp1 v).trans (isGreenAltering_stateAfterConnectA_iff G k v)

/-- Core inductive invariant of Lemma 9: at the start of round `k` of algorithm
`A` (with loops retained), every green vertex has a green parent and every red vertex has a green
grandparent. -/
lemma A_color_invariant (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (∀ v, isGreenAltering (runRounds .A G k true) v →
      isGreenAltering (runRounds .A G k true) ((runRounds .A G k true).parent v)) ∧
    (∀ v, ¬ isGreenAltering (runRounds .A G k true) v →
      isGreenAltering (runRounds .A G k true)
        ((runRounds .A G k true).parent ((runRounds .A G k true).parent v))) := by
  induction k with
  | zero =>
    constructor
    · intro v hv
      rw [runRounds_zero .A true] at hv ⊢
      rw [initState_parent]
      exact hv
    · intro v hred
      exfalso
      apply hred
      rw [isGreenAltering_iff]
      left
      rw [isRoot_iff, runRounds_zero .A true, initState_parent]
      rfl
  | succ k ih =>
    set s := runRounds .A G k true
    set s₁ := stateAfterConnectA G k
    set s₂ := stateAfterShortcutA G k
    set s₃ := runRounds .A G (k + 1) true
    have hc1 : ∀ v, isGreenAltering s₁ v ↔ isGreenAltering s v :=
      isGreenAltering_stateAfterConnectA_iff G k
    have hc2 : ∀ v, isGreenAltering s₂ v ↔ isGreenAltering s v :=
      isGreenAltering_stateAfterShortcutA_iff G k
    have hinv1_g : ∀ v, isGreenAltering s v → isGreenAltering s (s₁.parent v) := by
      intro v hv
      by_cases hchg : s₁.parent v = s.parent v
      · rw [hchg]; exact ih.1 v hv
      · have hg := connect_green .A hchg rfl
        dsimp only [s₁, s]
        rw [stateAfterConnectA_parent]
        simpa only [isGreen_iff, usesAlter_A, ↓reduceIte] using hg
    have hinv1_r : ∀ v, ¬ isGreenAltering s v → isGreenAltering s (s₁.parent (s₁.parent v)) := by
      intro v hred
      have hsame : s₁.parent v = s.parent v := connectStep_A_eq_of_not_isGreen hred
      rw [hsame]
      by_cases hchg : s₁.parent (s.parent v) = s.parent (s.parent v)
      · rw [hchg]; exact ih.2 v hred
      · have hg := connect_green .A hchg rfl
        dsimp only [s₁, s]
        rw [stateAfterConnectA_parent]
        simpa only [isGreen_iff, usesAlter_A, ↓reduceIte] using hg
    -- Every vertex has a green parent just after `shortcut`.
    have hall_p2 : ∀ v, isGreenAltering s (s₂.parent v) := by
      intro v
      rw [stateAfterShortcutA_parent, shortcut_eq]
      by_cases hv : isGreenAltering s v
      · exact hinv1_g _ (hinv1_g v hv)
      · exact hinv1_r v hv
    -- Exact characterization of green vertices after `alter` (`keepLoops = true`).
    have hgreen3 : ∀ v, isGreenAltering s₃ v ↔
        isRoot s₂.parent v ∨ ∃ w, isGreenAltering s w ∧ s₂.parent w = v := by
      intro v
      rw [isGreenAltering_iff, runRounds_A_succ_parent, runRounds_A_succ_edges]
      constructor
      · rintro (hr | ⟨e, he, hve⟩)
        · exact Or.inl hr
        · rcases mem_alterEdgesKeepLoops.mp he with ⟨e', he', rfl⟩
          induction e' using Sym2.ind with
          | _ a b =>
            rw [Sym2.map_mk] at hve
            rcases Sym2.mem_iff.mp hve with rfl | rfl
            · exact Or.inr ⟨a, isGreenAltering_iff.mpr
                (Or.inr ⟨s(a, b), he', Sym2.mem_mk_left a b⟩), rfl⟩
            · exact Or.inr ⟨b, isGreenAltering_iff.mpr
                (Or.inr ⟨s(a, b), he', Sym2.mem_mk_right a b⟩), rfl⟩
      · rintro (hr | ⟨w, hw, rfl⟩)
        · exact Or.inl hr
        · rcases isGreenAltering_iff.mp hw with hrw | ⟨e', he', hwe⟩
          · by_cases hedg : ∃ e' ∈ s.edges, w ∈ e'
            · rcases hedg with ⟨e', he', hwe⟩
              right
              refine ⟨Sym2.map s₂.parent e', mem_alterEdgesKeepLoops.mpr ⟨e', he', rfl⟩,
                Sym2.mem_map.mpr ⟨w, hwe, rfl⟩⟩
            · left
              have hw2 : isRoot s₂.parent w := by
                have hgw2 : isGreenAltering s₂ w :=
                  (hc2 w).mpr (isGreenAltering_iff.mpr (Or.inl hrw))
                rcases isGreenAltering_iff.mp hgw2 with hr2 | hedg'
                · exact hr2
                · exact (hedg hedg').elim
              rwa [isRoot_iff.mp hw2]
          · right
            refine ⟨Sym2.map s₂.parent e', mem_alterEdgesKeepLoops.mpr ⟨e', he', rfl⟩,
              Sym2.mem_map.mpr ⟨w, hwe, rfl⟩⟩
    -- No red vertex becomes green during `alter`.
    have hno_r2g : ∀ v, isGreenAltering s₃ v → isGreenAltering s v := by
      intro v hv3
      rcases (hgreen3 v).mp hv3 with hr | ⟨w, _, rfl⟩
      · exact (hc2 v).mp (isGreenAltering_iff.mpr (Or.inl hr))
      · exact hall_p2 w
    constructor
    · intro v hv3
      rw [runRounds_A_succ_parent]
      have hv : isGreenAltering s v := hno_r2g v hv3
      exact (hgreen3 (s₂.parent v)).mpr (Or.inr ⟨v, hv, rfl⟩)
    · intro v _
      rw [runRounds_A_succ_parent]
      have hpv : isGreenAltering s (s₂.parent v) := hall_p2 v
      exact (hgreen3 (s₂.parent (s₂.parent v))).mpr (Or.inr ⟨s₂.parent v, hpv, rfl⟩)

/-- **Lemma 9**: In algorithm `A` (with loops retained for analysis),
(i) each green vertex is a root or has a green parent (at the start of each round, after `connect`,
and after `shortcut`);
(ii) each red vertex has a green grandparent at the start of each round and after `connect`, and
has a green parent just after `shortcut`; and
(iii) `shortcut` followed by `alter` turns a green vertex red if and only if it is a non-root with
no green children after `shortcut`, and never turns a red vertex green. -/
theorem A_color (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    -- (i) start of round, after connect, after shortcut
    (∀ v, isGreenAltering (runRounds .A G k true) v →
      isRoot (runRounds .A G k true).parent v ∨
        isGreenAltering (runRounds .A G k true) ((runRounds .A G k true).parent v)) ∧
    (∀ v, isGreenAltering (stateAfterConnectA G k) v →
      isRoot (stateAfterConnectA G k).parent v ∨
        isGreenAltering (stateAfterConnectA G k) ((stateAfterConnectA G k).parent v)) ∧
    -- (ii) red vertices: green grandparent at round start, green parent just after shortcut
    (∀ v, ¬ isGreenAltering (runRounds .A G k true) v →
      isGreenAltering (runRounds .A G k true)
        ((runRounds .A G k true).parent ((runRounds .A G k true).parent v))) ∧
    (∀ v, ¬ isGreenAltering (stateAfterShortcutA G k) v →
      isGreenAltering (stateAfterShortcutA G k) ((stateAfterShortcutA G k).parent v)) ∧
    -- (iii) shortcut + alter color transition
    (∀ v, ¬ isGreenAltering (stateAfterConnectA G k) v →
      ¬ isGreenAltering (runRounds .A G (k + 1) true) v) ∧
    (∀ v, isGreenAltering (stateAfterConnectA G k) v →
      (¬ isGreenAltering (runRounds .A G (k + 1) true) v ↔
        ¬ isRoot (stateAfterShortcutA G k).parent v ∧
          ∀ w, isGreenAltering (stateAfterShortcutA G k) w →
            ¬ isChildOf (stateAfterShortcutA G k).parent w v)) := by
  set s := runRounds .A G k true
  set s₁ := stateAfterConnectA G k
  set s₂ := stateAfterShortcutA G k
  set s₃ := runRounds .A G (k + 1) true
  have hinv := A_color_invariant G k
  have hc1 : ∀ v, isGreenAltering s₁ v ↔ isGreenAltering s v :=
    isGreenAltering_stateAfterConnectA_iff G k
  have hc2 : ∀ v, isGreenAltering s₂ v ↔ isGreenAltering s v :=
    isGreenAltering_stateAfterShortcutA_iff G k
  have hinv1_g : ∀ v, isGreenAltering s v → isGreenAltering s (s₁.parent v) := by
    intro v hv
    by_cases hchg : s₁.parent v = s.parent v
    · rw [hchg]; exact hinv.1 v hv
    · have hg := connect_green .A hchg rfl
      dsimp only [s₁, s]
      rw [stateAfterConnectA_parent]
      simpa only [isGreen_iff, usesAlter_A, ↓reduceIte] using hg
  have hinv1_r : ∀ v, ¬ isGreenAltering s v → isGreenAltering s (s₁.parent (s₁.parent v)) := by
    intro v hred
    have hsame : s₁.parent v = s.parent v := connectStep_A_eq_of_not_isGreen hred
    rw [hsame]
    by_cases hchg : s₁.parent (s.parent v) = s.parent (s.parent v)
    · rw [hchg]; exact hinv.2 v hred
    · have hg := connect_green .A hchg rfl
      dsimp only [s₁, s]
      rw [stateAfterConnectA_parent]
      simpa only [isGreen_iff, usesAlter_A, ↓reduceIte] using hg
  have hall_p2 : ∀ v, isGreenAltering s (s₂.parent v) := by
    intro v
    rw [stateAfterShortcutA_parent, shortcut_eq]
    by_cases hv : isGreenAltering s v
    · exact hinv1_g _ (hinv1_g v hv)
    · exact hinv1_r v hv
  have hgreen3 : ∀ v, isGreenAltering s₃ v ↔
      isRoot s₂.parent v ∨ ∃ w, isGreenAltering s w ∧ s₂.parent w = v := by
    intro v
    rw [isGreenAltering_iff, runRounds_A_succ_parent, runRounds_A_succ_edges]
    constructor
    · rintro (hr | ⟨e, he, hve⟩)
      · exact Or.inl hr
      · rcases mem_alterEdgesKeepLoops.mp he with ⟨e', he', rfl⟩
        induction e' using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk] at hve
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · exact Or.inr ⟨a, isGreenAltering_iff.mpr
              (Or.inr ⟨s(a, b), he', Sym2.mem_mk_left a b⟩), rfl⟩
          · exact Or.inr ⟨b, isGreenAltering_iff.mpr
              (Or.inr ⟨s(a, b), he', Sym2.mem_mk_right a b⟩), rfl⟩
    · rintro (hr | ⟨w, hw, rfl⟩)
      · exact Or.inl hr
      · rcases isGreenAltering_iff.mp hw with hrw | ⟨e', he', hwe⟩
        · by_cases hedg : ∃ e' ∈ s.edges, w ∈ e'
          · rcases hedg with ⟨e', he', hwe⟩
            right
            exact ⟨Sym2.map s₂.parent e', mem_alterEdgesKeepLoops.mpr ⟨e', he', rfl⟩,
              Sym2.mem_map.mpr ⟨w, hwe, rfl⟩⟩
          · left
            have hw2 : isRoot s₂.parent w := by
              rcases isGreenAltering_iff.mp
                  ((hc2 w).mpr (isGreenAltering_iff.mpr (Or.inl hrw))) with hr2 | hedg'
              · exact hr2
              · exact (hedg hedg').elim
            rwa [isRoot_iff.mp hw2]
        · right
          exact ⟨Sym2.map s₂.parent e', mem_alterEdgesKeepLoops.mpr ⟨e', he', rfl⟩,
            Sym2.mem_map.mpr ⟨w, hwe, rfl⟩⟩
  refine ⟨fun v hv ↦ Or.inr (hinv.1 v hv),
    fun v hv ↦ Or.inr ((hc1 _).mpr (hinv1_g v ((hc1 v).mp hv))),
    hinv.2,
    fun v _ ↦ (hc2 _).mpr (hall_p2 v),
    fun v hred1 hv3 ↦ ?_,
    fun v _ ↦ ?_⟩
  · have hv : isGreenAltering s v := by
      rcases (hgreen3 v).mp hv3 with hr | ⟨w, _, rfl⟩
      · exact (hc2 v).mp (isGreenAltering_iff.mpr (Or.inl hr))
      · exact hall_p2 w
    exact hred1 ((hc1 v).mpr hv)
  · rw [hgreen3 v]
    push Not
    constructor
    · rintro ⟨hnr, hno⟩
      refine ⟨hnr, fun w hw hchild ↦ hno w ((hc2 w).mp hw) (isChildOf_iff.mp hchild).2⟩
    · rintro ⟨hnr, hno⟩
      refine ⟨hnr, fun w hw hpw ↦ ?_⟩
      have hne : w ≠ v := by
        rintro rfl
        exact hnr (isRoot_iff.mpr hpw)
      exact hno w ((hc2 w).mpr hw) (isChildOf_iff.mpr ⟨hne, hpw⟩)

/-- Corollary of Lemma 9 for vertices with no green children *before*
`shortcut`: any green non-root in `stateAfterConnectA G k` with no green children turns red after
the round's `shortcut` and `alter`. -/
lemma A_color_turns_red_of_no_green_child_before_shortcut (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) {v : V} (hg : isGreenAltering (stateAfterConnectA G k) v)
    (hnr : ¬ isRoot (stateAfterConnectA G k).parent v)
    (hno : ∀ w, isGreenAltering (stateAfterConnectA G k) w →
      ¬ isChildOf (stateAfterConnectA G k).parent w v) :
    ¬ isGreenAltering (runRounds .A G (k + 1) true) v := by
  have hp1 : IsMinLabeling (stateAfterConnectA G k).parent :=
    isMinLabeling_connectStep .A (isMinLabeling_runRounds .A G k true)
  have hcol := A_color G k
  rw [hcol.2.2.2.2.2 v hg]
  have hnr2 : ¬ isRoot (stateAfterShortcutA G k).parent v := by
    rw [stateAfterShortcutA_parent]
    intro hr
    have hr' : isRoot (shortcutStep .A (stateAfterConnectA G k).parent) v := by
      simpa only [shortcutStep_A, stateAfterConnectA_parent] using hr
    exact hnr ((isRoot_shortcutStep_iff .A hp1 v).mp hr')
  refine ⟨hnr2, fun w hw hchild ↦ ?_⟩
  have hpw2 : (stateAfterShortcutA G k).parent w = v := (isChildOf_iff.mp hchild).2
  rw [stateAfterShortcutA_parent, shortcut_eq] at hpw2
  change (stateAfterConnectA G k).parent ((stateAfterConnectA G k).parent w) = v at hpw2
  have hw1 : isGreenAltering (stateAfterConnectA G k) w :=
    (isGreenAltering_stateAfterConnectA_iff G k w).mpr
      ((isGreenAltering_stateAfterShortcutA_iff G k w).mp hw)
  have hpw1_green : isGreenAltering (stateAfterConnectA G k)
      ((stateAfterConnectA G k).parent w) := by
    rcases hcol.2.1 w hw1 with hrw | hgp
    · rwa [isRoot_iff.mp hrw]
    · exact hgp
  have hne : (stateAfterConnectA G k).parent w ≠ v := by
    intro heq
    rw [heq] at hpw2
    exact hnr (isRoot_iff.mpr hpw2)
  exact hno ((stateAfterConnectA G k).parent w) hpw1_green (isChildOf_iff.mpr ⟨hne, hpw2⟩)

/-- Every vertex that is green after round `k + 1` of `A` (with loops retained) has a preimage `w`
that was green after round `k` with `p_{k+1}(w) = v`. -/
lemma exists_green_preimage_A (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {v : V}
    (hv : isGreenAltering (runRounds .A G (k + 1) true) v) :
    ∃ w : V, isGreenAltering (runRounds .A G k true) w ∧
      (runRounds .A G (k + 1) true).parent w = v := by
  have hcol := A_color G k
  have hv1 : isGreenAltering (stateAfterConnectA G k) v := by
    by_contra hred
    exact hcol.2.2.2.2.1 v hred hv
  by_cases hr : isRoot (stateAfterShortcutA G k).parent v
  · refine ⟨v, (isGreenAltering_stateAfterConnectA_iff G k v).mp hv1, ?_⟩
    rw [runRounds_A_succ_parent]
    exact isRoot_iff.mp hr
  · have hnotred : ¬ ¬ isGreenAltering (runRounds .A G (k + 1) true) v := not_not.mpr hv
    rw [hcol.2.2.2.2.2 v hv1] at hnotred
    push Not at hnotred
    obtain ⟨w, hw2, hchild⟩ := hnotred hr
    refine ⟨w, (isGreenAltering_stateAfterShortcutA_iff G k w).mp hw2, ?_⟩
    rw [runRounds_A_succ_parent]
    exact (isChildOf_iff.mp hchild).2

end LemmaAColor

/-! ### Lemma 10 (`A_edge_reduce`): Edge-Path API, Literal-Typo Disproof, and Repaired Proof -/

section LemmaAEdgeReduce

/-- A path of exactly `k` edges in `E` connecting `u` and `v`. -/
inductive EdgePath {V : Type*} (E : Finset (Sym2 V)) : ℕ → V → V → Prop where
  | nil (v : V) : EdgePath E 0 v v
  | cons {k : ℕ} {u w v : V} (he : s(u, w) ∈ E) (rest : EdgePath E k w v) :
      EdgePath E (k + 1) u v

/-- `u` and `v` are connected by a path of at most `d` edges in `E`. -/
def HasEdgePathLe {V : Type*} (E : Finset (Sym2 V)) (d : ℕ) (u v : V) : Prop :=
  ∃ k ≤ d, EdgePath E k u v

lemma hasEdgePathLe_iff {V : Type*} (E : Finset (Sym2 V)) (d : ℕ) (u v : V) :
    HasEdgePathLe E d u v ↔ ∃ k ≤ d, EdgePath E k u v :=
  Iff.rfl

lemma edgePath_of_walk {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (p : G.Walk u v) :
    EdgePath G.edgeFinset p.length u v := by
  induction p with
  | nil => exact .nil _
  | cons hadj _ ih => exact .cons (SimpleGraph.mem_edgeFinset.mpr hadj) ih

lemma hasEdgePathLe_edgeFinset_of_dist {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {d : ℕ} (hreach : G.Reachable u v) (hd : G.dist u v ≤ d) :
    HasEdgePathLe G.edgeFinset d u v := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  exact ⟨p.length, hp.le.trans hd, edgePath_of_walk p⟩

lemma edgePath_snoc_of_ne {V : Type*} {E : Finset (Sym2 V)} {k : ℕ} {w u : V}
    (hp : EdgePath E k w u) (hne : w ≠ u) :
    ∃ k' < k, ∃ x : V, EdgePath E k' w x ∧ s(x, u) ∈ E := by
  induction hp with
  | nil v => exact (hne rfl).elim
  | @cons m a b c he rest ih =>
    by_cases hbc : b = c
    · subst hbc
      exact ⟨0, Nat.zero_lt_succ m, a, .nil a, he⟩
    · obtain ⟨k', hk', x, hpath, hlast⟩ := ih hbc
      exact ⟨k' + 1, Nat.succ_lt_succ hk', x, .cons he hpath, hlast⟩

lemma edgePath_map_alterEdgesKeepLoops {V : Type*} [DecidableEq V] {E : Finset (Sym2 V)}
    (p : V → V) {k : ℕ} {u v : V} (hp : EdgePath E k u v) :
    EdgePath (alterEdgesKeepLoops p E) k (p u) (p v) := by
  induction hp with
  | nil v => exact .nil (p v)
  | @cons m a b c he _ ih =>
    refine .cons ?_ ih
    exact mem_alterEdgesKeepLoops.mpr ⟨s(a, b), he, Sym2.map_mk p a b⟩

/-! #### Disproof of the literal `d - i` round-count typo in Lemma 10 (`main.tex:566`) -/

/-- Decidable adjacency of the 5-vertex path graph `0 - 1 - 2 - 3 - 4`. -/
@[expose] def path5Adj (u v : Fin 5) : Bool :=
  (u.val + 1 == v.val) || (v.val + 1 == u.val)

/-- The 5-vertex path graph `P_5 = 0 - 1 - 2 - 3 - 4` (`d = 4`, minimum vertex `0`). -/
@[expose] def path5Graph : SimpleGraph (Fin 5) where
  Adj u v := path5Adj u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

instance instDecidableRelPath5Graph : DecidableRel path5Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (path5Adj u v = true))

/-- `path5Graph` is connected of diameter `4` with minimum vertex `0`. -/
theorem path5Graph_valid :
    path5Graph.Connected ∧ path5Graph.diam = 4 ∧ ∀ v : Fin 5, (0 : Fin 5) ≤ v := by
  have hconn : path5Graph.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ w : Fin 5, path5Graph.Reachable 0 w := by
      intro w
      fin_cases w
      · exact .refl 0
      · exact SimpleGraph.Adj.reachable (by decide : path5Graph.Adj 0 1)
      · exact (SimpleGraph.Adj.reachable (by decide : path5Graph.Adj 0 1)).trans
          (SimpleGraph.Adj.reachable (by decide : path5Graph.Adj 1 2))
      · exact ((SimpleGraph.Adj.reachable (by decide : path5Graph.Adj 0 1)).trans
          (SimpleGraph.Adj.reachable (by decide : path5Graph.Adj 1 2))).trans
          (SimpleGraph.Adj.reachable (by decide : path5Graph.Adj 2 3))
      · exact (((SimpleGraph.Adj.reachable (by decide : path5Graph.Adj 0 1)).trans
          (SimpleGraph.Adj.reachable (by decide : path5Graph.Adj 1 2))).trans
          (SimpleGraph.Adj.reachable (by decide : path5Graph.Adj 2 3))).trans
          (SimpleGraph.Adj.reachable (by decide : path5Graph.Adj 3 4))
    exact (h0 u).symm.trans (h0 v)
  have hdist_le : ∀ u v : Fin 5, path5Graph.dist u v ≤ 4 := by
    have hadj_step : ∀ i : Fin 4, path5Graph.Adj i.castSucc i.succ := by decide
    have hwalk : ∀ a b : Fin 5, a.val ≤ b.val →
        ∃ w : path5Graph.Walk a b, w.length = b.val - a.val := by
      intro a b hab
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
      induction k generalizing b with
      | zero =>
        have hba : a = b := Fin.ext (by omega)
        subst hba
        exact ⟨.nil, by simp⟩
      | succ k ih =>
        have hb0 : 0 < b.val := by omega
        let b' : Fin 5 := ⟨b.val - 1, by omega⟩
        obtain ⟨w', hw'⟩ := ih b' (by dsimp [b']; omega) (by dsimp [b']; omega)
        have hstep : path5Graph.Adj b' b := by
          change path5Adj b' b = true
          simp [path5Adj, b']; omega
        exact ⟨w'.concat hstep, by rw [SimpleGraph.Walk.length_concat, hw']; dsimp [b']; omega⟩
    intro u v
    by_cases huv : u.val ≤ v.val
    · obtain ⟨w, hw⟩ := hwalk u v huv
      have hle := SimpleGraph.dist_le w
      omega
    · obtain ⟨w, hw⟩ := hwalk v u (by omega)
      rw [SimpleGraph.dist_comm]
      have hle := SimpleGraph.dist_le w
      omega
  have hdist_04 : path5Graph.dist (0 : Fin 5) (4 : Fin 5) = 4 := by
    apply le_antisymm (hdist_le 0 4)
    obtain ⟨w, hw⟩ := (hconn 0 4).exists_walk_length_eq_dist
    rw [← hw]
    have hstep_diff : ∀ {a b : Fin 5}, path5Graph.Adj a b → b.val ≤ a.val + 1 := by
      intro a b h; revert a b h; decide
    have hwalk_bound : ∀ {a b : Fin 5} (p : path5Graph.Walk a b), b.val ≤ a.val + p.length := by
      intro a b p
      induction p with
      | nil => simp
      | cons hadj _ ih =>
        have h1 := hstep_diff hadj
        simp only [SimpleGraph.Walk.length_cons]
        omega
    have hb := hwalk_bound w
    change 4 ≤ 0 + w.length at hb
    omega
  have hdiam : path5Graph.diam = 4 := by
    apply le_antisymm
    · obtain ⟨a, b, hab⟩ := path5Graph.exists_dist_eq_diam
      rw [← hab]
      exact hdist_le a b
    · rw [← maxComponentDiam_eq_diam hconn, ← hdist_04]
      exact dist_le_maxComponentDiam path5Graph 0 4
  exact ⟨hconn, hdiam, fun _ ↦ Fin.zero_le _⟩

/-- Disproof of the literal wording of Lemma 10 (`\label{A_edge_reduce}`, `main.tex:566`), which
reads "After `d - i` rounds of algorithm `A`, each green vertex has a path of at most `d - i`
current edges connecting it with `u`": on `P_5` (`d = 4`) with `i = 3`, after `d - i = 1` round of
`A` (with loops retained), vertex `2` is green yet has no path of at most `1` current edge to `0`.
-/
theorem A_edge_reduce_literal_false :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [NeZero n],
        G.Connected →
        ∀ i : ℕ, i ≤ G.diam →
        ∀ v : Fin n,
          isGreenAltering (runRounds .A G (G.diam - i) true) v →
          HasEdgePathLe (runRounds .A G (G.diam - i) true).edges (G.diam - i) v 0) := by
  intro hall
  rcases path5Graph_valid with ⟨hconn, hdiam, _⟩
  have hconn_step : ∀ v : Fin 5,
      connectStep .A (initState path5Graph) v = ⟨v.val - 1, by omega⟩ := by
    intro v
    apply le_antisymm
    · rw [connectStep_A, initState_parent, initState_edges]
      fin_cases v
      · exact updateParents_le_self _ _ _
      · exact updateParents_le_of_mem _ _ (mem_connectMsgs.mpr
          ⟨by decide, SimpleGraph.mem_edgeFinset.mpr (by decide : path5Graph.Adj 0 1)⟩)
      · exact updateParents_le_of_mem _ _ (mem_connectMsgs.mpr
          ⟨by decide, SimpleGraph.mem_edgeFinset.mpr (by decide : path5Graph.Adj 1 2)⟩)
      · exact updateParents_le_of_mem _ _ (mem_connectMsgs.mpr
          ⟨by decide, SimpleGraph.mem_edgeFinset.mpr (by decide : path5Graph.Adj 2 3)⟩)
      · exact updateParents_le_of_mem _ _ (mem_connectMsgs.mpr
          ⟨by decide, SimpleGraph.mem_edgeFinset.mpr (by decide : path5Graph.Adj 3 4)⟩)
    · rw [connectStep_A, initState_parent, initState_edges, le_updateParents_iff]
      refine ⟨by simp [Fin.le_def], fun w hw ↦ ?_⟩
      rcases mem_connectMsgs.mp hw with ⟨hle, he⟩
      have hadj : path5Graph.Adj w v := SimpleGraph.mem_edgeFinset.mp he
      fin_cases v <;> fin_cases w <;> simp_all [path5Graph, path5Adj]
  have hp1 : ∀ v : Fin 5,
      (runRounds .A path5Graph 1 true).parent v = ⟨v.val - 2, by omega⟩ := by
    intro v
    rw [runRounds_succ .A 0 true, runRounds_zero .A true, roundStep_parent, shortcutStep_A,
      shortcut_eq, hconn_step v, hconn_step]
    ext
    dsimp only
    omega
  have hgreen2 : isGreenAltering (runRounds .A path5Graph 1 true) 2 := by
    rw [isGreenAltering_iff]
    right
    refine ⟨s(1, 2), ?_, Sym2.mem_mk_right 1 2⟩
    rw [runRounds_succ .A 0 true, runRounds_zero .A true, roundStep_edges, alterStep_A]
    simp only [↓reduceIte, initState_edges, mem_alterEdgesKeepLoops]
    refine ⟨s(3, 4), SimpleGraph.mem_edgeFinset.mpr (by decide : path5Graph.Adj 3 4), ?_⟩
    have h3 : (roundStep .A true (initState path5Graph)).parent 3 = 1 := by
      have := hp1 3; rwa [runRounds_succ .A 0 true, runRounds_zero .A true] at this
    have h4 : (roundStep .A true (initState path5Graph)).parent 4 = 2 := by
      have := hp1 4; rwa [runRounds_succ .A 0 true, runRounds_zero .A true] at this
    rw [Sym2.map_mk, h3, h4]
  have hpath := hall 5 path5Graph hconn 3 (by omega) 2 (by rw [hdiam]; exact hgreen2)
  rw [hdiam] at hpath
  rcases hpath with ⟨k, hk, hedg⟩
  cases hedg with
  | @cons m _ w _ he rest =>
    have hm0 : m = 0 := by omega
    subst hm0
    cases rest with
    | nil =>
      rw [runRounds_succ .A 0 true, runRounds_zero .A true, roundStep_edges, alterStep_A] at he
      simp only [↓reduceIte, initState_edges, mem_alterEdgesKeepLoops] at he
      rcases he with ⟨e', he', hmap⟩
      induction e' using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk] at hmap
        have hadj : path5Graph.Adj a b := SimpleGraph.mem_edgeFinset.mp he'
        have hpa : (roundStep .A true (initState path5Graph)).parent a = ⟨a.val - 2, by omega⟩ := by
          have := hp1 a; rwa [runRounds_succ .A 0 true, runRounds_zero .A true] at this
        have hpb : (roundStep .A true (initState path5Graph)).parent b = ⟨b.val - 2, by omega⟩ := by
          have := hp1 b; rwa [runRounds_succ .A 0 true, runRounds_zero .A true] at this
        rw [hpa, hpb] at hmap
        fin_cases a <;> fin_cases b <;> simp_all [path5Graph, path5Adj]

/-! #### Repaired Lemma 10 and Theorem 11 -/

/-- **Repaired Lemma 10**: let `u` be the minimum vertex of a connected
component of `G` and `d` an upper bound on distances from `u` in that component. After `i ≤ d`
rounds of algorithm `A` (with loops retained), every green vertex in `u`'s component has a path of
at most `d - i` current edges connecting it with `u`. -/
theorem A_edge_reduce {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u : V} (hu : ∀ x, G.Reachable u x → u ≤ x)
    {d : ℕ} (hd : ∀ x, G.Reachable u x → G.dist u x ≤ d) :
    ∀ i : ℕ, i ≤ d → ∀ v : V, G.Reachable u v →
      isGreenAltering (runRounds .A G i true) v →
      HasEdgePathLe (runRounds .A G i true).edges (d - i) v u := by
  intro i
  induction i with
  | zero =>
    intro _ v hreach _
    rw [Nat.sub_zero, runRounds_zero .A true, initState_edges]
    exact hasEdgePathLe_edgeFinset_of_dist hreach.symm
      (by rw [SimpleGraph.dist_comm]; exact hd v hreach)
  | succ i ih =>
    intro hi v hreach hv
    by_cases hvu : v = u
    · subst v
      exact ⟨0, Nat.zero_le _, .nil u⟩
    · obtain ⟨w, hgw, hpw⟩ := exists_green_preimage_A G i hv
      have hreach_w : G.Reachable u w := by
        have hpw_r := (preservesComponents_runRounds .A G (i + 1) true).parent_reachable w
        rw [hpw] at hpw_r
        exact hreach.trans hpw_r.symm
      have hwu : w ≠ u := by
        intro hwu'
        subst w
        have hcu : compMin G u = u := compMin_eq_of_isMin G hu
        have hpu : (runRounds .A G (i + 1) true).parent u = u := by
          simpa only [hcu] using parent_runRounds_compMin .A G (i + 1) true u
        exact hvu (hpw.symm.trans hpu)
      obtain ⟨L, hL, hpath⟩ := ih (by omega) w hreach_w hgw
      obtain ⟨L', hL'_lt, x, hprefix, hlast⟩ := edgePath_snoc_of_ne hpath hwu
      have hmap_path : EdgePath (runRounds .A G (i + 1) true).edges L'
          ((runRounds .A G (i + 1) true).parent w)
          ((runRounds .A G (i + 1) true).parent x) := by
        rw [runRounds_A_succ_edges, runRounds_A_succ_parent]
        exact edgePath_map_alterEdgesKeepLoops _ hprefix
      have hreach_x : G.Reachable u x :=
        ((preservesComponents_runRounds .A G i true).edge_reachable hlast).symm
      have hcx : connectStep .A (runRounds .A G i true) x = u := by
        apply le_antisymm
        · rw [connectStep_A]
          exact updateParents_le_of_mem _ _ (mem_connectMsgs.mpr ⟨hu x hreach_x, by
            rwa [Sym2.eq_swap]⟩)
        · have hcu : compMin G x = u :=
            (compMin_eq_of_reachable G hreach_x.symm).trans (compMin_eq_of_isMin G hu)
          simpa only [hcu] using compMin_le_connectStep .A G i true x
      have hcu_step : connectStep .A (runRounds .A G i true) u = u := by
        have hcu : compMin G u = u := compMin_eq_of_isMin G hu
        simpa only [hcu] using connectStep_compMin .A G i true u
      have hpx : (runRounds .A G (i + 1) true).parent x = u := by
        rw [runRounds_A_succ_parent, stateAfterShortcutA_parent, shortcut_eq, hcx, hcu_step]
      rw [hpw, hpx] at hmap_path
      exact ⟨L', by omega, hmap_path⟩

/-- **Theorem 11**: on any finite simple graph `G`, algorithm `A` terminates
in at most `maxComponentDiam G + 2` rounds (`O(d)` steps). -/
theorem A_diameter {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalRounds .A G ≤ maxComponentDiam G + 2 := by
  set d := maxComponentDiam G
  -- After `d` rounds (`keepLoops = true`), the only green vertex in each component is `compMin`.
  have honly_green : ∀ x : V, isGreenAltering (runRounds .A G d true) x → x = compMin G x := by
    intro x hgx
    set u := compMin G x
    have hreach_ux : G.Reachable u x := (compMin_reachable G x).symm
    have hmin_u : ∀ y, G.Reachable u y → u ≤ y := fun y hy ↦
      compMin_le_of_reachable G ((compMin_reachable G x).trans hy)
    have hd_u : ∀ y, G.Reachable u y → G.dist u y ≤ d := fun y _ ↦
      dist_le_maxComponentDiam G u y
    obtain ⟨L, hL, hpath⟩ := A_edge_reduce G hmin_u hd_u d le_rfl x hreach_ux hgx
    have hL0 : L = 0 := by omega
    subst hL0
    have heq0 : ∀ {E : Finset (Sym2 V)} {a b : V}, EdgePath E 0 a b → a = b := fun h ↦ by
      cases h; rfl
    exact heq0 hpath
  -- After `d + 1` rounds, every vertex has parent `compMin G w`.
  have hall_d1 : ∀ w : V, (runRounds .A G (d + 1) true).parent w = compMin G w := by
    intro w
    set s := runRounds .A G d true
    set u := compMin G w
    have hgrand : s.parent (s.parent w) = u := by
      have hg_grand : isGreenAltering s (s.parent (s.parent w)) := by
        by_cases hgw : isGreenAltering s w
        · exact (A_color_invariant G d).1 _ ((A_color_invariant G d).1 w hgw)
        · exact (A_color_invariant G d).2 w hgw
      have hreach_g : G.Reachable w (s.parent (s.parent w)) :=
        ((preservesComponents_runRounds .A G d true).parent_reachable w).trans
          ((preservesComponents_runRounds .A G d true).parent_reachable (s.parent w))
      rw [honly_green _ hg_grand, ← compMin_eq_of_reachable G hreach_g]
    set p₁ := connectStep .A s
    have hcp1_pw : p₁ (s.parent w) = u := by
      apply le_antisymm
      · exact (connectStep_le .A s (s.parent w)).trans hgrand.le
      · have hreach_pw : G.Reachable w (s.parent w) :=
          (preservesComponents_runRounds .A G d true).parent_reachable w
        dsimp only [u]
        rw [compMin_eq_of_reachable G hreach_pw]
        exact compMin_le_connectStep .A G d true (s.parent w)
    have hcp1_u : p₁ u = u := connectStep_compMin .A G d true w
    rw [runRounds_A_succ_parent, stateAfterShortcutA_parent, shortcut_eq]
    change p₁ (p₁ w) = u
    by_cases hchg : p₁ w = s.parent w
    · rw [hchg, hcp1_pw]
    · have hg_p1 : isGreenAltering s (p₁ w) := by
        have hg := connect_green .A hchg rfl
        simpa only [isGreen_iff, usesAlter_A, ↓reduceIte] using hg
      have hcomp_p1 : compMin G (p₁ w) = compMin G w := by
        dsimp only [p₁] at hchg ⊢
        rw [connectStep_A] at hchg ⊢
        rcases updateParents_mem s.parent (connectMsgs s.edges) w with h | h
        · exact (hchg h).elim
        · rcases mem_connectMsgs.mp h with ⟨_, he⟩
          exact compMin_eq_of_reachable G
            ((preservesComponents_runRounds .A G d true).edge_reachable he)
      have hp1_eq : p₁ w = u := by
        rw [honly_green _ hg_p1, hcomp_p1]
      rw [hp1_eq, hcp1_u]
  -- At round `d + 2`, every vertex still has parent `compMin G w`.
  have heq : (runRounds .A G (d + 2) true).parent = (runRounds .A G (d + 1) true).parent := by
    funext w
    rw [hall_d1 w]
    apply le_antisymm
    · exact ((parent_monotone .A G true w).1 (Nat.le_succ (d + 1))).trans (hall_d1 w).le
    · exact compMin_le_parent_runRounds .A G (d + 2) true w
  exact totalRounds_le_of_eq .A G true heq

/-- **Theorem 11 (`\label{A_diameter}`, connected form)**: on a finite connected graph `G`,
algorithm `A` terminates in at most `G.diam + 2` rounds. -/
theorem A_diameter_connected {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    totalRounds .A G ≤ G.diam + 2 := by
  rw [← maxComponentDiam_eq_diam hconn]
  exact A_diameter G

end LemmaAEdgeReduce

end

end Papers.arxiv_1812_06177
