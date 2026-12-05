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

public import Papers.arxiv_1812_06177.LogarithmicRBasic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Height-3 Multi-Round Potential Lemma for Algorithms `R` and `RA`

This module formalizes the single-active-tree transition helpers and Lemma 27
of S. Cliff Liu and Robert E. Tarjan, *Simple Concurrent Labeling Algorithms for Connected
Components* (`arXiv:1812.06177`).

Because Theorem 2 is false (refuted in `Algorithms.lean`), Lemma 27 and all
helper lemmas are proved directly and unconditionally for **both** `Algo.R` and `Algo.RA`.

## Main results

* `single_active_step`, `new_root_from_passive`: single-active-tree round-transition helpers.
* `height_3`: Lemma 27, proving `4 * Φ_j(T) ≥ 5 * Φ_k(T)` for active trees of
  height `3` in round `k ≥ 3` (`j = max 2 (k - 2)`), for both `R` and `RA`.
* `isPassiveTree_of_single_flat_constituent`: criterion forcing a single flat constituent to be
  passive in the next round.
-/

namespace Papers.arxiv_1812_06177

public section

variable {V : Type*} [Fintype V] [LinearOrder V]

/-! ### Shared Single-Active-Tree Round-Transition Helpers -/

section SingleActiveHelpers

/-- If `T` (root `r`) is active in round `k` and has a single active constituent root `r_i` in
round `i` (`2 ≤ i < k`) and a single active constituent root `r_next` in round `i + 1`, then:
(1) `r_i` is a constituent root of `r_next`,
(2) every passive constituent root of `T` in round `i + 1` was already passive in round `i`, and
(3) every passive constituent root `q` in round `i` either remains passive in round `i + 1` or
    merges into `r_next`. -/
lemma single_active_step {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {i k : ℕ} (hi : 2 ≤ i) (hik : i < k) {r r_i r_n : V}
    (hact_i : isActiveTree alg G i r_i) (hr_i_mem : r_i ∈ constituentRoots alg G i k r)
    (huniq_i : ∀ q ∈ constituentRoots alg G i k r, isActiveTree alg G i q → q = r_i)
    (hact_n : isActiveTree alg G (i + 1) r_n)
    (hr_n_mem : r_n ∈ constituentRoots alg G (i + 1) k r)
    (huniq_n : ∀ q ∈ constituentRoots alg G (i + 1) k r, isActiveTree alg G (i + 1) q → q = r_n) :
    (treeRoot (runRounds alg G (i + 1) true).parent r_i = r_n) ∧
    (∀ q ∈ constituentRoots alg G (i + 1) k r, q ≠ r_n →
      isPassiveTree alg G (i + 1) q ∧ q ∈ constituentRoots alg G i k r ∧
      q ≠ r_i ∧ isPassiveTree alg G i q) ∧
    (∀ q ∈ constituentRoots alg G i k r, q ≠ r_i →
      isPassiveTree alg G i q ∧
      (treeRoot (runRounds alg G (i + 1) true).parent q = r_n ∨
        (q ∈ constituentRoots alg G (i + 1) k r ∧ q ≠ r_n ∧ isPassiveTree alg G (i + 1) q))) := by
  have hp_i := isMinLabeling_runRounds alg G i true
  have hp_n := isMinLabeling_runRounds alg G (i + 1) true
  -- (1) `r_n` has an active constituent root in round `i`; by uniqueness it must be `r_i`.
  have h1 : treeRoot (runRounds alg G (i + 1) true).parent r_i = r_n := by
    obtain ⟨q, hq_mem, hq_act⟩ := const_tree hR G (by omega : 2 < i + 1) hact_n i hi (by omega)
    have hq_in_k : q ∈ constituentRoots alg G i k r := by
      refine mem_constituentRoots.mpr ⟨(mem_constituentRoots.mp hq_mem).1, ?_⟩
      rw [treeRoot_runRounds_mono_eq hR G (by omega : i + 1 ≤ k) q,
        (mem_constituentRoots.mp hq_mem).2, (mem_constituentRoots.mp hr_n_mem).2]
    have hq_eq : q = r_i := huniq_i q hq_in_k hq_act
    subst hq_eq
    exact (mem_constituentRoots.mp hq_mem).2
  -- Helper: any `q ∈ C_i` with `q ≠ r_i` is passive in round `i`.
  have hpass_i : ∀ q ∈ constituentRoots alg G i k r, q ≠ r_i → isPassiveTree alg G i q := by
    intro q hq hne
    by_contra hnp
    exact hne (huniq_i q hq (isActiveTree_iff.mpr ⟨(mem_constituentRoots.mp hq).1, hnp⟩))
  -- Helper: any `q ∈ C_{i+1}` with `q ≠ r_n` is passive in round `i + 1`.
  have hpass_n : ∀ q ∈ constituentRoots alg G (i + 1) k r, q ≠ r_n →
      isPassiveTree alg G (i + 1) q := by
    intro q hq hne
    by_contra hnp
    exact hne (huniq_n q hq (isActiveTree_iff.mpr ⟨(mem_constituentRoots.mp hq).1, hnp⟩))
  -- (2) Any passive `q ∈ C_{i+1}` (`q ≠ r_n`) was already passive in round `i` (`q ≠ r_i`).
  have h2 : ∀ q ∈ constituentRoots alg G (i + 1) k r, q ≠ r_n →
      isPassiveTree alg G (i + 1) q ∧ q ∈ constituentRoots alg G i k r ∧
      q ≠ r_i ∧ isPassiveTree alg G i q := by
    intro q hq hne
    have hpn : isPassiveTree alg G (i + 1) q := hpass_n q hq hne
    have hq_root_i : isRoot (runRounds alg G i true).parent q := by
      simpa only [Nat.add_sub_cancel] using (isPassiveTree_iff.mp hpn).2.2.1
    have hq_in_i : q ∈ constituentRoots alg G i k r :=
      mem_constituentRoots.mpr ⟨hq_root_i, (mem_constituentRoots.mp hq).2⟩
    have hq_ne_ri : q ≠ r_i := by
      intro hEq
      have hroot_q : treeRoot (runRounds alg G (i + 1) true).parent q = q :=
        treeRoot_of_isRoot hp_n (isRoot_iff.mp (isPassiveTree_iff.mp hpn).2.1)
      exact hne (hroot_q.symm.trans (hEq ▸ h1))
    exact ⟨hpn, hq_in_i, hq_ne_ri, hpass_i q hq_in_i hq_ne_ri⟩
  -- (3) Any `q ∈ C_i` (`q ≠ r_i`) either merges into `r_n` or stays passive in round `i + 1`.
  have h3 : ∀ q ∈ constituentRoots alg G i k r, q ≠ r_i →
      isPassiveTree alg G i q ∧
      (treeRoot (runRounds alg G (i + 1) true).parent q = r_n ∨
        (q ∈ constituentRoots alg G (i + 1) k r ∧ q ≠ r_n ∧ isPassiveTree alg G (i + 1) q)) := by
    intro q hq hne
    have hpi := hpass_i q hq hne
    refine ⟨hpi, ?_⟩
    set s := treeRoot (runRounds alg G (i + 1) true).parent q
    have hs_in : s ∈ constituentRoots alg G (i + 1) k r := by
      refine mem_constituentRoots.mpr ⟨isRoot_iff.mpr (isRoot_treeRoot hp_n q), ?_⟩
      rw [← treeRoot_runRounds_mono_eq hR G (by omega : i + 1 ≤ k) q]
      exact (mem_constituentRoots.mp hq).2
    by_cases hsn : s = r_n
    · exact Or.inl hsn
    · right
      have hps := hpass_n s hs_in hsn
      have hq_in_s : q ∈ treeVerts (runRounds alg G (i + 1) true).parent s := mem_treeVerts.mpr rfl
      have hq_in_si : q ∈ treeVerts (runRounds alg G i true).parent s := by
        simpa only [Nat.add_sub_cancel] using (isPassiveTree_iff.mp hps).2.2.2.1 ▸ hq_in_s
      have hqs : q = s := by
        have := mem_treeVerts.mp hq_in_si
        rwa [treeRoot_of_isRoot hp_i (isRoot_iff.mp (mem_constituentRoots.mp hq).1)] at this
      rw [hqs]
      exact ⟨hs_in, hsn, hps⟩
  exact ⟨h1, h2, h3⟩

/-- When `r_i` is the unique active constituent root of `T` in round `i` and `r_n ≠ r_i` is the
unique active constituent root of `T` in round `i + 1`, `r_n` is a passive constituent root in
round `i`, `r_n < r_i`, `connect` in round `i + 1` maps `r_i ↦ r_n` and fixes `r_n`, and there is
an edge in round `i` witnessing `r_i → r_n`. -/
lemma new_root_from_passive {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {i k : ℕ} (hi : 2 ≤ i) (hik : i < k) {r r_i r_n : V}
    (hact_i : isActiveTree alg G i r_i) (hr_i_mem : r_i ∈ constituentRoots alg G i k r)
    (huniq_i : ∀ q ∈ constituentRoots alg G i k r, isActiveTree alg G i q → q = r_i)
    (hact_n : isActiveTree alg G (i + 1) r_n)
    (hr_n_mem : r_n ∈ constituentRoots alg G (i + 1) k r)
    (huniq_n : ∀ q ∈ constituentRoots alg G (i + 1) k r, isActiveTree alg G (i + 1) q → q = r_n)
    (hne : r_n ≠ r_i) :
    r_n ∈ constituentRoots alg G i k r ∧
    isPassiveTree alg G i r_n ∧
    r_n < r_i ∧
    connectStep alg (runRounds alg G i true) r_i = r_n ∧
    connectStep alg (runRounds alg G i true) r_n = r_n := by
  have hp_i := isMinLabeling_runRounds alg G i true
  have hp_c := isMinLabeling_connectStep alg hp_i
  have hp_n := isMinLabeling_runRounds alg G (i + 1) true
  have hstep := single_active_step hR G hi hik hact_i hr_i_mem huniq_i hact_n hr_n_mem huniq_n
  -- `r_n` was already a root in round `i`, and since `r_n ≠ r_i`, `r_n` was passive in round `i`.
  have hr_n_c : connectStep alg (runRounds alg G i true) r_n = r_n := by
    have hr := (isActiveTree_iff.mp hact_n).1
    rw [runRounds_succ alg i true, roundStep_parent, shortcutStep_R_RA hR] at hr
    have hr' : isRoot (shortcutStep alg (connectStep alg (runRounds alg G i true))) r_n := by
      rwa [shortcutStep_R_RA hR]
    exact isRoot_iff.mp ((isRoot_shortcutStep_iff alg hp_c r_n).mp hr')
  have hr_n_i : isRoot (runRounds alg G i true).parent r_n :=
    isRoot_before_of_isRoot_connectStep alg hp_i (isRoot_iff.mpr hr_n_c)
  have hr_n_in_i : r_n ∈ constituentRoots alg G i k r :=
    mem_constituentRoots.mpr ⟨hr_n_i, (mem_constituentRoots.mp hr_n_mem).2⟩
  have hr_n_pass : isPassiveTree alg G i r_n := (hstep.2.2 r_n hr_n_in_i hne).1
  -- `r_i` became a non-root in round `i + 1`'s `connect`, so `z := p'_{i+1} r_i < r_i`.
  have hroot_ri_c : treeRoot (connectStep alg (runRounds alg G i true)) r_i = r_n := by
    have := hstep.1
    rwa [runRounds_succ alg i true, roundStep_parent, shortcutStep_R_RA hR,
      treeRoot_shortcut hp_c] at this
  have hri_lt : r_n < r_i := by
    have hle : r_n ≤ r_i := hroot_ri_c ▸ treeRoot_le hp_c r_i
    exact lt_of_le_of_ne hle hne
  -- Let `z := connectStep alg s_i r_i`, `q := treeRoot p_i z`.
  set z := connectStep alg (runRounds alg G i true) r_i
  set q := treeRoot (runRounds alg G i true).parent z
  have hz_lt : z < r_i := by
    apply hp_c.lt_of_ne
    intro hfix
    have hEq := hroot_ri_c
    rw [treeRoot_of_isRoot hp_c hfix] at hEq
    exact hne hEq.symm
  have hq_ne_ri : q ≠ r_i := by
    intro hEq
    have hle : r_i ≤ z := hEq ▸ treeRoot_le hp_i z
    exact not_lt_of_ge hle hz_lt
  have hq_in_i : q ∈ constituentRoots alg G i k r := by
    refine mem_constituentRoots.mpr ⟨isRoot_iff.mpr (isRoot_treeRoot hp_i z), ?_⟩
    rw [← treeRoot_runRounds_mono_eq hR G (by omega : i ≤ k) z,
      treeRoot_runRounds_mono_eq hR G (by omega : i + 1 ≤ k) z]
    have hz_n : treeRoot (runRounds alg G (i + 1) true).parent z = r_n := by
      rw [runRounds_succ alg i true, roundStep_parent, shortcutStep_R_RA hR,
        treeRoot_shortcut hp_c, treeRoot_parent hp_c r_i]
      exact hroot_ri_c
    rw [hz_n]
    exact (mem_constituentRoots.mp hr_n_mem).2
  have hq_pass : isPassiveTree alg G i q := (hstep.2.2 q hq_in_i hq_ne_ri).1
  -- Since `q` is passive (flat) and `r_i` linked to `z ∈ T_q`, `z` cannot be a leaf, so `z = q`.
  have hz_eq_q : z = q := by
    have hflat := (isPassiveTree_flat_and_connect hR G hq_pass).2.1
    have hchg : connectStep alg (runRounds alg G i true) r_i ≠
        (runRounds alg G i true).parent r_i := by
      rw [isRoot_iff.mp (isActiveTree_iff.mp hact_i).1]; exact hz_lt.ne
    have hnl := not_isLeaf_of_connectStep_change hR G i hchg rfl
    by_contra hzq
    have hnr_z : (runRounds alg G i true).parent z ≠ z := fun hr ↦
      hzq (treeRoot_of_isRoot hp_i hr).symm
    apply hnl
    rw [isLeaf_iff]
    refine ⟨hnr_z, fun w hw ↦ ?_⟩
    have hw_in : w ∈ treeVerts (runRounds alg G i true).parent q := by
      rw [mem_treeVerts, ← treeRoot_parent hp_i w, hw]
    have hdw_le := (treeDepth_le_treeHeight hw_in).trans hflat
    have hne_w : (runRounds alg G i true).parent w ≠ w := fun hr ↦
      hnr_z (by have : w = z := hr.symm.trans hw; rw [← this, hr])
    have hdw : treeDepth (runRounds alg G i true).parent w =
        treeDepth (runRounds alg G i true).parent z + 1 := by
      rw [treeDepth_of_ne hp_i hne_w, hw]
    have hdz_pos : 1 ≤ treeDepth (runRounds alg G i true).parent z := by
      by_contra h0
      have hd0 : treeDepth (runRounds alg G i true).parent z = 0 := by omega
      exact hnr_z ((treeDepth_eq_zero_iff hp_i).mp hd0)
    omega
  -- Could `q` link to anything in round `i + 1`?
  -- Not to another passive tree (`no_consecutive_passive`), and not to `T_i` (since `q = z < r_i`
  -- and `r_i ≤ v` for all `v ∈ T_i`); nor outside `C_i` since `treeRoot p_{i+1} q = r_n`.
  have hq_fix : connectStep alg (runRounds alg G i true) q = q := by
    by_contra hq_chg
    set w := connectStep alg (runRounds alg G i true) q
    have hw_lt_q : w < q := hp_c.lt_of_ne hq_chg
    set q' := treeRoot (runRounds alg G i true).parent w
    have hq'_in : q' ∈ constituentRoots alg G i k r := by
      refine mem_constituentRoots.mpr ⟨isRoot_iff.mpr (isRoot_treeRoot hp_i w), ?_⟩
      rw [← treeRoot_runRounds_mono_eq hR G (by omega : i ≤ k) w,
        treeRoot_runRounds_mono_eq hR G (by omega : i + 1 ≤ k) w]
      have hw_n : treeRoot (runRounds alg G (i + 1) true).parent w = r_n := by
        rw [runRounds_succ alg i true, roundStep_parent, shortcutStep_R_RA hR,
          treeRoot_shortcut hp_c, treeRoot_parent hp_c q, ← hz_eq_q, treeRoot_parent hp_c r_i]
        exact hroot_ri_c
      rw [hw_n]
      exact (mem_constituentRoots.mp hr_n_mem).2
    have hq'_ne_ri : q' ≠ r_i := by
      intro hEq
      have hle : r_i ≤ w := hEq ▸ treeRoot_le hp_i w
      exact not_lt_of_ge hle (hw_lt_q.trans (hz_eq_q ▸ hz_lt))
    have hq'_ne_q : q' ≠ q := by
      intro hEq
      have hle : q ≤ w := hEq ▸ treeRoot_le hp_i w
      exact not_lt_of_ge hle hw_lt_q
    have hq'_pass : isPassiveTree alg G i q' := (hstep.2.2 q' hq'_in hq'_ne_ri).1
    have hnl := (no_consecutive_passive hR G (by omega : 2 < i + 1) hq'_ne_q.symm
      (by simpa only [Nat.add_sub_cancel] using hq_pass)
      (by simpa only [Nat.add_sub_cancel] using hq'_pass)).2.1
    exact hnl (by simpa only [Nat.add_sub_cancel] using (mem_treeVerts.mpr rfl :
      w ∈ treeVerts (runRounds alg G i true).parent q'))
  have hq_eq_rn : q = r_n := by
    have hroot_q : treeRoot (connectStep alg (runRounds alg G i true)) q = q :=
      treeRoot_of_isRoot hp_c hq_fix
    conv_lhs at hroot_q => rw [← hz_eq_q]
    rw [treeRoot_parent hp_c r_i, hroot_ri_c] at hroot_q
    exact hroot_q.symm
  exact ⟨hr_n_in_i, hr_n_pass, hri_lt, hz_eq_q.trans hq_eq_rn, hr_n_c⟩

/-- Exact depth in `T'_{i+1}` (after `connect` in round `i + 1`) of a vertex `v ∈ T_i` under a
single-active-tree transition: equals `treeDepth p_i v` if `r_{i+1} = r_i`, and
`treeDepth p_i v + 1` if `r_{i+1} ≠ r_i`. -/
lemma treeDepth_connectStep_of_mem_active {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {i : ℕ} {r_i r_n : V}
    (hc_ri : connectStep alg (runRounds alg G i true) r_i = r_n)
    (hc_rn : connectStep alg (runRounds alg G i true) r_n = r_n)
    {v : V} (hv : v ∈ treeVerts (runRounds alg G i true).parent r_i) :
    treeDepth (connectStep alg (runRounds alg G i true)) v =
      treeDepth (runRounds alg G i true).parent v + (if r_n = r_i then 0 else 1) := by
  have hp_i := isMinLabeling_runRounds alg G i true
  have hp_c := isMinLabeling_connectStep alg hp_i
  have hgen : ∀ d (u : V), u ∈ treeVerts (runRounds alg G i true).parent r_i →
      treeDepth (runRounds alg G i true).parent u = d →
      treeDepth (connectStep alg (runRounds alg G i true)) u =
        d + (if r_n = r_i then 0 else 1) := by
    intro d
    induction d with
    | zero =>
      intro u hu hd0
      have hru : (runRounds alg G i true).parent u = u := (treeDepth_eq_zero_iff hp_i).mp hd0
      have hur : u = r_i := by rw [← mem_treeVerts.mp hu, treeRoot_of_isRoot hp_i hru]
      rw [hur]
      by_cases heq : r_n = r_i
      · simp only [heq, ↓reduceIte, add_zero]
        rw [heq] at hc_ri
        exact treeDepth_of_isRoot hc_ri
      · simp only [heq, ↓reduceIte, zero_add]
        have hne : connectStep alg (runRounds alg G i true) r_i ≠ r_i := by rw [hc_ri]; exact heq
        rw [treeDepth_of_ne hp_c hne, hc_ri, treeDepth_of_isRoot hc_rn]
    | succ d ih =>
      intro u hu hd
      have hnr : (runRounds alg G i true).parent u ≠ u := by
        intro hr; rw [treeDepth_of_isRoot hr] at hd; omega
      have hsame : connectStep alg (runRounds alg G i true) u =
          (runRounds alg G i true).parent u := connectStep_eq_of_not_root_R_RA hR _ hnr
      have hpu_in : (runRounds alg G i true).parent u ∈
          treeVerts (runRounds alg G i true).parent r_i := by
        rw [mem_treeVerts, treeRoot_parent hp_i u]; exact mem_treeVerts.mp hu
      have hpu_d : treeDepth (runRounds alg G i true).parent
          ((runRounds alg G i true).parent u) = d := by
        rw [treeDepth_of_ne hp_i hnr] at hd; omega
      have hne_c : connectStep alg (runRounds alg G i true) u ≠ u := hsame ▸ hnr
      rw [treeDepth_of_ne hp_c hne_c, hsame, ih _ hpu_in hpu_d]
      omega
  exact hgen (treeDepth (runRounds alg G i true).parent v) v hv rfl

/-- Helper: in `R`, if `connect` in round `i + 1` maps root `x` to `y < x`, then there is an edge
`s(a, b) ∈ G.edgeFinset` with `p_i a = y` and `p_i b = x`. -/
lemma exists_edge_of_connectStep_R (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ)
    {x y : V} (hrx : isRoot (runRounds .R G i true).parent x)
    (hlt : y < x) (hxy : connectStep .R (runRounds .R G i true) x = y) :
    ∃ a b : V, s(a, b) ∈ G.edgeFinset ∧
      (runRounds .R G i true).parent a = y ∧ (runRounds .R G i true).parent b = x := by
  rw [connectStep_R, rootUpdateParents_of_root _ _ (isRoot_iff.mp hrx)] at hxy
  rcases updateParents_mem (runRounds .R G i true).parent
      (parentConnectMsgs (runRounds .R G i true).edges (runRounds .R G i true).parent) x with h | h
  · rw [isRoot_iff.mp hrx] at h
    exact absurd (hxy.symm.trans h) hlt.ne
  · rw [hxy, runRounds_R_edges, mem_parentConnectMsgs] at h
    rcases h with ⟨_, a, b, hab, hmap⟩
    rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨a, b, hab, h1, h2⟩
    · exact ⟨b, a, by rwa [Sym2.eq_swap], h2, h1⟩

/-- Helper: in `RA`, if `connect` in round `i + 1` maps root `x` to `y < x`, then
`s(y, x) ∈ (runRounds .RA G i true).edges`. -/
lemma edge_of_connectStep_RA (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ)
    {x y : V} (hrx : isRoot (runRounds .RA G i true).parent x)
    (hlt : y < x) (hxy : connectStep .RA (runRounds .RA G i true) x = y) :
    s(y, x) ∈ (runRounds .RA G i true).edges := by
  rw [connectStep_RA, rootUpdateParents_of_root _ _ (isRoot_iff.mp hrx)] at hxy
  rcases updateParents_mem (runRounds .RA G i true).parent
      (connectMsgs (runRounds .RA G i true).edges) x with h | h
  · rw [isRoot_iff.mp hrx] at h
    exact absurd (hxy.symm.trans h) hlt.ne
  · rw [hxy, mem_connectMsgs] at h
    exact h.2

end SingleActiveHelpers

/-! ### Lemma 27 (`height_3`) for Both `R` and `RA` -/

section LemmaHeight3

/-- **Lemma 27**: for both algorithms `R` and `RA`, let `T` (root `r`) be an
active tree of height `3` in round `k ≥ 3` (in a non-singleton component), and let
`j = max 2 (k - 2)`. Then `4 * Φ_j(T) ≥ 5 * Φ_k(T)`. -/
theorem height_3 {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {r : V}
    (hact : isActiveTree alg G k r)
    (hht : treeHeight (runRounds alg G k true).parent r = 3)
    (hdeg : ∀ v ∈ treeVerts (runRounds alg G k true).parent r, ∃ w : V, G.Adj v w) :
    5 * treePotentialAt alg G k k r ≤ 4 * treePotentialAt alg G (max 2 (k - 2)) k r := by
  classical
  set j := max 2 (k - 2)
  have hPhi_k : treePotentialAt alg G k k r = 4 := by
    rw [treePotentialAt_self (isActiveTree_iff.mp hact).1, treePotential_of_active hact, hht]; rfl
  -- By contradiction, assume `Φ_j(T) ≤ 4`.
  by_contra hlt_goal
  have hPhi_j_le : treePotentialAt alg G j k r ≤ 4 := by omega
  have hpos_i : ∀ i, 2 ≤ i → i ≤ k → ∀ q ∈ constituentRoots alg G i k r,
      1 ≤ treeHeight (runRounds alg G i true).parent q := by
    intro i hi hik q hq
    exact treeHeight_pos_of_non_isolated hR G
      (hdeg q (mem_treeVerts.mpr (mem_constituentRoots.mp hq).2)) hi (mem_constituentRoots.mp hq).1
  -- Helper: if `2 ≤ i < k` and `Φ_i(T) ≤ 4`, then there is a unique active constituent root `r_i`
  -- in round `i`, and `treeHeight p_i r_i = 3` if `Φ_i(T) = 4`.
  have huniq_active : ∀ i, j ≤ i → i < k →
      ∃ r_i ∈ constituentRoots alg G i k r,
        isActiveTree alg G i r_i ∧
        treeHeight (runRounds alg G i true).parent r_i = 3 ∧
        ∀ q ∈ constituentRoots alg G i k r, isActiveTree alg G i q → q = r_i := by
    intro i hji hik
    have hi2 : 2 ≤ i := le_trans (Nat.le_max_left 2 (k - 2)) hji
    have hPhi_ge : 4 ≤ treePotentialAt alg G i k r := by
      rw [← hPhi_k]; exact treePotentialAt_anti hR G hi2 hik.le hdeg
    have hPhi_le : treePotentialAt alg G i k r ≤ 4 := by
      have htrans := treePotentialAt_trans hR G hji hik.le r
      have hanti : treePotentialAt alg G i k r ≤ treePotentialAt alg G j k r := by
        rw [htrans, treePotentialAt_eq]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        rw [← treePotentialAt_self (mem_constituentRoots.mp hs).1]
        exact treePotentialAt_anti hR G (Nat.le_max_left _ _) hji fun v hv ↦
          hdeg v (treeVerts_subset_of_treeRoot_eq hR G hik.le (mem_constituentRoots.mp hs).2 hv)
      exact hanti.trans hPhi_j_le
    obtain ⟨r_i, hr_i_mem, hr_i_act⟩ := const_tree hR G (by omega : 2 < k) hact i hi2 hik
    have huniq : ∀ q ∈ constituentRoots alg G i k r, isActiveTree alg G i q → q = r_i := by
      intro q hq hq_act
      by_contra hne
      have hpair : ({q, r_i} : Finset V) ⊆ constituentRoots alg G i k r := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hq
        · rw [Finset.mem_singleton.mp hx']; exact hr_i_mem
      have hsum_ge : treePotential alg G i q + treePotential alg G i r_i ≤
          treePotentialAt alg G i k r := by
        rw [treePotentialAt_eq]
        calc treePotential alg G i q + treePotential alg G i r_i
            = ∑ x ∈ ({q, r_i} : Finset V), treePotential alg G i x := by
              rw [Finset.sum_pair hne]
          _ ≤ ∑ x ∈ constituentRoots alg G i k r, treePotential alg G i x :=
              Finset.sum_le_sum_of_subset hpair
      rw [treePotential_of_active hq_act, treePotential_of_active hr_i_act] at hsum_ge
      omega
    have hPhi_eq_ri : treePotentialAt alg G i k r = treePotential alg G i r_i := by
      rw [treePotentialAt_eq]
      rw [Finset.sum_eq_single r_i]
      · intro q hq hne
        have hpass : isPassiveTree alg G i q := by
          by_contra hnp
          exact hne (huniq q hq (isActiveTree_iff.mpr ⟨(mem_constituentRoots.mp hq).1, hnp⟩))
        exact treePotential_of_passive hpass
      · intro hnot; exact (hnot hr_i_mem).elim
    rw [hPhi_eq_ri, treePotential_of_active hr_i_act] at hPhi_ge hPhi_le
    exact ⟨r_i, hr_i_mem, hr_i_act, by omega, huniq⟩
  -- Apply `huniq_active` at round `k - 1`.
  obtain ⟨r₁, hr₁_mem, hr₁_act, hr₁_ht, hr₁_uniq⟩ := huniq_active (k - 1) (by omega) (by omega)
  have hk1_eq : k - 1 + 1 = k := by omega
  -- `r ≠ r₁`: otherwise `connect_tree_height_bound` caps `treeHeight p'_k r ≤ 3 + 1 = 4`,
  -- contradicting `treeHeight p_k r = 3`!
  have hr_ne_r1 : r ≠ r₁ := by
    rintro rfl
    have hbd := connect_tree_height_bound hR G (by omega : 2 < k)
      (hpos_i (k - 1) (by omega) (by omega))
    have hAct_eq : (constituentRoots alg G (k - 1) k r).filter (isActiveTree alg G (k - 1)) =
        {r} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hq, ha⟩ ↦ hr₁_uniq q hq ha, by rintro rfl; exact ⟨hr₁_mem, hr₁_act⟩⟩
    dsimp only at hbd
    rw [hAct_eq, Finset.sum_singleton, Finset.card_singleton] at hbd
    simp only [Finset.mem_singleton, ↓reduceIte, add_zero] at hbd
    have hpc := isMinLabeling_connectStep alg (isMinLabeling_runRounds alg G (k - 1) true)
    have hsh : treeHeight (runRounds alg G k true).parent r =
        (treeHeight (connectStep alg (runRounds alg G (k - 1) true)) r + 1) / 2 := by
      conv_lhs => rw [← hk1_eq]
      rw [runRounds_succ alg (k - 1) true, roundStep_parent, shortcutStep_R_RA hR,
        treeHeight_shortcut hpc]
    omega
  -- Hence `r` is passive at round `k - 1`, so `k - 1 > 2`, i.e., `k ≥ 4` and `j = k - 2`!
  have hr_self_mem : r ∈ constituentRoots alg G k k r :=
    mem_constituentRoots.mpr ⟨(isActiveTree_iff.mp hact).1,
      treeRoot_of_isRoot (isMinLabeling_runRounds alg G k true)
        (isRoot_iff.mp (isActiveTree_iff.mp hact).1)⟩
  have huniq_k : ∀ q ∈ constituentRoots alg G k k r, isActiveTree alg G k q → q = r := by
    intro q hq _
    have hp := isMinLabeling_runRounds alg G k true
    have := (mem_constituentRoots.mp hq).2
    rwa [treeRoot_of_isRoot hp (isRoot_iff.mp (mem_constituentRoots.mp hq).1)] at this
  have hnr1 := new_root_from_passive hR G (by omega : 2 ≤ k - 1) (by omega : k - 1 < k)
    hr₁_act hr₁_mem hr₁_uniq (hk1_eq.symm ▸ hact) (hk1_eq.symm ▸ hr_self_mem)
    (hk1_eq.symm ▸ huniq_k) hr_ne_r1
  have hr_pass1 : isPassiveTree alg G (k - 1) r := hnr1.2.1
  have hk4 : 4 ≤ k := by have := (isPassiveTree_iff.mp hr_pass1).1; omega
  have hj_eq : j = k - 2 := by dsimp only [j]; omega
  -- Apply `huniq_active` at round `k - 2`.
  obtain ⟨r₂, hr₂_mem, hr₂_act, hr₂_ht, hr₂_uniq⟩ := huniq_active (k - 2) (by omega) (by omega)
  have hk2_eq : k - 2 + 1 = k - 1 := by omega
  have hstep2 := single_active_step hR G (by omega : 2 ≤ k - 2) (by omega : k - 2 < k)
    hr₂_act hr₂_mem hr₂_uniq (hk2_eq.symm ▸ hr₁_act) (hk2_eq.symm ▸ hr₁_mem)
    (hk2_eq.symm ▸ hr₁_uniq)
  -- `r₁ ≠ r₂`: by the exact same `connect_tree_height_bound` on `r₁` in round `k - 1`!
  have hr1_ne_r2 : r₁ ≠ r₂ := by
    rintro rfl
    have hpos2 : ∀ q ∈ constituentRoots alg G (k - 1 - 1) (k - 1) r₁,
        1 ≤ treeHeight (runRounds alg G (k - 1 - 1) true).parent q := by
      intro q hq
      have hq_k : q ∈ constituentRoots alg G (k - 2) k r := by
        have hsub : k - 1 - 1 = k - 2 := by omega
        rw [hsub] at hq
        refine mem_constituentRoots.mpr ⟨(mem_constituentRoots.mp hq).1, ?_⟩
        rw [treeRoot_runRounds_mono_eq hR G (by omega : k - 1 ≤ k) q,
          (mem_constituentRoots.mp hq).2, (mem_constituentRoots.mp hr₁_mem).2]
      have hsub : k - 1 - 1 = k - 2 := by omega
      rw [hsub]
      exact hpos_i (k - 2) (by omega) (by omega) q hq_k
    have hbd := connect_tree_height_bound hR G (by omega : 2 < k - 1) hpos2
    have hsub : k - 1 - 1 = k - 2 := by omega
    have hAct2_eq : (constituentRoots alg G (k - 1 - 1) (k - 1) r₁).filter
        (isActiveTree alg G (k - 1 - 1)) = {r₁} := by
      rw [hsub]
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, ha⟩
        have hq_k : q ∈ constituentRoots alg G (k - 2) k r := by
          refine mem_constituentRoots.mpr ⟨(mem_constituentRoots.mp hq).1, ?_⟩
          rw [treeRoot_runRounds_mono_eq hR G (by omega : k - 1 ≤ k) q,
            (mem_constituentRoots.mp hq).2, (mem_constituentRoots.mp hr₁_mem).2]
        exact hr₂_uniq q hq_k ha
      · rintro rfl
        refine ⟨mem_constituentRoots.mpr ⟨(isActiveTree_iff.mp hr₂_act).1, ?_⟩, hr₂_act⟩
        exact hk2_eq ▸ hstep2.1
    dsimp only at hbd
    rw [hAct2_eq, Finset.sum_singleton, Finset.card_singleton, hsub] at hbd
    simp only [Finset.mem_singleton, ↓reduceIte, add_zero] at hbd
    have hpc := isMinLabeling_connectStep alg (isMinLabeling_runRounds alg G (k - 2) true)
    have hsh : treeHeight (runRounds alg G (k - 1) true).parent r₁ =
        (treeHeight (connectStep alg (runRounds alg G (k - 2) true)) r₁ + 1) / 2 := by
      conv_lhs => rw [← hk2_eq]
      rw [runRounds_succ alg (k - 2) true, roundStep_parent, shortcutStep_R_RA hR,
        treeHeight_shortcut hpc]
    omega
  have hnr2 := new_root_from_passive hR G (by omega : 2 ≤ k - 2) (by omega : k - 2 < k)
    hr₂_act hr₂_mem hr₂_uniq (hk2_eq.symm ▸ hr₁_act) (hk2_eq.symm ▸ hr₁_mem)
    (hk2_eq.symm ▸ hr₁_uniq) hr1_ne_r2
  -- Extract the exact root-update facts for rounds `k - 1` and `k`.
  have hr_lt_r1 : r < r₁ := hnr1.2.2.1
  have hr1_lt_r2 : r₁ < r₂ := hnr2.2.2.1
  have hc_r1_r : connectStep alg (runRounds alg G (k - 1) true) r₁ = r := hnr1.2.2.2.1
  have hc_r_r : connectStep alg (runRounds alg G (k - 1) true) r = r := hnr1.2.2.2.2
  have hc_r2_r1 : connectStep alg (runRounds alg G (k - 2) true) r₂ = r₁ := hnr2.2.2.2.1
  have hc_r1_r1 : connectStep alg (runRounds alg G (k - 2) true) r₁ = r₁ := hnr2.2.2.2.2
  -- Now finish separately for `alg = .R` and `alg = .RA`!
  rcases hR with rfl | rfl
  · -- **Case `alg = .R`**: the edge `(a, b)` linking `r₁ → r` in round `k` has `a ∈ T_r` and
    -- `b ∈ T₂` with `p_{k-2} b = r₂`, forcing `r₁ = p'_{k-1} r₂ ≤ r < r₁`, contradiction!
    obtain ⟨a, b, hab, hpa, hpb⟩ :=
      exists_edge_of_connectStep_R G (k - 1) (isActiveTree_iff.mp hr₁_act).1 hr_lt_r1 hc_r1_r
    have hp1 := isMinLabeling_runRounds .R G (k - 1) true
    have hp2 := isMinLabeling_runRounds .R G (k - 2) true
    have hpc2 := isMinLabeling_connectStep .R hp2
    -- `a ∈ treeVerts p_{k-2} r` and `p_{k-2} a = r`.
    have ha_in1 : a ∈ treeVerts (runRounds .R G (k - 1) true).parent r := by
      rw [mem_treeVerts, ← treeRoot_parent hp1 a, hpa,
        treeRoot_of_isRoot hp1 (isRoot_iff.mp (isPassiveTree_iff.mp hr_pass1).2.1)]
    have hr_pass2 := hstep2.2.1 r (hk2_eq.symm ▸ hnr1.1) hr_ne_r1
    have ha_in2 : a ∈ treeVerts (runRounds .R G (k - 2) true).parent r := by
      have hv := (isPassiveTree_iff.mp hr_pass1).2.2.2.1
      have hsub : k - 1 - 1 = k - 2 := by omega
      rw [hsub] at hv
      exact hv ▸ ha_in1
    have hpa2 : (runRounds .R G (k - 2) true).parent a = r := by
      have hfc := (isPassiveTree_flat_and_connect (Or.inl rfl) G hr_pass1).2.2.2
      have hsub : k - 1 - 1 = k - 2 := by omega
      rw [hsub] at hfc
      exact hfc a ha_in2
    -- `b` lies in `treeVerts p_{k-2} r₂` (cannot be in any passive constituent tree at `k - 2`!).
    have hb_in1 : b ∈ treeVerts (runRounds .R G (k - 1) true).parent r₁ := by
      rw [mem_treeVerts, ← treeRoot_parent hp1 b, hpb,
        treeRoot_of_isRoot hp1 (isRoot_iff.mp (isActiveTree_iff.mp hr₁_act).1)]
    have hb_in2 : b ∈ treeVerts (runRounds .R G (k - 2) true).parent r₂ := by
      set qb := treeRoot (runRounds .R G (k - 2) true).parent b
      have hqb_in : qb ∈ constituentRoots .R G (k - 2) k r := by
        refine mem_constituentRoots.mpr ⟨isRoot_iff.mpr (isRoot_treeRoot hp2 b), ?_⟩
        rw [← treeRoot_runRounds_mono_eq (Or.inl rfl) G (by omega : k - 2 ≤ k) b,
          treeRoot_runRounds_mono_eq (Or.inl rfl) G (by omega : k - 1 ≤ k) b,
          mem_treeVerts.mp hb_in1, (mem_constituentRoots.mp hr₁_mem).2]
      by_contra hnot
      have hqb_ne_r2 : qb ≠ r₂ := fun h ↦ hnot (mem_treeVerts.mpr h)
      have hqb_pass2 : isPassiveTree .R G (k - 2) qb := (hstep2.2.2 qb hqb_in hqb_ne_r2).1
      have hqb_ne_r : qb ≠ r := by
        intro hEq
        have hb_r1 : treeRoot (runRounds .R G (k - 1) true).parent b = r := by
          rw [treeRoot_runRounds_mono_eq (Or.inl rfl) G (by omega : k - 2 ≤ k - 1) b]
          change treeRoot (runRounds .R G (k - 1) true).parent qb = r
          rw [hEq, treeRoot_of_isRoot hp1 (isRoot_iff.mp (isPassiveTree_iff.mp hr_pass1).2.1)]
        exact hr_ne_r1 (hb_r1.symm.trans (mem_treeVerts.mp hb_in1))
      have hsub : k - 1 - 1 = k - 2 := by omega
      have hno := (no_consecutive_passive (Or.inl rfl) G (by omega : 2 < k - 1) hqb_ne_r.symm
        (hsub.symm ▸ hr_pass2.2.2.2) (hsub.symm ▸ hqb_pass2)).1
      rw [hsub, runRounds_R_edges] at hno
      exact hno a b ha_in2 (mem_treeVerts.mpr rfl) hab
    -- Since `p_{k-1} b = r₁` and `b ∈ T₂`, `treeDepth p_{k-2} b ≤ 1`, so `p_{k-2} b = r₂`!
    have hdb_le1 : treeDepth (runRounds .R G (k - 2) true).parent b ≤ 1 := by
      have hdb1 : treeDepth (runRounds .R G (k - 1) true).parent b ≤ 1 := by
        by_cases hbr1 : b = r₁
        · rw [hbr1, treeDepth_of_isRoot (isRoot_iff.mp (isActiveTree_iff.mp hr₁_act).1)]; omega
        · have hne : (runRounds .R G (k - 1) true).parent b ≠ b := by rw [hpb]; exact Ne.symm hbr1
          rw [treeDepth_of_ne hp1 hne, hpb,
            treeDepth_of_isRoot (isRoot_iff.mp (isActiveTree_iff.mp hr₁_act).1)]
      have hsh_b : treeDepth (runRounds .R G (k - 1) true).parent b =
          (treeDepth (connectStep .R (runRounds .R G (k - 2) true)) b + 1) / 2 := by
        conv_lhs => rw [← hk2_eq]
        rw [runRounds_succ .R (k - 2) true, roundStep_parent, shortcutStep_R,
          treeDepth_shortcut hpc2]
      have hdc_b := treeDepth_connectStep_of_mem_active (Or.inl rfl) G
        hc_r2_r1 hc_r1_r1 hb_in2
      simp only [hr1_ne_r2, ↓reduceIte] at hdc_b
      omega
    have hpb2 : (runRounds .R G (k - 2) true).parent b = r₂ := by
      by_cases hbr2 : b = r₂
      · rw [hbr2]; exact isRoot_iff.mp (isActiveTree_iff.mp hr₂_act).1
      · have hne : (runRounds .R G (k - 2) true).parent b ≠ b := fun hr ↦
          hbr2 ((treeRoot_of_isRoot hp2 hr).symm.trans (mem_treeVerts.mp hb_in2))
        have hd0 : treeDepth (runRounds .R G (k - 2) true).parent
            ((runRounds .R G (k - 2) true).parent b) = 0 := by
          rw [treeDepth_of_ne hp2 hne] at hdb_le1; omega
        have hrp := (treeDepth_eq_zero_iff hp2).mp hd0
        have := treeRoot_of_isRoot hp2 hrp
        rw [treeRoot_parent hp2 b, mem_treeVerts.mp hb_in2] at this
        exact this.symm
    -- Now `s(a, b) ∈ G.edgeFinset` gives `r ∈ parentConnectMsgs ... r₂` at round `k - 2`,
    -- forcing `r₁ = connectStep .R s_{k-2} r₂ ≤ r < r₁`, contradiction!
    have hdrop : connectStep .R (runRounds .R G (k - 2) true) r₂ ≤ r := by
      refine connectStep_lt_of_edge_R_RA (Or.inl rfl) G (k - 2)
        (isPassiveTree_iff.mp hr_pass2.2.2.2).2.1 (isActiveTree_iff.mp hr₂_act).1
        (hr_lt_r1.trans hr1_lt_r2) ?_ hpa2 hpb2 (fun h ↦ by cases h)
      rw [runRounds_R_edges]; exact hab
    rw [hc_r2_r1] at hdrop
    exact not_lt_of_ge hdrop hr_lt_r1
  · -- **Case `alg = .RA`**: no passive tree `q ∈ Pass_{k-1}` can link to depth `≥ 2` of `T₁` in
    -- round `k`, so `treeHeight p'_k r ≤ 4`, contradicting `treeHeight p_k r = 3`!
    have hp1 := isMinLabeling_runRounds .RA G (k - 1) true
    have hp2 := isMinLabeling_runRounds .RA G (k - 2) true
    have hpc1 := isMinLabeling_connectStep .RA hp1
    have hpc2 := isMinLabeling_connectStep .RA hp2
    have hht_c : treeHeight (connectStep .RA (runRounds .RA G (k - 1) true)) r ≤ 4 := by
      rw [treeHeight_le_iff]
      intro v hv
      have hv_k : v ∈ treeVerts (runRounds .RA G k true).parent r := by
        rw [mem_treeVerts, ← hk1_eq, runRounds_succ .RA (k - 1) true, roundStep_parent,
          shortcutStep_RA, treeRoot_shortcut hpc1]
        exact mem_treeVerts.mp hv
      set q := treeRoot (runRounds .RA G (k - 1) true).parent v
      have hq_in1 : q ∈ constituentRoots .RA G (k - 1) k r := by
        refine mem_constituentRoots.mpr ⟨isRoot_iff.mpr (isRoot_treeRoot hp1 v), ?_⟩
        rw [← treeRoot_runRounds_mono_eq (Or.inr rfl) G (by omega : k - 1 ≤ k) v]
        exact mem_treeVerts.mp hv_k
      by_cases hq_r1 : q = r₁
      · -- `v ∈ T₁`: `treeDepth p'_k v = treeDepth p_{k-1} v + 1 ≤ 3 + 1 = 4`.
        have hv1 : v ∈ treeVerts (runRounds .RA G (k - 1) true).parent r₁ := mem_treeVerts.mpr hq_r1
        have hdv := treeDepth_connectStep_of_mem_active (Or.inr rfl) G
          hc_r1_r hc_r_r hv1
        have hle3 : treeDepth (runRounds .RA G (k - 1) true).parent v ≤ 3 :=
          hr₁_ht ▸ treeDepth_le_treeHeight hv1
        simp only [hr_ne_r1, ↓reduceIte] at hdv
        omega
      · -- `v ∈ T_q` for a passive tree `q ∈ Pass_{k-1}`!
        have hq_pass1 : isPassiveTree .RA G (k - 1) q := by
          by_contra hnp
          exact hq_r1 (hr₁_uniq q hq_in1
            (isActiveTree_iff.mpr ⟨(mem_constituentRoots.mp hq_in1).1, hnp⟩))
        have hq_flat := (isPassiveTree_flat_and_connect (Or.inr rfl) G hq_pass1).2.1
        have hq_in2_info := hstep2.2.1 q (hk2_eq.symm ▸ hq_in1) hq_r1
        have hq_pass2 : isPassiveTree .RA G (k - 2) q := hq_in2_info.2.2.2
        -- First relate `treeDepth p'_k v` to `treeDepth p'_k q`: differs by at most `1`!
        have hdv_le_dq : treeDepth (connectStep .RA (runRounds .RA G (k - 1) true)) v ≤
            treeDepth (connectStep .RA (runRounds .RA G (k - 1) true)) q + 1 := by
          by_cases hvq : v = q
          · rw [hvq]; omega
          · have hnr : (runRounds .RA G (k - 1) true).parent v ≠ v := fun hr ↦
              hvq ((treeRoot_of_isRoot hp1 hr).symm.trans rfl)
            have hsame := connectStep_eq_of_not_root_R_RA (Or.inr rfl) _ hnr
            have hpv_eq : (runRounds .RA G (k - 1) true).parent v = q := by
              have hdv1 := (treeDepth_le_treeHeight (mem_treeVerts.mpr rfl :
                v ∈ treeVerts (runRounds .RA G (k - 1) true).parent q)).trans hq_flat
              have hd0 : treeDepth (runRounds .RA G (k - 1) true).parent
                  ((runRounds .RA G (k - 1) true).parent v) = 0 := by
                rw [treeDepth_of_ne hp1 hnr] at hdv1; omega
              have hrp := (treeDepth_eq_zero_iff hp1).mp hd0
              have := treeRoot_of_isRoot hp1 hrp
              rw [treeRoot_parent hp1 v] at this
              exact this.symm
            rw [treeDepth_of_ne hpc1 (hsame ▸ hnr), hsame, hpv_eq]
        by_cases hqr : q = r
        · rw [hqr, treeDepth_of_isRoot hc_r_r] at hdv_le_dq
          omega
        · -- `q ≠ r`, so `q` becomes a non-root in round `k`'s `connect`: `z := p'_k q < q`!
          set z := connectStep .RA (runRounds .RA G (k - 1) true) q
          have hz_lt : z < q := by
            apply hpc1.lt_of_ne
            intro hfix
            have hr_q : treeRoot (connectStep .RA (runRounds .RA G (k - 1) true)) q = r := by
              have := (mem_constituentRoots.mp hq_in1).2
              rwa [← hk1_eq, runRounds_succ .RA (k - 1) true, roundStep_parent, shortcutStep_RA,
                treeRoot_shortcut hpc1] at this
            rw [treeRoot_of_isRoot hpc1 hfix] at hr_q
            exact hqr hr_q
          -- `z` lies in `T₁` (cannot lie in another passive tree at `k - 1`).
          have hz_in1 : z ∈ treeVerts (runRounds .RA G (k - 1) true).parent r₁ := by
            set qz := treeRoot (runRounds .RA G (k - 1) true).parent z
            have hqz_in : qz ∈ constituentRoots .RA G (k - 1) k r := by
              refine mem_constituentRoots.mpr ⟨isRoot_iff.mpr (isRoot_treeRoot hp1 z), ?_⟩
              rw [← treeRoot_runRounds_mono_eq (Or.inr rfl) G (by omega : k - 1 ≤ k) z,
                ← hk1_eq, runRounds_succ .RA (k - 1) true, roundStep_parent, shortcutStep_RA,
                treeRoot_shortcut hpc1, treeRoot_parent hpc1 q]
              have := (mem_constituentRoots.mp hq_in1).2
              rwa [← hk1_eq, runRounds_succ .RA (k - 1) true, roundStep_parent, shortcutStep_RA,
                treeRoot_shortcut hpc1] at this
            by_contra hnot
            have hqz_ne_r1 : qz ≠ r₁ := fun h ↦ hnot (mem_treeVerts.mpr h)
            have hqz_pass : isPassiveTree .RA G (k - 1) qz := by
              by_contra hnp
              exact hqz_ne_r1 (hr₁_uniq qz hqz_in
                (isActiveTree_iff.mpr ⟨(mem_constituentRoots.mp hqz_in).1, hnp⟩))
            have hqz_ne_q : qz ≠ q := by
              intro hEq
              have hle : q ≤ z := hEq ▸ treeRoot_le hp1 z
              exact not_lt_of_ge hle hz_lt
            exact (no_consecutive_passive (Or.inr rfl) G (by omega : 2 < k) hqz_ne_q.symm
              hq_pass1 hqz_pass).2.1 (mem_treeVerts.mpr rfl)
          -- By `edge_of_connectStep_RA`, `s(z, q) ∈ E_{k-1} = alterEdgesKeepLoops p_{k-1} E_{k-2}`!
          have he1 : s(z, q) ∈ (runRounds .RA G (k - 1) true).edges :=
            edge_of_connectStep_RA G (k - 1) (isPassiveTree_iff.mp hq_pass1).2.1 hz_lt rfl
          rw [← hk2_eq, runRounds_RA_succ_edges, mem_alterEdgesKeepLoops] at he1
          rcases he1 with ⟨e', he', hmap⟩
          have hex_w : ∃ w ∈ treeVerts (runRounds .RA G (k - 2) true).parent r₂,
              (runRounds .RA G (k - 1) true).parent w = z := by
            induction e' using Sym2.ind with
            | _ a' b' =>
              rw [Sym2.map_mk] at hmap
              have hpull : ∀ {x y : V}, s(x, y) ∈ (runRounds .RA G (k - 2) true).edges →
                  (runRounds .RA G (k - 1) true).parent x = q →
                  (runRounds .RA G (k - 1) true).parent y = z →
                  y ∈ treeVerts (runRounds .RA G (k - 2) true).parent r₂ := by
                intro x y hxy hpx hpy
                have hx_in1 : x ∈ treeVerts (runRounds .RA G (k - 1) true).parent q := by
                  rw [mem_treeVerts, ← treeRoot_parent hp1 x, hpx,
                    treeRoot_of_isRoot hp1 (isRoot_iff.mp (isPassiveTree_iff.mp hq_pass1).2.1)]
                have hx_in2 : x ∈ treeVerts (runRounds .RA G (k - 2) true).parent q := by
                  have hv := (isPassiveTree_iff.mp hq_pass1).2.2.2.1
                  have hsub : k - 1 - 1 = k - 2 := by omega
                  rw [hsub] at hv; exact hv ▸ hx_in1
                have hy_in1 : y ∈ treeVerts (runRounds .RA G (k - 1) true).parent r₁ := by
                  rw [mem_treeVerts, ← treeRoot_parent hp1 y, hpy]
                  exact mem_treeVerts.mp hz_in1
                set qy := treeRoot (runRounds .RA G (k - 2) true).parent y
                have hqy_in : qy ∈ constituentRoots .RA G (k - 2) k r := by
                  refine mem_constituentRoots.mpr ⟨isRoot_iff.mpr (isRoot_treeRoot hp2 y), ?_⟩
                  rw [← treeRoot_runRounds_mono_eq (Or.inr rfl) G (by omega : k - 2 ≤ k) y,
                    treeRoot_runRounds_mono_eq (Or.inr rfl) G (by omega : k - 1 ≤ k) y,
                    mem_treeVerts.mp hy_in1, (mem_constituentRoots.mp hr₁_mem).2]
                by_contra hnot
                have hqy_ne_r2 : qy ≠ r₂ := fun h ↦ hnot (mem_treeVerts.mpr h)
                have hqy_pass : isPassiveTree .RA G (k - 2) qy :=
                  (hstep2.2.2 qy hqy_in hqy_ne_r2).1
                have hqy_ne_q : qy ≠ q := by
                  intro hEq
                  have hy_q1 : treeRoot (runRounds .RA G (k - 1) true).parent y = q := by
                    rw [treeRoot_runRounds_mono_eq (Or.inr rfl) G (by omega : k - 2 ≤ k - 1) y]
                    change treeRoot (runRounds .RA G (k - 1) true).parent qy = q
                    rw [hEq,
                      treeRoot_of_isRoot hp1 (isRoot_iff.mp (isPassiveTree_iff.mp hq_pass1).2.1)]
                  exact hq_r1 (hy_q1.symm.trans (mem_treeVerts.mp hy_in1))
                have hsub : k - 1 - 1 = k - 2 := by omega
                have hno := (no_consecutive_passive (Or.inr rfl) G (by omega : 2 < k - 1)
                  hqy_ne_q.symm (hsub.symm ▸ hq_pass2) (hsub.symm ▸ hqy_pass)).1
                rw [hsub] at hno
                exact hno x y hx_in2 (mem_treeVerts.mpr rfl) hxy
              rcases Sym2.eq_iff.mp hmap with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · rw [hk2_eq] at h1' h2'
                exact ⟨a', hpull (by rwa [Sym2.eq_swap]) h2' h1', h1'⟩
              · rw [hk2_eq] at h1' h2'
                exact ⟨b', hpull he' h1' h2', h2'⟩
          obtain ⟨w, hw_in2, hpw⟩ := hex_w
          -- `w ∈ T₂` ⇒ `treeDepth p_{k-2} w ≤ 3` ⇒ `treeDepth p'_{k-1} w ≤ 4`
          -- ⇒ `treeDepth p_{k-1} w ≤ 2` ⇒ `treeDepth p_{k-1} z ≤ 1`.
          have hdw2 : treeDepth (runRounds .RA G (k - 2) true).parent w ≤ 3 :=
            hr₂_ht ▸ treeDepth_le_treeHeight hw_in2
          have hdw_c : treeDepth (connectStep .RA (runRounds .RA G (k - 2) true)) w ≤ 4 := by
            have := treeDepth_connectStep_of_mem_active (Or.inr rfl) G
              hc_r2_r1 hc_r1_r1 hw_in2
            simp only [hr1_ne_r2, ↓reduceIte] at this
            omega
          have hdw1 : treeDepth (runRounds .RA G (k - 1) true).parent w ≤ 2 := by
            have hsh_w : treeDepth (runRounds .RA G (k - 1) true).parent w =
                (treeDepth (connectStep .RA (runRounds .RA G (k - 2) true)) w + 1) / 2 := by
              conv_lhs => rw [← hk2_eq]
              rw [runRounds_succ .RA (k - 2) true, roundStep_parent, shortcutStep_RA,
                treeDepth_shortcut hpc2]
            omega
          have hdz1 : treeDepth (runRounds .RA G (k - 1) true).parent z ≤ 1 := by
            by_cases hwz : w = z
            · rw [← hwz]; rw [← hwz] at hpw
              rw [treeDepth_of_isRoot hpw]; omega
            · have hne : (runRounds .RA G (k - 1) true).parent w ≠ w := fun hr ↦
                hwz (hr.symm.trans hpw)
              have := treeDepth_of_ne hp1 hne
              rw [hpw] at this
              omega
          -- Therefore `treeDepth p'_k z ≤ 2`, `treeDepth p'_k q ≤ 3`, `treeDepth p'_k v ≤ 4`!
          have hdz_c : treeDepth (connectStep .RA (runRounds .RA G (k - 1) true)) z ≤ 2 := by
            have := treeDepth_connectStep_of_mem_active (Or.inr rfl) G
              hc_r1_r hc_r_r hz_in1
            simp only [hr_ne_r1, ↓reduceIte] at this
            omega
          have hdq_c : treeDepth (connectStep .RA (runRounds .RA G (k - 1) true)) q =
              treeDepth (connectStep .RA (runRounds .RA G (k - 1) true)) z + 1 := by
            exact treeDepth_of_ne hpc1 hz_lt.ne
          omega
    -- Deduce `treeHeight p_k r ≤ 2`, contradicting `hht : treeHeight p_k r = 3`!
    have hsh : treeHeight (runRounds .RA G k true).parent r =
        (treeHeight (connectStep .RA (runRounds .RA G (k - 1) true)) r + 1) / 2 := by
      conv_lhs => rw [← hk1_eq]
      rw [runRounds_succ .RA (k - 1) true, roundStep_parent, shortcutStep_RA,
        treeHeight_shortcut hpc1]
    omega

end LemmaHeight3

/-- Helper: if at round `k - 1` (`k > 2`) a tree `T` (root `r`) has a single constituent root
`r` of height `≤ 1`, then `T` is passive in round `k`. -/
lemma isPassiveTree_of_single_flat_constituent {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 < k) {r : V}
    (hr : isRoot (runRounds alg G k true).parent r)
    (huniq : ∀ q ∈ constituentRoots alg G (k - 1) k r, q = r)
    (hflat : treeHeight (runRounds alg G (k - 1) true).parent r ≤ 1) :
    isPassiveTree alg G k r := by
  have hk_eq : k - 1 + 1 = k := by omega
  have hpm1 := isMinLabeling_runRounds alg G (k - 1) true
  have hpm := isMinLabeling_runRounds alg G k true
  have hpc := isMinLabeling_connectStep alg hpm1
  have hr_c : connectStep alg (runRounds alg G (k - 1) true) r = r := by
    have hr_succ : isRoot (shortcut (connectStep alg (runRounds alg G (k - 1) true))) r := by
      have hr0 := hr
      rw [← hk_eq, runRounds_succ alg (k - 1) true, roundStep_parent, shortcutStep_R_RA hR] at hr0
      exact hr0
    have hr' : isRoot (shortcutStep alg (connectStep alg (runRounds alg G (k - 1) true))) r := by
      rwa [shortcutStep_R_RA hR]
    exact isRoot_iff.mp ((isRoot_shortcutStep_iff alg hpc r).mp hr')
  have hr_prev : isRoot (runRounds alg G (k - 1) true).parent r :=
    isRoot_before_of_isRoot_connectStep alg hpm1 (isRoot_iff.mpr hr_c)
  have hverts : treeVerts (runRounds alg G k true).parent r =
      treeVerts (runRounds alg G (k - 1) true).parent r := by
    ext v
    simp only [mem_treeVerts]
    constructor
    · intro hv
      set q := treeRoot (runRounds alg G (k - 1) true).parent v
      have hq_mem : q ∈ constituentRoots alg G (k - 1) k r := by
        refine mem_constituentRoots.mpr ⟨isRoot_iff.mpr (isRoot_treeRoot hpm1 v), ?_⟩
        rw [← treeRoot_runRounds_mono_eq hR G (by omega : k - 1 ≤ k) v, hv]
      exact huniq q hq_mem
    · intro hv
      rw [treeRoot_runRounds_mono_eq hR G (by omega : k - 1 ≤ k) v, hv,
        treeRoot_of_isRoot hpm (isRoot_iff.mp hr)]
  refine isPassiveTree_iff.mpr ⟨hk, hr, hr_prev, hverts, fun v hv ↦ ?_⟩
  have hv1 : v ∈ treeVerts (runRounds alg G (k - 1) true).parent r := hverts ▸ hv
  have hp_prev_v : (runRounds alg G (k - 1) true).parent v = r := by
    by_cases hvr : v = r
    · subst hvr; exact isRoot_iff.mp hr_prev
    · have hne : (runRounds alg G (k - 1) true).parent v ≠ v := fun h ↦
        hvr ((treeRoot_of_isRoot hpm1 h).symm.trans (mem_treeVerts.mp hv1))
      have hd := (treeDepth_le_treeHeight hv1).trans hflat
      have hd0 : treeDepth (runRounds alg G (k - 1) true).parent
          ((runRounds alg G (k - 1) true).parent v) = 0 := by
        rw [treeDepth_of_ne hpm1 hne] at hd; omega
      have hrp := (treeDepth_eq_zero_iff hpm1).mp hd0
      have := treeRoot_of_isRoot hpm1 hrp
      rw [treeRoot_parent hpm1 v, mem_treeVerts.mp hv1] at this
      exact this.symm
  rw [hp_prev_v]
  conv_lhs => rw [← hk_eq]
  rw [runRounds_succ alg (k - 1) true, roundStep_parent, shortcutStep_R_RA hR, shortcut_eq]
  by_cases hvr : v = r
  · subst hvr; rw [hr_c, hr_c]
  · have hne : (runRounds alg G (k - 1) true).parent v ≠ v := by rw [hp_prev_v]; exact Ne.symm hvr
    rw [connectStep_eq_of_not_root_R_RA hR _ hne, hp_prev_v, hr_c]

end

end Papers.arxiv_1812_06177
