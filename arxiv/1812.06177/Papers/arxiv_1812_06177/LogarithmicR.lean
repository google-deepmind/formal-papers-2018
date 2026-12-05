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

public import Papers.arxiv_1812_06177.LogarithmicRHeight3

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Logarithmic `O(lg n)` Bound for Algorithms `R` and `RA` (Theorem 18, Lemmas 28–29)

This module completes Section 5.3 of S. Cliff Liu and Robert E. Tarjan, *Simple Concurrent Labeling
Algorithms for Connected Components* (`arXiv:1812.06177`), formalizing Lemma 28, Lemma 29, and
Theorem 18.

Because Theorem 2 is false (refuted in `Algorithms.lean`), every multi-round
potential lemma (`height_3`, `height_2`, `main_lemma`) and the headline `O(lg n)` bound
(`main_result`) are proved directly and unconditionally for **both** `Algo.R` and `Algo.RA`.

## Main definitions

* `potBase`: the constant `a = (4 / 3) ^ (1 / 5) ≈ 1.0592` governing geometric potential decay.

## Main results

* `height_2`: Lemma 28, proving `3 * Φ_j(T) ≥ 4 * Φ_k(T)` for active trees of
  height at most `2` in round `k ≥ 4` (`j = max 2 (k - 5)`), for both `R` and `RA`.
* `main_lemma`: Lemma 29, proving `Φ_k(T) ≤ 2 * |T| / a ^ (k - 2)` for
  every active tree `T` in round `k ≥ 2` (in a non-singleton component), for both `R` and `RA`.
* `main_result`: Theorem 18, proving
  `totalRounds alg G ≤ ⌈Real.logb 2 n / Real.logb 2 a⌉ + 2` (`O(lg n)` steps) for both
  `alg = .R` and `alg = .RA` on every finite simple graph `G` with `n` vertices.
-/

namespace Papers.arxiv_1812_06177

public section

variable {V : Type*} [Fintype V] [LinearOrder V]

/-! ### Lemma 28 (`height_2`) for Both `R` and `RA` -/

section LemmaHeight2

/-- **Lemma 28**: for both algorithms `R` and `RA`, let `T` (root `r`) be an
active tree of height at most `2` in round `k ≥ 4` (in a non-singleton component), and let
`j = max 2 (k - 5)`. Then `3 * Φ_j(T) ≥ 4 * Φ_k(T)`. -/
theorem height_2 {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 4 ≤ k) {r : V}
    (hact : isActiveTree alg G k r)
    (hht : treeHeight (runRounds alg G k true).parent r ≤ 2)
    (hdeg : ∀ v ∈ treeVerts (runRounds alg G k true).parent r, ∃ w : V, G.Adj v w) :
    4 * treePotentialAt alg G k k r ≤ 3 * treePotentialAt alg G (max 2 (k - 5)) k r := by
  classical
  set j := max 2 (k - 5)
  have hPhi_k : treePotentialAt alg G k k r = 3 := by
    rw [treePotentialAt_self (isActiveTree_iff.mp hact).1, treePotential_of_active hact]
    omega
  by_contra hlt_goal
  have hPhi_j_le : treePotentialAt alg G j k r ≤ 3 := by omega
  -- In every round `i` with `j ≤ i ≤ k`, there is a unique active constituent root `r_i` of `T`,
  -- with height `≤ 2`, and every other constituent root is passive in round `i`.
  have huniq_active : ∀ i, j ≤ i → i ≤ k →
      ∃ r_i ∈ constituentRoots alg G i k r,
        isActiveTree alg G i r_i ∧
        treeHeight (runRounds alg G i true).parent r_i ≤ 2 ∧
        ∀ q ∈ constituentRoots alg G i k r, isActiveTree alg G i q → q = r_i := by
    intro i hji hik
    have hi2 : 2 ≤ i := le_trans (Nat.le_max_left 2 (k - 5)) hji
    by_cases heq : i = k
    · subst heq
      have hself : r ∈ constituentRoots alg G i i r :=
        mem_constituentRoots.mpr ⟨(isActiveTree_iff.mp hact).1,
          treeRoot_of_isRoot (isMinLabeling_runRounds alg G i true)
            (isRoot_iff.mp (isActiveTree_iff.mp hact).1)⟩
      refine ⟨r, hself, hact, hht, fun q hq _ ↦ ?_⟩
      have := (mem_constituentRoots.mp hq).2
      rwa [treeRoot_of_isRoot (isMinLabeling_runRounds alg G i true)
        (isRoot_iff.mp (mem_constituentRoots.mp hq).1)] at this
    · have hik_lt : i < k := lt_of_le_of_ne hik heq
      have hPhi_ge : 3 ≤ treePotentialAt alg G i k r := by
        rw [← hPhi_k]; exact treePotentialAt_anti hR G hi2 hik hdeg
      have hPhi_le : treePotentialAt alg G i k r ≤ 3 := by
        have htrans := treePotentialAt_trans hR G hji hik r
        have hanti : treePotentialAt alg G i k r ≤ treePotentialAt alg G j k r := by
          rw [htrans, treePotentialAt_eq]
          refine Finset.sum_le_sum fun s hs ↦ ?_
          rw [← treePotentialAt_self (mem_constituentRoots.mp hs).1]
          exact treePotentialAt_anti hR G (Nat.le_max_left _ _) hji fun v hv ↦
            hdeg v (treeVerts_subset_of_treeRoot_eq hR G hik (mem_constituentRoots.mp hs).2 hv)
        exact hanti.trans hPhi_j_le
      obtain ⟨r_i, hr_i_mem, hr_i_act⟩ := const_tree hR G (by omega : 2 < k) hact i hi2 hik_lt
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
        rw [treePotentialAt_eq, Finset.sum_eq_single r_i]
        · intro q hq hne
          have hpass : isPassiveTree alg G i q := by
            by_contra hnp
            exact hne (huniq q hq (isActiveTree_iff.mpr ⟨(mem_constituentRoots.mp hq).1, hnp⟩))
          exact treePotential_of_passive hpass
        · intro hnot; exact (hnot hr_i_mem).elim
      rw [hPhi_eq_ri, treePotential_of_active hr_i_act] at hPhi_ge hPhi_le
      exact ⟨r_i, hr_i_mem, hr_i_act, by omega, huniq⟩
  -- Choose the unique active root `R i` for every `i` with `j ≤ i ≤ k`.
  let R : ℕ → V := fun i ↦
    if h : j ≤ i ∧ i ≤ k then (huniq_active i h.1 h.2).choose else r
  have hR_spec : ∀ i, j ≤ i → i ≤ k →
      R i ∈ constituentRoots alg G i k r ∧
      isActiveTree alg G i (R i) ∧
      treeHeight (runRounds alg G i true).parent (R i) ≤ 2 ∧
      ∀ q ∈ constituentRoots alg G i k r, isActiveTree alg G i q → q = R i := by
    intro i hji hik
    have h : j ≤ i ∧ i ≤ k := ⟨hji, hik⟩
    simpa only [R, dite_eq_left_of_eq_true (eq_true h)] using (huniq_active i hji hik).choose_spec
  have hRk : R k = r := by
    have hs := hR_spec k (by omega) le_rfl
    exact (hs.2.2.2 r (mem_constituentRoots.mpr ⟨(isActiveTree_iff.mp hact).1,
      treeRoot_of_isRoot (isMinLabeling_runRounds alg G k true)
        (isRoot_iff.mp (isActiveTree_iff.mp hact).1)⟩) hact).symm
  -- Passive constituent roots at round `i` (`j ≤ i ≤ k`): `Pass i := (C_i).erase (R i)`.
  let Pass : ℕ → Finset V := fun i ↦ (constituentRoots alg G i k r).erase (R i)
  have hPass_step : ∀ i, j ≤ i → i < k →
      (treeRoot (runRounds alg G (i + 1) true).parent (R i) = R (i + 1)) ∧
      (∀ q ∈ Pass (i + 1), q ∈ Pass i ∧ isPassiveTree alg G (i + 1) q ∧
        isPassiveTree alg G i q) ∧
      (∀ q ∈ Pass i, isPassiveTree alg G i q ∧
        (treeRoot (runRounds alg G (i + 1) true).parent q = R (i + 1) ∨ q ∈ Pass (i + 1))) := by
    intro i hji hik
    have hi2 : 2 ≤ i := le_trans (Nat.le_max_left 2 (k - 5)) hji
    have hs1 := hR_spec i hji hik.le
    have hs2 := hR_spec (i + 1) (by omega) hik
    have hst := single_active_step hR G hi2 hik hs1.2.1 hs1.1 hs1.2.2.2 hs2.2.1 hs2.1 hs2.2.2.2
    refine ⟨hst.1, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · rcases Finset.mem_erase.mp hq with ⟨hqne, hqC⟩
      rcases hst.2.1 q hqC hqne with ⟨hpn, hqCi, hqne_i, hpi⟩
      exact ⟨Finset.mem_erase.mpr ⟨hqne_i, hqCi⟩, hpn, hpi⟩
    · rcases Finset.mem_erase.mp hq with ⟨hqne, hqC⟩
      rcases hst.2.2 q hqC hqne with ⟨hpi, hmerge | ⟨hqCn, hqne_n, _⟩⟩
      · exact ⟨hpi, Or.inl hmerge⟩
      · exact ⟨hpi, Or.inr (Finset.mem_erase.mpr ⟨hqne_n, hqCn⟩)⟩
  -- Helper: `connect` on `R i` gives `R (i + 1)` and fixes `R (i + 1)`.
  have hR_conn : ∀ i, j ≤ i → i < k →
      connectStep alg (runRounds alg G i true) (R i) = R (i + 1) ∧
      connectStep alg (runRounds alg G i true) (R (i + 1)) = R (i + 1) := by
    intro i hji hik
    have hi2 : 2 ≤ i := le_trans (Nat.le_max_left 2 (k - 5)) hji
    have hs1 := hR_spec i hji hik.le
    have hs2 := hR_spec (i + 1) (by omega) hik
    by_cases heq : R (i + 1) = R i
    · have hp_i := isMinLabeling_runRounds alg G i true
      have hp_c := isMinLabeling_connectStep alg hp_i
      have hr := (isActiveTree_iff.mp hs2.2.1).1
      rw [runRounds_succ alg i true, roundStep_parent, shortcutStep_R_RA hR] at hr
      have hr' : isRoot (shortcutStep alg (connectStep alg (runRounds alg G i true)))
          (R (i + 1)) := by rwa [shortcutStep_R_RA hR]
      have hfix := isRoot_iff.mp ((isRoot_shortcutStep_iff alg hp_c (R (i + 1))).mp hr')
      exact ⟨by rw [← heq]; exact hfix, hfix⟩
    · have hnr := new_root_from_passive hR G hi2 hik hs1.2.1 hs1.1 hs1.2.2.2
        hs2.2.1 hs2.1 hs2.2.2.2 heq
      exact ⟨hnr.2.2.2.1, hnr.2.2.2.2⟩
  -- Helper: if `Pass i = ∅` for `j ≤ i < k`, then `T_{i+1}` has root `R i` and height `≤ 1`.
  have hflat_of_empty : ∀ i, j ≤ i → i < k → Pass i = ∅ →
      R (i + 1) = R i ∧ treeHeight (runRounds alg G (i + 1) true).parent (R (i + 1)) ≤ 1 := by
    intro i hji hik hemp
    have hs1 := hR_spec i hji hik.le
    have hs2 := hR_spec (i + 1) (by omega) hik
    have heq : R (i + 1) = R i := by
      by_contra hne
      have hnr := new_root_from_passive hR G (by omega) hik hs1.2.1 hs1.1 hs1.2.2.2
        hs2.2.1 hs2.1 hs2.2.2.2 hne
      have : R (i + 1) ∈ Pass i := Finset.mem_erase.mpr ⟨hne, hnr.1⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    refine ⟨heq, ?_⟩
    have hp_i := isMinLabeling_runRounds alg G i true
    have hp_c := isMinLabeling_connectStep alg hp_i
    have hverts_eq : treeVerts (connectStep alg (runRounds alg G i true)) (R (i + 1)) =
        treeVerts (runRounds alg G i true).parent (R i) := by
      ext v
      simp only [mem_treeVerts]
      constructor
      · intro hv
        set q := treeRoot (runRounds alg G i true).parent v
        have hqC : q ∈ constituentRoots alg G i k r := by
          refine mem_constituentRoots.mpr ⟨isRoot_iff.mpr (isRoot_treeRoot hp_i v), ?_⟩
          rw [← treeRoot_runRounds_mono_eq hR G (by omega : i ≤ k) v,
            treeRoot_runRounds_mono_eq hR G (by omega : i + 1 ≤ k) v,
            runRounds_succ alg i true, roundStep_parent, shortcutStep_R_RA hR,
            treeRoot_shortcut hp_c, hv, (mem_constituentRoots.mp hs2.1).2]
        by_contra hne
        have : q ∈ Pass i := Finset.mem_erase.mpr ⟨hne, hqC⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      · intro hv
        rw [treeRoot_connectStep_eq_of_treeRoot hR hp_i v, hv]
        have h1 := (hPass_step i hji hik).1
        rwa [runRounds_succ alg i true, roundStep_parent, shortcutStep_R_RA hR,
          treeRoot_shortcut hp_c] at h1
    have hht_c : treeHeight (connectStep alg (runRounds alg G i true)) (R (i + 1)) ≤ 2 := by
      rw [treeHeight_le_iff]
      intro v hv
      rw [hverts_eq] at hv
      have hdv := treeDepth_connectStep_of_mem_active hR G (hR_conn i hji hik).1
        (hR_conn i hji hik).2 hv
      simp only [heq, ↓reduceIte, add_zero] at hdv
      rw [hdv]
      exact (treeDepth_le_treeHeight hv).trans hs1.2.2.1
    have hsh : treeHeight (runRounds alg G (i + 1) true).parent (R (i + 1)) =
        (treeHeight (connectStep alg (runRounds alg G i true)) (R (i + 1)) + 1) / 2 := by
      rw [runRounds_succ alg i true, roundStep_parent, shortcutStep_R_RA hR,
        treeHeight_shortcut hp_c]
    omega
  -- `Pass (k - 2)` is nonempty (else `T_{k-1}` is flat and unique, making `T` passive).
  have hPass_k2_ne : (Pass (k - 2)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hfl := hflat_of_empty (k - 2) (by omega) (by omega) hemp
    have hk2_eq : k - 2 + 1 = k - 1 := by omega
    rw [hk2_eq] at hfl
    have hemp1 : Pass (k - 1) = ∅ := by
      ext q; simp only [Finset.notMem_empty, iff_false]
      intro hq
      have hq2 := ((hPass_step (k - 2) (by omega) (by omega)).2.1 q (hk2_eq.symm ▸ hq)).1
      rw [hemp] at hq2; exact Finset.notMem_empty _ hq2
    have hRk1_eq : R (k - 1) = r := by
      have h1 := (hflat_of_empty (k - 1) (by omega) (by omega) hemp1).1
      have hk1_eq : k - 1 + 1 = k := by omega
      rw [hk1_eq, hRk] at h1
      exact h1.symm
    have huniq1 : ∀ q ∈ constituentRoots alg G (k - 1) k r, q = r := by
      intro q hq
      by_contra hne
      have : q ∈ Pass (k - 1) := Finset.mem_erase.mpr ⟨hRk1_eq.symm ▸ hne, hq⟩
      rw [hemp1] at this; exact Finset.notMem_empty _ this
    exact (isActiveTree_iff.mp hact).2 (isPassiveTree_of_single_flat_constituent hR G (by omega)
      (isActiveTree_iff.mp hact).1 huniq1 (hRk1_eq ▸ hfl.2))
  -- Since `Pass (k - 2) ⊆ Pass j` and `Pass 2 = ∅`, we get `j > 2`, hence `k ≥ 8` and `j = k - 5`.
  have hPass_anti : ∀ i₁ i₂, j ≤ i₁ → i₁ ≤ i₂ → i₂ ≤ k → Pass i₂ ⊆ Pass i₁ := by
    intro i₁ i₂ hj1 h12 h2k
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
    induction d with
    | zero => exact Finset.Subset.refl _
    | succ d ih =>
      intro q hq
      have hq' := ((hPass_step (i₁ + d) (by omega) (by omega)).2.1 q (by
        simpa only [Nat.add_assoc] using hq)).1
      exact ih (by omega) (by omega) hq'
  have hj_gt2 : 2 < j := by
    obtain ⟨q, hq⟩ := hPass_k2_ne
    have hqj : q ∈ Pass j := hPass_anti j (k - 2) le_rfl (by omega) (by omega) hq
    have hq_pass : isPassiveTree alg G j q := ((hPass_step j le_rfl (by omega)).2.2 q hqj).1
    exact (isPassiveTree_iff.mp hq_pass).1
  have hk8 : 8 ≤ k := by dsimp only [j] at hj_gt2; omega
  have hj_eq : j = k - 5 := by dsimp only [j]; omega
  -- Helper: if `Pass (j + 4) = ∅` and `treeHeight p_{j+4} (R (j + 4)) ≤ 1`, then `False`.
  have hcontra_j4 : Pass (j + 4) = ∅ →
      treeHeight (runRounds alg G (j + 4) true).parent (R (j + 4)) ≤ 1 → False := by
    intro hemp4 hfl4
    have hj4_eq : j + 4 = k - 1 := by omega
    have hRk1_eq : R (j + 4) = r := by
      have h1 := (hflat_of_empty (j + 4) (by omega) (by omega) hemp4).1
      have : j + 4 + 1 = k := by omega
      rw [this, hRk] at h1
      exact h1.symm
    have huniq1 : ∀ q ∈ constituentRoots alg G (k - 1) k r, q = r := by
      intro q hq
      by_contra hne
      have : q ∈ Pass (j + 4) := Finset.mem_erase.mpr ⟨hRk1_eq.symm ▸ hne, hj4_eq.symm ▸ hq⟩
      rw [hemp4] at this; exact Finset.notMem_empty _ this
    exact (isActiveTree_iff.mp hact).2 (isPassiveTree_of_single_flat_constituent hR G (by omega)
      (isActiveTree_iff.mp hact).1 huniq1 (hj4_eq ▸ hRk1_eq ▸ hfl4))
  -- Helper: if `Pass (j + 3) = ∅`, then `False`.
  have hcontra_j3 : Pass (j + 3) = ∅ → False := by
    intro hemp3
    have hfl4 := (hflat_of_empty (j + 3) (by omega) (by omega) hemp3).2
    have hemp4 : Pass (j + 4) = ∅ := by
      ext q; simp only [Finset.notMem_empty, iff_false]
      intro hq
      have hq3 := hPass_anti (j + 3) (j + 4) (by omega) (by omega) (by omega) hq
      rw [hemp3] at hq3; exact Finset.notMem_empty _ hq3
    exact hcontra_j4 hemp4 hfl4
  -- Helper: if `R (j + 4) = R (j + 3)` and every `q ∈ Pass (j + 3)` links directly to `R (j + 3)`
  -- in round `j + 4`'s `connect`, then `Pass (j + 4) = ∅` and `T_{j+4}` is flat, yielding `False`.
  have hcontra_direct_j3 : R (j + 4) = R (j + 3) →
      (∀ q ∈ Pass (j + 3), connectStep alg (runRounds alg G (j + 3) true) q = R (j + 3)) →
      False := by
    intro hReq hlink
    have hp3 := isMinLabeling_runRounds alg G (j + 3) true
    have hpc3 := isMinLabeling_connectStep alg hp3
    have hs3 := hR_spec (j + 3) (by omega) (by omega)
    have hs4 := hR_spec (j + 4) (by omega) (by omega)
    have hconn3 := hR_conn (j + 3) (by omega) (by omega)
    have hemp4 : Pass (j + 4) = ∅ := by
      ext q; simp only [Finset.notMem_empty, iff_false]
      intro hq4
      have hq3_info := (hPass_step (j + 3) (by omega) (by omega)).2.1 q hq4
      have hq_root3 := (isPassiveTree_iff.mp hq3_info.2.2).2.1
      have hfix := (isPassiveTree_flat_and_connect hR G hq3_info.2.1).2.2.1 q
        (by simpa only [Nat.add_sub_cancel] using (mem_treeVerts.mpr
          (treeRoot_of_isRoot hp3 (isRoot_iff.mp hq_root3))))
      have hq_link := hlink q hq3_info.1
      rw [Nat.add_sub_cancel, isRoot_iff.mp hq_root3] at hfix
      have hq_eq : q = R (j + 3) := hfix.symm.trans hq_link
      exact (Finset.mem_erase.mp hq3_info.1).1 hq_eq
    have hht_c4 : treeHeight (connectStep alg (runRounds alg G (j + 3) true)) (R (j + 4)) ≤ 2 := by
      rw [treeHeight_le_iff]
      intro v hv
      have hv_k : v ∈ treeVerts (runRounds alg G k true).parent r := by
        have hv4 : v ∈ treeVerts (runRounds alg G (j + 4) true).parent (R (j + 4)) := by
          rw [mem_treeVerts, runRounds_succ alg (j + 3) true, roundStep_parent,
            shortcutStep_R_RA hR, treeRoot_shortcut hpc3]
          exact mem_treeVerts.mp hv
        exact treeVerts_subset_of_treeRoot_eq hR G (by omega) (mem_constituentRoots.mp hs4.1).2 hv4
      set q := treeRoot (runRounds alg G (j + 3) true).parent v
      have hqC : q ∈ constituentRoots alg G (j + 3) k r := by
        refine mem_constituentRoots.mpr ⟨isRoot_iff.mpr (isRoot_treeRoot hp3 v), ?_⟩
        rw [← treeRoot_runRounds_mono_eq hR G (by omega : j + 3 ≤ k) v]
        exact mem_treeVerts.mp hv_k
      by_cases hq3 : q = R (j + 3)
      · have hdv := treeDepth_connectStep_of_mem_active hR G hconn3.1 hconn3.2
          (mem_treeVerts.mpr hq3)
        simp only [hReq, ↓reduceIte, add_zero] at hdv
        rw [hdv]
        exact (treeDepth_le_treeHeight (mem_treeVerts.mpr hq3)).trans hs3.2.2.1
      · have hqP : q ∈ Pass (j + 3) := Finset.mem_erase.mpr ⟨hq3, hqC⟩
        have hq_pass := ((hPass_step (j + 3) (by omega) (by omega)).2.2 q hqP).1
        have hq_flat := (isPassiveTree_flat_and_connect hR G hq_pass).2.1
        have hdq : treeDepth (connectStep alg (runRounds alg G (j + 3) true)) q = 1 := by
          have hne_q : connectStep alg (runRounds alg G (j + 3) true) q ≠ q := by
            rw [hlink q hqP]; exact Ne.symm hq3
          rw [treeDepth_of_ne hpc3 hne_q, hlink q hqP,
            treeDepth_of_isRoot (hReq ▸ hconn3.2)]
        by_cases hvq : v = q
        · rw [hvq, hdq]; omega
        · have hnr : (runRounds alg G (j + 3) true).parent v ≠ v := fun h ↦
            hvq ((treeRoot_of_isRoot hp3 h).symm.trans rfl)
          have hsame := connectStep_eq_of_not_root_R_RA hR _ hnr
          have hpv : (runRounds alg G (j + 3) true).parent v = q := by
            have hdv1 := (treeDepth_le_treeHeight (mem_treeVerts.mpr rfl :
              v ∈ treeVerts (runRounds alg G (j + 3) true).parent q)).trans hq_flat
            have hd0 : treeDepth (runRounds alg G (j + 3) true).parent
                ((runRounds alg G (j + 3) true).parent v) = 0 := by
              rw [treeDepth_of_ne hp3 hnr] at hdv1; omega
            have hrp := (treeDepth_eq_zero_iff hp3).mp hd0
            have := treeRoot_of_isRoot hp3 hrp
            rw [treeRoot_parent hp3 v] at this
            exact this.symm
          rw [treeDepth_of_ne hpc3 (hsame ▸ hnr), hsame, hpv, hdq]
    have hfl4 : treeHeight (runRounds alg G (j + 4) true).parent (R (j + 4)) ≤ 1 := by
      have hsh : treeHeight (runRounds alg G (j + 4) true).parent (R (j + 4)) =
          (treeHeight (connectStep alg (runRounds alg G (j + 3) true)) (R (j + 4)) + 1) / 2 := by
        rw [runRounds_succ alg (j + 3) true, roundStep_parent, shortcutStep_R_RA hR,
          treeHeight_shortcut hpc3]
      omega
    exact hcontra_j4 hemp4 hfl4
  -- Shared depth-evolution helper for vertices `b ∈ T_i` (`j ≤ i < k`).
  have hstep_depth : ∀ i, j ≤ i → i < k → ∀ {b : V},
      b ∈ treeVerts (runRounds alg G i true).parent (R i) →
      b ∈ treeVerts (runRounds alg G (i + 1) true).parent (R (i + 1)) ∧
      treeDepth (runRounds alg G (i + 1) true).parent b =
        (treeDepth (runRounds alg G i true).parent b +
          (if R (i + 1) = R i then 0 else 1) + 1) / 2 := by
    intro i hji hik b hb
    have hpi := isMinLabeling_runRounds alg G i true
    have hpci := isMinLabeling_connectStep alg hpi
    refine ⟨?_, ?_⟩
    · rw [mem_treeVerts, treeRoot_runRounds_step_eq hR G i b, mem_treeVerts.mp hb]
      exact (hPass_step i hji hik).1
    · rw [runRounds_succ alg i true, roundStep_parent, shortcutStep_R_RA hR,
        treeDepth_shortcut hpci]
      rw [treeDepth_connectStep_of_mem_active hR G (hR_conn i hji hik).1 (hR_conn i hji hik).2 hb]
  -- Shared helper: if `q ∈ Pass i`, `R i < q`, and `connectStep alg s_i q ≤ R i`, then
  -- `connectStep alg s_i q = R i`.
  have hconn_eq_R_of_le : ∀ i, j ≤ i → i < k → ∀ {q : V}, q ∈ Pass i → R i < q →
      connectStep alg (runRounds alg G i true) q ≤ R i →
      connectStep alg (runRounds alg G i true) q = R i := by
    intro i hji hik q hq hlt hle
    have hpi := isMinLabeling_runRounds alg G i true
    have hpci := isMinLabeling_connectStep alg hpi
    have hq_pass := ((hPass_step i hji hik).2.2 q hq).1
    set z := connectStep alg (runRounds alg G i true) q
    have hzq_lt : z < q := lt_of_le_of_lt hle hlt
    exact le_antisymm hle (by
      set qz := treeRoot (runRounds alg G i true).parent z
      have hqzC : qz ∈ constituentRoots alg G i k r := by
        refine mem_constituentRoots.mpr ⟨isRoot_iff.mpr (isRoot_treeRoot hpi z), ?_⟩
        rw [← treeRoot_runRounds_mono_eq hR G (by omega : i ≤ k) z,
          treeRoot_runRounds_mono_eq hR G (by omega : i + 1 ≤ k) z,
          runRounds_succ alg i true, roundStep_parent, shortcutStep_R_RA hR,
          treeRoot_shortcut hpci, treeRoot_parent hpci q,
          ← treeRoot_shortcut hpci, ← shortcutStep_R_RA hR, ← roundStep_parent,
          ← runRounds_succ alg i true, ← treeRoot_runRounds_mono_eq hR G (by omega : i + 1 ≤ k) q]
        exact (mem_constituentRoots.mp (Finset.mem_erase.mp hq).2).2
      by_cases hqzR : qz = R i
      · exact hqzR ▸ treeRoot_le hpi z
      · have hqzP : qz ∈ Pass i := Finset.mem_erase.mpr ⟨hqzR, hqzC⟩
        have hqz_pass := ((hPass_step i hji hik).2.2 qz hqzP).1
        have hqz_ne_q : qz ≠ q := fun h ↦ not_lt_of_ge (h ▸ treeRoot_le hpi z) hzq_lt
        exact ((no_consecutive_passive hR G (by omega : 2 < i + 1) hqz_ne_q.symm
          (by simpa only [Nat.add_sub_cancel] using hq_pass)
          (by simpa only [Nat.add_sub_cancel] using hqz_pass)).2.1
          (by simpa only [Nat.add_sub_cancel] using (mem_treeVerts.mpr rfl :
            z ∈ treeVerts (runRounds alg G i true).parent qz))).elim)
  -- Shared helper: any vertex in `T_x` of depth `≤ 1` has parent `x`.
  have hpar_of_le1 : ∀ {p : V → V}, IsMinLabeling p → ∀ {x b : V}, isRoot p x →
      b ∈ treeVerts p x → treeDepth p b ≤ 1 → p b = x := by
    intro p hp x b hx hb hd
    by_cases hbx : b = x
    · rw [hbx]; exact isRoot_iff.mp hx
    · have hne : p b ≠ b := fun hr ↦
        hbx ((treeRoot_of_isRoot hp hr).symm.trans (mem_treeVerts.mp hb))
      have hd0 : treeDepth p (p b) = 0 := by rw [treeDepth_of_ne hp hne] at hd; omega
      have hrp := (treeDepth_eq_zero_iff hp).mp hd0
      have := treeRoot_of_isRoot hp hrp
      rw [treeRoot_parent hp b, mem_treeVerts.mp hb] at this
      exact this.symm
  -- **Key fact (for both `R` and `RA`)**: every `q ∈ Pass i` (`j ≤ i < k`) has a current edge
  -- in round `i` connecting `T_q` to `T_i`.
  have hex_edge_to_active : ∀ i, j ≤ i → i < k → ∀ q ∈ Pass i,
      ∃ a b : V, s(a, b) ∈ (runRounds alg G i true).edges ∧
        a ∈ treeVerts (runRounds alg G i true).parent q ∧
        b ∈ treeVerts (runRounds alg G i true).parent (R i) := by
    intro i hji hik q hq
    suffices hdown : ∀ (d : ℕ) (m : ℕ), j ≤ m → m + d < k → q ∈ Pass (m + d) →
        (∃ a b : V, s(a, b) ∈ (runRounds alg G (m + d) true).edges ∧
          a ∈ treeVerts (runRounds alg G (m + d) true).parent q ∧
          b ∈ treeVerts (runRounds alg G (m + d) true).parent (R (m + d))) →
        ∃ a b : V, s(a, b) ∈ (runRounds alg G m true).edges ∧
          a ∈ treeVerts (runRounds alg G m true).parent q ∧
          b ∈ treeVerts (runRounds alg G m true).parent (R m) by
      have hnot_k : q ∉ Pass k := by
        intro hqk
        have hq_in := (Finset.mem_erase.mp hqk).2
        have hp_k := isMinLabeling_runRounds alg G k true
        have hqr : q = r := by
          have := (mem_constituentRoots.mp hq_in).2
          rwa [treeRoot_of_isRoot hp_k (isRoot_iff.mp (mem_constituentRoots.mp hq_in).1)] at this
        exact (Finset.mem_erase.mp hqk).1 (hqr.trans hRk.symm)
      have hex_m : ∃ m, i ≤ m ∧ m < k ∧ q ∈ Pass m ∧ q ∉ Pass (m + 1) := by
        have hsub : ∀ s, s ≤ k - i → ∀ d, k - i - d = s → i + d ≤ k → q ∈ Pass (i + d) →
            ∃ m, i + d ≤ m ∧ m < k ∧ q ∈ Pass m ∧ q ∉ Pass (m + 1) := by
          intro s
          induction s with
          | zero =>
            intro _ d hd hle hqd
            have : i + d = k := by omega
            rw [this] at hqd; exact (hnot_k hqd).elim
          | succ s ihs =>
            intro hs d hd hle hqd
            by_cases hnext : q ∈ Pass (i + d + 1)
            · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := ihs (by omega) (d + 1) (by omega) (by omega)
                (by simpa only [Nat.add_assoc] using hnext)
              exact ⟨m, by omega, hm2, hm3, hm4⟩
            · exact ⟨i + d, le_rfl, by omega, hqd, hnext⟩
        exact hsub (k - i) le_rfl 0 (by omega) (by omega) (by simpa using hq)
      obtain ⟨m, him, hmk, hqm, hq_not_m1⟩ := hex_m
      have hqm_pass : isPassiveTree alg G m q := ((hPass_step m (by omega) hmk).2.2 q hqm).1
      have hqm_merge : treeRoot (runRounds alg G (m + 1) true).parent q = R (m + 1) := by
        rcases ((hPass_step m (by omega) hmk).2.2 q hqm).2 with h | h
        · exact h
        · exact (hq_not_m1 h).elim
      have hpm := isMinLabeling_runRounds alg G m true
      have hpcm := isMinLabeling_connectStep alg hpm
      have hsm := hR_spec m (by omega) hmk.le
      have hedge_m : ∃ a b : V, s(a, b) ∈ (runRounds alg G m true).edges ∧
          a ∈ treeVerts (runRounds alg G m true).parent q ∧
          b ∈ treeVerts (runRounds alg G m true).parent (R m) := by
        by_cases hq_new : q = R (m + 1)
        · have hne_Rm : R (m + 1) ≠ R m := hq_new ▸ (Finset.mem_erase.mp hqm).1
          have hnr := new_root_from_passive hR G (by omega) hmk hsm.2.1 hsm.1 hsm.2.2.2
            (hR_spec (m + 1) (by omega) hmk).2.1 (hR_spec (m + 1) (by omega) hmk).1
            (hR_spec (m + 1) (by omega) hmk).2.2.2 hne_Rm
          rcases hR with rfl | rfl
          · obtain ⟨a, b, hab, hpa, hpb⟩ :=
              exists_edge_of_connectStep_R G m (isActiveTree_iff.mp hsm.2.1).1
                hnr.2.2.1 hnr.2.2.2.1
            refine ⟨a, b, by rw [runRounds_R_edges]; exact hab, ?_, ?_⟩
            · rw [mem_treeVerts, ← treeRoot_parent hpm a, hpa, hq_new,
                treeRoot_of_isRoot hpm (isRoot_iff.mp (isPassiveTree_iff.mp hnr.2.1).2.1)]
            · rw [mem_treeVerts, ← treeRoot_parent hpm b, hpb,
                treeRoot_of_isRoot hpm (isRoot_iff.mp (isActiveTree_iff.mp hsm.2.1).1)]
          · have he := edge_of_connectStep_RA G m (isActiveTree_iff.mp hsm.2.1).1
              hnr.2.2.1 hnr.2.2.2.1
            refine ⟨q, R m, by rwa [hq_new],
              mem_treeVerts.mpr (treeRoot_of_isRoot hpm
                (isRoot_iff.mp (isPassiveTree_iff.mp hqm_pass).2.1)),
              mem_treeVerts.mpr (treeRoot_of_isRoot hpm
                (isRoot_iff.mp (isActiveTree_iff.mp hsm.2.1).1))⟩
        · set z := connectStep alg (runRounds alg G m true) q
          have hz_lt : z < q := by
            apply hpcm.lt_of_ne
            intro hfix
            have := hqm_merge
            rw [runRounds_succ alg m true, roundStep_parent, shortcutStep_R_RA hR,
              treeRoot_shortcut hpcm, treeRoot_of_isRoot hpcm hfix] at this
            exact hq_new this
          have hz_in_Rm : z ∈ treeVerts (runRounds alg G m true).parent (R m) := by
            set qz := treeRoot (runRounds alg G m true).parent z
            have hqzC : qz ∈ constituentRoots alg G m k r := by
              refine mem_constituentRoots.mpr ⟨isRoot_iff.mpr (isRoot_treeRoot hpm z), ?_⟩
              rw [← treeRoot_runRounds_mono_eq hR G (by omega : m ≤ k) z,
                treeRoot_runRounds_mono_eq hR G (by omega : m + 1 ≤ k) z,
                runRounds_succ alg m true, roundStep_parent, shortcutStep_R_RA hR,
                treeRoot_shortcut hpcm, treeRoot_parent hpcm q]
              have : treeRoot (connectStep alg (runRounds alg G m true)) q = R (m + 1) := by
                rwa [runRounds_succ alg m true, roundStep_parent, shortcutStep_R_RA hR,
                  treeRoot_shortcut hpcm] at hqm_merge
              rw [this, (mem_constituentRoots.mp (hR_spec (m + 1) (by omega) hmk).1).2]
            by_contra hnot
            have hqzP : qz ∈ Pass m :=
              Finset.mem_erase.mpr ⟨fun h ↦ hnot (mem_treeVerts.mpr h), hqzC⟩
            have hqz_pass := ((hPass_step m (by omega) hmk).2.2 qz hqzP).1
            have hqz_ne : qz ≠ q := fun h ↦ not_lt_of_ge (h ▸ treeRoot_le hpm z) hz_lt
            exact (no_consecutive_passive hR G (by omega : 2 < m + 1) hqz_ne.symm
              (by simpa only [Nat.add_sub_cancel] using hqm_pass)
              (by simpa only [Nat.add_sub_cancel] using hqz_pass)).2.1
              (by simpa only [Nat.add_sub_cancel] using (mem_treeVerts.mpr rfl :
                z ∈ treeVerts (runRounds alg G m true).parent qz))
          rcases hR with rfl | rfl
          · obtain ⟨b, a, hba, hpb, hpa⟩ :=
              exists_edge_of_connectStep_R G m (isPassiveTree_iff.mp hqm_pass).2.1 hz_lt rfl
            refine ⟨a, b, by rw [runRounds_R_edges, Sym2.eq_swap]; exact hba, ?_, ?_⟩
            · rw [mem_treeVerts, ← treeRoot_parent hpm a, hpa,
                treeRoot_of_isRoot hpm (isRoot_iff.mp (isPassiveTree_iff.mp hqm_pass).2.1)]
            · rw [mem_treeVerts, ← treeRoot_parent hpm b, hpb]
              exact mem_treeVerts.mp hz_in_Rm
          · have he := edge_of_connectStep_RA G m (isPassiveTree_iff.mp hqm_pass).2.1 hz_lt rfl
            exact ⟨q, z, by rwa [Sym2.eq_swap],
              mem_treeVerts.mpr (treeRoot_of_isRoot hpm
                (isRoot_iff.mp (isPassiveTree_iff.mp hqm_pass).2.1)), hz_in_Rm⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le him
      exact hdown d i hji hmk hqm hedge_m
    -- Prove `hdown` by induction on `d`: pull an edge back one round from `s + 1` to `s`.
    intro d
    induction d with
    | zero => intro m _ _ _ h; simpa using h
    | succ d ih =>
      intro m hjm hmdk hqs1 hex
      set s := m + d
      have hs_eq : m + (d + 1) = s + 1 := by omega
      rw [hs_eq] at hqs1 hex
      rcases (hPass_step s (by omega) (by omega)).2.1 q hqs1 with ⟨hqs, hq_pass_s1, hq_pass_s⟩
      apply ih m hjm (by omega) hqs
      rcases hex with ⟨a, b, hab, ha_s1, hb_s1⟩
      have hps := isMinLabeling_runRounds alg G s true
      have hps1 := isMinLabeling_runRounds alg G (s + 1) true
      have hpull : ∀ {x y : V}, s(x, y) ∈ (runRounds alg G s true).edges →
          x ∈ treeVerts (runRounds alg G s true).parent q →
          y ∈ treeVerts (runRounds alg G (s + 1) true).parent (R (s + 1)) →
          y ∈ treeVerts (runRounds alg G s true).parent (R s) := by
        intro x y hxy hx_s hy_s1
        set qy := treeRoot (runRounds alg G s true).parent y
        have hqyC : qy ∈ constituentRoots alg G s k r := by
          refine mem_constituentRoots.mpr ⟨isRoot_iff.mpr (isRoot_treeRoot hps y), ?_⟩
          rw [← treeRoot_runRounds_mono_eq hR G (by omega : s ≤ k) y,
            treeRoot_runRounds_mono_eq hR G (by omega : s + 1 ≤ k) y,
            mem_treeVerts.mp hy_s1, (mem_constituentRoots.mp (hR_spec (s + 1) (by omega)
              (by omega)).1).2]
        by_contra hnot
        have hqyP : qy ∈ Pass s :=
          Finset.mem_erase.mpr ⟨fun h ↦ hnot (mem_treeVerts.mpr h), hqyC⟩
        have hqy_pass := ((hPass_step s (by omega) (by omega)).2.2 qy hqyP).1
        have hqy_ne_q : qy ≠ q := by
          intro hEq
          have hy_q : treeRoot (runRounds alg G (s + 1) true).parent y = q := by
            rw [treeRoot_runRounds_step_eq hR G s y]
            change treeRoot (runRounds alg G (s + 1) true).parent qy = q
            rw [hEq, treeRoot_of_isRoot hps1 (isRoot_iff.mp (isPassiveTree_iff.mp hq_pass_s1).2.1)]
          exact (Finset.mem_erase.mp hqs1).1 (hy_q.symm.trans (mem_treeVerts.mp hy_s1))
        have hno := (no_consecutive_passive hR G (by omega : 2 < s + 1) hqy_ne_q.symm
          (by simpa only [Nat.add_sub_cancel] using hq_pass_s)
          (by simpa only [Nat.add_sub_cancel] using hqy_pass)).1
        rw [Nat.add_sub_cancel] at hno
        exact hno x y hx_s (mem_treeVerts.mpr rfl) hxy
      rcases hR with rfl | rfl
      · have hab_s : s(a, b) ∈ (runRounds .R G s true).edges := by
          rw [runRounds_R_edges] at hab ⊢; exact hab
        have ha_s : a ∈ treeVerts (runRounds .R G s true).parent q := by
          have hv := (isPassiveTree_iff.mp hq_pass_s1).2.2.2.1
          rw [Nat.add_sub_cancel] at hv
          exact hv ▸ ha_s1
        exact ⟨a, b, hab_s, ha_s, hpull hab_s ha_s hb_s1⟩
      · rw [runRounds_RA_succ_edges, mem_alterEdgesKeepLoops] at hab
        rcases hab with ⟨e', he', hmap⟩
        induction e' using Sym2.ind with
        | _ a' b' =>
          rw [Sym2.map_mk] at hmap
          have hpair : ∀ {x y : V}, s(x, y) ∈ (runRounds .RA G s true).edges →
              (runRounds .RA G (s + 1) true).parent x = a →
              (runRounds .RA G (s + 1) true).parent y = b →
              ∃ a₁ b₁ : V, s(a₁, b₁) ∈ (runRounds .RA G s true).edges ∧
                a₁ ∈ treeVerts (runRounds .RA G s true).parent q ∧
                b₁ ∈ treeVerts (runRounds .RA G s true).parent (R s) := by
            intro x y hxy hpx hpy
            have hx_s1 : x ∈ treeVerts (runRounds .RA G (s + 1) true).parent q := by
              rw [mem_treeVerts, ← treeRoot_parent hps1 x, hpx]
              exact mem_treeVerts.mp ha_s1
            have hx_s : x ∈ treeVerts (runRounds .RA G s true).parent q := by
              have hv := (isPassiveTree_iff.mp hq_pass_s1).2.2.2.1
              rw [Nat.add_sub_cancel] at hv
              exact hv ▸ hx_s1
            have hy_s1 : y ∈ treeVerts (runRounds .RA G (s + 1) true).parent (R (s + 1)) := by
              rw [mem_treeVerts, ← treeRoot_parent hps1 y, hpy]
              exact mem_treeVerts.mp hb_s1
            exact ⟨x, y, hxy, hx_s, hpull hxy hx_s hy_s1⟩
          rcases Sym2.eq_iff.mp hmap with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact hpair he' h1' h2'
          · exact hpair (by rwa [Sym2.eq_swap]) h2' h1'
  -- Now finish separately for `alg = .R` and `alg = .RA`!
  rcases hR with rfl | rfl
  · -- **Case `alg = .R`**: track primary passive trees (edge to depth `≤ 1` of `T_i`) and show no
    -- two consecutive root changes occur.
    let isPrimary : ℕ → V → Prop := fun i q ↦
      ∃ a b : V, s(a, b) ∈ G.edgeFinset ∧
        a ∈ treeVerts (runRounds .R G i true).parent q ∧
        b ∈ treeVerts (runRounds .R G i true).parent (R i) ∧
        treeDepth (runRounds .R G i true).parent b ≤ 1
    -- Helper R1: consequences of `isPrimary i q` for `q ∈ Pass i`.
    have hprimary_step : ∀ i, j ≤ i → i < k → ∀ {q : V}, q ∈ Pass i → isPrimary i q →
        (R i < q →
          connectStep .R (runRounds .R G i true) q = R i ∧ q ∉ Pass (i + 1)) ∧
        (q ∈ Pass (i + 1) →
          R (i + 1) ≠ R i ∧ R (i + 1) < q ∧ isPrimary (i + 1) q) := by
      intro i hji hik q hq ⟨a, b, hab, ha, hb, hdb⟩
      have hpi := isMinLabeling_runRounds .R G i true
      have hs := hR_spec i hji hik.le
      have hq_pass := ((hPass_step i hji hik).2.2 q hq).1
      have hq_root := (isPassiveTree_iff.mp hq_pass).2.1
      have hq_flat := (isPassiveTree_flat_and_connect (Or.inl rfl) G hq_pass).2.1
      have hpa : (runRounds .R G i true).parent a = q :=
        hpar_of_le1 hpi hq_root ha ((treeDepth_le_treeHeight ha).trans hq_flat)
      have hpb : (runRounds .R G i true).parent b = R i :=
        hpar_of_le1 hpi (isActiveTree_iff.mp hs.2.1).1 hb hdb
      have hgt_case : R i < q →
          connectStep .R (runRounds .R G i true) q = R i ∧ q ∉ Pass (i + 1) := by
        intro hlt
        have hle : connectStep .R (runRounds .R G i true) q ≤ R i :=
          connectStep_lt_of_edge_R_RA (Or.inl rfl) G i (isActiveTree_iff.mp hs.2.1).1 hq_root hlt
            (by rw [runRounds_R_edges, Sym2.eq_swap]; exact hab) hpb hpa (fun h ↦ by cases h)
        have heq_R : connectStep .R (runRounds .R G i true) q = R i :=
          hconn_eq_R_of_le i hji hik hq hlt hle
        refine ⟨heq_R, fun hq1 ↦ ?_⟩
        have hq1_pass := ((hPass_step i hji hik).2.1 q hq1).2.1
        have hfix := (isPassiveTree_flat_and_connect (Or.inl rfl) G hq1_pass).2.2.1 q
          (by simpa only [Nat.add_sub_cancel] using (mem_treeVerts.mpr
            (treeRoot_of_isRoot hpi (isRoot_iff.mp hq_root))))
        rw [Nat.add_sub_cancel, isRoot_iff.mp hq_root] at hfix
        exact hlt.ne (heq_R.symm.trans hfix)
      refine ⟨hgt_case, fun hq1 ↦ ?_⟩
      have hq_lt_R : q < R i := by
        rcases lt_or_gt_of_ne (Finset.mem_erase.mp hq).1 with hlt | hgt
        · exact hlt
        · exact ((hgt_case hgt).2 hq1).elim
      have hR_le_q : R (i + 1) ≤ q := by
        rw [← (hR_conn i hji hik).1]
        exact connectStep_lt_of_edge_R_RA (Or.inl rfl) G i hq_root
          (isActiveTree_iff.mp hs.2.1).1 hq_lt_R (by rw [runRounds_R_edges]; exact hab)
          hpa hpb (fun h ↦ by cases h)
      have hR_ne : R (i + 1) ≠ R i := (lt_of_le_of_lt hR_le_q hq_lt_R).ne
      have hR_lt_q : R (i + 1) < q :=
        lt_of_le_of_ne hR_le_q (Finset.mem_erase.mp hq1).1.symm
      have hq1_pass := ((hPass_step i hji hik).2.1 q hq1).2.1
      have ha1 : a ∈ treeVerts (runRounds .R G (i + 1) true).parent q := by
        have hv := (isPassiveTree_iff.mp hq1_pass).2.2.2.1
        rw [Nat.add_sub_cancel] at hv
        exact hv.symm ▸ ha
      have ⟨hb1, hdb1⟩ := hstep_depth i hji hik hb
      refine ⟨hR_ne, hR_lt_q, a, b, hab, ha1, hb1, ?_⟩
      simp only [hR_ne, ↓reduceIte] at hdb1
      omega
    -- Helper R2: if `R (i + 1) = R i`, then every `q ∈ Pass (i + 1)` is primary at `i + 1`.
    have hprimary_after_same : ∀ i, j ≤ i → i < k → R (i + 1) = R i →
        ∀ q ∈ Pass (i + 1), isPrimary (i + 1) q := by
      intro i hji hik hReq q hq1
      rcases (hPass_step i hji hik).2.1 q hq1 with ⟨hq, hq1_pass, _⟩
      obtain ⟨a, b, hab, ha, hb⟩ := hex_edge_to_active i hji hik q hq
      rw [runRounds_R_edges] at hab
      have ha1 : a ∈ treeVerts (runRounds .R G (i + 1) true).parent q := by
        have hv := (isPassiveTree_iff.mp hq1_pass).2.2.2.1
        rw [Nat.add_sub_cancel] at hv
        exact hv.symm ▸ ha
      have ⟨hb1, hdb1⟩ := hstep_depth i hji hik hb
      have hdb_le2 : treeDepth (runRounds .R G i true).parent b ≤ 2 :=
        (treeDepth_le_treeHeight hb).trans (hR_spec i hji hik.le).2.2.1
      simp only [hReq, ↓reduceIte, add_zero] at hdb1
      exact ⟨a, b, hab, ha1, hb1, by omega⟩
    -- Helper R3: no two consecutive root changes in `R` (`R(i+1) ≠ R(i) → R(i+2) = R(i+1)`).
    have hno_two_changes : ∀ i, j ≤ i → i + 1 < k → R (i + 1) ≠ R i → R (i + 2) = R (i + 1) := by
      intro i hji hi1k hne1
      by_contra hne2
      have hi2 : 2 ≤ i := le_trans (Nat.le_max_left 2 (k - 5)) hji
      have hs0 := hR_spec i hji (by omega)
      have hs1 := hR_spec (i + 1) (by omega) (by omega)
      have hs2 := hR_spec (i + 2) (by omega) (by omega)
      have hnr1 := new_root_from_passive (Or.inl rfl) G hi2 (by omega)
        hs0.2.1 hs0.1 hs0.2.2.2 hs1.2.1 hs1.1 hs1.2.2.2 hne1
      have hnr2 := new_root_from_passive (Or.inl rfl) G (by omega) hi1k
        hs1.2.1 hs1.1 hs1.2.2.2 hs2.2.1 hs2.1 hs2.2.2.2 hne2
      set q := R (i + 2)
      have hqP1 : q ∈ Pass (i + 1) := Finset.mem_erase.mpr ⟨hne2, hnr2.1⟩
      rcases (hPass_step i hji (by omega)).2.1 q hqP1 with ⟨hqP0, hq_pass1, hq_pass0⟩
      obtain ⟨a, b, hab, hpa1, hpb1⟩ := exists_edge_of_connectStep_R G (i + 1)
        (isActiveTree_iff.mp hs1.2.1).1 hnr2.2.2.1 hnr2.2.2.2.1
      have hpi0 := isMinLabeling_runRounds .R G i true
      have hpi1 := isMinLabeling_runRounds .R G (i + 1) true
      have ha1 : a ∈ treeVerts (runRounds .R G (i + 1) true).parent q := by
        rw [mem_treeVerts, ← treeRoot_parent hpi1 a, hpa1,
          treeRoot_of_isRoot hpi1 (isRoot_iff.mp (isPassiveTree_iff.mp hq_pass1).2.1)]
      have ha0 : a ∈ treeVerts (runRounds .R G i true).parent q := by
        have hv := (isPassiveTree_iff.mp hq_pass1).2.2.2.1
        rw [Nat.add_sub_cancel] at hv
        exact hv ▸ ha1
      have hpa0 : (runRounds .R G i true).parent a = q := by
        have hfc := (isPassiveTree_flat_and_connect (Or.inl rfl) G hq_pass1).2.2.2
        rw [Nat.add_sub_cancel] at hfc
        exact hfc a ha0
      have hb1 : b ∈ treeVerts (runRounds .R G (i + 1) true).parent (R (i + 1)) := by
        rw [mem_treeVerts, ← treeRoot_parent hpi1 b, hpb1,
          treeRoot_of_isRoot hpi1 (isRoot_iff.mp (isActiveTree_iff.mp hs1.2.1).1)]
      have hb0 : b ∈ treeVerts (runRounds .R G i true).parent (R i) := by
        set qb := treeRoot (runRounds .R G i true).parent b
        have hqbC : qb ∈ constituentRoots .R G i k r := by
          refine mem_constituentRoots.mpr ⟨isRoot_iff.mpr (isRoot_treeRoot hpi0 b), ?_⟩
          rw [← treeRoot_runRounds_mono_eq (Or.inl rfl) G (by omega : i ≤ k) b,
            treeRoot_runRounds_mono_eq (Or.inl rfl) G (by omega : i + 1 ≤ k) b,
            mem_treeVerts.mp hb1, (mem_constituentRoots.mp hs1.1).2]
        by_contra hnot
        have hqbP : qb ∈ Pass i :=
          Finset.mem_erase.mpr ⟨fun h ↦ hnot (mem_treeVerts.mpr h), hqbC⟩
        have hqb_pass := ((hPass_step i hji (by omega)).2.2 qb hqbP).1
        have hqb_ne_q : qb ≠ q := by
          intro hEq
          have hb_q : treeRoot (runRounds .R G (i + 1) true).parent b = q := by
            rw [treeRoot_runRounds_step_eq (Or.inl rfl) G i b]
            change treeRoot (runRounds .R G (i + 1) true).parent qb = q
            rw [hEq, treeRoot_of_isRoot hpi1 (isRoot_iff.mp (isPassiveTree_iff.mp hq_pass1).2.1)]
          exact hne2 (hb_q.symm.trans (mem_treeVerts.mp hb1))
        have hno := (no_consecutive_passive (Or.inl rfl) G (by omega : 2 < i + 1) hqb_ne_q.symm
          (by simpa only [Nat.add_sub_cancel] using hq_pass0)
          (by simpa only [Nat.add_sub_cancel] using hqb_pass)).1
        rw [Nat.add_sub_cancel, runRounds_R_edges] at hno
        exact hno a b ha0 (mem_treeVerts.mpr rfl) hab
      have hdb1_le1 : treeDepth (runRounds .R G (i + 1) true).parent b ≤ 1 := by
        by_cases hbr : b = R (i + 1)
        · rw [hbr, treeDepth_of_isRoot (isRoot_iff.mp (isActiveTree_iff.mp hs1.2.1).1)]; omega
        · have hne : (runRounds .R G (i + 1) true).parent b ≠ b := by rw [hpb1]; exact Ne.symm hbr
          rw [treeDepth_of_ne hpi1 hne, hpb1,
            treeDepth_of_isRoot (isRoot_iff.mp (isActiveTree_iff.mp hs1.2.1).1)]
      have hdb0_le1 : treeDepth (runRounds .R G i true).parent b ≤ 1 := by
        have hst := (hstep_depth i hji (by omega) hb0).2
        simp only [hne1, ↓reduceIte] at hst
        omega
      have hpb0 : (runRounds .R G i true).parent b = R i :=
        hpar_of_le1 hpi0 (isActiveTree_iff.mp hs0.2.1).1 hb0 hdb0_le1
      have hdrop : connectStep .R (runRounds .R G i true) (R i) ≤ q :=
        connectStep_lt_of_edge_R_RA (Or.inl rfl) G i (isPassiveTree_iff.mp hq_pass0).2.1
          (isActiveTree_iff.mp hs0.2.1).1 (hnr2.2.2.1.trans hnr1.2.2.1)
          (by rw [runRounds_R_edges]; exact hab) hpa0 hpb0 (fun h ↦ by cases h)
      rw [hnr1.2.2.2.1] at hdrop
      exact not_lt_of_ge hdrop hnr2.2.2.1
    -- Combine R1–R3 on `j .. j + 4`:
    by_cases h1 : R (j + 1) = R j
    · -- Subcase 1: every `q ∈ Pass (j + 1)` is primary at `j + 1`.
      have hprim1 := hprimary_after_same j le_rfl (by omega) h1
      by_cases h2 : R (j + 2) = R (j + 1)
      · apply hcontra_j3
        ext q; simp only [Finset.notMem_empty, iff_false]
        intro hq3
        have hq2 := hPass_anti (j + 2) (j + 3) (by omega) (by omega) (by omega) hq3
        have hq1 := ((hPass_step (j + 1) (by omega) (by omega)).2.1 q hq2).1
        exact ((hprimary_step (j + 1) (by omega) (by omega) hq1 (hprim1 q hq1)).2 hq2).1 h2
      · apply hcontra_j3
        ext q; simp only [Finset.notMem_empty, iff_false]
        intro hq3
        have hq2 := ((hPass_step (j + 2) (by omega) (by omega)).2.1 q hq3).1
        have hq1 := ((hPass_step (j + 1) (by omega) (by omega)).2.1 q hq2).1
        have ⟨_, hlt2, hprim2⟩ :=
          (hprimary_step (j + 1) (by omega) (by omega) hq1 (hprim1 q hq1)).2 hq2
        exact ((hprimary_step (j + 2) (by omega) (by omega) hq2 hprim2).1 hlt2).2 hq3
    · -- Subcase 2: `R (j + 1) ≠ R j` ⇒ `R (j + 2) = R (j + 1)` ⇒ `Pass (j + 2)` is primary.
      have h2 : R (j + 2) = R (j + 1) := hno_two_changes j le_rfl (by omega) h1
      have hprim2 := hprimary_after_same (j + 1) (by omega) (by omega) h2
      by_cases h3 : R (j + 3) = R (j + 2)
      · apply hcontra_j3
        ext q; simp only [Finset.notMem_empty, iff_false]
        intro hq3
        have hq2 := ((hPass_step (j + 2) (by omega) (by omega)).2.1 q hq3).1
        exact ((hprimary_step (j + 2) (by omega) (by omega) hq2 (hprim2 q hq2)).2 hq3).1 h3
      · have h4 : R (j + 4) = R (j + 3) := hno_two_changes (j + 2) (by omega) (by omega) h3
        refine hcontra_direct_j3 h4 fun q hq3 ↦ ?_
        have hq2 := ((hPass_step (j + 2) (by omega) (by omega)).2.1 q hq3).1
        have ⟨_, hlt3, hprim3⟩ :=
          (hprimary_step (j + 2) (by omega) (by omega) hq2 (hprim2 q hq2)).2 hq3
        exact ((hprimary_step (j + 3) (by omega) (by omega) hq3 hprim3).1 hlt3).1
  · -- **Case `alg = .RA`**: edge alteration halves endpoint depth inside `T_i` each round!
    have haltered_decay : ∀ i, j ≤ i → i < k → ∀ {q : V} {D : ℕ}, q ∈ Pass (i + 1) →
        (∃ b ∈ treeVerts (runRounds .RA G i true).parent (R i),
          s(q, b) ∈ (runRounds .RA G i true).edges ∧
          treeDepth (runRounds .RA G i true).parent b ≤ D) →
        ∃ b' ∈ treeVerts (runRounds .RA G (i + 1) true).parent (R (i + 1)),
          s(q, b') ∈ (runRounds .RA G (i + 1) true).edges ∧
          treeDepth (runRounds .RA G (i + 1) true).parent b' ≤ D / 2 := by
      intro i hji hik q D hq1 ⟨b, hb, hqb, hdb⟩
      have hq1_pass := ((hPass_step i hji hik).2.1 q hq1).2.1
      have hpq1 : (runRounds .RA G (i + 1) true).parent q = q :=
        isRoot_iff.mp (isPassiveTree_iff.mp hq1_pass).2.1
      have hpi1 := isMinLabeling_runRounds .RA G (i + 1) true
      set b' := (runRounds .RA G (i + 1) true).parent b
      have he1 : s(q, b') ∈ (runRounds .RA G (i + 1) true).edges := by
        rw [runRounds_RA_succ_edges, mem_alterEdgesKeepLoops]
        exact ⟨s(q, b), hqb, by rw [Sym2.map_mk, hpq1]⟩
      have ⟨hb1, hdb1⟩ := hstep_depth i hji hik hb
      have hb'1 : b' ∈ treeVerts (runRounds .RA G (i + 1) true).parent (R (i + 1)) := by
        rw [mem_treeVerts, treeRoot_parent hpi1 b]; exact mem_treeVerts.mp hb1
      have hdb1_le : treeDepth (runRounds .RA G (i + 1) true).parent b ≤ (D + 2) / 2 := by
        split_ifs at hdb1 <;> omega
      have hdb' : treeDepth (runRounds .RA G (i + 1) true).parent b' ≤ D / 2 := by
        by_cases hbr : (runRounds .RA G (i + 1) true).parent b = b
        · have : treeDepth (runRounds .RA G (i + 1) true).parent b' = 0 := by
            dsimp only [b']; rw [hbr]; exact treeDepth_of_isRoot hbr
          omega
        · have hstep_b := treeDepth_of_ne hpi1 hbr
          change treeDepth (runRounds .RA G (i + 1) true).parent b =
            treeDepth (runRounds .RA G (i + 1) true).parent b' + 1 at hstep_b
          omega
      exact ⟨b', hb'1, he1, hdb'⟩
    -- Base at `j`: every `q ∈ Pass j` has an edge `s(q, b) ∈ E_j` with `b ∈ T_j`, depth `≤ 2`.
    have hbase_j : ∀ q ∈ Pass j, ∃ b ∈ treeVerts (runRounds .RA G j true).parent (R j),
        s(q, b) ∈ (runRounds .RA G j true).edges ∧
        treeDepth (runRounds .RA G j true).parent b ≤ 2 := by
      intro q hq
      obtain ⟨a, b, hab, ha, hb⟩ := hex_edge_to_active j le_rfl (by omega) q hq
      have hq_pass := ((hPass_step j le_rfl (by omega)).2.2 q hq).1
      have hq_flat := (isPassiveTree_flat_and_connect (Or.inr rfl) G hq_pass).2.1
      have haq : a = q := edge_endpoint_eq_root_of_flat_RA G j (by omega) hq_flat ha hab
        (Sym2.mem_mk_left a b)
      subst haq
      exact ⟨b, hb, hab, (treeDepth_le_treeHeight hb).trans (hR_spec j le_rfl (by omega)).2.2.1⟩
    -- Decay twice: every `q ∈ Pass (j + 2)` has direct edge `s(q, R (j + 2)) ∈ E_{j+2}`!
    have hedge_j2 : ∀ q ∈ Pass (j + 2), s(q, R (j + 2)) ∈ (runRounds .RA G (j + 2) true).edges := by
      intro q hq2
      have hq1 := ((hPass_step (j + 1) (by omega) (by omega)).2.1 q hq2).1
      have hq0 := ((hPass_step j le_rfl (by omega)).2.1 q hq1).1
      have h1 := haltered_decay j le_rfl (by omega) hq1 (hbase_j q hq0)
      obtain ⟨b, hb, hqb, hdb⟩ := haltered_decay (j + 1) (by omega) (by omega) hq2 h1
      have hdb0 : treeDepth (runRounds .RA G (j + 2) true).parent b = 0 :=
        Nat.eq_zero_of_le_zero hdb
      have hpb := (treeDepth_eq_zero_iff (isMinLabeling_runRounds .RA G (j + 2) true)).mp hdb0
      have hb_eq : b = R (j + 2) := by
        rw [← mem_treeVerts.mp hb, treeRoot_of_isRoot (isMinLabeling_runRounds .RA G (j + 2) true)
          hpb]
      rwa [hb_eq] at hqb
    -- Helper RA: if `q ∈ Pass i` and `s(q, R i) ∈ E_i`, then `R i < q` links `q ↦ R i` directly,
    -- and `q < R i` forces `R (i + 1) ≤ q < R i`.
    have hdirect_RA : ∀ i, j ≤ i → i < k → ∀ {q : V}, q ∈ Pass i →
        s(q, R i) ∈ (runRounds .RA G i true).edges →
        (R i < q → connectStep .RA (runRounds .RA G i true) q = R i ∧ q ∉ Pass (i + 1)) ∧
        (q ∈ Pass (i + 1) → R (i + 1) ≠ R i ∧ R (i + 1) < q) := by
      intro i hji hik q hq he
      have hpi := isMinLabeling_runRounds .RA G i true
      have hs := hR_spec i hji hik.le
      have hq_pass := ((hPass_step i hji hik).2.2 q hq).1
      have hq_root := (isPassiveTree_iff.mp hq_pass).2.1
      have hR_root := (isActiveTree_iff.mp hs.2.1).1
      have hgt : R i < q →
          connectStep .RA (runRounds .RA G i true) q = R i ∧ q ∉ Pass (i + 1) := by
        intro hlt
        have hle : connectStep .RA (runRounds .RA G i true) q ≤ R i :=
          connectStep_lt_of_edge_R_RA (Or.inr rfl) G i hR_root hq_root hlt
            (by rwa [Sym2.eq_swap]) (isRoot_iff.mp hR_root) (isRoot_iff.mp hq_root)
            (fun _ ↦ ⟨rfl, rfl⟩)
        have heq_R := hconn_eq_R_of_le i hji hik hq hlt hle
        refine ⟨heq_R, fun hq1 ↦ ?_⟩
        have hq1_pass := ((hPass_step i hji hik).2.1 q hq1).2.1
        have hfix := (isPassiveTree_flat_and_connect (Or.inr rfl) G hq1_pass).2.2.1 q
          (by simpa only [Nat.add_sub_cancel] using (mem_treeVerts.mpr
            (treeRoot_of_isRoot hpi (isRoot_iff.mp hq_root))))
        rw [Nat.add_sub_cancel, isRoot_iff.mp hq_root] at hfix
        exact hlt.ne (heq_R.symm.trans hfix)
      refine ⟨hgt, fun hq1 ↦ ?_⟩
      have hq_lt_R : q < R i := by
        rcases lt_or_gt_of_ne (Finset.mem_erase.mp hq).1 with hlt | hgt'
        · exact hlt
        · exact ((hgt hgt').2 hq1).elim
      have hR_le_q : R (i + 1) ≤ q := by
        rw [← (hR_conn i hji hik).1]
        exact connectStep_lt_of_edge_R_RA (Or.inr rfl) G i hq_root hR_root hq_lt_R he
          (isRoot_iff.mp hq_root) (isRoot_iff.mp hR_root) (fun _ ↦ ⟨rfl, rfl⟩)
      exact ⟨(lt_of_le_of_lt hR_le_q hq_lt_R).ne,
        lt_of_le_of_ne hR_le_q (Finset.mem_erase.mp hq1).1.symm⟩
    -- Finish `RA` by splitting on `R (j + 3) = R (j + 2)`.
    by_cases h3 : R (j + 3) = R (j + 2)
    · apply hcontra_j3
      ext q; simp only [Finset.notMem_empty, iff_false]
      intro hq3
      have hq2 := ((hPass_step (j + 2) (by omega) (by omega)).2.1 q hq3).1
      exact ((hdirect_RA (j + 2) (by omega) (by omega) hq2 (hedge_j2 q hq2)).2 hq3).1 h3
    · have hgt3 : ∀ q ∈ Pass (j + 3), R (j + 3) < q := fun q hq3 ↦ by
        have hq2 := ((hPass_step (j + 2) (by omega) (by omega)).2.1 q hq3).1
        exact ((hdirect_RA (j + 2) (by omega) (by omega) hq2 (hedge_j2 q hq2)).2 hq3).2
      have hedge_j3 : ∀ q ∈ Pass (j + 3),
          s(q, R (j + 3)) ∈ (runRounds .RA G (j + 3) true).edges := by
        intro q hq3
        have hq2 := ((hPass_step (j + 2) (by omega) (by omega)).2.1 q hq3).1
        have hp2 := isMinLabeling_runRounds .RA G (j + 2) true
        have hR2_root := (isActiveTree_iff.mp (hR_spec (j + 2) (by omega) (by omega)).2.1).1
        obtain ⟨b, hb, hqb, hdb⟩ := haltered_decay (j + 2) (by omega) (by omega) hq3
          ⟨R (j + 2), mem_treeVerts.mpr (treeRoot_of_isRoot hp2 (isRoot_iff.mp hR2_root)),
            hedge_j2 q hq2, by rw [treeDepth_of_isRoot (isRoot_iff.mp hR2_root)]⟩
        have hdb0 : treeDepth (runRounds .RA G (j + 3) true).parent b = 0 :=
          Nat.eq_zero_of_le_zero hdb
        have hpb := (treeDepth_eq_zero_iff (isMinLabeling_runRounds .RA G (j + 3) true)).mp hdb0
        have hb_eq : b = R (j + 3) := by
          rw [← mem_treeVerts.mp hb, treeRoot_of_isRoot (isMinLabeling_runRounds .RA G (j + 3) true)
            hpb]
        rwa [hb_eq] at hqb
      have h4 : R (j + 4) = R (j + 3) := by
        by_contra hne4
        have hs3 := hR_spec (j + 3) (by omega) (by omega)
        have hs4 := hR_spec (j + 4) (by omega) (by omega)
        have hnr4 := new_root_from_passive (Or.inr rfl) G (by omega) (by omega)
          hs3.2.1 hs3.1 hs3.2.2.2 hs4.2.1 hs4.1 hs4.2.2.2 hne4
        have hmem : R (j + 4) ∈ Pass (j + 3) := Finset.mem_erase.mpr ⟨hne4, hnr4.1⟩
        exact not_lt_of_gt (hgt3 _ hmem) hnr4.2.2.1
      refine hcontra_direct_j3 h4 fun q hq3 ↦ ?_
      exact ((hdirect_RA (j + 3) (by omega) (by omega) hq3 (hedge_j3 q hq3)).1 (hgt3 q hq3)).1

end LemmaHeight2

/-! ### Lemma 29 (`main_lemma`) and Theorem 18 (`main_result`) for Both `R` and `RA` -/

section MainLogarithmic

/-- The base `a = (4 / 3) ^ (1 / 5) ≈ 1.0592` governing the exponential decay of the potential
function in Lemma 29 and Theorem 18. -/
noncomputable def potBase : ℝ := ((4 : ℝ) / 3) ^ ((1 : ℝ) / 5)

lemma potBase_pos : 0 < potBase := by
  unfold potBase; positivity

lemma one_lt_potBase : 1 < potBase := by
  unfold potBase
  exact Real.one_lt_rpow (by norm_num) (by norm_num)

lemma potBase_pow_five : potBase ^ 5 = 4 / 3 := by
  unfold potBase
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 3)]
  norm_num

lemma potBase_le_six_fifths : potBase ≤ 6 / 5 := by
  have h5 : potBase ^ 5 ≤ ((6 : ℝ) / 5) ^ 5 := by
    rw [potBase_pow_five]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by norm_num : (0 : ℝ) ≤ 6 / 5) h5

lemma potBase_le_four_thirds : potBase ≤ 4 / 3 :=
  potBase_le_six_fifths.trans (by norm_num)

lemma potBase_sq_le_five_fourths : potBase ^ 2 ≤ 5 / 4 := by
  have h5 : (potBase ^ 2) ^ 5 ≤ ((5 : ℝ) / 4) ^ 5 := by
    have hpow : (potBase ^ 2) ^ 5 = (potBase ^ 5) ^ 2 := by ring
    rw [hpow, potBase_pow_five]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by norm_num : (0 : ℝ) ≤ 5 / 4) h5

/-- **Lemma 29**: for both algorithms `R` and `RA`, for any `k ≥ 2` and any
active tree `T` (root `r`) in round `k` in a non-singleton component,
`Φ_k(T) ≤ 2 * |T| / a ^ (k - 2)`, where `a = potBase = (4 / 3) ^ (1 / 5)`. -/
theorem main_lemma {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) {r : V}
    (hact : isActiveTree alg G k r)
    (hdeg : ∀ v ∈ treeVerts (runRounds alg G k true).parent r, ∃ w : V, G.Adj v w) :
    (treePotential alg G k r : ℝ) ≤
      2 * ((treeVerts (runRounds alg G k true).parent r).card : ℝ) / potBase ^ (k - 2) := by
  suffices hgen : ∀ n : ℕ, ∀ (k : ℕ), k ≤ n → 2 ≤ k → ∀ {r : V},
      isActiveTree alg G k r →
      (∀ v ∈ treeVerts (runRounds alg G k true).parent r, ∃ w : V, G.Adj v w) →
      (treePotential alg G k r : ℝ) * potBase ^ (k - 2) ≤
        2 * ((treeVerts (runRounds alg G k true).parent r).card : ℝ) by
    exact (le_div_iff₀ (pow_pos potBase_pos (k - 2))).mpr (hgen k k le_rfl hk hact hdeg)
  intro n
  induction n with
  | zero => intro k hle hk2; omega
  | succ n ih =>
    intro k hkn hk2 r hact hdeg
    by_cases hk_eq2 : k = 2
    · subst hk_eq2
      simp only [Nat.sub_self, pow_zero, mul_one]
      have hp2 := isMinLabeling_runRounds alg G 2 true
      have hr2 := (isActiveTree_iff.mp hact).1
      have hcard_ge2 : 2 ≤ (treeVerts (runRounds alg G 2 true).parent r).card := by
        have hr_in : r ∈ treeVerts (runRounds alg G 2 true).parent r :=
          mem_treeVerts.mpr (treeRoot_of_isRoot hp2 (isRoot_iff.mp hr2))
        have hns := no_singleton hR G (hdeg r hr_in) le_rfl
        rwa [treeRoot_of_isRoot hp2 (isRoot_iff.mp hr2)] at hns
      have hht_lt := treeHeight_lt_card_treeVerts hp2 hr2
      have hpot_le : treePotential alg G 2 r ≤
          2 * (treeVerts (runRounds alg G 2 true).parent r).card := by
        rw [treePotential_of_active hact]
        omega
      exact_mod_cast hpot_le
    · -- `k ≥ 3`: first establish the inductive bound for `Φ_i(T)` for all `2 ≤ i < k`.
      have hih_at : ∀ i, 2 ≤ i → i < k →
          (treePotentialAt alg G i k r : ℝ) * potBase ^ (i - 2) ≤
            2 * ((treeVerts (runRounds alg G k true).parent r).card : ℝ) := by
        intro i hi2 hik
        rw [treePotentialAt_eq, Nat.cast_sum, Finset.sum_mul,
          card_treeVerts_eq_sum_constituent hR G hik.le r, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun q hq ↦ ?_
        by_cases hqp : isPassiveTree alg G i q
        · rw [treePotential_of_passive hqp, Nat.cast_zero, zero_mul]
          positivity
        · have hqa : isActiveTree alg G i q :=
            isActiveTree_iff.mpr ⟨(mem_constituentRoots.mp hq).1, hqp⟩
          exact ih i (by omega) hi2 hqa fun v hv ↦
            hdeg v (treeVerts_subset_of_treeRoot_eq hR G hik.le (mem_constituentRoots.mp hq).2 hv)
      have ha1 : 1 ≤ potBase := one_lt_potBase.le
      have hpow_pos : ∀ m, (0 : ℝ) ≤ potBase ^ m := fun m ↦ pow_nonneg potBase_pos.le m
      have hPhi_self : treePotentialAt alg G k k r = treePotential alg G k r :=
        treePotentialAt_self (isActiveTree_iff.mp hact).1
      set h := treeHeight (runRounds alg G k true).parent r
      by_cases hh4 : 4 ≤ h
      · -- Case `h ≥ 4`: Corollary 26 (`high_tree_case`), `6 * Φ_k ≤ 5 * Φ_{k-1}`.
        have hpos_all : ∀ q ∈ constituentRoots alg G (k - 1) k r,
            1 ≤ treeHeight (runRounds alg G (k - 1) true).parent q := fun q hq ↦
          treeHeight_pos_of_non_isolated hR G
            (hdeg q (mem_treeVerts.mpr (mem_constituentRoots.mp hq).2)) (by omega)
            (mem_constituentRoots.mp hq).1
        have hhc := high_tree_case hR G (by omega : 2 < k) hact hpos_all hh4
        rw [hPhi_self] at hhc
        have hhcR : (treePotential alg G k r : ℝ) * (6 / 5) ≤
            (treePotentialAt alg G (k - 1) k r : ℝ) := by
          have : (6 : ℝ) * (treePotential alg G k r : ℝ) ≤
              5 * (treePotentialAt alg G (k - 1) k r : ℝ) := by exact_mod_cast hhc
          linarith
        have hpow_split : potBase ^ (k - 2) = potBase * potBase ^ (k - 1 - 2) := by
          have : k - 2 = (k - 1 - 2) + 1 := by omega
          rw [this, pow_succ, mul_comm]
        calc (treePotential alg G k r : ℝ) * potBase ^ (k - 2)
            = ((treePotential alg G k r : ℝ) * potBase) * potBase ^ (k - 1 - 2) := by
              rw [hpow_split]; ring
          _ ≤ ((treePotential alg G k r : ℝ) * (6 / 5)) * potBase ^ (k - 1 - 2) := by
              gcongr; exact potBase_le_six_fifths
          _ ≤ (treePotentialAt alg G (k - 1) k r : ℝ) * potBase ^ (k - 1 - 2) := by
              gcongr
          _ ≤ 2 * ((treeVerts (runRounds alg G k true).parent r).card : ℝ) :=
              hih_at (k - 1) (by omega) (by omega)
      · by_cases hh3 : h = 3
        · -- Case `h = 3`: Lemma 27 (`height_3`), `5 * Φ_k ≤ 4 * Φ_j` (`j = max 2 (k - 2)`).
          set j := max 2 (k - 2)
          have hh3' := height_3 hR G (by omega : 3 ≤ k) hact hh3 hdeg
          rw [hPhi_self] at hh3'
          have hhcR : (treePotential alg G k r : ℝ) * (5 / 4) ≤
              (treePotentialAt alg G j k r : ℝ) := by
            have : (5 : ℝ) * (treePotential alg G k r : ℝ) ≤
                4 * (treePotentialAt alg G j k r : ℝ) := by exact_mod_cast hh3'
            linarith
          have hkj_le : k - j ≤ 2 := by dsimp only [j]; omega
          have hpow_split : potBase ^ (k - 2) = potBase ^ (k - j) * potBase ^ (j - 2) := by
            rw [← pow_add]; congr 1; dsimp only [j]; omega
          have hpow_le : potBase ^ (k - j) ≤ 5 / 4 :=
            (pow_le_pow_right₀ ha1 hkj_le).trans potBase_sq_le_five_fourths
          calc (treePotential alg G k r : ℝ) * potBase ^ (k - 2)
              = ((treePotential alg G k r : ℝ) * potBase ^ (k - j)) * potBase ^ (j - 2) := by
                rw [hpow_split]; ring
            _ ≤ ((treePotential alg G k r : ℝ) * (5 / 4)) * potBase ^ (j - 2) := by gcongr
            _ ≤ (treePotentialAt alg G j k r : ℝ) * potBase ^ (j - 2) := by gcongr
            _ ≤ 2 * ((treeVerts (runRounds alg G k true).parent r).card : ℝ) :=
                hih_at j (by dsimp only [j]; omega) (by dsimp only [j]; omega)
        · -- Case `h ≤ 2`: split on `k = 3` vs `k ≥ 4`.
          have hh2 : h ≤ 2 := by omega
          by_cases hk3 : k = 3
          · subst hk3
            have hpk := isMinLabeling_runRounds alg G 3 true
            have hr3 := (isActiveTree_iff.mp hact).1
            have hcard_ge2 : 2 ≤ (treeVerts (runRounds alg G 3 true).parent r).card := by
              have hr_in : r ∈ treeVerts (runRounds alg G 3 true).parent r :=
                mem_treeVerts.mpr (treeRoot_of_isRoot hpk (isRoot_iff.mp hr3))
              have hns := no_singleton hR G (hdeg r hr_in) (by omega)
              rwa [treeRoot_of_isRoot hpk (isRoot_iff.mp hr3)] at hns
            have hpot3 : treePotential alg G 3 r = 3 := by
              rw [treePotential_of_active hact]; omega
            have hcardR : (2 : ℝ) ≤ (treeVerts (runRounds alg G 3 true).parent r).card := by
              exact_mod_cast hcard_ge2
            rw [hpot3]
            simp only [show 3 - 2 = 1 from rfl, pow_one, Nat.cast_ofNat]
            have hle := potBase_le_four_thirds
            linarith
          · -- `k ≥ 4`: Lemma 28 (`height_2`), `4 * Φ_k ≤ 3 * Φ_j` (`j = max 2 (k - 5)`).
            set j := max 2 (k - 5)
            have hh2' := height_2 hR G (by omega : 4 ≤ k) hact hh2 hdeg
            rw [hPhi_self] at hh2'
            have hhcR : (treePotential alg G k r : ℝ) * (4 / 3) ≤
                (treePotentialAt alg G j k r : ℝ) := by
              have : (4 : ℝ) * (treePotential alg G k r : ℝ) ≤
                  3 * (treePotentialAt alg G j k r : ℝ) := by exact_mod_cast hh2'
              linarith
            have hkj_le : k - j ≤ 5 := by dsimp only [j]; omega
            have hpow_split : potBase ^ (k - 2) = potBase ^ (k - j) * potBase ^ (j - 2) := by
              rw [← pow_add]; congr 1; dsimp only [j]; omega
            have hpow_le : potBase ^ (k - j) ≤ 4 / 3 :=
              (pow_le_pow_right₀ ha1 hkj_le).trans potBase_pow_five.le
            calc (treePotential alg G k r : ℝ) * potBase ^ (k - 2)
                = ((treePotential alg G k r : ℝ) * potBase ^ (k - j)) * potBase ^ (j - 2) := by
                  rw [hpow_split]; ring
              _ ≤ ((treePotential alg G k r : ℝ) * (4 / 3)) * potBase ^ (j - 2) := by gcongr
              _ ≤ (treePotentialAt alg G j k r : ℝ) * potBase ^ (j - 2) := by gcongr
              _ ≤ 2 * ((treeVerts (runRounds alg G k true).parent r).card : ℝ) :=
                  hih_at j (by dsimp only [j]; omega) (by dsimp only [j]; omega)

/-- **Theorem 18**: both algorithms `R` and `RA` terminate in at most
`⌈log_a n⌉ + 2` rounds (`O(lg n)` steps) on every finite simple graph `G` with `n = Fintype.card V`
vertices, where `a = potBase = (4 / 3) ^ (1 / 5)`. -/
theorem main_result {alg : Algo} (hR : alg = .R ∨ alg = .RA)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalRounds alg G ≤
      Nat.ceil (Real.logb 2 (Fintype.card V : ℝ) / Real.logb 2 potBase) + 2 := by
  set n := Fintype.card V
  set M := Nat.ceil (Real.logb 2 (n : ℝ) / Real.logb 2 potBase)
  by_cases hn2 : n < 2
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have heq : (runRounds alg G 1 true).parent = (runRounds alg G 0 true).parent := by
      funext v; exact Subsingleton.elim _ _
    exact (totalRounds_le_of_eq alg G true heq).trans (by omega)
  · have hn_ge2 : 2 ≤ n := by omega
    have hlog_a_pos : 0 < Real.logb 2 potBase :=
      Real.logb_pos (by norm_num : (1 : ℝ) < 2) one_lt_potBase
    have hlog_n_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 1 < n))
    have hM_ge : Real.logb 2 (n : ℝ) / Real.logb 2 potBase ≤ (M : ℝ) :=
      Nat.le_ceil _
    have hM_pos : 1 ≤ M := by
      have h0 : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (div_pos hlog_n_pos hlog_a_pos) hM_ge
      exact_mod_cast Nat.pos_of_ne_zero (by intro h; rw [h, Nat.cast_zero] at h0; linarith)
    set K := M + 2
    -- Show `(n : ℝ) ≤ potBase ^ M`.
    have hn_le_pow : (n : ℝ) ≤ potBase ^ M := by
      have hmul : Real.logb 2 (n : ℝ) ≤ (M : ℝ) * Real.logb 2 potBase :=
        (div_le_iff₀ hlog_a_pos).mp hM_ge
      have hlog_pow : Real.logb 2 (potBase ^ M) = (M : ℝ) * Real.logb 2 potBase := by
        rw [Real.logb_pow]
      rw [← hlog_pow] at hmul
      have hlog_le : Real.log (n : ℝ) ≤ Real.log (potBase ^ M) := by
        unfold Real.logb at hmul
        exact (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp hmul
      exact (Real.log_le_log_iff (by positivity) (pow_pos potBase_pos M)).mp hlog_le
    -- Helper: every vertex is reachable in `G` from its `treeRoot` at any round `t`.
    have hreach_root : ∀ (t : ℕ) (v : V),
        G.Reachable v (treeRoot (runRounds alg G t true).parent v) := by
      intro t v
      rw [treeRoot_eq_iterate_card]
      have hiter : ∀ m, G.Reachable v ((runRounds alg G t true).parent^[m] v) := by
        intro m
        induction m with
        | zero => exact SimpleGraph.Reachable.refl v
        | succ m ihm =>
          rw [Function.iterate_succ_apply']
          exact ihm.trans ((preservesComponents_runRounds alg G t true).parent_reachable _)
      exact hiter (Fintype.card V)
    -- Every root `r` in round `K` is passive!
    have hall_pass : ∀ r : V, isRoot (runRounds alg G K true).parent r →
        isPassiveTree alg G K r := by
      intro r hr
      by_cases hdeg_r : ∃ w : V, G.Adj r w
      · -- Non-isolated vertex: if `r` were active, Lemma 29 gives `3 ≤ Φ_K(T) ≤ 2 * n / a^M ≤ 2`.
        by_contra hnp
        have hact : isActiveTree alg G K r := isActiveTree_iff.mpr ⟨hr, hnp⟩
        have hdeg : ∀ v ∈ treeVerts (runRounds alg G K true).parent r, ∃ w : V, G.Adj v w := by
          intro v hv
          have hreach : G.Reachable v r := by
            have := hreach_root K v
            rwa [mem_treeVerts.mp hv] at this
          by_cases hvr : v = r
          · exact hvr ▸ hdeg_r
          · rcases hreach.exists_isPath with ⟨p, _⟩
            cases p with
            | nil => exact (hvr rfl).elim
            | cons hadj _ => exact ⟨_, hadj⟩
        have hml := main_lemma hR G (by omega : 2 ≤ K) hact hdeg
        have hcard_le : ((treeVerts (runRounds alg G K true).parent r).card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Finset.card_le_univ _
        have hpot_ge3 : (3 : ℝ) ≤ (treePotential alg G K r : ℝ) := by
          have : 3 ≤ treePotential alg G K r := by rw [treePotential_of_active hact]; omega
          exact_mod_cast this
        have hK_sub : K - 2 = M := by omega
        rw [hK_sub] at hml
        have hle2 : (treePotential alg G K r : ℝ) ≤ 2 := by
          calc (treePotential alg G K r : ℝ)
              ≤ 2 * ((treeVerts (runRounds alg G K true).parent r).card : ℝ) / potBase ^ M := hml
            _ ≤ 2 * (n : ℝ) / potBase ^ M :=
                div_le_div_of_nonneg_right (by linarith) (pow_nonneg potBase_pos.le M)
            _ ≤ 2 * (n : ℝ) / (n : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hn_le_pow
            _ = 2 := by field_simp
        linarith
      · -- Isolated vertex `r`: its tree is `{r}` in every round, so it is passive at `K > 2`.
        have hiso : ∀ t, treeVerts (runRounds alg G t true).parent r = {r} ∧
            (runRounds alg G t true).parent r = r := by
          intro t
          have hreach_only : ∀ v : V, G.Reachable v r → v = r := by
            intro v hv
            by_contra hne
            rcases hv.symm.exists_isPath with ⟨p, _⟩
            cases p with
            | nil => exact hne rfl
            | cons hadj _ => exact hdeg_r ⟨_, hadj⟩
          have hpr : (runRounds alg G t true).parent r = r :=
            hreach_only _ ((preservesComponents_runRounds alg G t true).parent_reachable r).symm
          have hv : treeVerts (runRounds alg G t true).parent r = {r} := by
            ext v
            simp only [mem_treeVerts, Finset.mem_singleton]
            constructor
            · intro hvr
              have := hreach_root t v
              rw [hvr] at this
              exact hreach_only v this
            · rintro rfl
              exact treeRoot_of_isRoot (isMinLabeling_runRounds alg G t true) hpr
          exact ⟨hv, hpr⟩
        refine isPassiveTree_iff.mpr ⟨by omega, hr, isRoot_iff.mpr (hiso (K - 1)).2,
          (hiso K).1.trans (hiso (K - 1)).1.symm, fun v hv ↦ ?_⟩
        rw [(hiso K).1, Finset.mem_singleton] at hv
        subst hv
        rw [(hiso K).2, (hiso (K - 1)).2]
    have hpar_eq := parent_eq_of_all_passive G hall_pass
    have hK_eq : K - 1 + 1 = K := by omega
    rw [← hK_eq] at hpar_eq
    have htot := totalRounds_le_of_eq alg G true hpar_eq
    omega

end MainLogarithmic

end

end Papers.arxiv_1812_06177
