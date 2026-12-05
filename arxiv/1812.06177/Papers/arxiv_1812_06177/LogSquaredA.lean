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

public import Papers.arxiv_1812_06177.LogSquaredAPaths

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Log-Squared `O(lg² n)` Bound for Algorithm `A` (Theorem 12 & Lemma 17)

This module formalizes Lemma 17 and Theorem 12 of S. Cliff Liu and Robert E. Tarjan,
*Simple Concurrent Labeling Algorithms for Connected Components* (`arXiv:1812.06177`).

## Main definitions

* `greenVertsInComp`: the finset of green vertices in a given connected component at round `k` of
  algorithm `A` (with loops retained for analysis).

## Main results

* `green_reduce_constant`: Lemma 17, showing `57 * ⌈lg n'⌉ + 21`
  rounds halve the green vertex count of any component starting from `n' ≥ 16`.
* `main_result2`: Theorem 12, proving
  `totalRounds .A G ≤ Nat.clog 2 n * (57 * Nat.clog 2 n + 21) + 31` (`O(lg² n)` steps) for every
  finite simple graph `G` on `n` vertices.
-/

namespace Papers.arxiv_1812_06177

public section

/-! ### Helper Summation Lemmas -/

section Helpers

private lemma sum_le_of_step_drop {a d : ℕ → ℕ} {T : ℕ}
    (hstep : ∀ i < T, a (i + 1) + d i ≤ a i) :
    ∑ i ∈ Finset.range T, d i ≤ a 0 := by
  suffices h : a T + ∑ i ∈ Finset.range T, d i ≤ a 0 by omega
  induction T with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun i hi ↦ hstep i (by omega)
    have h2 := hstep m (Nat.lt_succ_self m)
    omega

private lemma sum_le_of_step_gain {a d : ℕ → ℕ} {T : ℕ}
    (hstep : ∀ i < T, a i + d i ≤ a (i + 1)) :
    ∑ i ∈ Finset.range T, d i ≤ a T := by
  suffices h : a 0 + ∑ i ∈ Finset.range T, d i ≤ a T by omega
  induction T with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun i hi ↦ hstep i (by omega)
    have h2 := hstep m (Nat.lt_succ_self m)
    omega

private lemma sum_disjoint_list_le {V α : Type*} (S : Finset V) (f : V → ℕ)
    (paths : List α) (verts : α → Finset V)
    (hsub : ∀ x ∈ paths, verts x ⊆ S)
    (hdisj : paths.Pairwise (fun a b ↦ Disjoint (verts a) (verts b))) :
    (paths.map (fun x ↦ ∑ v ∈ verts x, f v)).sum ≤ ∑ v ∈ S, f v := by
  classical
  induction paths generalizing S with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at hdisj
    simp only [List.map_cons, List.sum_cons]
    have ha_sub : verts a ⊆ S := hsub a (List.mem_cons_self ..)
    have hrest_sub : ∀ x ∈ rest, verts x ⊆ S \ verts a := by
      intro x hx v hv
      exact Finset.mem_sdiff.mpr ⟨hsub x (List.mem_cons_of_mem _ hx) hv,
        Finset.disjoint_right.mp (hdisj.1 x hx) hv⟩
    have hrec := ih (S \ verts a) hrest_sub hdisj.2
    have hsplit : (∑ v ∈ verts a, f v) + (∑ v ∈ S \ verts a, f v) = ∑ v ∈ S, f v := by
      rw [add_comm, Finset.sum_sdiff ha_sub]
    omega

end Helpers

/-! ### Lemma 17 (`green_reduce_constant`) and Theorem 12 (`main_result2`) -/

section MainLogSquared

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The finset of green vertices in the connected component of `c` at the start of round `k` of
algorithm `A` (with loops retained for analysis). -/
noncomputable def greenVertsInComp (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) (k : ℕ) :
    Finset V :=
  let _ : DecidablePred (G.Reachable c) := Classical.decPred _
  Finset.univ.filter (fun v ↦ G.Reachable c v ∧ isGreenAltering (runRounds .A G k true) v)

lemma mem_greenVertsInComp {G : SimpleGraph V} [DecidableRel G.Adj] {c : V} {k : ℕ} {v : V} :
    v ∈ greenVertsInComp G c k ↔
      G.Reachable c v ∧ isGreenAltering (runRounds .A G k true) v := by
  classical
  simp [greenVertsInComp]

lemma greenVertsInComp_anti (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    greenVertsInComp G c k₂ ⊆ greenVertsInComp G c k₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih =>
    intro v hv
    apply ih (by omega)
    rcases mem_greenVertsInComp.mp hv with ⟨hr, hg⟩
    refine mem_greenVertsInComp.mpr ⟨hr, ?_⟩
    by_contra hred
    have hred1 : ¬ isGreenAltering (stateAfterConnectA G (k₁ + d)) v := fun h ↦
      hred ((isGreenAltering_stateAfterConnectA_iff G (k₁ + d) v).mp h)
    exact (A_color G (k₁ + d)).2.2.2.2.1 v hred1 hg

lemma compMin_mem_greenVertsInComp (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) (k : ℕ) :
    compMin G c ∈ greenVertsInComp G c k := by
  refine mem_greenVertsInComp.mpr ⟨compMin_reachable G c, isGreenAltering_iff.mpr (Or.inl ?_)⟩
  rw [isRoot_iff]
  exact parent_runRounds_compMin .A G k true c

/-- **Lemma 17**: suppose a connected component of `G` has
`n' ≥ 16` green vertices just before round `t₀` of algorithm `A` (with loops retained). Then after
at most `57 * Nat.clog 2 n' + 21` rounds (`O(lg n')`), at most `n' / 2` green vertices remain in
that component. -/
theorem green_reduce_constant (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) (t₀ : ℕ)
    (h16 : 16 ≤ (greenVertsInComp G c t₀).card) :
    2 * (greenVertsInComp G c
      (t₀ + (57 * Nat.clog 2 (greenVertsInComp G c t₀).card + 21))).card ≤
      (greenVertsInComp G c t₀).card := by
  classical
  set S₀ := greenVertsInComp G c t₀
  set n' := S₀.card
  set L := Nat.clog 2 n'
  set k := 2 * L
  set D := 20 * L + 10
  set T := 57 * L + 21
  set u := compMin G c
  by_contra hbig
  have hhalf : ∀ i < T, n' < 2 * (greenVertsInComp G c (t₀ + i)).card := by
    intro i hi
    have hle := Finset.card_le_card (greenVertsInComp_anti G c (by omega : t₀ + i ≤ t₀ + T))
    omega
  let Gt : ℕ → Finset V := fun i ↦ greenVertsInComp G c (t₀ + i)
  let p1 : ℕ → V → V := fun i ↦ (stateAfterConnectA G (t₀ + i)).parent
  let Aset : ℕ → Finset V := fun i ↦
    (noGreenChild (p1 i) (Gt i)).filter (fun v ↦ isRoot (p1 i) v ∧ v ≠ u)
  let Bset : ℕ → Finset V := fun i ↦
    (noGreenChild (p1 i) (Gt i)).filter (fun v ↦ ¬ isRoot (p1 i) v)
  let I₁ := (Finset.range T).filter (fun i ↦ n' ≤ D * (Aset i).card)
  let I₂ := (Finset.range T).filter (fun i ↦ n' ≤ D * (Bset i).card)
  let I₃ := (Finset.range T).filter (fun i ↦ D * (Aset i).card < n' ∧ D * (Bset i).card < n')
  -- Bound 1: `I₁.card ≤ D`.
  have hI₁ : I₁.card ≤ D := by
    let Rcard : ℕ → ℕ := fun i ↦ (S₀.filter (fun v ↦ isRoot (p1 i) v)).card
    have hRdrop : ∀ i < T, Rcard (i + 1) + (Aset i).card ≤ Rcard i := by
      intro i _
      set t := t₀ + i
      have hR_sub : S₀.filter (fun v ↦ isRoot (p1 (i + 1)) v) ⊆
          S₀.filter (fun v ↦ isRoot (p1 i) v) := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvS, hr_next⟩
        refine Finset.mem_filter.mpr ⟨hvS, ?_⟩
        have hr_next' : isRoot (connectStep .A (runRounds .A G (t + 1) true)) v := by
          have : t₀ + (i + 1) = t + 1 := by omega
          simpa only [p1, this, stateAfterConnectA_parent] using hr_next
        have hr_s : isRoot (runRounds .A G (t + 1) true).parent v :=
          isRoot_before_of_isRoot_connectStep .A
            (isMinLabeling_runRounds .A G (t + 1) true) hr_next'
        rw [runRounds_A_succ_parent, stateAfterShortcutA_parent] at hr_s
        have hp1_min : IsMinLabeling (p1 i) := by
          dsimp only [p1]; rw [stateAfterConnectA_parent]
          exact isMinLabeling_connectStep .A (isMinLabeling_runRounds .A G t true)
        have hr' : isRoot (shortcutStep .A (p1 i)) v := by
          simpa only [shortcutStep_A, p1, stateAfterConnectA_parent] using hr_s
        exact (isRoot_shortcutStep_iff .A hp1_min v).mp hr'
      have hA_sub : Aset i ⊆ S₀.filter (fun v ↦ isRoot (p1 i) v) := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hno, hr, _⟩
        exact Finset.mem_filter.mpr
          ⟨greenVertsInComp_anti G c (Nat.le_add_right t₀ i) (mem_noGreenChild.mp hno).1, hr⟩
      have hdisj : Disjoint (S₀.filter (fun v ↦ isRoot (p1 (i + 1)) v)) (Aset i) := by
        refine Finset.disjoint_left.mpr fun v hv1 hvA ↦ ?_
        have hr_next : isRoot (p1 (i + 1)) v := (Finset.mem_filter.mp hv1).2
        rcases Finset.mem_filter.mp hvA with ⟨hno, hr, hne_u⟩
        rcases mem_noGreenChild.mp hno with ⟨hvG, hno_child⟩
        have hcv : G.Reachable c v := (mem_greenVertsInComp.mp hvG).1
        have hmin_eq : compMin G v = u := (compMin_eq_of_reachable G hcv).symm
        have hno_all : ∀ w, isGreenAltering (stateAfterConnectA G t) w →
            ¬ isChildOf (stateAfterConnectA G t).parent w v := by
          intro w hgw hchild
          have hw_g : isGreenAltering (runRounds .A G t true) w :=
            (isGreenAltering_stateAfterConnectA_iff G t w).mp hgw
          have hpw : (stateAfterConnectA G t).parent w = v := (isChildOf_iff.mp hchild).2
          have hreach_wv : G.Reachable w v := by
            by_cases hchg : (stateAfterConnectA G t).parent w = (runRounds .A G t true).parent w
            · rw [← hpw, hchg]
              exact (preservesComponents_runRounds .A G t true).parent_reachable w
            · rw [stateAfterConnectA_parent, connectStep_A] at hchg hpw
              rcases updateParents_mem (runRounds .A G t true).parent
                  (connectMsgs (runRounds .A G t true).edges) w with h | h
              · exact (hchg h).elim
              · rcases mem_connectMsgs.mp h with ⟨_, he⟩
                rw [← hpw]
                exact ((preservesComponents_runRounds .A G t true).edge_reachable he).symm
          exact hno_child w (mem_greenVertsInComp.mpr ⟨hcv.trans hreach_wv.symm, hw_g⟩) hchild
        have hnot_root := non_green_non_root G t hr (by rw [hmin_eq]; exact hne_u) hno_all
        exact hnot_root (by simpa only [p1, t, Nat.add_assoc] using hr_next)
      calc Rcard (i + 1) + (Aset i).card
          = (S₀.filter (fun v ↦ isRoot (p1 (i + 1)) v) ∪ Aset i).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ Rcard i := Finset.card_le_card (Finset.union_subset hR_sub hA_sub)
    have hsum_A : ∑ i ∈ Finset.range T, (Aset i).card ≤ n' :=
      (sum_le_of_step_drop hRdrop).trans (Finset.card_le_card (Finset.filter_subset _ _))
    have hmul : n' * I₁.card ≤ n' * D := by
      calc n' * I₁.card
          = ∑ _i ∈ I₁, n' := by simp [mul_comm]
        _ ≤ ∑ i ∈ I₁, D * (Aset i).card := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
        _ = D * ∑ i ∈ I₁, (Aset i).card := (Finset.mul_sum ..).symm
        _ ≤ D * ∑ i ∈ Finset.range T, (Aset i).card :=
            Nat.mul_le_mul_left D (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        _ ≤ D * n' := Nat.mul_le_mul_left D hsum_A
        _ = n' * D := mul_comm D n'
    exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < n')
  -- Bound 2: `I₂.card ≤ D`.
  have hI₂ : I₂.card ≤ D := by
    let Gcard : ℕ → ℕ := fun i ↦ (Gt i).card
    have hGdrop : ∀ i < T, Gcard (i + 1) + (Bset i).card ≤ Gcard i := by
      intro i _
      set t := t₀ + i
      have hG_sub : Gt (i + 1) ⊆ Gt i :=
        greenVertsInComp_anti G c (by omega : t₀ + i ≤ t₀ + (i + 1))
      have hB_sub : Bset i ⊆ Gt i := fun v hv ↦
        (mem_noGreenChild.mp (Finset.mem_filter.mp hv).1).1
      have hdisj : Disjoint (Gt (i + 1)) (Bset i) := by
        refine Finset.disjoint_left.mpr fun v hv1 hvB ↦ ?_
        rcases Finset.mem_filter.mp hvB with ⟨hno, hnr⟩
        rcases mem_noGreenChild.mp hno with ⟨hvG, hno_child⟩
        have hcv : G.Reachable c v := (mem_greenVertsInComp.mp hvG).1
        have hgv1 : isGreenAltering (stateAfterConnectA G t) v :=
          (isGreenAltering_stateAfterConnectA_iff G t v).mpr (mem_greenVertsInComp.mp hvG).2
        have hno_all : ∀ w, isGreenAltering (stateAfterConnectA G t) w →
            ¬ isChildOf (stateAfterConnectA G t).parent w v := by
          intro w hgw hchild
          have hw_g : isGreenAltering (runRounds .A G t true) w :=
            (isGreenAltering_stateAfterConnectA_iff G t w).mp hgw
          have hpw : (stateAfterConnectA G t).parent w = v := (isChildOf_iff.mp hchild).2
          have hreach_wv : G.Reachable w v := by
            by_cases hchg : (stateAfterConnectA G t).parent w = (runRounds .A G t true).parent w
            · rw [← hpw, hchg]
              exact (preservesComponents_runRounds .A G t true).parent_reachable w
            · rw [stateAfterConnectA_parent, connectStep_A] at hchg hpw
              rcases updateParents_mem (runRounds .A G t true).parent
                  (connectMsgs (runRounds .A G t true).edges) w with h | h
              · exact (hchg h).elim
              · rcases mem_connectMsgs.mp h with ⟨_, he⟩
                rw [← hpw]
                exact ((preservesComponents_runRounds .A G t true).edge_reachable he).symm
          exact hno_child w (mem_greenVertsInComp.mpr ⟨hcv.trans hreach_wv.symm, hw_g⟩) hchild
        have hred := A_color_turns_red_of_no_green_child_before_shortcut G t hgv1 hnr hno_all
        exact hred (by simpa only [t, Nat.add_assoc] using (mem_greenVertsInComp.mp hv1).2)
      calc Gcard (i + 1) + (Bset i).card
          = (Gt (i + 1) ∪ Bset i).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ Gcard i := Finset.card_le_card (Finset.union_subset hG_sub hB_sub)
    have hsum_B : ∑ i ∈ Finset.range T, (Bset i).card ≤ n' := by
      have h0 : Gcard 0 = n' := by simp [Gcard, Gt, S₀, n']
      rw [← h0]
      exact sum_le_of_step_drop hGdrop
    have hmul : n' * I₂.card ≤ n' * D := by
      calc n' * I₂.card
          = ∑ _i ∈ I₂, n' := by simp [mul_comm]
        _ ≤ ∑ i ∈ I₂, D * (Bset i).card := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
        _ = D * ∑ i ∈ I₂, (Bset i).card := (Finset.mul_sum ..).symm
        _ ≤ D * ∑ i ∈ Finset.range T, (Bset i).card :=
            Nat.mul_le_mul_left D (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        _ ≤ D * n' := Nat.mul_le_mul_left D hsum_B
        _ = n' * D := mul_comm D n'
    exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < n')
  -- Bound 3: `I₃.card ≤ 17 * L` via total level potential `Φ(i) = ∑ v ∈ S₀, greenLevel S₀ p_i v`.
  have hI₃ : I₃.card ≤ 17 * L := by
    let Φ : ℕ → ℕ := fun i ↦ ∑ v ∈ S₀, greenLevel S₀ (runRounds .A G (t₀ + i) true).parent v
    have hΦ_le : ∀ i, Φ i ≤ n' * L := by
      intro i
      calc Φ i
          ≤ ∑ _v ∈ S₀, L := Finset.sum_le_sum fun v hv ↦
            (greenLevel_lt_clog _ hv (by omega)).le
        _ = n' * L := by simp [n']
    have hΦ_step : ∀ i, Φ i ≤ Φ (i + 1) := by
      intro i
      refine Finset.sum_le_sum fun v _ ↦ greenLevel_mono_parent ?_
      exact (parent_monotone .A G true v).1 (by omega : t₀ + i ≤ t₀ + (i + 1))
    have hΦ_gain : ∀ i ∈ I₃, n' ≤ 17 * (Φ (i + 1) - Φ i) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiT, hAsmall, hBsmall⟩
      rw [Finset.mem_range] at hiT
      set t := t₀ + i
      set p := p1 i
      have hp_eq : p = connectStep .A (runRounds .A G t true) := stateAfterConnectA_parent G t
      have hp_min : IsMinLabeling p := by
        rw [hp_eq]; exact isMinLabeling_connectStep .A (isMinLabeling_runRounds .A G t true)
      have hGt_closed : ∀ v ∈ Gt i, p v ∈ Gt i := by
        intro v hv
        rcases mem_greenVertsInComp.mp hv with ⟨hcv, hgv⟩
        have hgv1 : isGreenAltering (stateAfterConnectA G t) v :=
          (isGreenAltering_stateAfterConnectA_iff G t v).mpr hgv
        have hp_g : isGreenAltering (runRounds .A G t true) (p v) := by
          rcases (A_color G t).2.1 v hgv1 with hr | hg
          · have hr' : p v = v := isRoot_iff.mp hr
            rw [hr']; exact hgv
          · exact (isGreenAltering_stateAfterConnectA_iff G t _).mp hg
        have hp_r : G.Reachable c (p v) := by
          by_cases hchg : p v = (runRounds .A G t true).parent v
          · rw [hchg]
            exact hcv.trans ((preservesComponents_runRounds .A G t true).parent_reachable v)
          · rw [hp_eq, connectStep_A] at hchg ⊢
            rcases updateParents_mem (runRounds .A G t true).parent
                (connectMsgs (runRounds .A G t true).edges) v with h | h
            · exact (hchg h).elim
            · rcases mem_connectMsgs.mp h with ⟨_, he⟩
              exact hcv.trans ((preservesComponents_runRounds .A G t true).edge_reachable he).symm
        exact mem_greenVertsInComp.mpr ⟨hp_r, hp_g⟩
      have hGt_half : n' < 2 * (Gt i).card := hhalf i hiT
      have hexH : ∃ H : Finset V, H ⊆ Gt i ∧ (∀ v ∈ H, p v ∈ H) ∧
          n' ≤ 2 * H.card + 1 ∧ (noGreenChild p H).card ≤ (Aset i).card + (Bset i).card := by
        by_cases hu_no : u ∈ noGreenChild p (Gt i)
        · refine ⟨(Gt i).erase u, Finset.erase_subset _ _, ?_, ?_, ?_⟩
          · intro v hv
            rcases Finset.mem_erase.mp hv with ⟨hvu, hvG⟩
            refine Finset.mem_erase.mpr ⟨?_, hGt_closed v hvG⟩
            intro hpvu
            exact (mem_noGreenChild.mp hu_no).2 v hvG (isChildOf_iff.mpr ⟨hvu, hpvu⟩)
          · have hu_in : u ∈ Gt i := compMin_mem_greenVertsInComp G c t
            rw [Finset.card_erase_of_mem hu_in]
            dsimp only [Gt] at hu_in hGt_half ⊢
            have hpos : 1 ≤ (greenVertsInComp G c (t₀ + i)).card := Finset.card_pos.mpr ⟨u, hu_in⟩
            omega
          · have hsub : noGreenChild p ((Gt i).erase u) ⊆ Aset i ∪ Bset i := by
              intro v hv
              rcases mem_noGreenChild.mp hv with ⟨hvE, hnoE⟩
              rcases Finset.mem_erase.mp hvE with ⟨hvu, hvG⟩
              have hv_noG : v ∈ noGreenChild p (Gt i) := by
                refine mem_noGreenChild.mpr ⟨hvG, fun w hwG hchild ↦ ?_⟩
                have hwu : w ≠ u := by
                  rintro rfl
                  have hpu : p u = u := by
                    rw [hp_eq]; exact connectStep_compMin .A G t true c
                  exact (isChildOf_iff.mp hchild).1 (hpu.symm.trans (isChildOf_iff.mp hchild).2)
                exact hnoE w (Finset.mem_erase.mpr ⟨hwu, hwG⟩) hchild
              by_cases hr : isRoot p v
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv_noG, hr, hvu⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv_noG, hr⟩)
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        · refine ⟨Gt i, Finset.Subset.refl _, hGt_closed, by omega, ?_⟩
          have hsub : noGreenChild p (Gt i) ⊆ Aset i ∪ Bset i := by
            intro v hv
            by_cases hr : isRoot p v
            · have hvu : v ≠ u := fun heq ↦ hu_no (heq ▸ hv)
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hr, hvu⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hr⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      obtain ⟨H, hHG, hHclosed, hHhalf, hHno⟩ := hexH
      have hsmallH : 2 * (k + 1) * (noGreenChild p H).card < H.card := by
        have h1 : 10 * (k + 1) = D := by omega
        have h2 : 10 * (k + 1) * ((Aset i).card + (Bset i).card) < 2 * n' := by
          rw [mul_add, h1]; omega
        have h3 : 10 * (k + 1) * (noGreenChild p H).card ≤
            10 * (k + 1) * ((Aset i).card + (Bset i).card) :=
          Nat.mul_le_mul_left _ hHno
        have h4 : 10 * (k + 1) * (noGreenChild p H).card =
            5 * (2 * (k + 1) * (noGreenChild p H).card) := by ring
        omega
      obtain ⟨paths, hpaths_mem, hpaths_disj, hpaths_cov⟩ :=
        disjoint_green_path hp_min hHclosed (by omega : 1 ≤ k + 1) hsmallH
      have hpath_gain : ∀ x ∈ paths,
          x.2 ≤ 4 * ∑ v ∈ treePathVerts p x.1 x.2,
            (greenLevel S₀ (shortcut p) v - greenLevel S₀ p v) := by
        intro x hx
        rcases hpaths_mem x hx with ⟨hm_ge, hm_dep, hm_sub⟩
        set b := x.1
        set m := x.2
        set k' := m - 2
        have hm_eq : m = k' + 2 := by omega
        have hk'_ge : 2 * L ≤ k' := by omega
        have hsub_S0 : treePathVerts p b (k' + 2) ⊆ S₀ := by
          rw [← hm_eq]
          exact hm_sub.trans (hHG.trans (greenVertsInComp_anti G c (Nat.le_add_right t₀ i)))
        have hnat := level_sum_increase_nat hp_min (by omega : 2 ≤ S₀.card)
          (by omega : k' + 1 ≤ treeDepth p b) hsub_S0
        have hbS0 : b ∈ S₀ :=
          hsub_S0 (mem_treePathVerts.mpr ⟨0, Nat.zero_lt_succ _, rfl⟩)
        have hℓ0 : greenLevel S₀ p b < L := greenLevel_lt_clog p hbS0 (by omega)
        have hinj : Set.InjOn (fun j : ℕ ↦ p^[j] b) (Finset.range k' : Set ℕ) := by
          intro a ha c' hc' heq
          rw [Finset.mem_coe, Finset.mem_range] at ha hc'
          dsimp only at heq
          have hda := iterate_treeDepth_sub hp_min b a
          have hdc := iterate_treeDepth_sub hp_min b c'
          rw [heq] at hda
          omega
        have himg_sub : (Finset.range k').image (fun j ↦ p^[j] b) ⊆ treePathVerts p b m := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
          exact mem_treePathVerts.mpr ⟨j, by rw [Finset.mem_range] at hj; omega, rfl⟩
        have hsum_le :
            ∑ j ∈ Finset.range k',
              (greenLevel S₀ (shortcut p) (p^[j] b) - greenLevel S₀ p (p^[j] b)) ≤
            ∑ v ∈ treePathVerts p b m, (greenLevel S₀ (shortcut p) v - greenLevel S₀ p v) := by
          rw [← Finset.sum_image (f := fun v ↦ greenLevel S₀ (shortcut p) v - greenLevel S₀ p v)
            hinj]
          exact Finset.sum_le_sum_of_subset himg_sub
        omega
      have htotal_path : (paths.map Prod.snd).sum ≤
          4 * ∑ v ∈ S₀, (greenLevel S₀ (shortcut p) v - greenLevel S₀ p v) := by
        have h1 : (paths.map Prod.snd).sum ≤
            (paths.map (fun x ↦ 4 * ∑ v ∈ treePathVerts p x.1 x.2,
              (greenLevel S₀ (shortcut p) v - greenLevel S₀ p v))).sum := by
          clear hpaths_disj hpaths_cov
          induction paths with
          | nil => simp
          | cons a rest ih =>
            simp only [List.map_cons, List.sum_cons]
            have ha := hpath_gain a (List.mem_cons_self ..)
            have hr := ih (fun x hx ↦ hpaths_mem x (List.mem_cons_of_mem _ hx))
              (fun x hx ↦ hpath_gain x (List.mem_cons_of_mem _ hx))
            omega
        have hmul_sum :
            (paths.map (fun x ↦ 4 * ∑ v ∈ treePathVerts p x.1 x.2,
              (greenLevel S₀ (shortcut p) v - greenLevel S₀ p v))).sum =
            4 * (paths.map (fun x ↦ ∑ v ∈ treePathVerts p x.1 x.2,
              (greenLevel S₀ (shortcut p) v - greenLevel S₀ p v))).sum := by
          clear h1 hpath_gain hpaths_mem hpaths_disj hpaths_cov
          induction paths with
          | nil => simp
          | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
        have hdisj_le := sum_disjoint_list_le S₀
          (fun v ↦ greenLevel S₀ (shortcut p) v - greenLevel S₀ p v)
          paths (fun x ↦ treePathVerts p x.1 x.2)
          (fun x hx ↦ (hpaths_mem x hx).2.2.trans
            (hHG.trans (greenVertsInComp_anti G c (Nat.le_add_right t₀ i))))
          hpaths_disj
        rw [hmul_sum] at h1
        omega
      have hΦ_ge : ∑ v ∈ S₀, (greenLevel S₀ (shortcut p) v - greenLevel S₀ p v) ≤
          Φ (i + 1) - Φ i := by
        have hconn_le : ∀ v ∈ S₀,
            greenLevel S₀ (runRounds .A G t true).parent v ≤ greenLevel S₀ p v := fun v _ ↦ by
          rw [hp_eq]
          exact greenLevel_mono_parent (connectStep_le .A (runRounds .A G t true) v)
        have hshort_le : ∀ v ∈ S₀,
            greenLevel S₀ p v ≤ greenLevel S₀ (shortcut p) v := fun v _ ↦
          greenLevel_mono_parent (hp_min.le _)
        have hpar_eq : (runRounds .A G (t₀ + (i + 1)) true).parent = shortcut p := by
          have : t₀ + (i + 1) = t + 1 := by omega
          rw [this, runRounds_A_succ_parent, stateAfterShortcutA_parent, hp_eq]
        have hadd : (∑ v ∈ S₀, (greenLevel S₀ (shortcut p) v - greenLevel S₀ p v)) + Φ i ≤
            Φ (i + 1) := by
          dsimp only [Φ]
          rw [hpar_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have h1 := hconn_le v hv
          have h2 := hshort_le v hv
          dsimp only [t] at h1
          omega
        omega
      omega
    let Δ : ℕ → ℕ := fun i ↦ Φ (i + 1) - Φ i
    have hstep : ∀ i < T, Φ i + Δ i ≤ Φ (i + 1) := fun i _ ↦ by
      have := hΦ_step i; dsimp only [Δ]; omega
    have hsum_Δ : ∑ i ∈ Finset.range T, Δ i ≤ n' * L :=
      (sum_le_of_step_gain hstep).trans (hΦ_le T)
    have hmul : n' * I₃.card ≤ n' * (17 * L) := by
      calc n' * I₃.card
          = ∑ _i ∈ I₃, n' := by simp [mul_comm]
        _ ≤ ∑ i ∈ I₃, 17 * Δ i := Finset.sum_le_sum hΦ_gain
        _ = 17 * ∑ i ∈ I₃, Δ i := (Finset.mul_sum ..).symm
        _ ≤ 17 * ∑ i ∈ Finset.range T, Δ i :=
            Nat.mul_le_mul_left 17 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        _ ≤ 17 * (n' * L) := Nat.mul_le_mul_left 17 hsum_Δ
        _ = n' * (17 * L) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < n')
  have hcover : Finset.range T ⊆ I₁ ∪ (I₂ ∪ I₃) := by
    intro i hi
    by_cases h1 : n' ≤ D * (Aset i).card
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h1⟩)
    · by_cases h2 : n' ≤ D * (Bset i).card
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hi, by omega, by omega⟩))
  have hcard_T : T ≤ I₁.card + I₂.card + I₃.card := by
    calc T = (Finset.range T).card := (Finset.card_range T).symm
      _ ≤ (I₁ ∪ (I₂ ∪ I₃)).card := Finset.card_le_card hcover
      _ ≤ I₁.card + (I₂ ∪ I₃).card := Finset.card_union_le _ _
      _ ≤ I₁.card + (I₂.card + I₃.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = I₁.card + I₂.card + I₃.card := by omega
  omega

/-- Helper: once a component has `≤ 15` green vertices, at most `29` additional rounds reduce it to
a single green vertex (the component minimum `compMin G c`). -/
private lemma greenVertsInComp_le_one_after_29 (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V) (t₀ : ℕ) (h15 : (greenVertsInComp G c t₀).card ≤ 15) :
    (greenVertsInComp G c (t₀ + 29)).card ≤ 1 := by
  classical
  set u := compMin G c
  let Gt : ℕ → Finset V := fun d ↦ greenVertsInComp G c (t₀ + d)
  let Rt : ℕ → Finset V := fun d ↦
    (Gt d).filter (fun v ↦ isRoot (stateAfterConnectA G (t₀ + d)).parent v ∧ v ≠ u)
  let M : ℕ → ℕ := fun d ↦ (Gt d).card + (Rt d).card
  have hM0 : M 0 ≤ 29 := by
    have hR0 : (Rt 0).card < (Gt 0).card := by
      have hu_in : u ∈ Gt 0 := compMin_mem_greenVertsInComp G c t₀
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩)
      have : u ∈ Rt 0 := heq ▸ hu_in
      exact (Finset.mem_filter.mp this).2.2 rfl
    have hG0 : (Gt 0).card ≤ 15 := by simpa only [Gt, Nat.add_zero] using h15
    dsimp only [M]
    omega
  have hdrop : ∀ d, 2 ≤ (Gt d).card → M (d + 1) + 1 ≤ M d := by
    intro d hge2
    set t := t₀ + d
    set p := (stateAfterConnectA G t).parent
    have hp_eq : p = connectStep .A (runRounds .A G t true) := stateAfterConnectA_parent G t
    have hp_min : IsMinLabeling p := by
      rw [hp_eq]; exact isMinLabeling_connectStep .A (isMinLabeling_runRounds .A G t true)
    have hGsub : Gt (d + 1) ⊆ Gt d := greenVertsInComp_anti G c (by omega)
    have hRsub : Rt (d + 1) ⊆ Rt d := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvG1, hr_next, hne⟩
      refine Finset.mem_filter.mpr ⟨hGsub hvG1, ?_, hne⟩
      have hr_next' : isRoot (connectStep .A (runRounds .A G (t + 1) true)) v := by
        have : t₀ + (d + 1) = t + 1 := by omega
        simpa only [this, stateAfterConnectA_parent] using hr_next
      have hr_s : isRoot (runRounds .A G (t + 1) true).parent v :=
        isRoot_before_of_isRoot_connectStep .A (isMinLabeling_runRounds .A G (t + 1) true) hr_next'
      rw [runRounds_A_succ_parent, stateAfterShortcutA_parent] at hr_s
      have hr' : isRoot (shortcutStep .A p) v := by
        simpa only [shortcutStep_A, hp_eq] using hr_s
      exact (isRoot_shortcutStep_iff .A hp_min v).mp hr'
    have hne_er : ((Gt d).erase u).Nonempty := by
      have hcard_er : ((Gt d).erase u).card = (Gt d).card - 1 :=
        Finset.card_erase_of_mem (compMin_mem_greenVertsInComp G c t)
      rw [← Finset.card_pos, hcard_er]
      omega
    obtain ⟨v, hvE, hv_max⟩ := Finset.exists_max_image ((Gt d).erase u) (treeDepth p) hne_er
    rcases Finset.mem_erase.mp hvE with ⟨hvu, hvG⟩
    have hno_G : ∀ w ∈ Gt d, ¬ isChildOf p w v := by
      intro w hwG hchild
      rcases isChildOf_iff.mp hchild with ⟨hwv, hpw⟩
      have hwu : w ≠ u := by
        rintro rfl
        have hpu : p u = u := by rw [hp_eq]; exact connectStep_compMin .A G t true c
        exact hwv (hpu.symm.trans hpw)
      have hle := hv_max w (Finset.mem_erase.mpr ⟨hwu, hwG⟩)
      have hne_w : p w ≠ w := fun heq ↦ hwv (heq.symm.trans hpw)
      have hdw : treeDepth p w = treeDepth p v + 1 := by rw [treeDepth_of_ne hp_min hne_w, hpw]
      omega
    have hcv : G.Reachable c v := (mem_greenVertsInComp.mp hvG).1
    have hno_all : ∀ w, isGreenAltering (stateAfterConnectA G t) w → ¬ isChildOf p w v := by
      intro w hgw hchild
      have hw_g : isGreenAltering (runRounds .A G t true) w :=
        (isGreenAltering_stateAfterConnectA_iff G t w).mp hgw
      have hpw : p w = v := (isChildOf_iff.mp hchild).2
      have hreach_wv : G.Reachable w v := by
        by_cases hchg : p w = (runRounds .A G t true).parent w
        · rw [← hpw, hchg]
          exact (preservesComponents_runRounds .A G t true).parent_reachable w
        · rw [hp_eq, connectStep_A] at hchg hpw
          rcases updateParents_mem (runRounds .A G t true).parent
              (connectMsgs (runRounds .A G t true).edges) w with h | h
          · exact (hchg h).elim
          · rcases mem_connectMsgs.mp h with ⟨_, he⟩
            rw [← hpw]
            exact ((preservesComponents_runRounds .A G t true).edge_reachable he).symm
      exact hno_G w (mem_greenVertsInComp.mpr ⟨hcv.trans hreach_wv.symm, hw_g⟩) hchild
    by_cases hr : isRoot p v
    · have hvR : v ∈ Rt d := Finset.mem_filter.mpr ⟨hvG, hr, hvu⟩
      have hv_notR1 : v ∉ Rt (d + 1) := by
        intro hv1
        have hr_next := (Finset.mem_filter.mp hv1).2.1
        have hmin_eq : compMin G v = u := (compMin_eq_of_reachable G hcv).symm
        have hnot := non_green_non_root G t hr (by rw [hmin_eq]; exact hvu) hno_all
        exact hnot (by simpa only [t, Nat.add_assoc] using hr_next)
      have hRlt : (Rt (d + 1)).card < (Rt d).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hRsub, fun heq ↦ hv_notR1 (heq ▸ hvR)⟩)
      have hGle : (Gt (d + 1)).card ≤ (Gt d).card := Finset.card_le_card hGsub
      dsimp only [M]; omega
    · have hgv1 : isGreenAltering (stateAfterConnectA G t) v :=
        (isGreenAltering_stateAfterConnectA_iff G t v).mpr (mem_greenVertsInComp.mp hvG).2
      have hred := A_color_turns_red_of_no_green_child_before_shortcut G t hgv1 hr hno_all
      have hv_notG1 : v ∉ Gt (d + 1) := fun hv1 ↦
        hred (by simpa only [t, Nat.add_assoc] using (mem_greenVertsInComp.mp hv1).2)
      have hGlt : (Gt (d + 1)).card < (Gt d).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hGsub, fun heq ↦ hv_notG1 (heq ▸ hvG)⟩)
      have hRle : (Rt (d + 1)).card ≤ (Rt d).card := Finset.card_le_card hRsub
      dsimp only [M]; omega
  by_contra hgt
  have hge_all : ∀ d ≤ 29, 2 ≤ (Gt d).card := fun d hd ↦ by
    have hle := Finset.card_le_card (greenVertsInComp_anti G c (by omega : t₀ + d ≤ t₀ + 29))
    dsimp only [Gt]
    omega
  have hind : ∀ d ≤ 29, M d + d ≤ M 0 := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hdrop d (hge_all d (by omega))
      omega
  have h29 := hind 29 le_rfl
  have hM29 : 2 ≤ M 29 := by
    have : 2 ≤ (Gt 29).card := hge_all 29 le_rfl
    dsimp only [M]; omega
  omega

/-- **Theorem 12**: on any finite simple graph `G` with `n` vertices
(`n = Fintype.card V`), algorithm `A` terminates in at most
`Nat.clog 2 n * (57 * Nat.clog 2 n + 21) + 31` rounds (`O(lg² n)` steps). -/
theorem main_result2 (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalRounds .A G ≤
      Nat.clog 2 (Fintype.card V) * (57 * Nat.clog 2 (Fintype.card V) + 21) + 31 := by
  set n := Fintype.card V
  set L := Nat.clog 2 n
  set B := 57 * L + 21
  set T₁ := L * B
  have hhalve : ∀ (c : V) (r : ℕ),
      (greenVertsInComp G c (r * B)).card ≤ 15 ∨
        2 ^ r * (greenVertsInComp G c (r * B)).card ≤ n := by
    intro c r
    induction r with
    | zero =>
      right
      simp only [pow_zero, one_mul]
      exact Finset.card_le_univ _
    | succ r ih =>
      rcases ih with h15 | hbound
      · left
        have hle := Finset.card_le_card
          (greenVertsInComp_anti G c (by nlinarith : r * B ≤ (r + 1) * B))
        exact hle.trans h15
      · by_cases hlt16 : (greenVertsInComp G c (r * B)).card ≤ 15
        · left
          have hle := Finset.card_le_card
            (greenVertsInComp_anti G c (by nlinarith : r * B ≤ (r + 1) * B))
          exact hle.trans hlt16
        · right
          have h16 : 16 ≤ (greenVertsInComp G c (r * B)).card := by omega
          have hstep := green_reduce_constant G c (r * B) h16
          have hclog_le : Nat.clog 2 (greenVertsInComp G c (r * B)).card ≤ L :=
            Nat.clog_mono_right 2 (Finset.card_le_univ _)
          have htime_le :
              r * B + (57 * Nat.clog 2 (greenVertsInComp G c (r * B)).card + 21) ≤
                (r + 1) * B := by
            have h1 : (r + 1) * B = r * B + B := by ring
            have h2 : 57 * Nat.clog 2 (greenVertsInComp G c (r * B)).card + 21 ≤ B := by
              change 57 * Nat.clog 2 (greenVertsInComp G c (r * B)).card + 21 ≤ 57 * L + 21
              omega
            omega
          have hmono := Finset.card_le_card (greenVertsInComp_anti G c htime_le)
          have h2 : 2 * (greenVertsInComp G c ((r + 1) * B)).card ≤
              (greenVertsInComp G c (r * B)).card := by omega
          calc 2 ^ (r + 1) * (greenVertsInComp G c ((r + 1) * B)).card
              = 2 ^ r * (2 * (greenVertsInComp G c ((r + 1) * B)).card) := by ring
            _ ≤ 2 ^ r * (greenVertsInComp G c (r * B)).card := Nat.mul_le_mul_left _ h2
            _ ≤ n := hbound
  have h15_all : ∀ c : V, (greenVertsInComp G c T₁).card ≤ 15 := by
    intro c
    rcases hhalve c L with h15 | hbound
    · exact h15
    · have hpow : n ≤ 2 ^ L := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp le_rfl
      have h2L_pos : 0 < 2 ^ L := Nat.two_pow_pos L
      have hbound' : 2 ^ L * (greenVertsInComp G c T₁).card ≤ n := hbound
      have hle1 : (greenVertsInComp G c T₁).card ≤ 1 := by
        by_contra h2
        have hge2 : 2 ≤ (greenVertsInComp G c T₁).card := by omega
        have hmul2 : 2 ^ L * 2 ≤ 2 ^ L * (greenVertsInComp G c T₁).card :=
          Nat.mul_le_mul_left (2 ^ L) hge2
        omega
      omega
  set T₂ := T₁ + 29
  have honly_green : ∀ x : V, isGreenAltering (runRounds .A G T₂ true) x → x = compMin G x := by
    intro x hgx
    have hle1 : (greenVertsInComp G x T₂).card ≤ 1 :=
      greenVertsInComp_le_one_after_29 G x T₁ (h15_all x)
    have hx_in : x ∈ greenVertsInComp G x T₂ :=
      mem_greenVertsInComp.mpr ⟨SimpleGraph.Reachable.refl x, hgx⟩
    have hu_in : compMin G x ∈ greenVertsInComp G x T₂ :=
      compMin_mem_greenVertsInComp G x T₂
    by_contra hne
    have h2 : 2 ≤ (greenVertsInComp G x T₂).card := by
      have hsub : ({x, compMin G x} : Finset V) ⊆ greenVertsInComp G x T₂ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hx_in
        · rw [Finset.mem_singleton.mp hz']; exact hu_in
      calc 2 = ({x, compMin G x} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ (greenVertsInComp G x T₂).card := Finset.card_le_card hsub
    omega
  have hall_1 : ∀ w : V, (runRounds .A G (T₂ + 1) true).parent w = compMin G w := by
    intro w
    set s := runRounds .A G T₂ true
    set u := compMin G w
    have hgrand : s.parent (s.parent w) = u := by
      have hg_grand : isGreenAltering s (s.parent (s.parent w)) := by
        by_cases hgw : isGreenAltering s w
        · exact (A_color_invariant G T₂).1 _ ((A_color_invariant G T₂).1 w hgw)
        · exact (A_color_invariant G T₂).2 w hgw
      have hreach_g : G.Reachable w (s.parent (s.parent w)) :=
        ((preservesComponents_runRounds .A G T₂ true).parent_reachable w).trans
          ((preservesComponents_runRounds .A G T₂ true).parent_reachable (s.parent w))
      rw [honly_green _ hg_grand, ← compMin_eq_of_reachable G hreach_g]
    set p₁ := connectStep .A s
    have hcp1_pw : p₁ (s.parent w) = u := by
      apply le_antisymm
      · exact (connectStep_le .A s (s.parent w)).trans hgrand.le
      · have hreach_pw : G.Reachable w (s.parent w) :=
          (preservesComponents_runRounds .A G T₂ true).parent_reachable w
        dsimp only [u]
        rw [compMin_eq_of_reachable G hreach_pw]
        exact compMin_le_connectStep .A G T₂ true (s.parent w)
    have hcp1_u : p₁ u = u := connectStep_compMin .A G T₂ true w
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
            ((preservesComponents_runRounds .A G T₂ true).edge_reachable he)
      have hp1_eq : p₁ w = u := by rw [honly_green _ hg_p1, hcomp_p1]
      rw [hp1_eq, hcp1_u]
  have heq : (runRounds .A G (T₂ + 2) true).parent = (runRounds .A G (T₂ + 1) true).parent := by
    funext w
    rw [hall_1 w]
    apply le_antisymm
    · exact ((parent_monotone .A G true w).1 (Nat.le_succ (T₂ + 1))).trans (hall_1 w).le
    · exact compMin_le_parent_runRounds .A G (T₂ + 2) true w
  exact totalRounds_le_of_eq .A G true heq

end MainLogSquared

end

end Papers.arxiv_1812_06177
