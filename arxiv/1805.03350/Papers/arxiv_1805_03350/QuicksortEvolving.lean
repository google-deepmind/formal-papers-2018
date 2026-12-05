module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Jose Besa, William E. Devanny, David
   Eppstein, Michael T. Goodrich, Timothy Johnson, "Optimally Sorting Evolving Data",
   arXiv:1805.03350, https://arxiv.org/abs/1805.03350. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1805_03350.QuicksortDefs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Runtime and Inversion Bounds for Evolving-Data Quicksort

This module proves the Anagnostopoulos et al. (2011) `O(n log n)` runtime and `O(n log n)`
Kendall tau distance bounds for randomized quicksort in the evolving-data comparison model
(`quicksort_evolving_time_and_inversions_whp`), unconditionally under standard Lean axioms.

## Main results

* `Papers.«arxiv-1805.03350».quicksort_evolving_time_and_inversions_whp`: for all `n ≥ 65` and
  initial permutations `l₀, l'₀ : Equiv.Perm (Fin n)`, randomized quicksort terminates in at most
  `87 * n * Nat.clog 2 n` comparisons and leaves Kendall tau distance at most
  `5280 * n * Nat.clog 2 n`, except with probability at most `2 / n^2`.
-/

public section

namespace Papers.arxiv_1805_03350

open scoped ENNReal

/-! ### Step C: Exponential Moment Bound on Per-Item Quicksort Depth (`O(n log n)` Time) -/

/-- Number of middle-half pivots in a nodup list `A`: exactly `3 * k / 4 - k / 4` pivot indices
`idx : Fin k` have rank in `[k / 4, 3 * k / 4)`. -/
private lemma card_middle_pivots {n : ℕ} (A : List (Fin n)) (hnodup : A.Nodup)
    (l' : Equiv.Perm (Fin n)) :
    let rA : Fin A.length → ℕ := fun idx ↦
      ((A.eraseIdx idx.val).filter fun y ↦
        decide ((l'.symm y).val < (l'.symm A[idx.val]).val)).length
    (Finset.univ.filter fun idx : Fin A.length ↦
        A.length / 4 ≤ rA idx ∧ rA idx < 3 * A.length / 4).card =
      3 * A.length / 4 - A.length / 4 := by
  intro rA
  have hrA_lt : ∀ idx : Fin A.length, rA idx < A.length := by
    intro idx
    have h1 := List.length_filter_le
      (fun y ↦ decide ((l'.symm y).val < (l'.symm A[idx.val]).val)) (A.eraseIdx idx.val)
    have h2 : (A.eraseIdx idx.val).length = A.length - 1 := List.length_eraseIdx_of_lt idx.isLt
    have h3 : 0 < A.length := Nat.lt_of_le_of_lt (Nat.zero_le _) idx.isLt
    dsimp only [rA]; omega
  have hrA_eq : ∀ idx : Fin A.length,
      rA idx = (A.toFinset.filter fun y ↦ (l'.symm y).val < (l'.symm A[idx.val]).val).card := by
    intro idx
    have hnd_e : (A.eraseIdx idx.val).Nodup := hnodup.eraseIdx idx.val
    have hnd_f : ((A.eraseIdx idx.val).filter fun y ↦
        decide ((l'.symm y).val < (l'.symm A[idx.val]).val)).Nodup := hnd_e.filter _
    dsimp only [rA]
    rw [← List.toFinset_card_of_nodup hnd_f]
    congr 1; ext y
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]
    constructor
    · rintro ⟨hy, hlt⟩
      refine ⟨?_, hlt⟩
      have herase : A.eraseIdx idx.val = A.take idx.val ++ A.drop (idx.val + 1) :=
        List.eraseIdx_eq_take_drop_succ A idx.val
      have hA_eq : A = A.take idx.val ++ A[idx.val] :: A.drop (idx.val + 1) := by
        rw [← List.drop_eq_getElem_cons idx.isLt, List.take_append_drop]
      rw [herase, List.mem_append] at hy
      rw [hA_eq, List.mem_append]
      exact hy.elim Or.inl (fun h ↦ Or.inr (List.mem_cons_of_mem _ h))
    · rintro ⟨hy, hlt⟩
      have hne : y ≠ A[idx.val] := fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
      have herase : A.eraseIdx idx.val = A.take idx.val ++ A.drop (idx.val + 1) :=
        List.eraseIdx_eq_take_drop_succ A idx.val
      have hA_eq : A = A.take idx.val ++ A[idx.val] :: A.drop (idx.val + 1) := by
        rw [← List.drop_eq_getElem_cons idx.isLt, List.take_append_drop]
      rw [hA_eq, List.mem_append] at hy
      rw [herase, List.mem_append]
      refine ⟨?_, hlt⟩
      rcases hy with h1 | h2
      · exact Or.inl h1
      · rcases List.mem_cons.mp h2 with heq | h3
        · exact absurd heq hne
        · exact Or.inr h3
  let g : Fin A.length → Fin A.length := fun idx ↦ ⟨rA idx, hrA_lt idx⟩
  have hginj : Function.Injective g := by
    intro i j hij
    have hval : rA i = rA j := congrArg Fin.val hij
    by_contra hne
    have hne_elem : A[i.val] ≠ A[j.val] := fun heq ↦
      hne (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq))
    have hne_rk : (l'.symm A[i.val]).val ≠ (l'.symm A[j.val]).val :=
      fun heq ↦ hne_elem (l'.symm.injective (Fin.ext heq))
    have hlt_imp : ∀ a b : Fin A.length, (l'.symm A[a.val]).val < (l'.symm A[b.val]).val →
        rA a < rA b := by
      intro a b hab
      rw [hrA_eq a, hrA_eq b]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro y hy
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, lt_trans hy.2 hab⟩
      · intro heq
        have hmem : A[a.val] ∈
            A.toFinset.filter (fun y ↦ (l'.symm y).val < (l'.symm A[b.val]).val) := by
          simp only [Finset.mem_filter, List.mem_toFinset]
          exact ⟨List.getElem_mem a.isLt, hab⟩
        rw [← heq, Finset.mem_filter] at hmem
        exact lt_irrefl _ hmem.2
    rcases lt_or_gt_of_ne hne_rk with h1 | h2
    · exact ne_of_lt (hlt_imp i j h1) hval
    · exact ne_of_gt (hlt_imp j i h2) hval
  let e : Fin A.length ≃ Fin A.length :=
    Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  have hcard_eq : (Finset.univ.filter fun idx : Fin A.length ↦
      A.length / 4 ≤ rA idx ∧ rA idx < 3 * A.length / 4).card =
      (Finset.univ.filter fun m : Fin A.length ↦
        A.length / 4 ≤ m.val ∧ m.val < 3 * A.length / 4).card := by
    refine Finset.card_bij (fun idx _ ↦ e idx) ?_ ?_ ?_
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      exact hidx
    · intro i _ j _ h; exact e.injective h
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      refine ⟨e.symm m, ?_, e.apply_symm_apply m⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : (e (e.symm m)).val = m.val := congrArg Fin.val (e.apply_symm_apply m)
      change A.length / 4 ≤ (e (e.symm m)).val ∧ (e (e.symm m)).val < 3 * A.length / 4
      rw [this]; exact hm
  rw [hcard_eq]
  have hIco : (Finset.univ.filter fun m : Fin A.length ↦
      A.length / 4 ≤ m.val ∧ m.val < 3 * A.length / 4).card =
      (Finset.Ico (A.length / 4) (3 * A.length / 4)).card := by
    refine Finset.card_bij (fun m _ ↦ m.val) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hm ⊢
      exact hm
    · intro m₁ _ m₂ _ h; exact Fin.ext h
    · intro v hv
      simp only [Finset.mem_Ico] at hv
      have hlt : v < A.length := by omega
      exact ⟨⟨v, hlt⟩, by simp [hv.1, hv.2], rfl⟩
  rw [hIco, Nat.card_Ico]

/-- Exponential moment bound on the per-item recursion depth of evolving-data quicksort:
for `n ≥ 65`, `A.Nodup`, and `x ∈ A`, `E[(8/7)^(depth x)] ≤ (8/7)^15 * |A|^6`. -/
private lemma quicksortJointPMF_depth_mgf {n : ℕ} (hn65 : 65 ≤ n) (A : List (Fin n))
    (l' : Equiv.Perm (Fin n)) (hnodup : A.Nodup) (x : Fin n) (hx : x ∈ A) :
    pmfExp (quicksortJointPMF A (by omega) l')
      (fun res ↦ (ENNReal.ofReal (8 / 7 : ℝ)) ^ (res.depth x)) ≤
      (ENNReal.ofReal (8 / 7 : ℝ)) ^ 15 * (A.length : ℝ≥0∞) ^ 6 := by
  have hn : 2 ≤ n := by omega
  let γ : ℝ := 8 / 7
  have hγ1 : (1 : ℝ) ≤ γ := by norm_num [γ]
  have hγE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal γ := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hγ1
  induction hk : A.length using Nat.strong_induction_on generalizing A l' with
  | _ k ih =>
    subst hk
    by_cases hk16 : A.length < 16
    · have hpos : 1 ≤ A.length := List.length_pos_of_mem hx
      have h1 : pmfExp (quicksortJointPMF A hn l')
          (fun res ↦ (ENNReal.ofReal γ) ^ (res.depth x)) ≤
          pmfExp (quicksortJointPMF A hn l') (fun _ ↦ (ENNReal.ofReal γ) ^ 15) :=
        pmfExp_mono_support _ fun res hsupp ↦ by
          have hd := (quicksortJointPMF_support A hn l' hnodup hsupp).2.2.2.2 x hx
          exact pow_le_pow_right₀ hγE (by omega)
      refine h1.trans ?_
      rw [pmfExp_const]
      have hlen1 : (1 : ℝ≥0∞) ≤ (A.length : ℝ≥0∞) ^ 6 :=
        one_le_pow₀ (by exact_mod_cast hpos)
      calc (ENNReal.ofReal γ) ^ 15 = (ENNReal.ofReal γ) ^ 15 * 1 := (mul_one _).symm
        _ ≤ (ENNReal.ofReal γ) ^ 15 * (A.length : ℝ≥0∞) ^ 6 :=
            mul_le_mul_of_nonneg_left hlen1 bot_le
    · push Not at hk16
      rw [quicksortJointPMF_of_gt_one (by omega), pmfExp_bind]
      let v_bad : ℝ := γ ^ 16 * (A.length : ℝ) ^ 6
      let v_good : ℝ := γ ^ 16 * ((7 / 8 : ℝ) * (A.length : ℝ)) ^ 6
      have hv_good_nn : 0 ≤ v_good := by positivity
      have hv_le : v_good ≤ v_bad := by
        dsimp only [v_good, v_bad]
        have h1 : (7 / 8 : ℝ) * (A.length : ℝ) ≤ (A.length : ℝ) := by
          have : (0 : ℝ) ≤ (A.length : ℝ) := Nat.cast_nonneg _; linarith
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 6) (by positivity)
      let rA : Fin A.length → ℕ := fun idx ↦
        ((A.eraseIdx idx.val).filter fun y ↦
          decide ((l'.symm y).val < (l'.symm A[idx.val]).val)).length
      let qsBranch : ∀ (idx : Fin A.length),
          List (Fin n) × List (Fin n) × List (Fin (n - 1)) × Equiv.Perm (Fin n) →
          PMF (QSResult n) := fun idx part ↦
        let p := A[idx.val]
        let rest := A.eraseIdx idx.val
        if hL : part.1.length < A.length then
          if hR : part.2.1.length < A.length then
            (quicksortJointPMF part.1 hn part.2.2.2).bind fun leftRes ↦
              (quicksortJointPMF part.2.1 hn leftRes.l').map fun rightRes ↦
                QSResult.mk (leftRes.out ++ p :: rightRes.out)
                  (part.2.2.1 ++ leftRes.swaps ++ rightRes.swaps)
                  rightRes.l'
                  (fun y ↦ (if y ∈ rest then 1 else 0) + leftRes.depth y + rightRes.depth y)
          else PMF.pure ⟨A, [], l', fun _ ↦ 0⟩
        else PMF.pure ⟨A, [], l', fun _ ↦ 0⟩
      have hpart_bound : ∀ (idx : Fin A.length),
          ∀ part ∈ (partitionJointPMF A[idx.val] (A.eraseIdx idx.val) hn l').support,
            pmfExp (qsBranch idx part) (fun res ↦ (ENNReal.ofReal γ) ^ (res.depth x)) ≤
              (ENNReal.ofReal γ) ^ 16 * ((max part.1.length part.2.1.length : ℕ) : ℝ≥0∞) ^ 6 := by
        intro idx part hpart
        let p := A[idx.val]
        let rest := A.eraseIdx idx.val
        rcases partitionJointPMF_support hpart with ⟨hperm_p, _, _, _, _⟩
        have hrest_len : rest.length = A.length - 1 := List.length_eraseIdx_of_lt idx.isLt
        have hlen_app : part.1.length + part.2.1.length = rest.length := by
          have := hperm_p.length_eq; rw [List.length_append] at this; exact this
        have hL : part.1.length < A.length := by omega
        have hR : part.2.1.length < A.length := by omega
        dsimp only [qsBranch]
        simp only [hL, hR, ↓reduceDIte]
        rw [pmfExp_bind]
        have hrest_nodup : rest.Nodup := hnodup.eraseIdx idx.val
        have happ_nodup : (part.1 ++ part.2.1).Nodup := hperm_p.nodup_iff.mpr hrest_nodup
        have hL_nodup : part.1.Nodup := (List.nodup_append.mp happ_nodup).1
        have hR_nodup : part.2.1.Nodup := (List.nodup_append.mp happ_nodup).2.1
        have hdisj : ∀ a ∈ part.1, ∀ b ∈ part.2.1, a ≠ b := (List.nodup_append.mp happ_nodup).2.2
        have hmax_pos : 1 ≤ max part.1.length part.2.1.length := by omega
        by_cases hx_rest : x ∈ rest
        · rcases List.mem_append.mp (hperm_p.symm.subset hx_rest) with hxL | hxR
          · have hx_notR : x ∉ part.2.1 := fun h ↦ hdisj x hxL x h rfl
            have hstep1 : pmfExp (quicksortJointPMF part.1 hn part.2.2.2) (fun leftRes ↦
                pmfExp ((quicksortJointPMF part.2.1 hn leftRes.l').map fun rightRes ↦
                  QSResult.mk (leftRes.out ++ A[idx.val] :: rightRes.out)
                    (part.2.2.1 ++ leftRes.swaps ++ rightRes.swaps) rightRes.l'
                    (fun y ↦ (if y ∈ A.eraseIdx idx.val then 1 else 0) +
                      leftRes.depth y + rightRes.depth y))
                  (fun res ↦ (ENNReal.ofReal γ) ^ (res.depth x))) ≤
                pmfExp (quicksortJointPMF part.1 hn part.2.2.2)
                  (fun leftRes ↦ ENNReal.ofReal γ * (ENNReal.ofReal γ) ^ (leftRes.depth x)) := by
              refine pmfExp_mono_support _ fun leftRes _ ↦ ?_
              rw [pmfExp_map]
              have hinner : pmfExp (quicksortJointPMF part.2.1 hn leftRes.l')
                  (fun rightRes ↦ (ENNReal.ofReal γ) ^
                    ((if x ∈ A.eraseIdx idx.val then 1 else 0) +
                      leftRes.depth x + rightRes.depth x)) ≤
                  pmfExp (quicksortJointPMF part.2.1 hn leftRes.l')
                    (fun _ ↦ ENNReal.ofReal γ * (ENNReal.ofReal γ) ^ (leftRes.depth x)) :=
                pmfExp_mono_support _ fun rightRes hright ↦ by
                  have hzR :=
                    (quicksortJointPMF_support part.2.1 hn leftRes.l' hR_nodup hright).2.2.1
                      x hx_notR
                  have hx_e : x ∈ A.eraseIdx idx.val := hx_rest
                  simp only [hx_e, ↓reduceIte, hzR, add_zero, pow_add, pow_one]
                  exact le_rfl
              exact hinner.trans (le_of_eq (pmfExp_const _ _))
            refine hstep1.trans ?_
            rw [pmfExp_mul_left]
            have hihL := ih part.1.length hL part.1 part.2.2.2 hL_nodup hxL rfl
            calc ENNReal.ofReal γ *
                  pmfExp (quicksortJointPMF part.1 hn part.2.2.2)
                    (fun res ↦ (ENNReal.ofReal γ) ^ (res.depth x))
              _ ≤ ENNReal.ofReal γ * ((ENNReal.ofReal γ) ^ 15 * (part.1.length : ℝ≥0∞) ^ 6) :=
                  mul_le_mul_of_nonneg_left hihL bot_le
              _ = (ENNReal.ofReal γ) ^ 16 * (part.1.length : ℝ≥0∞) ^ 6 := by
                  rw [← mul_assoc, ← pow_succ']
              _ ≤ (ENNReal.ofReal γ) ^ 16 *
                    ((max part.1.length part.2.1.length : ℕ) : ℝ≥0∞) ^ 6 := by
                  refine mul_le_mul_of_nonneg_left (pow_le_pow_left' ?_ 6) bot_le
                  exact_mod_cast le_max_left part.1.length part.2.1.length
          · have hx_notL : x ∉ part.1 := fun h ↦ hdisj x h x hxR rfl
            have hstep1 : pmfExp (quicksortJointPMF part.1 hn part.2.2.2) (fun leftRes ↦
                pmfExp ((quicksortJointPMF part.2.1 hn leftRes.l').map fun rightRes ↦
                  QSResult.mk (leftRes.out ++ A[idx.val] :: rightRes.out)
                    (part.2.2.1 ++ leftRes.swaps ++ rightRes.swaps) rightRes.l'
                    (fun y ↦ (if y ∈ A.eraseIdx idx.val then 1 else 0) +
                      leftRes.depth y + rightRes.depth y))
                  (fun res ↦ (ENNReal.ofReal γ) ^ (res.depth x))) ≤
                pmfExp (quicksortJointPMF part.1 hn part.2.2.2)
                  (fun _ ↦ (ENNReal.ofReal γ) ^ 16 *
                    ((max part.1.length part.2.1.length : ℕ) : ℝ≥0∞) ^ 6) := by
              refine pmfExp_mono_support _ fun leftRes hleft ↦ ?_
              have hzL :=
                (quicksortJointPMF_support part.1 hn part.2.2.2 hL_nodup hleft).2.2.1 x hx_notL
              rw [pmfExp_map]
              have heq_f : ∀ rightRes : QSResult n,
                  (ENNReal.ofReal γ) ^
                    ((if x ∈ A.eraseIdx idx.val then 1 else 0) +
                      leftRes.depth x + rightRes.depth x) =
                  ENNReal.ofReal γ * (ENNReal.ofReal γ) ^ (rightRes.depth x) := fun rightRes ↦ by
                have hx_e : x ∈ A.eraseIdx idx.val := hx_rest
                simp only [hx_e, ↓reduceIte, hzL, add_zero, pow_add, pow_one]
              simp_rw [heq_f]
              rw [pmfExp_mul_left]
              have hihR := ih part.2.1.length hR part.2.1 leftRes.l' hR_nodup hxR rfl
              calc ENNReal.ofReal γ *
                    pmfExp (quicksortJointPMF part.2.1 hn leftRes.l')
                      (fun res ↦ (ENNReal.ofReal γ) ^ (res.depth x))
                _ ≤ ENNReal.ofReal γ * ((ENNReal.ofReal γ) ^ 15 * (part.2.1.length : ℝ≥0∞) ^ 6) :=
                    mul_le_mul_of_nonneg_left hihR bot_le
                _ = (ENNReal.ofReal γ) ^ 16 * (part.2.1.length : ℝ≥0∞) ^ 6 := by
                    rw [← mul_assoc, ← pow_succ']
                _ ≤ (ENNReal.ofReal γ) ^ 16 *
                      ((max part.1.length part.2.1.length : ℕ) : ℝ≥0∞) ^ 6 := by
                    refine mul_le_mul_of_nonneg_left (pow_le_pow_left' ?_ 6) bot_le
                    exact_mod_cast le_max_right part.1.length part.2.1.length
            exact hstep1.trans (le_of_eq (pmfExp_const _ _))
        · have hx_notL : x ∉ part.1 := fun h ↦ hx_rest (hperm_p.subset (List.mem_append_left _ h))
          have hx_notR : x ∉ part.2.1 :=
            fun h ↦ hx_rest (hperm_p.subset (List.mem_append_right _ h))
          have hstep1 : pmfExp (quicksortJointPMF part.1 hn part.2.2.2) (fun leftRes ↦
              pmfExp ((quicksortJointPMF part.2.1 hn leftRes.l').map fun rightRes ↦
                QSResult.mk (leftRes.out ++ A[idx.val] :: rightRes.out)
                  (part.2.2.1 ++ leftRes.swaps ++ rightRes.swaps) rightRes.l'
                  (fun y ↦ (if y ∈ A.eraseIdx idx.val then 1 else 0) +
                    leftRes.depth y + rightRes.depth y))
                (fun res ↦ (ENNReal.ofReal γ) ^ (res.depth x))) ≤
              pmfExp (quicksortJointPMF part.1 hn part.2.2.2)
                (fun _ ↦ (ENNReal.ofReal γ) ^ 16 *
                  ((max part.1.length part.2.1.length : ℕ) : ℝ≥0∞) ^ 6) := by
            refine pmfExp_mono_support _ fun leftRes hleft ↦ ?_
            have hzL :=
              (quicksortJointPMF_support part.1 hn part.2.2.2 hL_nodup hleft).2.2.1 x hx_notL
            rw [pmfExp_map]
            have hinner : pmfExp (quicksortJointPMF part.2.1 hn leftRes.l')
                (fun rightRes ↦ (ENNReal.ofReal γ) ^
                  ((if x ∈ A.eraseIdx idx.val then 1 else 0) +
                    leftRes.depth x + rightRes.depth x)) ≤
                pmfExp (quicksortJointPMF part.2.1 hn leftRes.l')
                  (fun _ ↦ (ENNReal.ofReal γ) ^ 16 *
                    ((max part.1.length part.2.1.length : ℕ) : ℝ≥0∞) ^ 6) :=
              pmfExp_mono_support _ fun rightRes hright ↦ by
                have hzR :=
                  (quicksortJointPMF_support part.2.1 hn leftRes.l' hR_nodup hright).2.2.1 x hx_notR
                have hx_ne : x ∉ A.eraseIdx idx.val := hx_rest
                simp only [hx_ne, ↓reduceIte, hzL, hzR, add_zero, pow_zero]
                have h1 : (1 : ℝ≥0∞) ≤ (ENNReal.ofReal γ) ^ 16 := one_le_pow₀ hγE
                have h2 : (1 : ℝ≥0∞) ≤ ((max part.1.length part.2.1.length : ℕ) : ℝ≥0∞) ^ 6 :=
                  one_le_pow₀ (by exact_mod_cast hmax_pos)
                calc (1 : ℝ≥0∞) = 1 * 1 := (mul_one 1).symm
                  _ ≤ _ := mul_le_mul' h1 h2
            exact hinner.trans (le_of_eq (pmfExp_const _ _))
          exact hstep1.trans (le_of_eq (pmfExp_const _ _))
      have hbad_pivot : ∀ idx : Fin A.length,
          pmfExp (partitionJointPMF A[idx.val] (A.eraseIdx idx.val) hn l')
            (fun part ↦ pmfExp (qsBranch idx part) (fun res ↦ (ENNReal.ofReal γ) ^ (res.depth x))) ≤
            ENNReal.ofReal v_bad := by
        intro idx
        have hstep1 : pmfExp (partitionJointPMF A[idx.val] (A.eraseIdx idx.val) hn l')
            (fun part ↦ pmfExp (qsBranch idx part) (fun res ↦ (ENNReal.ofReal γ) ^ (res.depth x))) ≤
            pmfExp (partitionJointPMF A[idx.val] (A.eraseIdx idx.val) hn l')
              (fun _ ↦ ENNReal.ofReal v_bad) :=
          pmfExp_mono_support _ fun part hpart ↦ by
            refine (hpart_bound idx part hpart).trans ?_
            rcases partitionJointPMF_support hpart with ⟨hperm_p, _, _, _, _⟩
            have hlen_app : part.1.length + part.2.1.length = (A.eraseIdx idx.val).length := by
              have := hperm_p.length_eq; rw [List.length_append] at this; exact this
            have hrest_len : (A.eraseIdx idx.val).length = A.length - 1 :=
              List.length_eraseIdx_of_lt idx.isLt
            have hle_k : max part.1.length part.2.1.length ≤ A.length := by omega
            dsimp only [v_bad]
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left' (by exact_mod_cast hle_k) 6) bot_le
        exact hstep1.trans (le_of_eq (pmfExp_const _ _))
      have hgood_pivot : ∀ idx : Fin A.length,
          A.length / 4 ≤ rA idx → rA idx < 3 * A.length / 4 →
          pmfExp (partitionJointPMF A[idx.val] (A.eraseIdx idx.val) hn l')
            (fun part ↦ pmfExp (qsBranch idx part) (fun res ↦ (ENNReal.ofReal γ) ^ (res.depth x))) ≤
            ENNReal.ofReal ((3 / 4 : ℝ) * v_good + (1 / 4 : ℝ) * v_bad) := by
        intro idx hlo hhi
        let p := A[idx.val]
        let rest := A.eraseIdx idx.val
        let P := partitionJointPMF p rest hn l'
        let E_bad : Set (List (Fin n) × List (Fin n) × List (Fin (n - 1)) × Equiv.Perm (Fin n)) :=
          {part | (A.length : ℝ) / 8 ≤ (touches l' p part.2.2.1 : ℝ)}
        have hmarkov : P.toOuterMeasure E_bad ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
          have h1 := pmf_markov P E_bad (c := ENNReal.ofReal ((A.length : ℝ) / 8))
            (fun part ↦ (touches l' p part.2.2.1 : ℝ≥0∞)) fun part _ hmem ↦ by
              rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hmem
          have h2 := partitionJointPMF_exp_touches p rest hn l'
          have h3 : (2 * rest.length : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) ≤
              ENNReal.ofReal ((A.length : ℝ) / 8) * ENNReal.ofReal (1 / 4 : ℝ) := by
            have hrest_le : rest.length ≤ A.length := by
              dsimp only [rest]; rw [List.length_eraseIdx_of_lt idx.isLt]; omega
            have hn64 : (64 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 64 ≤ n - 1)
            have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by linarith
            rw [← ENNReal.ofReal_mul (by positivity)]
            have hLHS : (2 * rest.length : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) =
                ENNReal.ofReal (2 * (rest.length : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
              rw [ENNReal.ofReal_div_of_pos hn1_pos, ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
            rw [hLHS]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_le_iff₀ hn1_pos]
            have hrl : (rest.length : ℝ) ≤ (A.length : ℝ) := by exact_mod_cast hrest_le
            nlinarith
          have hpos_c : ENNReal.ofReal ((A.length : ℝ) / 8) ≠ 0 :=
            ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
          exact ennreal_le_of_mul_le_mul_left hpos_c ENNReal.ofReal_ne_top (h1.trans (h2.trans h3))
        have hpw : ∀ part ∈ P.support,
            pmfExp (qsBranch idx part) (fun res ↦ (ENNReal.ofReal γ) ^ (res.depth x)) ≤
            ENNReal.ofReal v_good +
              E_bad.indicator (fun _ ↦ ENNReal.ofReal (v_bad - v_good)) part := by
          intro part hpart
          by_cases hmem : part ∈ E_bad
          · rw [Set.indicator_of_mem hmem, ← ENNReal.ofReal_add hv_good_nn (by linarith)]
            have hadd_eq : v_good + (v_bad - v_good) = v_bad := by ring
            rw [hadd_eq]
            refine (hpart_bound idx part hpart).trans ?_
            rcases partitionJointPMF_support hpart with ⟨hperm_p, _, _, _, _⟩
            have hlen_app : part.1.length + part.2.1.length = rest.length := by
              have := hperm_p.length_eq; rw [List.length_append] at this; exact this
            have hrest_len : rest.length = A.length - 1 := List.length_eraseIdx_of_lt idx.isLt
            have hle_k : max part.1.length part.2.1.length ≤ A.length := by omega
            dsimp only [v_bad]
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left' (by exact_mod_cast hle_k) 6) bot_le
          · rw [Set.indicator_of_notMem hmem, add_zero]
            have hlt_t : (touches l' p part.2.2.1 : ℝ) < (A.length : ℝ) / 8 := lt_of_not_ge hmem
            have hp_not_rest : p ∉ rest := by
              intro hm
              have herase : rest = A.take idx.val ++ A.drop (idx.val + 1) :=
                List.eraseIdx_eq_take_drop_succ A idx.val
              have hA_eq : A = A.take idx.val ++ p :: A.drop (idx.val + 1) := by
                rw [← List.drop_eq_getElem_cons idx.isLt, List.take_append_drop]
              rw [hA_eq] at hnodup
              have hnd := List.nodup_append.mp hnodup
              rw [herase, List.mem_append] at hm
              rcases hm with htake | hdrop
              · exact hnd.2.2 p htake p List.mem_cons_self rfl
              · exact (List.nodup_cons.mp hnd.2.1).1 hdrop
            rcases partitionJointPMF_lengths_le (hnodup.eraseIdx idx.val) hp_not_rest hpart with
              ⟨hL_le, hR_le⟩
            have hR0_eq :
                (rest.filter fun y ↦ decide ((l'.symm p).val < (l'.symm y).val)).length + rA idx =
                  rest.length := by
              have hpart_len : ∀ (l : List (Fin n)) (q : Fin n → Bool),
                  (l.filter q).length + (l.filter fun y ↦ !q y).length = l.length := fun l q ↦ by
                induction l with
                | nil => rfl
                | cons a as ih => cases hq : q a <;> simp [List.filter, hq] <;> omega
              have hpl := hpart_len rest (fun y ↦ decide ((l'.symm y).val < (l'.symm p).val))
              have hfilter_eq : rest.filter (fun y ↦ decide ((l'.symm p).val < (l'.symm y).val)) =
                  rest.filter (fun y ↦ !decide ((l'.symm y).val < (l'.symm p).val)) := by
                refine List.filter_congr fun y hy ↦ ?_
                have hne : y ≠ p := fun heq ↦ hp_not_rest (heq ▸ hy)
                have hne_val : (l'.symm y).val ≠ (l'.symm p).val :=
                  fun heq ↦ hne (l'.symm.injective (Fin.ext heq))
                by_cases hlt : (l'.symm y).val < (l'.symm p).val
                · have hnot : ¬ (l'.symm p).val < (l'.symm y).val := by omega
                  simp [hlt, hnot]
                · have hgt : (l'.symm p).val < (l'.symm y).val := by omega
                  simp [hlt, hgt]
              rw [hfilter_eq]
              dsimp only [rA, rest, p] at hpl ⊢
              omega
            have hrest_len : rest.length = A.length - 1 := List.length_eraseIdx_of_lt idx.isLt
            have hmax_real : ((max part.1.length part.2.1.length : ℕ) : ℝ) ≤
                (7 / 8 : ℝ) * (A.length : ℝ) := by
              have hL0_r : (rA idx : ℝ) ≤ (3 / 4 : ℝ) * (A.length : ℝ) := by
                have h1 : 4 * rA idx ≤ 3 * A.length := by omega
                have h2 : (4 * rA idx : ℝ) ≤ (3 * A.length : ℝ) := by exact_mod_cast h1
                linarith
              have hR0_r : ((rest.filter fun y ↦
                  decide ((l'.symm p).val < (l'.symm y).val)).length : ℝ) ≤
                  (3 / 4 : ℝ) * (A.length : ℝ) := by
                have h1 : 4 * (rest.filter fun y ↦
                    decide ((l'.symm p).val < (l'.symm y).val)).length ≤ 3 * A.length := by omega
                have h2 : (4 * (rest.filter fun y ↦
                    decide ((l'.symm p).val < (l'.symm y).val)).length : ℝ) ≤
                    (3 * A.length : ℝ) := by exact_mod_cast h1
                linarith
              have hL_r : (part.1.length : ℝ) ≤ (7 / 8 : ℝ) * (A.length : ℝ) := by
                have h1 : (part.1.length : ℝ) ≤ (rA idx : ℝ) + (touches l' p part.2.2.1 : ℝ) := by
                  exact_mod_cast hL_le
                linarith
              have hR_r : (part.2.1.length : ℝ) ≤ (7 / 8 : ℝ) * (A.length : ℝ) := by
                have h1 : (part.2.1.length : ℝ) ≤
                    ((rest.filter fun y ↦
                      decide ((l'.symm p).val < (l'.symm y).val)).length : ℝ) +
                      (touches l' p part.2.2.1 : ℝ) := by
                  exact_mod_cast hR_le
                linarith
              rcases le_total part.1.length part.2.1.length with h | h
              · rwa [max_eq_right h]
              · rwa [max_eq_left h]
            refine (hpart_bound idx part hpart).trans ?_
            dsimp only [v_good]
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_pow (by positivity)]
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left' ?_ 6) bot_le
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal hmax_real
        calc pmfExp P _ ≤ pmfExp P (fun part ↦ ENNReal.ofReal v_good +
                E_bad.indicator (fun _ ↦ ENNReal.ofReal (v_bad - v_good)) part) :=
              pmfExp_mono_support P hpw
          _ = ENNReal.ofReal v_good + ENNReal.ofReal (v_bad - v_good) * P.toOuterMeasure E_bad := by
              rw [pmfExp_add, pmfExp_const, pmfExp_indicator]
          _ ≤ ENNReal.ofReal v_good + ENNReal.ofReal (v_bad - v_good) * ENNReal.ofReal (1 / 4) :=
              add_le_add_right (mul_le_mul_of_nonneg_left hmarkov bot_le) _
          _ = ENNReal.ofReal ((3 / 4 : ℝ) * v_good + (1 / 4 : ℝ) * v_bad) := by
              rw [← ENNReal.ofReal_mul (by linarith),
                ← ENNReal.ofReal_add hv_good_nn (by positivity)]
              congr 1; ring
      let _ : Nonempty (Fin A.length) := ⟨⟨0, by omega⟩⟩
      let S_good : Finset (Fin A.length) :=
        Finset.univ.filter fun idx ↦ A.length / 4 ≤ rA idx ∧ rA idx < 3 * A.length / 4
      let f_idx : Fin A.length → ℝ≥0∞ := fun idx ↦
        if idx ∈ S_good then ENNReal.ofReal ((3 / 4 : ℝ) * v_good + (1 / 4 : ℝ) * v_bad)
        else ENNReal.ofReal v_bad
      have havg : pmfExp (Cslib.Probability.PMF.uniformOfFintype (Fin A.length))
          (fun idx ↦ pmfExp ((partitionJointPMF A[idx.val] (A.eraseIdx idx.val) hn l').bind
            (qsBranch idx)) (fun res ↦ (ENNReal.ofReal γ) ^ (res.depth x))) ≤
          pmfExp (Cslib.Probability.PMF.uniformOfFintype (Fin A.length)) f_idx := by
        refine pmfExp_mono_support _ fun idx _ ↦ ?_
        rw [pmfExp_bind]
        dsimp only [f_idx]
        split_ifs with hg
        · have hg' := (Finset.mem_filter.mp hg).2
          exact hgood_pivot idx hg'.1 hg'.2
        · exact hbad_pivot idx
      refine havg.trans ?_
      rw [pmfExp_uniformOfFintype, Fintype.card_fin]
      have hsum_f : ∑ idx : Fin A.length, f_idx idx =
          ENNReal.ofReal ((S_good.card : ℝ) * ((3 / 4 : ℝ) * v_good + (1 / 4 : ℝ) * v_bad) +
            ((A.length - S_good.card : ℕ) : ℝ) * v_bad) := by
        have hsplit_sum : ∑ idx : Fin A.length, f_idx idx =
            ∑ idx ∈ S_good, ENNReal.ofReal ((3 / 4 : ℝ) * v_good + (1 / 4 : ℝ) * v_bad) +
            ∑ idx ∈ S_goodᶜ, ENNReal.ofReal v_bad := by
          rw [← Finset.sum_add_sum_compl S_good]
          congr 1
          · refine Finset.sum_congr rfl fun idx hidx ↦ by simp [f_idx, hidx]
          · refine Finset.sum_congr rfl fun idx hidx ↦ ?_
            have hnot : idx ∉ S_good := Finset.mem_compl.mp hidx
            simp [f_idx, hnot]
        rw [hsplit_sum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hc_compl : S_goodᶜ.card = A.length - S_good.card := by
          rw [Finset.card_compl, Fintype.card_fin]
        rw [hc_compl, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
      rw [hsum_f]
      have hk_pos : (0 : ℝ) < (A.length : ℝ) := by exact_mod_cast (by omega : 0 < A.length)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hk_pos]
      have hRHS : (ENNReal.ofReal (8 / 7 : ℝ)) ^ 15 * (ENNReal.ofReal (A.length : ℝ)) ^ 6 =
          ENNReal.ofReal (γ ^ 15 * (A.length : ℝ) ^ 6) := by
        dsimp only [γ]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_pow (Nat.cast_nonneg _)]
      rw [hRHS]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hk_pos]
      have hScard : S_good.card = 3 * A.length / 4 - A.length / 4 :=
        card_middle_pivots A hnodup l'
      have hS_ge : (4 / 10 : ℝ) * (A.length : ℝ) ≤ (S_good.card : ℝ) := by
        have hnat : 4 * A.length ≤ 10 * S_good.card := by omega
        have hreal : (4 * A.length : ℝ) ≤ (10 * S_good.card : ℝ) := by exact_mod_cast hnat
        linarith
      have hS_le : S_good.card ≤ A.length := by omega
      have hsub_cast : ((A.length - S_good.card : ℕ) : ℝ) = (A.length : ℝ) - (S_good.card : ℝ) :=
        Nat.cast_sub hS_le
      rw [hsub_cast]
      have hcomb : (S_good.card : ℝ) * ((3 / 4 : ℝ) * v_good + (1 / 4 : ℝ) * v_bad) +
          ((A.length : ℝ) - (S_good.card : ℝ)) * v_bad =
          (A.length : ℝ) * v_bad - (3 / 4 : ℝ) * (S_good.card : ℝ) * (v_bad - v_good) := by ring
      rw [hcomb]
      have hstep_sub : (A.length : ℝ) * v_bad - (3 / 4 : ℝ) * (S_good.card : ℝ) * (v_bad - v_good) ≤
          (A.length : ℝ) * ((3 / 10 : ℝ) * v_good + (7 / 10 : ℝ) * v_bad) := by
        have hdiff_nn : 0 ≤ v_bad - v_good := by linarith
        nlinarith
      refine hstep_sub.trans ?_
      have hfac : (3 / 10 : ℝ) * v_good + (7 / 10 : ℝ) * v_bad =
          (γ * ((3 / 10 : ℝ) * (7 / 8 : ℝ) ^ 6 + 7 / 10)) * (γ ^ 15 * (A.length : ℝ) ^ 6) := by
        dsimp only [v_good, v_bad]; ring
      rw [hfac]
      have hconst : γ * ((3 / 10 : ℝ) * (7 / 8 : ℝ) ^ 6 + 7 / 10) ≤ 1 := by norm_num [γ]
      have hnn_term : 0 ≤ γ ^ 15 * (A.length : ℝ) ^ 6 := by positivity
      nlinarith

/-! ### Step A: Supermartingale Touch MGF Bound for `quicksortJointPMF` -/

private lemma quicksortJointPMF_touches_mgf {n : ℕ} (A : List (Fin n)) (hn : 2 ≤ n)
    (l' : Equiv.Perm (Fin n)) (z : Fin n) (m : ℕ) :
    pmfExp (quicksortJointPMF A hn l')
      (fun res ↦ ENNReal.ofReal (Real.exp (touchesUpTo l' z res.swaps m : ℝ)) *
        (touchAlpha n) ^ (m - min res.swaps.length m)) ≤
      (touchAlpha n) ^ m := by
  induction hk : A.length using Nat.strong_induction_on generalizing A l' m with
  | _ k ih =>
    subst hk
    by_cases h1 : A.length ≤ 1
    · rw [quicksortJointPMF_of_le_one h1, pmfExp_pure]; simp
    · rw [quicksortJointPMF_of_gt_one (by omega), pmfExp_bind]
      let _ : Nonempty (Fin A.length) := ⟨⟨0, by omega⟩⟩
      have houter : pmfExp (Cslib.Probability.PMF.uniformOfFintype (Fin A.length))
          (fun idx ↦ pmfExp
            ((partitionJointPMF A[idx.val] (A.eraseIdx idx.val) hn l').bind fun part ↦
              if hL : part.1.length < A.length then
                if hR : part.2.1.length < A.length then
                  (quicksortJointPMF part.1 hn part.2.2.2).bind fun leftRes ↦
                    (quicksortJointPMF part.2.1 hn leftRes.l').map fun rightRes ↦
                      QSResult.mk (leftRes.out ++ A[idx.val] :: rightRes.out)
                        (part.2.2.1 ++ leftRes.swaps ++ rightRes.swaps) rightRes.l'
                        (fun x ↦ (if x ∈ A.eraseIdx idx.val then 1 else 0) +
                          leftRes.depth x + rightRes.depth x)
                else PMF.pure ⟨A, [], l', fun _ ↦ 0⟩
              else PMF.pure ⟨A, [], l', fun _ ↦ 0⟩)
            (fun res ↦ ENNReal.ofReal (Real.exp (touchesUpTo l' z res.swaps m : ℝ)) *
              (touchAlpha n) ^ (m - min res.swaps.length m))) ≤
          pmfExp (Cslib.Probability.PMF.uniformOfFintype (Fin A.length))
            (fun _ ↦ (touchAlpha n) ^ m) := by
        refine pmfExp_mono_support _ fun idx _ ↦ ?_
        rw [pmfExp_bind]
        let p := A[idx.val]
        let rest := A.eraseIdx idx.val
        have hpart_step : ∀ part ∈ (partitionJointPMF p rest hn l').support,
            pmfExp
              (if hL : part.1.length < A.length then
                if hR : part.2.1.length < A.length then
                  (quicksortJointPMF part.1 hn part.2.2.2).bind fun leftRes ↦
                    (quicksortJointPMF part.2.1 hn leftRes.l').map fun rightRes ↦
                      QSResult.mk (leftRes.out ++ p :: rightRes.out)
                        (part.2.2.1 ++ leftRes.swaps ++ rightRes.swaps) rightRes.l'
                        (fun y ↦ (if y ∈ rest then 1 else 0) +
                          leftRes.depth y + rightRes.depth y)
                else PMF.pure ⟨A, [], l', fun _ ↦ 0⟩
              else PMF.pure ⟨A, [], l', fun _ ↦ 0⟩)
              (fun res ↦ ENNReal.ofReal (Real.exp (touchesUpTo l' z res.swaps m : ℝ)) *
                (touchAlpha n) ^ (m - min res.swaps.length m)) ≤
            ENNReal.ofReal (Real.exp (touchesUpTo l' z part.2.2.1 m : ℝ)) *
              (touchAlpha n) ^ (m - min part.2.2.1.length m) := by
          intro part hpart
          rcases partitionJointPMF_support hpart with ⟨hperm_p, _, hl'_p, _, _⟩
          have hrest_len : rest.length = A.length - 1 := List.length_eraseIdx_of_lt idx.isLt
          have hlen_app : part.1.length + part.2.1.length = rest.length := by
            have := hperm_p.length_eq; rw [List.length_append] at this; exact this
          have hL : part.1.length < A.length := by omega
          have hR : part.2.1.length < A.length := by omega
          simp only [hL, hR, ↓reduceDIte]
          rw [pmfExp_bind]
          let m₁ : ℕ := m - min part.2.2.1.length m
          have hm₁_eq : m - part.2.2.1.length = m₁ := by omega
          have hL_step : ∀ leftRes ∈ (quicksortJointPMF part.1 hn part.2.2.2).support,
              pmfExp ((quicksortJointPMF part.2.1 hn leftRes.l').map fun rightRes ↦
                QSResult.mk (leftRes.out ++ p :: rightRes.out)
                  (part.2.2.1 ++ leftRes.swaps ++ rightRes.swaps) rightRes.l'
                  (fun y ↦ (if y ∈ rest then 1 else 0) + leftRes.depth y + rightRes.depth y))
                (fun res ↦ ENNReal.ofReal (Real.exp (touchesUpTo l' z res.swaps m : ℝ)) *
                  (touchAlpha n) ^ (m - min res.swaps.length m)) ≤
              ENNReal.ofReal (Real.exp (touchesUpTo l' z part.2.2.1 m : ℝ)) *
                (ENNReal.ofReal (Real.exp (touchesUpTo part.2.2.2 z leftRes.swaps m₁ : ℝ)) *
                  (touchAlpha n) ^ (m₁ - min leftRes.swaps.length m₁)) := by
            intro leftRes hleft
            have hl'L : leftRes.l' = applySwaps part.2.2.2 leftRes.swaps :=
              quicksortJointPMF_support_l' part.1 hn part.2.2.2 hleft
            rw [pmfExp_map]
            let m₂ : ℕ := m₁ - min leftRes.swaps.length m₁
            have hm₂_eq : m - (part.2.2.1 ++ leftRes.swaps).length = m₂ := by
              rw [List.length_append]; omega
            have hrew : ∀ rightRes : QSResult n,
                ENNReal.ofReal
                    (Real.exp (touchesUpTo l' z (part.2.2.1 ++ leftRes.swaps ++ rightRes.swaps) m :
                      ℝ)) *
                  (touchAlpha n) ^
                    (m - min (part.2.2.1 ++ leftRes.swaps ++ rightRes.swaps).length m) =
                (ENNReal.ofReal (Real.exp (touchesUpTo l' z part.2.2.1 m : ℝ)) *
                  ENNReal.ofReal (Real.exp (touchesUpTo part.2.2.2 z leftRes.swaps m₁ : ℝ))) *
                (ENNReal.ofReal (Real.exp (touchesUpTo leftRes.l' z rightRes.swaps m₂ : ℝ)) *
                  (touchAlpha n) ^ (m₂ - min rightRes.swaps.length m₂)) := by
              intro rightRes
              rw [touchesUpTo_append, touchesUpTo_append, applySwaps_append, ← hl'_p, ← hl'L,
                hm₁_eq, hm₂_eq]
              simp only [Nat.cast_add, Real.exp_add]
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
              have hsub : m - min (part.2.2.1 ++ leftRes.swaps ++ rightRes.swaps).length m =
                  m₂ - min rightRes.swaps.length m₂ := by
                simp only [List.length_append]
                omega
              rw [hsub, mul_assoc]
            simp_rw [hrew]
            rw [pmfExp_mul_left]
            have hihR := ih part.2.1.length hR part.2.1 leftRes.l' m₂ rfl
            calc (ENNReal.ofReal (Real.exp (touchesUpTo l' z part.2.2.1 m : ℝ)) *
                    ENNReal.ofReal (Real.exp (touchesUpTo part.2.2.2 z leftRes.swaps m₁ : ℝ))) *
                  pmfExp (quicksortJointPMF part.2.1 hn leftRes.l') _
              _ ≤ (ENNReal.ofReal (Real.exp (touchesUpTo l' z part.2.2.1 m : ℝ)) *
                    ENNReal.ofReal (Real.exp (touchesUpTo part.2.2.2 z leftRes.swaps m₁ : ℝ))) *
                  (touchAlpha n) ^ m₂ := mul_le_mul_of_nonneg_left hihR bot_le
              _ = ENNReal.ofReal (Real.exp (touchesUpTo l' z part.2.2.1 m : ℝ)) *
                    (ENNReal.ofReal (Real.exp (touchesUpTo part.2.2.2 z leftRes.swaps m₁ : ℝ)) *
                      (touchAlpha n) ^ (m₁ - min leftRes.swaps.length m₁)) := by rw [mul_assoc]
          refine (pmfExp_mono_support _ hL_step).trans ?_
          rw [pmfExp_mul_left]
          exact mul_le_mul_of_nonneg_left (ih part.1.length hL part.1 part.2.2.2 m₁ rfl) bot_le
        exact (pmfExp_mono_support _ hpart_step).trans
          (partitionJointPMF_touches_mgf p rest hn l' z m)
      exact houter.trans (le_of_eq (pmfExp_const _ _))

/-! ### Combined Evolving Quicksort Theorem (`O(n log n)` Time and Inversions w.h.p.) -/

private lemma exp_one_le_27_div_8 : Real.exp 1 ≤ 27 / 8 := by
  have h1 : (2 : ℝ) / 3 ≤ Real.exp (-(1 / 3 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
  rw [Real.exp_neg] at h1
  have h2 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have hpos : (0 : ℝ) < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
    have hmul : (2 : ℝ) / 3 * Real.exp (1 / 3 : ℝ) ≤ 1 := by
      calc (2 : ℝ) / 3 * Real.exp (1 / 3 : ℝ)
        _ ≤ (Real.exp (1 / 3 : ℝ))⁻¹ * Real.exp (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
    linarith
  have h3 : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h3]
  calc (Real.exp (1 / 3 : ℝ)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h2 3
    _ = 27 / 8 := by norm_num

/-- **Evolving Quicksort Theorem (Anagnostopoulos et al., 2011, self-contained under standard Lean
axioms)**: For every `n ≥ 65` and any initial permutations `l₀, l'₀ : Equiv.Perm (Fin n)`, running
randomized quicksort in the evolving-data model finishes in at most `87 * n * Nat.clog 2 n`
comparisons and outputs a list with Kendall tau distance at most `5280 * n * Nat.clog 2 n` from the
final underlying order `l'`, except with probability at most `2 / n^2`. -/
theorem quicksort_evolving_time_and_inversions_whp {n : ℕ} (hn65 : 65 ≤ n)
    (l₀ l'₀ : Equiv.Perm (Fin n)) :
    let hn : 2 ≤ n := by omega
    let L_log : ℕ := Nat.clog 2 n
    let T₀ : ℕ := 87 * n * L_log
    let I₀ : ℕ := 5280 * n * L_log
    ((quicksortJointPMF (List.ofFn l₀) hn l'₀).toOuterMeasure
        {res | T₀ < res.swaps.length ∨
          ∃ h : res.out.Perm (List.finRange n),
            I₀ < kendallTau (listToPerm res.out h) res.l'}).toReal ≤
      2 / (n : ℝ) ^ 2 := by
  intro hn L_log T₀ I₀
  let P := quicksortJointPMF (List.ofFn l₀) hn l'₀
  have hnodup : (List.ofFn l₀).Nodup := List.nodup_ofFn.mpr l₀.injective
  have hL_ge1 : 1 ≤ L_log := by
    dsimp only [L_log]
    have h1 : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    omega
  have hn_le_pow : n ≤ 2 ^ L_log := Nat.le_pow_clog (by norm_num) n
  let D : ℕ := 72 * L_log + 15
  let M : ℕ := 880 * L_log
  -- Event 1: `∃ x : Fin n, D ≤ res.depth x` (probability `≤ 1 / n^2`).
  let E_time : Set (QSResult n) := ⋃ x : Fin n, {res | D ≤ res.depth x}
  have hE_time : P.toOuterMeasure E_time ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    refine (pmf_toOuterMeasure_iUnion_fintype_le P _).trans ?_
    have hsingle : ∀ x : Fin n,
        P.toOuterMeasure {res | D ≤ res.depth x} ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 3) := by
      intro x
      have hx : x ∈ List.ofFn l₀ := by
        rw [List.mem_ofFn]; exact ⟨l₀.symm x, by simp⟩
      have hmgf := quicksortJointPMF_depth_mgf hn65 (List.ofFn l₀) l'₀ hnodup x hx
      rw [List.length_ofFn] at hmgf
      have hmarkov := pmf_markov P {res | D ≤ res.depth x}
        (c := (ENNReal.ofReal (8 / 7 : ℝ)) ^ D)
        (fun res ↦ (ENNReal.ofReal (8 / 7 : ℝ)) ^ (res.depth x)) fun res _ hmem ↦
          pow_le_pow_right₀
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)) hmem
      have hrhs_le : (ENNReal.ofReal (8 / 7 : ℝ)) ^ 15 * (n : ℝ≥0∞) ^ 6 ≤
          (ENNReal.ofReal (8 / 7 : ℝ)) ^ D * ENNReal.ofReal (1 / (n : ℝ) ^ 3) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hpow8 : (2 : ℝ) ≤ (8 / 7 : ℝ) ^ 8 := by norm_num
        have hpow_ge : (n : ℝ) ^ 9 ≤ (8 / 7 : ℝ) ^ (72 * L_log) := by
          have h1 : (n : ℝ) ≤ (2 : ℝ) ^ L_log := by exact_mod_cast hn_le_pow
          calc (n : ℝ) ^ 9 ≤ ((2 : ℝ) ^ L_log) ^ 9 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 9
            _ = (2 : ℝ) ^ (9 * L_log) := by rw [← pow_mul]; ring_nf
            _ ≤ ((8 / 7 : ℝ) ^ 8) ^ (9 * L_log) := pow_le_pow_left₀ (by norm_num) hpow8 _
            _ = (8 / 7 : ℝ) ^ (72 * L_log) := by rw [← pow_mul]; ring_nf
        have hD_eq : (8 / 7 : ℝ) ^ D = (8 / 7 : ℝ) ^ 15 * (8 / 7 : ℝ) ^ (72 * L_log) := by
          dsimp only [D]; rw [add_comm, pow_add]
        rw [hD_eq]
        have hdiv : (n : ℝ) ^ 6 = (n : ℝ) ^ 9 * (1 / (n : ℝ) ^ 3) := by field_simp
        rw [hdiv]
        have hstep : (n : ℝ) ^ 9 * (1 / (n : ℝ) ^ 3) ≤
            (8 / 7 : ℝ) ^ (72 * L_log) * (1 / (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right hpow_ge (by positivity)
        have hstep2 :=
          mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ (8 / 7 : ℝ) ^ 15 by positivity)
        linarith
      have hpos_c : (ENNReal.ofReal (8 / 7 : ℝ)) ^ D ≠ 0 :=
        pow_ne_zero D (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num)))
      have htop_c : (ENNReal.ofReal (8 / 7 : ℝ)) ^ D ≠ ⊤ :=
        ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      exact ennreal_le_of_mul_le_mul_left hpos_c htop_c ((hmarkov.trans hmgf).trans hrhs_le)
    calc ∑ x : Fin n, P.toOuterMeasure {res | D ≤ res.depth x}
      _ ≤ ∑ _x : Fin n, ENNReal.ofReal (1 / (n : ℝ) ^ 3) :=
          Finset.sum_le_sum fun x _ ↦ hsingle x
      _ = (n : ℝ≥0∞) * ENNReal.ofReal (1 / (n : ℝ) ^ 3) := by simp
      _ = ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; have : (n : ℝ) ≠ 0 := by positivity
          field_simp
  -- Event 2: `∃ z : Fin n, M ≤ touchesUpTo l'₀ z res.swaps T₀` (probability `≤ 1 / n^2`).
  let E_touch : Set (QSResult n) := ⋃ z : Fin n, {res | M ≤ touchesUpTo l'₀ z res.swaps T₀}
  have hE_touch : P.toOuterMeasure E_touch ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    refine (pmf_toOuterMeasure_iUnion_fintype_le P _).trans ?_
    have hsingle : ∀ z : Fin n,
        P.toOuterMeasure {res | M ≤ touchesUpTo l'₀ z res.swaps T₀} ≤
          ENNReal.ofReal (1 / (n : ℝ) ^ 3) := by
      intro z
      have hmgf := quicksortJointPMF_touches_mgf (List.ofFn l₀) hn l'₀ z T₀
      have hmarkov := pmf_markov P {res | M ≤ touchesUpTo l'₀ z res.swaps T₀}
        (c := ENNReal.ofReal (Real.exp (M : ℝ)))
        (fun res ↦ ENNReal.ofReal (Real.exp (touchesUpTo l'₀ z res.swaps T₀ : ℝ)) *
          (touchAlpha n) ^ (T₀ - min res.swaps.length T₀)) fun res _ hmem ↦ by
          have h1 : ENNReal.ofReal (Real.exp (M : ℝ)) ≤
              ENNReal.ofReal (Real.exp (touchesUpTo l'₀ z res.swaps T₀ : ℝ)) :=
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by exact_mod_cast hmem))
          have h2 : (1 : ℝ≥0∞) ≤ (touchAlpha n) ^ (T₀ - min res.swaps.length T₀) :=
            one_le_pow₀ (one_le_touchAlpha n)
          calc ENNReal.ofReal (Real.exp (M : ℝ)) = ENNReal.ofReal (Real.exp (M : ℝ)) * 1 :=
                (mul_one _).symm
            _ ≤ _ := mul_le_mul' h1 h2
      have hrhs_le : (touchAlpha n) ^ T₀ ≤
          ENNReal.ofReal (Real.exp (M : ℝ)) * ENNReal.ofReal (1 / (n : ℝ) ^ 3) := by
        rw [touchAlpha_eq]
        have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hnn_a : 0 ≤ 1 + 2 * (Real.exp 1 - 1) / ((n - 1 : ℕ) : ℝ) := by positivity
        rw [← ENNReal.ofReal_pow hnn_a, ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have he_ub := exp_one_le_27_div_8
        have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        have hstep1 : 1 + 2 * (Real.exp 1 - 1) / ((n - 1 : ℕ) : ℝ) ≤
            Real.exp (5 / ((n - 1 : ℕ) : ℝ)) := by
          have h1 : 1 + 2 * (Real.exp 1 - 1) / ((n - 1 : ℕ) : ℝ) ≤
              1 + 5 / ((n - 1 : ℕ) : ℝ) := by
            have hnum : 2 * (Real.exp 1 - 1) ≤ 5 := by linarith
            have := div_le_div_of_nonneg_right hnum (le_of_lt hn1_pos)
            linarith
          exact h1.trans (by linarith [Real.add_one_le_exp (5 / ((n - 1 : ℕ) : ℝ))])
        have hpow_le : (1 + 2 * (Real.exp 1 - 1) / ((n - 1 : ℕ) : ℝ)) ^ T₀ ≤
            Real.exp (870 * (L_log : ℝ)) := by
          calc (1 + 2 * (Real.exp 1 - 1) / ((n - 1 : ℕ) : ℝ)) ^ T₀
            _ ≤ (Real.exp (5 / ((n - 1 : ℕ) : ℝ))) ^ T₀ :=
                pow_le_pow_left₀ hnn_a hstep1 T₀
            _ = Real.exp ((T₀ : ℝ) * (5 / ((n - 1 : ℕ) : ℝ))) := by
                rw [← Real.exp_nat_mul]
            _ ≤ Real.exp (870 * (L_log : ℝ)) := by
                refine Real.exp_le_exp.mpr ?_
                have hT0_r : (T₀ : ℝ) = 87 * (n : ℝ) * (L_log : ℝ) := by
                  dsimp only [T₀]; push_cast; ring
                rw [hT0_r, mul_div_assoc', div_le_iff₀ hn1_pos]
                have hn_le : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
                  exact_mod_cast (show n ≤ 2 * (n - 1) by omega)
                nlinarith
        refine hpow_le.trans ?_
        have hM_r : (M : ℝ) = 880 * (L_log : ℝ) := by dsimp only [M]; push_cast; ring
        have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hn3_le : (n : ℝ) ^ 3 ≤ Real.exp (10 * (L_log : ℝ)) := by
          have h1 : (n : ℝ) ≤ (2 : ℝ) ^ L_log := by exact_mod_cast hn_le_pow
          calc (n : ℝ) ^ 3 ≤ ((2 : ℝ) ^ L_log) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
            _ = (2 : ℝ) ^ (3 * L_log) := by rw [← pow_mul]; ring_nf
            _ ≤ (Real.exp 1) ^ (3 * L_log) := pow_le_pow_left₀ (by norm_num) h2_le_e _
            _ = Real.exp (3 * (L_log : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
            _ ≤ Real.exp (10 * (L_log : ℝ)) :=
                Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) L_log])
        have hinv_le : Real.exp (870 * (L_log : ℝ)) * (n : ℝ) ^ 3 ≤ Real.exp (M : ℝ) := by
          calc Real.exp (870 * (L_log : ℝ)) * (n : ℝ) ^ 3
            _ ≤ Real.exp (870 * (L_log : ℝ)) * Real.exp (10 * (L_log : ℝ)) :=
                mul_le_mul_of_nonneg_left hn3_le (le_of_lt (Real.exp_pos _))
            _ = Real.exp (M : ℝ) := by rw [← Real.exp_add, hM_r]; congr 1; ring
        have hn3_pos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
        rw [mul_one_div, le_div_iff₀ hn3_pos]
        exact hinv_le
      have hpos_c : ENNReal.ofReal (Real.exp (M : ℝ)) ≠ 0 :=
        ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
      exact ennreal_le_of_mul_le_mul_left hpos_c ENNReal.ofReal_ne_top
        ((hmarkov.trans hmgf).trans hrhs_le)
    calc ∑ z : Fin n, P.toOuterMeasure {res | M ≤ touchesUpTo l'₀ z res.swaps T₀}
      _ ≤ ∑ _z : Fin n, ENNReal.ofReal (1 / (n : ℝ) ^ 3) :=
          Finset.sum_le_sum fun z _ ↦ hsingle z
      _ = (n : ℝ≥0∞) * ENNReal.ofReal (1 / (n : ℝ) ^ 3) := by simp
      _ = ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; have : (n : ℝ) ≠ 0 := by positivity
          field_simp
  -- Cover the target failure event by `E_time ∪ E_touch` on `P.support`.
  have hcover : P.toOuterMeasure
      {res | T₀ < res.swaps.length ∨
        ∃ h : res.out.Perm (List.finRange n), I₀ < kendallTau (listToPerm res.out h) res.l'} ≤
      P.toOuterMeasure (E_time ∪ E_touch) := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun res ↦ ?_
    by_cases h0 : P res = 0
    · simp only [Set.indicator_apply, h0, ite_self]; exact bot_le
    · have hsupp : res ∈ P.support := by simpa [PMF.mem_support_iff] using h0
      by_cases hbad : T₀ < res.swaps.length ∨
          ∃ h : res.out.Perm (List.finRange n), I₀ < kendallTau (listToPerm res.out h) res.l'
      · have hin : res ∈ E_time ∪ E_touch := by
          by_contra hnot
          rw [Set.mem_union] at hnot
          push Not at hnot
          rcases hnot with ⟨hnt, hntouch⟩
          have hall_d : ∀ x : Fin n, res.depth x < D := fun x ↦ by
            by_contra hge; push Not at hge
            exact hnt (Set.mem_iUnion.mpr ⟨x, hge⟩)
          have hlen_le : res.swaps.length ≤ T₀ := by
            have hsum := (quicksortJointPMF_support (List.ofFn l₀) hn l'₀ hnodup hsupp).2.2.2.1
            rw [hsum]
            have hle : ∑ x : Fin n, res.depth x ≤ ∑ _x : Fin n, D :=
              Finset.sum_le_sum fun x _ ↦ le_of_lt (hall_d x)
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
            have hD_le : n * D ≤ T₀ := by
              dsimp only [T₀, D]
              have : 15 ≤ 15 * L_log := by omega
              nlinarith
            exact hle.trans hD_le
          rcases hbad with hgt_T | ⟨hperm, hgt_I⟩
          · omega
          · have hall_t : ∀ z : Fin n, touches l'₀ z res.swaps ≤ M := fun z ↦ by
              rw [← touchesUpTo_eq_touches_of_le l'₀ z res.swaps hlen_le]
              by_contra hge; push Not at hge
              exact hntouch (Set.mem_iUnion.mpr ⟨z, le_of_lt hge⟩)
            have hinv := quicksortJointPMF_inversions_le l₀ l'₀ hsupp hall_t hperm
            have hIeq : 6 * M * n = I₀ := by dsimp only [M, I₀]; ring
            omega
        rw [Set.indicator_of_mem hbad, Set.indicator_of_mem hin]
      · rw [Set.indicator_of_notMem hbad]; exact bot_le
  have htot : P.toOuterMeasure
      {res | T₀ < res.swaps.length ∨
        ∃ h : res.out.Perm (List.finRange n), I₀ < kendallTau (listToPerm res.out h) res.l'} ≤
      ENNReal.ofReal (2 / (n : ℝ) ^ 2) := by
    calc _ ≤ P.toOuterMeasure (E_time ∪ E_touch) := hcover
      _ ≤ P.toOuterMeasure E_time + P.toOuterMeasure E_touch := pmf_toOuterMeasure_union_le P _ _
      _ ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) + ENNReal.ofReal (1 / (n : ℝ) ^ 2) :=
          add_le_add hE_time hE_touch
      _ = ENNReal.ofReal (2 / (n : ℝ) ^ 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htot

end Papers.arxiv_1805_03350
