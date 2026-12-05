module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Making Change in 2048",
   arXiv:1804.07396, https://arxiv.org/abs/1804.07396. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_07396.Defs

import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Fin

/-!
# Structural Operations on Abstract Generalized 2048 Plays and Sorted Positions

This module provides the structural combinators on `Position`, `MergeOp`, `Step`, and `Play`
used throughout the optimal-strategy analysis and sliding-tile simulation for
*"Making Change in 2048"* (`arXiv:1804.07396`).

## Main results

* `Position.tileMultiset_eq_iff_sortedValues_eq` and `Position.exists_perm_of_sortedValues_eq` —
  two positions have the same tile multiset iff they have the same sorted values iff they differ
  by a cell permutation.
* `Position.rearrange_le_of_monotone` — sorting a pointwise-dominated tuple preserves dominance
  against any monotone bound.
* `Position.sortedValues_removeCell_max` — removing the maximum-value cell drops the last entry
  of `sortedValues`.
* `MergeOp.comp`, `MergeOp.allToCell`, `MergeOp.perm`, `MergeOp.redirect`, `MergeOp.embed` and
  their lifts to `Step` and `Play`.
-/

public section

namespace Papers.arxiv_1804_07396

namespace Position

variable {n : ℕ} {A : Set ℕ}

theorem tileMultiset_eq_iff_sortedValues_eq (hpos : ∀ x ∈ A, 0 < x)
    (P Q : Position n A) :
    P.tileMultiset = Q.tileMultiset ↔ P.sortedValues = Q.sortedValues := by
  classical
  have hcount : ∀ (R : Position n A) (v : ℕ), 0 < v →
      R.tileMultiset.count v = (Finset.univ.filter (fun i ↦ R.tileVal i = v)).card := by
    intro R v hv
    rw [tileMultiset_eq]
    have haux : ∀ s : Finset (Fin n),
        ((s.val.map R.cells).filterMap id).count v = (s.filter (fun i ↦ R.tileVal i = v)).card := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a s ha ih
        rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Finset.filter_insert]
        cases hc : R.cells a with
        | none =>
          have h0 : ¬ (0 = v) := by omega
          simp [hc, h0, ih]
        | some w =>
          by_cases hwv : w = v
          · subst hwv
            have hnot : a ∉ s.filter (fun i ↦ R.tileVal i = w) := by simp [ha]
            simp [hc, ih, Finset.card_insert_of_notMem hnot]
          · have hne' : v ≠ w := Ne.symm hwv
            simp [hc, hwv, hne', ih]
    exact haux Finset.univ
  have hcount_sort : ∀ (R : Position n A) (v : ℕ),
      (Finset.univ.filter (fun i ↦ R.tileVal i = v)).card =
      (Finset.univ.filter (fun i ↦ R.sortedValues i = v)).card := by
    intro R v
    refine Finset.card_bij (fun i _ ↦ (Tuple.sort R.tileVal).symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [sortedValues_apply, Equiv.apply_symm_apply]
      exact hi
    · intro i₁ _ i₂ _ h
      exact (Tuple.sort R.tileVal).symm.injective h
    · intro j hj
      refine ⟨Tuple.sort R.tileVal j, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rwa [sortedValues_apply] at hj
  have hval_pos_mem : ∀ (R : Position n A) (v : ℕ), v ∈ R.tileMultiset → 0 < v := by
    intro R v hv
    rw [tileMultiset_eq] at hv
    simp only [Multiset.mem_filterMap, Multiset.mem_map, Finset.mem_val,
      Finset.mem_univ, true_and, id_eq] at hv
    rcases hv with ⟨_, ⟨i, hi⟩, rfl⟩
    exact hpos v (R.valid i v hi)
  constructor
  · intro hms
    have hcard_eq : ∀ v : ℕ,
        (Finset.univ.filter (fun i ↦ P.sortedValues i = v)).card =
        (Finset.univ.filter (fun i ↦ Q.sortedValues i = v)).card := by
      intro v
      by_cases hv : 0 < v
      · rw [← hcount_sort P v, ← hcount_sort Q v, ← hcount P v hv, ← hcount Q v hv, hms]
      · have hv0 : v = 0 := by omega
        subst hv0
        have hcompl : ∀ R : Position n A,
            (Finset.univ.filter (fun i ↦ R.sortedValues i = 0)).card +
            (Finset.univ.filter (fun i ↦ R.sortedValues i ≠ 0)).card = n := by
          intro R
          simpa using Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ R.sortedValues i = 0)
        have hnz : ∀ R : Position n A,
            (Finset.univ.filter (fun i ↦ R.sortedValues i ≠ 0)).card = R.tileMultiset.card := by
          intro R
          have h1 : (Finset.univ.filter (fun i ↦ R.sortedValues i ≠ 0)).card =
              (Finset.univ.filter (fun i ↦ R.tileVal i ≠ 0)).card := by
            refine Finset.card_bij (fun i _ ↦ Tuple.sort R.tileVal i) ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              rwa [sortedValues_apply] at hi
            · intro i₁ _ i₂ _ h
              exact (Tuple.sort R.tileVal).injective h
            · intro j hj
              refine ⟨(Tuple.sort R.tileVal).symm j, ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              rw [sortedValues_apply, Equiv.apply_symm_apply]
              exact hj
          rw [h1, tileMultiset_eq]
          have haux : ∀ s : Finset (Fin n),
              (s.filter (fun i ↦ R.tileVal i ≠ 0)).card =
              ((s.val.map R.cells).filterMap id).card := by
            intro s
            refine Finset.induction_on s ?_ ?_
            · simp
            · intro a s ha ih
              rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Finset.filter_insert]
              cases hc : R.cells a with
              | none => simp [hc, ih]
              | some w =>
                have hwne : w ≠ 0 := (hpos w (R.valid a w hc)).ne'
                have hnot : a ∉ s.filter (fun i ↦ R.tileVal i ≠ 0) := by simp [ha]
                simp [hc, hwne, ih, Finset.card_insert_of_notMem hnot]
          exact haux Finset.univ
        have hP := hcompl P
        have hQ := hcompl Q
        rw [hnz P, hms] at hP
        rw [hnz Q] at hQ
        omega
    have hle_count : ∀ (f : Fin n → ℕ), Monotone f → ∀ (i : Fin n) (v : ℕ),
        f i ≤ v ↔ i.1 < (Finset.univ.filter (fun j ↦ f j ≤ v)).card := by
      intro f hf i v
      constructor
      · intro hfi
        have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j ↦ f j ≤ v) := by
          intro j hj
          simp only [Finset.mem_Iic] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact le_trans (hf hj) hfi
        have hle := Finset.card_le_card hsub
        rw [Fin.card_Iic] at hle
        omega
      · intro hlt
        by_contra hnot
        have hgt : v < f i := Nat.lt_of_not_ge hnot
        have hsub : Finset.univ.filter (fun j ↦ f j ≤ v) ⊆ Finset.Iio i := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_Iio]
          by_contra hji
          exact absurd (le_trans (hf (le_of_not_gt hji)) hj) (not_le_of_gt hgt)
        have hle := Finset.card_le_card hsub
        rw [Fin.card_Iio] at hle
        omega
    have hle_eq : ∀ v : ℕ,
        (Finset.univ.filter (fun j ↦ P.sortedValues j ≤ v)).card =
        (Finset.univ.filter (fun j ↦ Q.sortedValues j ≤ v)).card := by
      intro v
      have hdecomp : ∀ R : Position n A,
          (Finset.univ.filter (fun j ↦ R.sortedValues j ≤ v)).card =
          ∑ w ∈ Finset.range (v + 1), (Finset.univ.filter (fun j ↦ R.sortedValues j = w)).card := by
        intro R
        rw [← Finset.card_biUnion]
        · congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_range]
          constructor
          · intro hj; exact ⟨R.sortedValues j, Nat.lt_succ_of_le hj, rfl⟩
          · rintro ⟨w, hw, hjeq⟩; omega
        · intro w₁ _ w₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro j hj₁ hj₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          exact hne (hj₁.symm.trans hj₂)
      rw [hdecomp P, hdecomp Q]
      exact Finset.sum_congr rfl fun w _ ↦ hcard_eq w
    funext i
    apply le_antisymm
    · rw [hle_count P.sortedValues P.sortedValues_monotone i (Q.sortedValues i), hle_eq]
      exact (hle_count Q.sortedValues Q.sortedValues_monotone i (Q.sortedValues i)).mp le_rfl
    · rw [hle_count Q.sortedValues Q.sortedValues_monotone i (P.sortedValues i), ← hle_eq]
      exact (hle_count P.sortedValues P.sortedValues_monotone i (P.sortedValues i)).mp le_rfl
  · intro hsort
    ext v
    by_cases hv : 0 < v
    · rw [hcount P v hv, hcount Q v hv, hcount_sort P v, hcount_sort Q v, hsort]
    · have hv0 : v = 0 := by omega
      subst hv0
      have hP0 : 0 ∉ P.tileMultiset := fun h ↦ Nat.lt_irrefl 0 (hval_pos_mem P 0 h)
      have hQ0 : 0 ∉ Q.tileMultiset := fun h ↦ Nat.lt_irrefl 0 (hval_pos_mem Q 0 h)
      rw [Multiset.count_eq_zero_of_notMem hP0, Multiset.count_eq_zero_of_notMem hQ0]

theorem exists_perm_of_sortedValues_eq (hpos : ∀ x ∈ A, 0 < x)
    {P Q : Position n A} (h : P.sortedValues = Q.sortedValues) :
    ∃ σ : Equiv.Perm (Fin n), P.perm σ = Q := by
  refine ⟨Tuple.sort Q.tileVal * (Tuple.sort P.tileVal).symm, ?_⟩
  ext i : 2
  rw [perm_cells]
  have hval : P.tileVal (((Tuple.sort Q.tileVal * (Tuple.sort P.tileVal).symm).symm) i) =
      Q.tileVal i := by
    have h1 := congrFun h ((Tuple.sort Q.tileVal).symm i)
    rw [sortedValues_apply, sortedValues_apply, Equiv.apply_symm_apply] at h1
    simpa [Equiv.Perm.mul_def] using h1
  cases hP : P.cells (((Tuple.sort Q.tileVal * (Tuple.sort P.tileVal).symm).symm) i) with
  | none =>
    rw [tileVal_of_none hP] at hval
    cases hQ : Q.cells i with
    | none => rfl
    | some w =>
      rw [tileVal_of_some hQ] at hval
      have hw : 0 < w := hpos w (Q.valid i w hQ)
      omega
  | some v =>
    rw [tileVal_of_some hP] at hval
    cases hQ : Q.cells i with
    | none =>
      rw [tileVal_of_none hQ] at hval
      have hv : 0 < v := hpos v (P.valid _ v hP)
      omega
    | some w =>
      rw [tileVal_of_some hQ] at hval
      exact congrArg some hval

/-- Pigeonhole rearrangement lemma: if a tuple `u : Fin n → ℕ` is dominated pointwise by a
monotone bound `g : Fin n → ℕ∞`, then its ascending sort is also dominated pointwise by `g`. -/
theorem rearrange_le_of_monotone {n : ℕ} (u : Fin n → ℕ) (g : Fin n → ℕ∞)
    (hg : Monotone g) (h : ∀ i, (u i : ℕ∞) ≤ g i) :
    ∀ i : Fin n, (u (Tuple.sort u i) : ℕ∞) ≤ g i := by
  intro i
  set v : Fin n → ℕ := fun j ↦ u (Tuple.sort u j)
  have hv_mono : Monotone v := Tuple.monotone_sort u
  have hS_card : i.1 + 1 ≤ (Finset.univ.filter (fun j : Fin n ↦ (v j : ℕ∞) ≤ g i)).card := by
    have hbij : (Finset.univ.filter (fun k : Fin n ↦ (u k : ℕ∞) ≤ g i)).card =
        (Finset.univ.filter (fun j : Fin n ↦ (v j : ℕ∞) ≤ g i)).card := by
      refine Finset.card_bij (fun k _ ↦ (Tuple.sort u).symm k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simpa [v] using hk
      · intro k₁ _ k₂ _ heq
        exact (Tuple.sort u).symm.injective heq
      · intro j hj
        refine ⟨Tuple.sort u j, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
    rw [← hbij]
    have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun k : Fin n ↦ (u k : ℕ∞) ≤ g i) := by
      intro k hk
      simp only [Finset.mem_Iic] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_trans (h k) (hg hk)
    calc i.1 + 1 = (Finset.Iic i).card := by rw [Fin.card_Iic]
      _ ≤ (Finset.univ.filter (fun k : Fin n ↦ (u k : ℕ∞) ≤ g i)).card :=
        Finset.card_le_card hsub
  have hex : ∃ j : Fin n, i ≤ j ∧ (v j : ℕ∞) ≤ g i := by
    by_contra hnone
    push Not at hnone
    have hsub : Finset.univ.filter (fun j : Fin n ↦ (v j : ℕ∞) ≤ g i) ⊆ Finset.Iio i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Iio]
      by_contra hji
      exact absurd hj (not_le_of_gt (hnone j (le_of_not_gt hji)))
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hle
    omega
  rcases hex with ⟨j, hij, hjle⟩
  exact le_trans (by exact_mod_cast hv_mono hij) hjle

/-- Removing the cell holding the largest tile value drops the last entry of `sortedValues`. -/
theorem sortedValues_removeCell_max (P : Position (n + 1) A) :
    (P.removeCell (Tuple.sort P.tileVal (Fin.last n))).sortedValues =
      fun i ↦ P.sortedValues i.castSucc := by
  set c := Tuple.sort P.tileVal (Fin.last n)
  have hne_i : ∀ i : Fin n, Tuple.sort P.tileVal i.castSucc ≠ c := fun i heq ↦
    Fin.castSucc_ne_last i ((Tuple.sort P.tileVal).injective heq)
  have hne_j : ∀ j : Fin n, (Tuple.sort P.tileVal).symm (c.succAbove j) ≠ Fin.last n := by
    intro j heq
    have := congrArg (Tuple.sort P.tileVal) heq
    simp only [Equiv.apply_symm_apply] at this
    exact Fin.succAbove_ne c j this
  let e : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ finRemove (hne_i i)
      invFun := fun j ↦ ((Tuple.sort P.tileVal).symm (c.succAbove j)).castPred (hne_j j)
      left_inv := by
        intro i
        ext
        simp [succAbove_finRemove (hne_i i)]
      right_inv := by
        intro j
        have hcast : (((Tuple.sort P.tileVal).symm (c.succAbove j)).castPred (hne_j j)).castSucc =
            (Tuple.sort P.tileVal).symm (c.succAbove j) := Fin.castSucc_castPred _ _
        change finRemove _ = j
        have harg : Tuple.sort P.tileVal
            (((Tuple.sort P.tileVal).symm (c.succAbove j)).castPred (hne_j j)).castSucc =
            c.succAbove j := by
          rw [hcast, Equiv.apply_symm_apply]
        have hfin : ∀ (x : Fin (n + 1)) (hx : x ≠ c) (heq : x = c.succAbove j),
            finRemove hx = j := by
          rintro _ hx rfl
          exact finRemove_succAbove c j
        exact hfin _ _ harg }
  have hcomp : (P.removeCell c).tileVal ∘ e = fun i ↦ P.sortedValues i.castSucc := by
    funext i
    simp only [Function.comp_apply, removeCell_tileVal, e, Equiv.coe_fn_mk,
      succAbove_finRemove (hne_i i)]
    exact (sortedValues_apply P i.castSucc).symm
  have hmono : Monotone ((P.removeCell c).tileVal ∘ e) := by
    rw [hcomp]
    intro i j hij
    exact P.sortedValues_monotone (Fin.castSucc_le_castSucc_iff.mpr hij)
  have hsort := Tuple.comp_perm_comp_sort_eq_comp_sort (f := (P.removeCell c).tileVal) (σ := e)
  have hrefl : Tuple.sort ((P.removeCell c).tileVal ∘ e) = 1 :=
    Tuple.sort_eq_refl_iff_monotone.mpr hmono
  funext i
  have h1 := congrFun hsort i
  rw [hrefl] at h1
  rw [sortedValues_apply]
  simpa [hcomp] using h1.symm

end Position

namespace MergeOp

variable {n : ℕ} {A : Set ℕ} {P Q R : Position n A}

private theorem comp_fiber_sum (m₁ : MergeOp n A P Q) (m₂ : MergeOp n A Q R) (k : Fin n) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧
      (if P.cells i ≠ none then m₂.target (m₁.target i) else i) = k), P.tileVal i) =
    ∑ j ∈ Finset.univ.filter (fun j ↦ Q.cells j ≠ none ∧ m₂.target j = k), Q.tileVal j := by
  have hcongr : Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧
      (if P.cells i ≠ none then m₂.target (m₁.target i) else i) = k) =
    (Finset.univ.filter (fun j ↦ Q.cells j ≠ none ∧ m₂.target j = k)).biUnion
      (fun j ↦ Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ m₁.target i = j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hi, hti⟩
      simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte] at hti
      refine ⟨m₁.target i, ?_, hi, rfl⟩
      exact ⟨(m₁.cells_ne_none_iff _).mpr ⟨m₁.target_occupied i hi, m₁.target_idem i hi⟩, hti⟩
    · rintro ⟨j, ⟨_, htj⟩, hi, hmi⟩
      exact ⟨hi, by simp [hi, hmi, htj]⟩
  rw [hcongr, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact (m₁.tileVal_eq hj.1).symm
  · intro j₁ _ j₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (hi₁.2.symm.trans hi₂.2)

/-- Sequential composition of two valid merge operations is a single valid merge operation. -/
def comp (m₁ : MergeOp n A P Q) (m₂ : MergeOp n A Q R) : MergeOp n A P R where
  target := fun i ↦ if P.cells i ≠ none then m₂.target (m₁.target i) else i
  target_occupied := by
    intro i hi
    simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte]
    have hq : Q.cells (m₁.target i) ≠ none :=
      (m₁.cells_ne_none_iff _).mpr ⟨m₁.target_occupied i hi, m₁.target_idem i hi⟩
    exact ((m₁.cells_ne_none_iff _).mp (m₂.target_occupied _ hq)).1
  target_idem := by
    intro i hi
    simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte]
    have hq : Q.cells (m₁.target i) ≠ none :=
      (m₁.cells_ne_none_iff _).mpr ⟨m₁.target_occupied i hi, m₁.target_idem i hi⟩
    have hq2 : Q.cells (m₂.target (m₁.target i)) ≠ none := m₂.target_occupied _ hq
    have hp2 := (m₁.cells_ne_none_iff _).mp hq2
    simp only [hp2.1, hp2.2, not_false_eq_true, ↓reduceIte]
    exact m₂.target_idem _ hq
  target_of_none := fun i hi ↦ by simp [hi]
  sum_mem := by
    intro k hk htk
    simp only [hk, ne_eq, not_false_eq_true, ↓reduceIte] at htk
    have hq1 : Q.cells (m₁.target k) ≠ none :=
      (m₁.cells_ne_none_iff _).mpr ⟨m₁.target_occupied k hk, m₁.target_idem k hk⟩
    have hqk : Q.cells k ≠ none := htk ▸ m₂.target_occupied _ hq1
    have hpk := (m₁.cells_ne_none_iff k).mp hqk
    have hm2k : m₂.target k = k := by simpa [hpk.2] using htk
    rw [comp_fiber_sum m₁ m₂ k]
    exact m₂.sum_mem k hqk hm2k
  result_eq := by
    intro k
    rw [m₂.result_eq k]
    have hiff : (P.cells k ≠ none ∧
        (if P.cells k ≠ none then m₂.target (m₁.target k) else k) = k) ↔
        (Q.cells k ≠ none ∧ m₂.target k = k) := by
      constructor
      · rintro ⟨hk, htk⟩
        simp only [hk, ne_eq, not_false_eq_true, ↓reduceIte] at htk
        have hq1 : Q.cells (m₁.target k) ≠ none :=
          (m₁.cells_ne_none_iff _).mpr ⟨m₁.target_occupied k hk, m₁.target_idem k hk⟩
        have hqk : Q.cells k ≠ none := htk ▸ m₂.target_occupied _ hq1
        have hpk := (m₁.cells_ne_none_iff k).mp hqk
        exact ⟨hqk, by simpa [hpk.2] using htk⟩
      · rintro ⟨hqk, hm2k⟩
        have hpk := (m₁.cells_ne_none_iff k).mp hqk
        exact ⟨hpk.1, by simp [hpk.1, hpk.2, hm2k]⟩
    by_cases hcond : Q.cells k ≠ none ∧ m₂.target k = k
    · have hcond' := hiff.mpr hcond
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
          ite_eq_left_of_eq_true _ _ (eq_true hcond')]
      exact congrArg some (comp_fiber_sum m₁ m₂ k).symm
    · have hcond' := mt hiff.mp hcond
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
          ite_eq_right_of_eq_false _ _ (eq_false hcond')]

/-- Merging all nonempty cells of `P` into a single nonempty cell `c`, given `P.totalValue ∈ A`. -/
def allToCell (P : Position n A) (c : Fin n) (hc : P.cells c ≠ none) (hmem : P.totalValue ∈ A) :
    MergeOp n A P (Position.singleTile c P.totalValue hmem) :=
  have hsum : (∑ i ∈ Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧
      (if P.cells i ≠ none then c else i) = c), P.tileVal i) = P.totalValue := by
    rw [Position.totalValue_eq_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ P.cells i ≠ none)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬P.cells i ≠ none), P.tileVal i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact Position.tileVal_of_none hi
    rw [hzero, add_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hi
    simp [hi]
  { target := fun i ↦ if P.cells i ≠ none then c else i
    target_occupied := fun i hi ↦ by simp [hi, hc]
    target_idem := fun i hi ↦ by simp [hi, hc]
    target_of_none := fun i hi ↦ by simp [hi]
    sum_mem := by
      intro j hj htj
      simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte] at htj
      subst htj
      rwa [hsum]
    result_eq := by
      intro j
      by_cases hjc : j = c
      · subst hjc
        rw [Position.singleTile_cells_self]
        have hcond : P.cells j ≠ none ∧ (if P.cells j ≠ none then j else j) = j :=
          ⟨hc, by simp⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hsum]
      · rw [Position.singleTile_cells_ne hjc]
        have hnot : ¬(P.cells j ≠ none ∧ (if P.cells j ≠ none then c else j) = j) := by
          rintro ⟨hj, htj⟩
          simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte] at htj
          exact hjc htj.symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] }

/-- Conjugating a merge operation by a cell permutation `σ : Equiv.Perm (Fin n)`. -/
def perm (m : MergeOp n A P Q) (σ : Equiv.Perm (Fin n)) :
    MergeOp n A (P.perm σ) (Q.perm σ) :=
  have hsum_eq : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter (fun i ↦ (P.perm σ).cells i ≠ none ∧
        σ (m.target (σ.symm i)) = j), (P.perm σ).tileVal i) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ m.target i = σ.symm j), P.tileVal i := by
    intro j
    refine Finset.sum_bij (fun i _ ↦ σ.symm i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Position.perm_cells] at hi ⊢
      exact ⟨hi.1, (Equiv.eq_symm_apply σ).mpr hi.2⟩
    · intro i₁ _ i₂ _ heq; exact σ.symm.injective heq
    · intro k hk
      refine ⟨σ k, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Position.perm_cells,
        Equiv.symm_apply_apply] at hk ⊢
      exact ⟨hk.1, (Equiv.eq_symm_apply σ).mp hk.2⟩
    · intro i _; exact Position.perm_tileVal P σ i
  { target := fun i ↦ σ (m.target (σ.symm i))
    target_occupied := by
      intro i hi
      rw [Position.perm_cells] at hi ⊢
      simpa using m.target_occupied (σ.symm i) hi
    target_idem := by
      intro i hi
      rw [Position.perm_cells] at hi
      simp only [Equiv.symm_apply_apply]
      exact congrArg σ (m.target_idem (σ.symm i) hi)
    target_of_none := by
      intro i hi
      rw [Position.perm_cells] at hi
      simp [m.target_of_none (σ.symm i) hi]
    sum_mem := by
      intro j hj htj
      rw [Position.perm_cells] at hj
      rw [hsum_eq j]
      exact m.sum_mem (σ.symm j) hj ((Equiv.eq_symm_apply σ).mpr htj)
    result_eq := by
      intro j
      rw [Position.perm_cells, m.result_eq (σ.symm j)]
      have hiff : ((P.perm σ).cells j ≠ none ∧ σ (m.target (σ.symm j)) = j) ↔
          (P.cells (σ.symm j) ≠ none ∧ m.target (σ.symm j) = σ.symm j) := by
        simp only [Position.perm_cells]
        exact and_congr_right fun _ ↦ (Equiv.eq_symm_apply σ).symm
      by_cases hcond : P.cells (σ.symm j) ≠ none ∧ m.target (σ.symm j) = σ.symm j
      · have hcond' := hiff.mpr hcond
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
            ite_eq_left_of_eq_true _ _ (eq_true hcond'), hsum_eq j]
      · have hcond' := mt hiff.mp hcond
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
            ite_eq_right_of_eq_false _ _ (eq_false hcond')] }

/-- Redirecting the destination of the merge group containing an occupied cell `i₀` from
`j₀ = m.target i₀` to `i₀` itself produces `Q.perm (Equiv.swap i₀ j₀)`. -/
def redirect (m : MergeOp n A P Q) (i₀ : Fin n) (hi₀ : P.cells i₀ ≠ none) :
    MergeOp n A P (Q.perm (Equiv.swap i₀ (m.target i₀))) :=
  let j₀ := m.target i₀
  let tgt : Fin n → Fin n := fun i ↦
    if P.cells i ≠ none then (if m.target i = j₀ then i₀ else m.target i) else i
  have hj₀_idem : m.target j₀ = j₀ := m.target_idem i₀ hi₀
  have hfilt_i0 : Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ tgt i = i₀) =
      Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ m.target i = j₀) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, tgt]
    constructor
    · rintro ⟨hi, hti⟩
      simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte] at hti
      by_cases hmi : m.target i = j₀
      · exact ⟨hi, hmi⟩
      · simp only [hmi, ↓reduceIte] at hti
        have hidem := m.target_idem i hi
        rw [hti] at hidem
        exact absurd (hti.trans hidem.symm) hmi
    · rintro ⟨hi, hmi⟩
      exact ⟨hi, by simp [hi, hmi]⟩
  have hfilt_other : ∀ j : Fin n, j ≠ i₀ → j ≠ j₀ →
      Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ tgt i = j) =
      Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ m.target i = j) := by
    intro j hji hjj
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, tgt]
    constructor
    · rintro ⟨hi, hti⟩
      simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte] at hti
      by_cases hmi : m.target i = j₀
      · simp only [hmi, ↓reduceIte] at hti
        exact absurd hti.symm hji
      · simp only [hmi, ↓reduceIte] at hti
        exact ⟨hi, hti⟩
    · rintro ⟨hi, hmi⟩
      refine ⟨hi, ?_⟩
      simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte, hmi, hjj]
  { target := tgt
    target_occupied := by
      intro i hi
      simp only [tgt, hi, ne_eq, not_false_eq_true, ↓reduceIte]
      split_ifs
      · exact hi₀
      · exact m.target_occupied i hi
    target_idem := by
      intro i hi
      simp only [tgt, hi, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases h1 : m.target i = j₀
      · simp [h1, hi₀, j₀]
      · have hocc : P.cells (m.target i) ≠ none := m.target_occupied i hi
        have hidem : m.target (m.target i) = m.target i := m.target_idem i hi
        simp [h1, hocc, hidem]
    target_of_none := fun i hi ↦ by simp [tgt, hi]
    sum_mem := by
      intro j hj htj
      by_cases hji : j = i₀
      · subst hji
        rw [hfilt_i0]
        exact m.sum_mem j₀ (m.target_occupied j hi₀) hj₀_idem
      · by_cases hjj : j = j₀
        · subst hjj
          simp only [tgt, hj, ne_eq, not_false_eq_true, ↓reduceIte, hj₀_idem] at htj
          exact absurd htj.symm hji
        · rw [hfilt_other j hji hjj]
          simp only [tgt, hj, ne_eq, not_false_eq_true, ↓reduceIte] at htj
          by_cases hmj : m.target j = j₀
          · simp only [hmj, ↓reduceIte] at htj
            exact absurd htj.symm hji
          · simp only [hmj, ↓reduceIte] at htj
            exact m.sum_mem j hj htj
    result_eq := by
      intro j
      rw [Position.perm_cells, Equiv.symm_swap, m.result_eq (Equiv.swap i₀ j₀ j)]
      by_cases hji : j = i₀
      · subst hji
        rw [Equiv.swap_apply_left]
        have hcondL : P.cells j ≠ none ∧ tgt j = j := ⟨hi₀, by simp [tgt, hi₀, j₀]⟩
        have hcondR : P.cells j₀ ≠ none ∧ m.target j₀ = j₀ :=
          ⟨m.target_occupied j hi₀, hj₀_idem⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcondR),
            ite_eq_left_of_eq_true _ _ (eq_true hcondL), hfilt_i0]
      · by_cases hjj : j = j₀
        · rw [hjj, Equiv.swap_apply_right]
          have hnotL : ¬(P.cells j₀ ≠ none ∧ tgt j₀ = j₀) := by
            rintro ⟨hj, htj⟩
            simp only [tgt, hj, ne_eq, not_false_eq_true, ↓reduceIte, hj₀_idem] at htj
            exact hji (hjj.trans htj.symm)
          have hnotR : ¬(P.cells i₀ ≠ none ∧ m.target i₀ = i₀) := by
            rintro ⟨_, hmi⟩
            exact hji (hjj.trans hmi)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnotR),
              ite_eq_right_of_eq_false _ _ (eq_false hnotL)]
        · rw [Equiv.swap_apply_of_ne_of_ne hji hjj]
          have hiff : (P.cells j ≠ none ∧ tgt j = j) ↔ (P.cells j ≠ none ∧ m.target j = j) := by
            constructor
            · rintro ⟨hj, htj⟩
              simp only [tgt, hj, ne_eq, not_false_eq_true, ↓reduceIte] at htj
              by_cases hmj : m.target j = j₀
              · simp only [hmj, ↓reduceIte] at htj
                exact absurd htj.symm hji
              · simp only [hmj, ↓reduceIte] at htj
                exact ⟨hj, htj⟩
            · rintro ⟨hj, hmj⟩
              exact ⟨hj, by simp only [tgt, hj, ne_eq, not_false_eq_true, ↓reduceIte, hmj, hjj]⟩
          by_cases hcond : P.cells j ≠ none ∧ m.target j = j
          · have hcond' := hiff.mpr hcond
            rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
                ite_eq_left_of_eq_true _ _ (eq_true hcond'), hfilt_other j hji hjj]
          · have hcond' := mt hiff.mp hcond
            rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
                ite_eq_right_of_eq_false _ _ (eq_false hcond')] }

/-- Embedding a merge operation on `n` cells into `n + 1` cells while keeping cell `c` fixed. -/
def embed (m : MergeOp n A P Q) (c : Fin (n + 1)) (o : Option ℕ)
    (ho : ∀ v, o = some v → v ∈ A) :
    MergeOp (n + 1) A (P.insertCell c o ho) (Q.insertCell c o ho) :=
  let tgt : Fin (n + 1) → Fin (n + 1) := fun i ↦
    if h : i = c then c else c.succAbove (m.target (finRemove h))
  have htgt_c : tgt c = c := by simp [tgt]
  have htgt_sa : ∀ j : Fin n, tgt (c.succAbove j) = c.succAbove (m.target j) := by
    intro j
    simp [tgt, Fin.succAbove_ne c j, finRemove_succAbove]
  have hfilt_c : ∀ (hc : (P.insertCell c o ho).cells c ≠ none),
      Finset.univ.filter (fun i ↦ (P.insertCell c o ho).cells i ≠ none ∧ tgt i = c) = {c} := by
    intro hc
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hi⟩
      by_contra hne
      rcases Fin.exists_succAbove_eq hne with ⟨j, rfl⟩
      rw [htgt_sa] at hi
      exact Fin.succAbove_ne c _ hi
    · rintro rfl; exact ⟨hc, htgt_c⟩
  have hsum_sa : ∀ k : Fin n,
      (∑ i ∈ Finset.univ.filter (fun i ↦ (P.insertCell c o ho).cells i ≠ none ∧
        tgt i = c.succAbove k), (P.insertCell c o ho).tileVal i) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ m.target i = k), P.tileVal i := by
    intro k
    refine Finset.sum_bij (fun i hi ↦
      have hic : i ≠ c := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        intro heq; rw [heq, htgt_c] at hi; exact Fin.succAbove_ne c k hi.2.symm
      finRemove hic) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hic : i ≠ c := by
        intro heq; rw [heq, htgt_c] at hi; exact Fin.succAbove_ne c k hi.2.symm
      rcases Fin.exists_succAbove_eq hic with ⟨l, rfl⟩
      rw [htgt_sa, Position.insertCell_cells_succAbove] at hi
      rw [finRemove_succAbove]
      exact ⟨hi.1, Fin.succAbove_right_injective hi.2⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have h1 : i₁ ≠ c := by
        intro h; rw [h, htgt_c] at hi₁; exact Fin.succAbove_ne c k hi₁.2.symm
      have h2 : i₂ ≠ c := by
        intro h; rw [h, htgt_c] at hi₂; exact Fin.succAbove_ne c k hi₂.2.symm
      have heq' : finRemove h1 = finRemove h2 := heq
      rw [← succAbove_finRemove h1, ← succAbove_finRemove h2, heq']
    · intro l hl
      refine ⟨c.succAbove l, ?_, finRemove_succAbove c l⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      rw [htgt_sa, Position.insertCell_cells_succAbove]
      exact ⟨hl.1, congrArg c.succAbove hl.2⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hic : i ≠ c := by
        intro h; rw [h, htgt_c] at hi; exact Fin.succAbove_ne c k hi.2.symm
      rcases Fin.exists_succAbove_eq hic with ⟨l, rfl⟩
      rw [finRemove_succAbove, Position.tileVal_eq_getD, Position.tileVal_eq_getD,
        Position.insertCell_cells_succAbove]
  { target := tgt
    target_occupied := by
      intro i hi
      by_cases hic : i = c
      · subst hic; rwa [htgt_c]
      · rcases Fin.exists_succAbove_eq hic with ⟨j, rfl⟩
        rw [Position.insertCell_cells_succAbove] at hi
        rw [htgt_sa, Position.insertCell_cells_succAbove]
        exact m.target_occupied j hi
    target_idem := by
      intro i hi
      by_cases hic : i = c
      · subst hic; simp [htgt_c]
      · rcases Fin.exists_succAbove_eq hic with ⟨j, rfl⟩
        rw [Position.insertCell_cells_succAbove] at hi
        rw [htgt_sa, htgt_sa, m.target_idem j hi]
    target_of_none := by
      intro i hi
      by_cases hic : i = c
      · subst hic; exact htgt_c
      · rcases Fin.exists_succAbove_eq hic with ⟨j, rfl⟩
        rw [Position.insertCell_cells_succAbove] at hi
        rw [htgt_sa, m.target_of_none j hi]
    sum_mem := by
      intro j hj htj
      by_cases hjc : j = c
      · subst hjc
        rw [hfilt_c hj, Finset.sum_singleton]
        exact (P.insertCell j o ho).tileVal_mem_of_ne_none hj
      · rcases Fin.exists_succAbove_eq hjc with ⟨k, rfl⟩
        rw [Position.insertCell_cells_succAbove] at hj
        rw [htgt_sa] at htj
        rw [hsum_sa k]
        exact m.sum_mem k hj (Fin.succAbove_right_injective htj)
    result_eq := by
      intro j
      by_cases hjc : j = c
      · subst hjc
        rw [Position.insertCell_cells_same]
        by_cases hoc : o = none
        · simp [hoc]
        · have hcond : (P.insertCell j o ho).cells j ≠ none ∧ tgt j = j := by
            simp [hoc, htgt_c]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hfilt_c hcond.1, Finset.sum_singleton]
          simpa using (P.insertCell j o ho).cells_eq_some_tileVal hcond.1
      · rcases Fin.exists_succAbove_eq hjc with ⟨k, rfl⟩
        rw [Position.insertCell_cells_succAbove, m.result_eq k]
        have hiff : ((P.insertCell c o ho).cells (c.succAbove k) ≠ none ∧
            tgt (c.succAbove k) = c.succAbove k) ↔ (P.cells k ≠ none ∧ m.target k = k) := by
          rw [Position.insertCell_cells_succAbove, htgt_sa]
          exact and_congr_right fun _ ↦
            ⟨fun h ↦ Fin.succAbove_right_injective h, congrArg c.succAbove⟩
        by_cases hcond : P.cells k ≠ none ∧ m.target k = k
        · have hcond' := hiff.mpr hcond
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
              ite_eq_left_of_eq_true _ _ (eq_true hcond'), hsum_sa k]
        · have hcond' := mt hiff.mp hcond
          rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
              ite_eq_right_of_eq_false _ _ (eq_false hcond')] }

/-- Transporting the source position of a merge operation along an equality preserves `target`. -/
def castLeft {P₁ P₂ Q : Position n A} (h : P₁ = P₂) (m : MergeOp n A P₁ Q) :
    MergeOp n A P₂ Q :=
  h ▸ m

theorem castLeft_target {P₁ P₂ Q : Position n A} (h : P₁ = P₂) (m : MergeOp n A P₁ Q)
    (i : Fin n) : (m.castLeft h).target i = m.target i := by
  cases h
  rfl

end MergeOp

namespace Step

variable {n : ℕ} {A : Set ℕ} {a : ℕ} {P Q R : Position n A}

/-- Composing a step with a subsequent merge operation yields a single valid step. -/
def compMerge (s : Step n A a P Q) (m : MergeOp n A Q R) : Step n A a P R where
  place := s.place
  place_empty := s.place_empty
  ha := s.ha
  merge := s.merge.comp m

private theorem perm_placeTile_eq (P : Position n A) (c : Fin n) (a : ℕ) (ha : a ∈ A)
    (σ : Equiv.Perm (Fin n)) :
    (P.perm σ).placeTile (σ c) a ha = (P.placeTile c a ha).perm σ := by
  ext i : 2
  by_cases hi : i = σ c
  · subst hi; simp
  · have hne : σ.symm i ≠ c := fun h ↦ hi (by simpa using congrArg σ h)
    simp [hi, hne]

/-- Conjugating a step by a cell permutation `σ : Equiv.Perm (Fin n)`. -/
def perm (s : Step n A a P Q) (σ : Equiv.Perm (Fin n)) :
    Step n A a (P.perm σ) (Q.perm σ) where
  place := σ s.place
  place_empty := by simpa [Position.perm_cells] using s.place_empty
  ha := s.ha
  merge := (s.merge.perm σ).castLeft (perm_placeTile_eq P s.place a s.ha σ).symm

theorem perm_place (s : Step n A a P Q) (σ : Equiv.Perm (Fin n)) :
    (s.perm σ).place = σ s.place := by rfl

theorem perm_merge_target (s : Step n A a P Q) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (s.perm σ).merge.target k = σ (s.merge.target (σ.symm k)) := by
  exact MergeOp.castLeft_target (perm_placeTile_eq P s.place a s.ha σ).symm (s.merge.perm σ) k

theorem isEager_perm (s : Step n A a P Q) (σ : Equiv.Perm (Fin n)) (hs : s.IsEager) :
    (s.perm σ).IsEager := by
  rw [isEager_iff] at hs ⊢
  intro i hi hne
  have hi' : (P.placeTile s.place a s.ha).cells (σ.symm i) ≠ none := by
    change ((P.perm σ).placeTile (σ s.place) a s.ha).cells i ≠ none at hi
    rw [perm_placeTile_eq, Position.perm_cells] at hi
    exact hi
  rw [perm_merge_target] at hne ⊢
  change σ (s.merge.target (σ.symm i)) = (s.perm σ).merge.target (σ s.place)
  rw [perm_merge_target, Equiv.symm_apply_apply]
  have hne' : s.merge.target (σ.symm i) ≠ σ.symm i := fun h ↦ hne (by simp [h])
  exact congrArg σ (hs (σ.symm i) hi' hne')

/-- Redirecting the merge group of an occupied cell `i₀` to land on `i₀`. -/
def redirect (s : Step n A a P Q) (i₀ : Fin n)
    (hi₀ : (P.placeTile s.place a s.ha).cells i₀ ≠ none) :
    Step n A a P (Q.perm (Equiv.swap i₀ (s.merge.target i₀))) where
  place := s.place
  place_empty := s.place_empty
  ha := s.ha
  merge := s.merge.redirect i₀ hi₀

theorem redirect_place (s : Step n A a P Q) (i₀ : Fin n)
    (hi₀ : (P.placeTile s.place a s.ha).cells i₀ ≠ none) :
    (s.redirect i₀ hi₀).place = s.place := by rfl

theorem redirect_merge_target_eq (s : Step n A a P Q) (i₀ : Fin n)
    (hi₀ : (P.placeTile s.place a s.ha).cells i₀ ≠ none) (i : Fin n) :
    (s.redirect i₀ hi₀).merge.target i =
      if (P.placeTile s.place a s.ha).cells i ≠ none then
        (if s.merge.target i = s.merge.target i₀ then i₀ else s.merge.target i)
      else i := by
  rfl

theorem redirect_merge_target_self (s : Step n A a P Q) (i₀ : Fin n)
    (hi₀ : (P.placeTile s.place a s.ha).cells i₀ ≠ none) :
    (s.redirect i₀ hi₀).merge.target i₀ = i₀ := by
  rw [redirect_merge_target_eq]
  simp [hi₀]

theorem isEager_redirect (s : Step n A a P Q) (i₀ : Fin n)
    (hi₀ : (P.placeTile s.place a s.ha).cells i₀ ≠ none) (hs : s.IsEager) :
    (s.redirect i₀ hi₀).IsEager := by
  rw [isEager_iff] at hs ⊢
  intro i hi hne
  set P₁ := P.placeTile s.place a s.ha
  set j₀ := s.merge.target i₀
  have hi_occ : P₁.cells i ≠ none := hi
  have hplace_occ : P₁.cells s.place ≠ none := by simp [P₁]
  rw [redirect_merge_target_eq] at hne ⊢
  change (if P₁.cells i ≠ none then if s.merge.target i = j₀ then i₀ else s.merge.target i else i) =
    (s.redirect i₀ hi₀).merge.target s.place
  rw [redirect_merge_target_eq]
  change (if P₁.cells i ≠ none then if s.merge.target i = j₀ then i₀ else s.merge.target i else i) =
    (if P₁.cells s.place ≠ none then if s.merge.target s.place = j₀ then i₀
      else s.merge.target s.place else s.place)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hi_occ),
      ite_eq_left_of_eq_true _ _ (eq_true hplace_occ)]
  have hne' : (if s.merge.target i = j₀ then i₀ else s.merge.target i) ≠ i := by
    rw [ite_eq_left_of_eq_true _ _ (eq_true hi_occ)] at hne
    exact hne
  by_cases h1 : s.merge.target i = j₀
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hne' ⊢
    by_cases h2 : s.merge.target s.place = j₀
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
    · exfalso
      by_cases hij : i = j₀
      · have hi₀_ne : s.merge.target i₀ ≠ i₀ := by
          intro heq
          exact hne' (heq.symm.trans hij.symm)
        exact h2 (hs i₀ hi₀ hi₀_ne).symm
      · have hni : s.merge.target i ≠ i := by rw [h1]; exact Ne.symm hij
        exact h2 (h1.symm.trans (hs i hi_occ hni)).symm
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hne' ⊢
    have hsp : s.merge.target i = s.merge.target s.place := hs i hi_occ hne'
    have h2 : s.merge.target s.place ≠ j₀ := by rwa [← hsp]
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
    exact hsp

private theorem insertCell_placeTile_eq (P : Position n A) (p : Fin n) (a : ℕ) (ha : a ∈ A)
    (c : Fin (n + 1)) (o : Option ℕ) (ho : ∀ v, o = some v → v ∈ A) :
    (P.insertCell c o ho).placeTile (c.succAbove p) a ha =
      (P.placeTile p a ha).insertCell c o ho := by
  ext i : 2
  by_cases hic : i = c
  · subst hic
    have hne : i ≠ i.succAbove p := (Fin.succAbove_ne i p).symm
    simp [hne]
  · rcases Fin.exists_succAbove_eq hic with ⟨j, rfl⟩
    by_cases hjp : j = p
    · subst hjp; simp
    · have hne : c.succAbove j ≠ c.succAbove p :=
        fun h ↦ hjp (Fin.succAbove_right_injective h)
      simp [hne, hjp]

/-- Embedding a step on `n` cells into `n + 1` cells while leaving cell `c` fixed. -/
def embed (s : Step n A a P Q) (c : Fin (n + 1)) (o : Option ℕ)
    (ho : ∀ v, o = some v → v ∈ A) :
    Step (n + 1) A a (P.insertCell c o ho) (Q.insertCell c o ho) where
  place := c.succAbove s.place
  place_empty := by simp [s.place_empty]
  ha := s.ha
  merge := insertCell_placeTile_eq P s.place a s.ha c o ho ▸ s.merge.embed c o ho

end Step

namespace Play

variable {n : ℕ} {A : Set ℕ} {a : ℕ}

/-- Conjugating a play by a cell permutation `σ : Equiv.Perm (Fin n)`. -/
def perm : {P Q : Position n A} → Play n A a P Q → (σ : Equiv.Perm (Fin n)) →
    Play n A a (P.perm σ) (Q.perm σ)
  | _, _, .nil P, σ => .nil (P.perm σ)
  | _, _, .cons s rest, σ => .cons (s.perm σ) (rest.perm σ)

@[simp]
theorem length_perm {P Q : Position n A} (p : Play n A a P Q) (σ : Equiv.Perm (Fin n)) :
    (p.perm σ).length = p.length := by
  induction p with
  | nil _ => simp [perm]
  | cons _ _ ih => simp [perm, ih]

theorem isEager_perm {P Q : Position n A} (p : Play n A a P Q) (σ : Equiv.Perm (Fin n))
    (hp : p.IsEager) : (p.perm σ).IsEager := by
  induction p with
  | nil _ => simp [perm]
  | cons s rest ih =>
    rw [isEager_cons] at hp
    rw [perm, isEager_cons]
    exact ⟨s.isEager_perm σ hp.1, ih hp.2⟩

/-- Embedding a play on `n` cells into `n + 1` cells while holding cell `c` fixed. -/
def embed : {P Q : Position n A} → Play n A a P Q → (c : Fin (n + 1)) → (o : Option ℕ) →
    (ho : ∀ v, o = some v → v ∈ A) →
    Play (n + 1) A a (P.insertCell c o ho) (Q.insertCell c o ho)
  | _, _, .nil P, c, o, ho => .nil (P.insertCell c o ho)
  | _, _, .cons s rest, c, o, ho => .cons (s.embed c o ho) (rest.embed c o ho)

@[simp]
theorem length_embed {P Q : Position n A} (p : Play n A a P Q) (c : Fin (n + 1))
    (o : Option ℕ) (ho : ∀ v, o = some v → v ∈ A) :
    (p.embed c o ho).length = p.length := by
  induction p with
  | nil _ => simp [embed]
  | cons _ _ ih => simp [embed, ih]

/-- Composing a final merge operation into the last step of a non-empty play. -/
def compLastMerge : {P Q R : Position n A} → (p : Play n A a P Q) → (0 < p.length) →
    MergeOp n A Q R → Play n A a P R
  | _, _, _, .nil _, hlen, _ => absurd (length_nil _ ▸ hlen) (Nat.lt_irrefl 0)
  | _, _, _, .cons s (.nil _), _, m => .cons (s.compMerge m) (.nil _)
  | _, _, _, .cons s (.cons s' rest), _, m =>
    .cons s (compLastMerge (.cons s' rest) (by simp) m)

@[simp]
theorem length_compLastMerge {P Q R : Position n A} (p : Play n A a P Q) (hlen : 0 < p.length)
    (m : MergeOp n A Q R) : (p.compLastMerge hlen m).length = p.length := by
  induction p with
  | nil _ => exact absurd (length_nil _ ▸ hlen) (Nat.lt_irrefl 0)
  | cons s rest ih =>
    cases rest with
    | nil _ => simp [compLastMerge]
    | cons s' rest' =>
      simp only [compLastMerge, length_cons]
      rw [ih (by simp) m, length_cons]

end Play

theorem reachable_perm {n : ℕ} {A : Set ℕ} {a : ℕ} {P : Position n A}
    (h : Reachable n A a P) (σ : Equiv.Perm (Fin n)) :
    Reachable n A a (P.perm σ) := by
  rw [reachable_iff] at h ⊢
  rcases h with ⟨p⟩
  exact ⟨Position.perm_empty σ ▸ p.perm σ⟩

theorem reachable_compLastMerge {n : ℕ} {A : Set ℕ} {a : ℕ} {P Q : Position n A}
    (hpos : ∀ x ∈ A, 0 < x) (h : Reachable n A a P) (hP : P ≠ Position.empty n A)
    (m : MergeOp n A P Q) :
    Reachable n A a Q := by
  rw [reachable_iff] at h ⊢
  rcases h with ⟨p⟩
  have hlen : 0 < p.length := by
    by_contra h0
    have hl0 : p.length = 0 := by omega
    have htv := p.totalValue_eq
    rw [Position.empty_totalValue, hl0, mul_zero, zero_add] at htv
    exact hP ((Position.totalValue_eq_zero_iff hpos P).mp htv)
  exact ⟨p.compLastMerge hlen m⟩

theorem reachableSingle_iff_forall_cell {n : ℕ} {A : Set ℕ} {x : ℕ} (hx : x ∈ A) (c : Fin n) :
    ReachableSingle n A x ↔ Reachable n A 1 (Position.singleTile c x hx) := by
  rw [reachableSingle_iff]
  constructor
  · rintro ⟨c', _, h⟩
    have h' := reachable_perm h (Equiv.swap c' c)
    simpa [Position.perm_singleTile] using h'
  · intro h
    exact ⟨c, hx, h⟩

end Papers.arxiv_1804_07396
